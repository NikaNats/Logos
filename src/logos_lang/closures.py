"""The ``compiled`` engine: lowers a parsed program into nested Python closures.

The AST visitor re-discovers every node on every execution: which rule it is, which method
handles it, what its children are. This compiler does that once per node and returns a
zero-argument closure (a ``Thunk``) that only does the node's work, so loops and mysteries
stop paying for tree dispatch.

It is an optimisation, never a second definition of the language:

* Fast paths cover only operands whose result cannot differ from the visitor's (``int + int``
  and the like). Everything else, including every error message, is delegated to the same
  ``LogosInterpreter`` methods the visitor calls. Put new semantics there.
* A rule without a ``_c_<rule>`` method runs on the visitor, so new grammar works here before
  anyone teaches this file about it.
"""

from __future__ import annotations

import operator
from collections.abc import Callable
from typing import TYPE_CHECKING, Any, Dict, List, Optional

from lark import Tree

from .exceptions import LogosError, SecurityError
from .models import AGAIN, DISMISS, LoopSignal, ReturnValue, TailCall, UserFunction
from .types import EXACT_HOST_TYPES, Diptych, TypeCanon, unescape_string

if TYPE_CHECKING:
    from .interpreter import LogosInterpreter

Thunk = Callable[[], Any]

# What a statement can return to stop the block it is in.
_SIGNALS = frozenset({ReturnValue, LoopSignal})

_NUMBERS = frozenset({int, float})
_SCALARS = frozenset({int, float, str, bool})

# Operators that cannot fail when both operands have the same one of these exact types
# (`bool` is a different type from `int` here). Division and modulo have their own closures.
_SAFE_BINARY: Dict[str, tuple[Callable[[Any, Any], Any], frozenset[type]]] = {
    "add": (operator.add, _NUMBERS),
    "sub": (operator.sub, _NUMBERS),
    "mul": (operator.mul, _NUMBERS),
    "lt": (operator.lt, _NUMBERS),
    "gt": (operator.gt, _NUMBERS),
    "le": (operator.le, _NUMBERS),
    "ge": (operator.ge, _NUMBERS),
}

# Statements that never yield a signal: control always goes on to the next one.
_NEVER_STOPS = frozenset({"proclaim", "amend", "inscribe", "expr_stmt", "silence", "mystery_def"})

# Statements that never bind a name in the block they stand in. A block made only of these
# needs no scope frame of its own, because nothing could ever be stored in it.
_NON_BINDING = frozenset(
    {
        "proclaim", "amend", "expr_stmt", "silence", "offer", "dismiss", "again", "block",
        "discernment", "chant", "litany", "vigil",
    }
)


def _binds_in_place(statement: Any) -> bool:
    """True if running ``statement`` may declare a name in the enclosing block's scope."""
    rule = getattr(statement, "data", None)
    if rule == "contemplation":
        # A case body that is a bare statement runs in the enclosing scope.
        return any(_binds_in_place(case.children[1]) for case in statement.children[1:])
    return rule not in _NON_BINDING


class ClosureCompiler:
    def __init__(self, interpreter: "LogosInterpreter") -> None:
        self._interp = interpreter
        # True only for code that is lexically outside every block and mystery: the one
        # place where the visitor's type stack is empty and it may elide global checks.
        self._top_level = False

    def compile_program(self, tree: Tree[Any]) -> List[Thunk]:
        self._top_level = True
        try:
            return [self._compile(statement) for statement in tree.children]
        finally:
            self._top_level = False

    def compile_body(self, body: Tree[Any]) -> Thunk:
        """Compile a mystery's body block."""
        return self._nested(body)

    def _nested(self, node: Any) -> Thunk:
        outer = self._top_level
        self._top_level = False
        try:
            return self._compile(node)
        finally:
            self._top_level = outer

    def _compile(self, node: Any) -> Thunk:
        method: Optional[Callable[[Any], Thunk]] = getattr(self, f"_c_{node.data}", None)
        return method(node) if method is not None else self._on_visitor(node)

    def _on_visitor(self, node: Any) -> Thunk:
        visit = self._interp.visit
        return lambda: visit(node)

    def _args(self, node: Any, index: int) -> List[Thunk]:
        if len(node.children) <= index or not node.children[index]:
            return []
        return [self._compile(child) for child in node.children[index].children]

    def _locator(self, node: Any) -> Callable[[LogosError], None]:
        """Record ``node``'s position on an error, as ``LogosInterpreter.visit`` does."""
        meta = getattr(node, "meta", None)
        if meta is None or getattr(meta, "empty", True):
            return lambda _exc: None
        interp, line, column = self._interp, meta.line, meta.column
        return lambda exc: exc.attach_location(line, column, interp._current_file)

    def _located(self, node: Any, run: Callable[..., Any]) -> Callable[..., Any]:
        """``run``, with errors located at ``node``. For slow paths: it costs a call."""
        locate = self._locator(node)

        def located(*args: Any) -> Any:
            try:
                return run(*args)
            except LogosError as exc:
                locate(exc)
                raise

        return located

    # --- Statements ---

    def _c_block(self, node: Any) -> Thunk:
        statements = [self._nested(child) for child in node.children]

        def run_statements() -> Any:
            result = None
            for statement in statements:
                result = statement()
                if type(result) in _SIGNALS:
                    return result
            return result

        *first, last = statements or [lambda: None]

        def run_straight_through() -> Any:
            for statement in first:
                statement()
            return last()

        # When only the last statement can stop the block, its result is the block's.
        if all(child.data in _NEVER_STOPS for child in node.children[:-1]):
            run_statements = run_straight_through

        if not any(_binds_in_place(child) for child in node.children):
            return statements[0] if len(statements) == 1 else run_statements

        interp, scope = self._interp, self._interp.scope

        def run_block() -> Any:
            # A call swaps these lists out and restores them, so they stay valid throughout.
            frames, types = scope.stack, interp._type_stack
            frames.append({})
            types.append({})
            try:
                return run_statements()
            finally:
                types.pop()
                frames.pop()

        return run_block

    def _c_proclaim(self, node: Any) -> Thunk:
        interp = self._interp
        value = self._compile(node.children[0])
        locate = self._locator(node)

        def proclaim() -> None:
            try:
                interp._emit("☩", interp._format_value(value()))
            except LogosError as exc:
                locate(exc)
                raise

        return proclaim

    def _c_expr_stmt(self, node: Any) -> Thunk:
        return self._compile(node.children[0])

    def _c_silence(self, _node: Any) -> Thunk:
        return lambda: None

    def _c_dismiss(self, _node: Any) -> Thunk:
        return lambda: DISMISS

    def _c_again(self, _node: Any) -> Thunk:
        return lambda: AGAIN

    def _c_inscribe(self, node: Any) -> Thunk:
        interp, scope = self._interp, self._interp.scope
        name = str(node.children[0])
        declared = str(node.children[1]) if len(node.children) == 3 else None
        expr = self._compile(node.children[-1])
        bind = self._located(node, interp._inscribe_value)

        def inscribe_typed() -> Any:
            value = expr()
            bind(name, declared, value)
            return value

        def inscribe_untyped() -> Any:
            value = expr()
            frames = scope.stack
            if frames and name not in frames[-1]:
                # A new local: an untyped shadow of whatever is outside (see _UNTYPED).
                interp._type_stack[-1][name] = ""
                frames[-1][name] = value
            else:
                bind(name, None, value)
            return value

        return inscribe_untyped if declared is None else inscribe_typed

    def _c_amend(self, node: Any) -> Thunk:
        target, value_node = node.children
        expr = self._compile(value_node)
        if target.data == "mut_var":
            return self._amend_variable(node, str(target.children[0]), expr)

        interp = self._interp
        locate = self._locator(node)
        container = self._mutable_target(target.children[0])

        if target.data == "mut_attr":
            name = str(target.children[1])

            def amend_attr() -> None:
                try:
                    value = expr()
                    interp._mutate_attr(container(), name, value)
                except LogosError as exc:
                    locate(exc)
                    raise

            return amend_attr

        index = self._compile(target.children[1])

        def amend_item() -> None:
            try:
                value = expr()
                aggregate = container()
                position = index()
                if type(aggregate) is list and type(position) is int:
                    try:
                        aggregate[position] = value
                        return
                    except IndexError:
                        pass  # reported below
                interp._mutate_item(aggregate, position, value)
            except LogosError as exc:
                locate(exc)
                raise

        return amend_item

    def _amend_variable(self, node: Any, name: str, expr: Thunk) -> Thunk:
        interp, scope = self._interp, self._interp.scope
        global_values, global_types = scope.globals, interp._global_types
        may_elide = self._top_level
        check = self._located(node, interp._enforce_value_type)
        unknown = self._located(node, scope.mutate)

        def amend_variable() -> None:
            value = expr()
            declared: Optional[str] = None
            type_frames = interp._type_stack
            if type_frames:  # at the top level there is nothing to search
                for types in reversed(type_frames):
                    if name in types:
                        declared = types[name]
                        break
                else:
                    declared = global_types.get(name)
            else:
                declared = global_types.get(name)
            if (
                declared
                and EXACT_HOST_TYPES.get(declared) is not type(value)
                and not (may_elide and interp._elided_declared_types.get(name) == declared)
            ):
                check(value, declared, name)
            frames = scope.stack
            if frames:
                for frame in reversed(frames):
                    if name in frame:
                        frame[name] = value
                        return
            if name in global_values:
                global_values[name] = value
                return
            unknown(name, value)

        return amend_variable

    def _mutable_target(self, node: Any) -> Thunk:
        """The aggregate an ``amend`` path walks through. Errors belong to the ``amend``."""
        interp = self._interp
        if node.data == "mut_var":
            name, scope = str(node.children[0]), interp.scope
            return lambda: scope.get(name)
        inner = self._mutable_target(node.children[0])
        if node.data == "mut_attr":
            attr = str(node.children[1])
            return lambda: interp._read_attr(inner(), attr)
        index = self._compile(node.children[1])
        return lambda: interp._read_item(inner(), index())

    def _condition(self, node: Any, context: str) -> Thunk:
        """A ``discern``/``chant`` condition: evaluates to a Bool or raises."""
        interp = self._interp
        condition = self._compile(node.children[0])
        check = self._located(node, interp._enforce_value_type)

        def checked() -> Any:
            value = condition()
            if value is not True and value is not False:
                check(value, "Bool", context)
            return value

        # Comparisons and logic already yield a Bool or raise.
        rule = getattr(node.children[0], "data", None)
        always_bool = rule in {
            "lt", "gt", "le", "ge", "eq", "ne", "and_op", "or_op", "not_op", "verily", "nay",
        }
        return condition if always_bool else checked

    def _c_discernment(self, node: Any) -> Thunk:
        condition = self._condition(node, "discern condition")
        then = self._nested(node.children[1])
        otherwise_node = node.children[2] if len(node.children) > 2 else None
        if otherwise_node is None:
            return lambda: then() if condition() else None
        otherwise = self._nested(otherwise_node)
        return lambda: then() if condition() else otherwise()

    def _c_chant(self, node: Any) -> Thunk:
        condition = self._condition(node, "chant condition")
        body = self._nested(node.children[1])

        def chant() -> Any:
            while condition():
                result = body()
                if type(result) is ReturnValue:
                    return result
                if result is DISMISS:
                    break
            return None

        return chant

    def _c_litany(self, node: Any) -> Thunk:
        interp, scope = self._interp, self._interp.scope
        name = str(node.children[0])
        iterable = self._compile(node.children[1])
        body = self._nested(node.children[2])
        items = self._located(node, interp._litany_items)

        def litany() -> Any:
            for item in items(iterable()):
                frames, types = scope.stack, interp._type_stack
                frames.append({name: item})
                types.append({name: ""})
                try:
                    result = body()
                finally:
                    types.pop()
                    frames.pop()
                if type(result) is ReturnValue:
                    return result
                if result is DISMISS:
                    break
            return None

        return litany

    def _c_vigil(self, node: Any) -> Thunk:
        interp = self._interp
        attempt = self._nested(node.children[0])
        name = str(node.children[1])
        confess = self._nested(node.children[2])

        def vigil() -> Any:
            try:
                return attempt()
            except (SecurityError, MemoryError):
                raise  # terminal, as in LogosInterpreter.vigil
            except Exception as exc:
                interp._push_block_scope()
                try:
                    interp._inscribe_value(name, None, str(exc))
                    return confess()
                finally:
                    interp._pop_block_scope()

        return vigil

    def _c_contemplation(self, node: Any) -> Thunk:
        target = self._compile(node.children[0])
        cases: List[tuple[Optional[Thunk], Thunk]] = []
        for case in node.children[1:]:
            pattern, body = case.children
            # None is the wildcard. The body is compiled in place: it may be a bare statement.
            matcher = None if pattern.data == "wildcard" else self._compile(pattern)
            cases.append((matcher, self._compile(body)))
        values_equal = TypeCanon.values_equal

        def contemplation() -> Any:
            value = target()
            for matcher, body in cases:
                if matcher is None or values_equal(value, matcher()):
                    return body()
            return None

        return contemplation

    def _c_offer(self, node: Any) -> Thunk:
        expr = node.children[0]
        if expr.data != "call":
            value = self._compile(expr)
            return lambda: ReturnValue(value())

        interp, scope = self._interp, self._interp.scope
        name = str(expr.children[0])
        args = self._args(expr, 1)
        locate = self._locator(node)

        def offer_call() -> ReturnValue:
            try:
                values = [arg() for arg in args]
                spirit = scope.get(name)
                if isinstance(spirit, UserFunction) and (
                    spirit.owner is interp or spirit.owner is None
                ):
                    return ReturnValue(TailCall(spirit, values))
                return ReturnValue(interp._call_value(spirit, values, name))
            except LogosError as exc:
                locate(exc)
                raise

        return offer_call

    # --- Mysteries and calls ---

    def _c_mystery_def(self, node: Any) -> Thunk:
        interp = self._interp
        name = str(node.children[0])
        signature = interp._read_signature(node.children[1:])
        code = self.compile_body(signature.body)
        return self._located(
            node, lambda: interp._define_mystery(name, interp._close_over(name, signature, code))
        )

    def _c_mystery_expr(self, node: Any) -> Thunk:
        interp = self._interp
        signature = interp._read_signature(node.children)
        code = self.compile_body(signature.body)
        return lambda: interp._close_over("anonymous", signature, code)

    def _c_call(self, node: Any) -> Thunk:
        interp, scope = self._interp, self._interp.scope
        name = str(node.children[0])
        args = self._args(node, 1)
        locate = self._locator(node)

        def call() -> Any:
            try:
                values = [arg() for arg in args]
                return interp._call_value(scope.get(name), values, name)
            except LogosError as exc:
                locate(exc)
                raise

        return call

    def _c_method_call(self, node: Any) -> Thunk:
        interp = self._interp
        receiver = self._compile(node.children[0])
        name = str(node.children[1])
        args = self._args(node, 2)
        locate = self._locator(node)

        def method_call() -> Any:
            try:
                spirit = interp._callable_member(receiver(), name)
                return interp._call_value(spirit, [arg() for arg in args], name)
            except LogosError as exc:
                locate(exc)
                raise

        return method_call

    def _c_call_value(self, node: Any) -> Thunk:
        interp = self._interp
        callee = self._compile(node.children[0])
        args = self._args(node, 1)
        locate = self._locator(node)

        def call_value() -> Any:
            try:
                spirit = callee()
                name = interp._require_callable(spirit)
                return interp._call_value(spirit, [arg() for arg in args], name)
            except LogosError as exc:
                locate(exc)
                raise

        return call_value

    # --- Expressions ---

    def _constant(self, node: Any) -> Any:
        """The value of a number or text written in place, else None."""
        rule = getattr(node, "data", None)
        if rule == "atom" and len(node.children) == 1:
            return self._constant(node.children[0])
        if rule in ("number", "string"):
            try:
                return self._compile(node)()
            except LogosError:  # a number too long to read fails when it runs, not before
                return None
        return None

    def _c_atom(self, node: Any) -> Thunk:
        return self._compile(node.children[0]) if node.children else lambda: None

    def _c_number(self, node: Any) -> Thunk:
        try:
            value = self._interp.number(node)
        except ValueError:  # beyond Python's digit limit: fail when it runs, not before
            return self._on_visitor(node)
        return lambda: value

    def _c_string(self, node: Any) -> Thunk:
        value = unescape_string(str(node.children[0])[1:-1])
        return lambda: value

    def _c_intonation(self, node: Any) -> Thunk:
        parts = [
            self._intoned(part) if part.data == "intoned" else self._compile(part)
            for part in node.children
        ]
        join = self._interp._join_intoned
        return self._located(node, lambda: join([part() for part in parts]))

    def _intoned(self, node: Any) -> Thunk:
        value, spec = self._compile(node.children[0]), str(node.children[1])
        intone = self._interp._intone_value
        return lambda: intone(value(), spec)

    def _c_verily(self, _node: Any) -> Thunk:
        return lambda: True

    def _c_nay(self, _node: Any) -> Thunk:
        return lambda: False

    def _c_var(self, node: Any) -> Thunk:
        scope = self._interp.scope
        global_values = scope.globals
        name = str(node.children[0])
        unknown = self._located(node, scope.get)

        def var() -> Any:
            frames = scope.stack
            if frames:
                if name in (innermost := frames[-1]):
                    return innermost[name]
                for frame in reversed(frames):
                    if name in frame:
                        return frame[name]
            if name in global_values:
                return global_values[name]
            return unknown(name)

        return var

    def _c_procession(self, node: Any) -> Thunk:
        items = [self._compile(child) for child in node.children]
        return lambda: [item() for item in items]

    def _c_diptych(self, node: Any) -> Thunk:
        interp = self._interp
        pairs = [
            (self._compile(pair.children[0]), self._compile(pair.children[1]))
            for pair in node.children
        ]
        new_key = self._located(node, interp._new_diptych_key)

        def diptych() -> Diptych:
            result = Diptych()
            for key_expr, value_expr in pairs:
                key = new_key(result, key_expr())
                result[key] = value_expr()
            return result

        return diptych

    def _c_write_icon(self, node: Any) -> Thunk:
        interp = self._interp
        name = str(node.children[0])
        assigns = [
            (str(assign.children[0]), self._compile(assign.children[1]))
            for assign in (node.children[1].children if len(node.children) > 1 else [])
        ]
        locate = self._locator(node)

        def write_icon() -> Dict[str, Any]:
            try:
                schema = interp._icon_schema(name)
                return interp._construct_icon(
                    name, schema, {field: value() for field, value in assigns}
                )
            except LogosError as exc:
                locate(exc)
                raise

        return write_icon

    def _c_get_attr(self, node: Any) -> Thunk:
        obj_expr = self._compile(node.children[0])
        name = str(node.children[1])
        read = self._located(node, self._interp._read_attr)
        reserved = name.startswith("_")

        def get_attr() -> Any:
            obj = obj_expr()
            if type(obj) is dict and name in obj and not reserved:
                return obj[name]
            return read(obj, name)

        return get_attr

    def _c_get_item(self, node: Any) -> Thunk:
        obj_expr = self._compile(node.children[0])
        index_expr = self._compile(node.children[1])
        read = self._located(node, self._interp._read_item)

        def get_item() -> Any:
            obj = obj_expr()
            index = index_expr()
            if type(index) is int and (type(obj) is list or type(obj) is str):
                try:
                    return obj[index]
                except IndexError:
                    pass  # reported below
            return read(obj, index)

        return get_item

    def _binary(self, node: Any) -> Thunk:
        op = str(node.data)
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        apply, safe = _SAFE_BINARY[op]
        checked = self._located(node, self._interp._eval_binary_op)
        constant = self._constant(node.children[1])
        if type(constant) in safe:
            # `i + 1`, `n < 2`: the right side needs neither a call nor a type check.
            constant_kind = type(constant)

            def binary_constant() -> Any:
                a = left()
                if type(a) is constant_kind:
                    return apply(a, constant)
                return checked(op, a, constant)

            return binary_constant

        def binary() -> Any:
            a = left()
            b = right()
            kind = type(a)
            if kind is type(b) and kind in safe:
                return apply(a, b)
            return checked(op, a, b)

        return binary

    _c_add = _c_sub = _c_mul = _c_lt = _c_gt = _c_le = _c_ge = _binary

    def _c_div(self, node: Any) -> Thunk:
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        checked = self._located(node, self._interp._eval_binary_op)

        def div() -> Any:
            a = left()
            b = right()
            if type(a) is float and type(b) is float and b:
                return a / b
            return checked("div", a, b)  # int / int may overflow a float

        return div

    def _c_mod(self, node: Any) -> Thunk:
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        checked = self._located(node, self._interp._eval_binary_op)
        constant = self._constant(node.children[1])
        if type(constant) is int and constant:

            def mod_constant() -> Any:
                a = left()
                return a % constant if type(a) is int else checked("mod", a, constant)

            return mod_constant

        def mod() -> Any:
            a = left()
            b = right()
            if type(a) is int and type(b) is int and b:
                return a % b
            return checked("mod", a, b)

        return mod

    def _c_neg(self, node: Any) -> Thunk:
        operand = self._compile(node.children[0])
        negate = self._located(node, self._interp._negate)

        def neg() -> Any:
            value = operand()
            return -value if type(value) in _NUMBERS else negate(value)

        return neg

    def _equality(self, node: Any) -> Thunk:
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        values_equal = TypeCanon.values_equal
        constant = self._constant(node.children[1])
        if type(constant) in _SCALARS:
            constant_kind = type(constant)

            def equal_constant() -> bool:
                a = left()
                if type(a) is constant_kind:
                    return bool(a == constant)
                return values_equal(a, constant)

            return equal_constant

        def equal() -> bool:
            a = left()
            b = right()
            kind = type(a)
            if kind is type(b) and kind in _SCALARS:
                return bool(a == b)
            return values_equal(a, b)

        return equal

    def _c_eq(self, node: Any) -> Thunk:
        return self._equality(node)

    def _c_ne(self, node: Any) -> Thunk:
        equal = self._equality(node)
        return lambda: not equal()

    def _c_and_op(self, node: Any) -> Thunk:
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        require = self._located(node, self._interp._require_bool)
        return lambda: require(right(), "and") if require(left(), "and") else False

    def _c_or_op(self, node: Any) -> Thunk:
        left, right = self._compile(node.children[0]), self._compile(node.children[1])
        require = self._located(node, self._interp._require_bool)
        return lambda: True if require(left(), "or") else require(right(), "or")

    def _c_not_op(self, node: Any) -> Thunk:
        operand = self._compile(node.children[0])
        require = self._located(node, self._interp._require_bool)
        return lambda: not require(operand(), "not")

    def _c_transfigure(self, node: Any) -> Thunk:
        operand = self._compile(node.children[0])
        target = str(node.children[1])
        cast = self._located(node, self._interp._cast_value)
        return lambda: cast(operand(), target)
