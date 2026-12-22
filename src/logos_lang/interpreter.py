import ctypes
import os
import re
import sys
import weakref
from typing import Any, Dict, List, Optional

from lark import Tree
from lark.visitors import Interpreter

from .bytecode import BytecodeCompiler, BytecodeProgram, BytecodeUnsupported, BytecodeVM
from .closures import ClosureCompiler, Thunk
from .exceptions import LogosError, SecurityError
from .ffi import FFIManager
from .grammar import check_loop_control, expand_intonations
from .interfaces import ConsoleIO, IOHandler, _resolve_print
from .intonation import render
from .lexicon import OPERATOR_SYMBOLS, closest, counsel_for_operation, counsel_for_type
from .models import (
    AGAIN,
    DISMISS,
    ForeignFunction,
    LoopSignal,
    ModuleFunction,
    ReturnValue,
    SecurityContext,
    Signature,
    TailCall,
    UserFunction,
)
from .modules import Module, ModuleManager
from .scope import ScopeManager
from .static_analysis import StaticTypeAnalyzer
from .stdlib import StdLib
from .types import EXACT_HOST_TYPES, Diptych, TypeCanon, logos_repr

# უნიკალური Sentinel ობიექტი Pattern Matching-ისთვის
WILDCARD_SENTINEL = object()

# Type-frame marker for a local that shadows an outer binding without declaring a type.
_UNTYPED = ""

# Host (Python) frames one Logos call can use: visit -> block -> statement -> expression ->
# call -> _call_value -> _invoke_user_function, measured at ~23 for a simple body. The host
# limit must cover LOGOS_MAX_RECURSION Logos calls, or deep recursion fails with "Host
# recursion limit reached" long before the documented "Pride: Recursion depth exceeded".
_HOST_FRAMES_PER_CALL = 40

# Bounds for LOGOS_MAX_RECURSION. The host recursion limit is raised to cover it, and an
# unbounded value would let the C stack overflow (a segfault) before "Pride" is reported.
_DEFAULT_MAX_RECURSION = 1000
_MAX_RECURSION_CEILING = 10_000
_DEFAULT_MAX_TCO = 1_000_000


def _env_int(name: str, default: int, low: int, high: int) -> int:
    """Read a positive integer policy knob from the environment, as an actionable error."""
    raw = os.environ.get(name)
    if raw is None or not raw.strip():
        return default
    try:
        value = int(raw.strip())
    except ValueError:
        raise LogosError(
            f"Canon Error: {name} must be a whole number between {low} and {high}, got {raw!r}."
        ) from None
    if not low <= value <= high:
        raise LogosError(
            f"Canon Error: {name} must be between {low} and {high}, got {value}."
        )
    return value


def _did_you_mean(name: str, candidates: Any) -> Optional[str]:
    """Counsel for a misspelt member: the closest one, or else all there are."""
    names = [str(c) for c in candidates if not str(c).startswith("_")]
    near = closest(name, names)
    if near:
        return f"did you mean '{near}'?"
    return f"it has: {', '.join(names)}" if 0 < len(names) <= 8 else None


# Builtins registered by any interpreter (module interpreters have their own StdLib, so their
# builtins are distinct objects). Weak, so finished interpreters' builtins can be collected.
_HOST_BUILTINS: "weakref.WeakSet[Any]" = weakref.WeakSet()


def _is_host_builtin(value: Any) -> bool:
    """True only for registered stdlib builtins, never for host methods read off values."""
    if not callable(value):
        return False
    try:
        return value in _HOST_BUILTINS
    except TypeError:  # unhashable or not weak-referenceable, e.g. `xs.append`
        return False


class LogosInterpreter(Interpreter[Any, Any]):
    def __init__(
        self,
        base_path: Optional[str] = None,
        module_manager: Optional[ModuleManager] = None,
        security: Optional[SecurityContext] = None,
        io_handler: Optional[IOHandler] = None,
        execution_engine: Optional[str] = None,
        enable_static_type_elision: bool = True,
        trusted_lsp_types: Optional[Dict[str, str]] = None,
        script_args: Optional[List[str]] = None,
    ):
        self.base_path = os.path.abspath(base_path or os.getcwd())
        self.security = security if security is not None else SecurityContext.strict()
        self.scope = ScopeManager()
        self.ffi = FFIManager(self.security)
        # The interpreter that creates the module manager owns it, and closes the module
        # interpreters' resources in close().
        self._owns_module_manager = module_manager is None
        self.module_manager = module_manager if module_manager else ModuleManager()
        self.module_manager.security = self.security
        self.stdlib = StdLib(
            self.base_path,
            security=self.security,
            script_args=script_args,
            quota=self.module_manager.scroll_quota,
        )
        self.io = io_handler if io_handler is not None else ConsoleIO()

        self.stdlib.register_into(self.scope)
        self._builtin_snapshot: Dict[str, Any] = dict(self.scope.globals)
        for value in self._builtin_snapshot.values():
            if callable(value):
                _HOST_BUILTINS.add(value)
        self._recursion_depth = 0
        self._max_recursion = _env_int(
            "LOGOS_MAX_RECURSION", _DEFAULT_MAX_RECURSION, 1, _MAX_RECURSION_CEILING
        )
        # Parsed once: the trampoline used to re-read the environment on every call.
        self._max_tail_hops = max(
            _env_int("LOGOS_MAX_TCO", _DEFAULT_MAX_TCO, 1, 10**12), self._max_recursion * 100
        )
        self._current_file = os.path.join(self.base_path, "__main__.lg")

        self._global_types: Dict[str, str] = {}
        self._type_stack: List[Dict[str, str]] = []
        self._icons: Dict[str, Dict[str, str]] = {}
        # Icon schemas of aliased traditions: used only to check icon values those modules
        # hand out (closed records), never for `write` or to shadow this program's icons.
        self._foreign_icons: Dict[str, Dict[str, str]] = {}

        # _max_recursion is capped, so this stays bounded (at most ~401k host frames).
        try:
            sys.setrecursionlimit(
                max(sys.getrecursionlimit(), self._max_recursion * _HOST_FRAMES_PER_CALL + 1000)
            )
        except Exception:  # an embedding host may forbid changing it; "Pride" still applies
            pass

        self._re_icon = re.compile(r"^[A-Z][A-Za-z0-9_]*$")
        self._re_func = re.compile(r"^[a-z][a-z0-9_]*$")
        self.execution_engine = (
            execution_engine or os.environ.get("LOGOS_EXECUTION_ENGINE", "compiled")
        ).lower()
        self.enable_static_type_elision = enable_static_type_elision
        self.trusted_lsp_types = dict(trusted_lsp_types or {})
        self._elided_declared_types: Dict[str, str] = {}
        self._bytecode_compiler = BytecodeCompiler()
        self._bytecode_vm = BytecodeVM(self)
        self._closure_compiler = ClosureCompiler(self)
        self._last_execution_backend = "visitor"

    def visit(self, tree: Any) -> Any:
        if isinstance(tree, Tree) and tree.data == "start":
            # Also done by parse_source; must precede the analysis, which reads the holes.
            expand_intonations(tree, self._current_file)
            self._prepare_static_type_elision(tree)
            try:
                return self._execute_start_tree(tree)
            except (LogosError, SecurityError) as exc:
                exc.attach_location(None, None, self._current_file)
                raise
            except Exception as exc:
                raise LogosError(
                    f"Anathema: Unhandled host exception was trapped: {type(exc).__name__}: {exc}",
                    source_file=self._current_file,
                ) from exc
        try:
            return super().visit(tree)
        except LogosError as exc:
            # Innermost node with a position wins; outer frames leave it untouched.
            meta = getattr(tree, "meta", None)
            if meta is not None and not getattr(meta, "empty", True):
                exc.attach_location(meta.line, meta.column, self._current_file)
            raise

    def close(self) -> None:
        """Release host resources (open scroll descriptors) held by this interpreter and,
        when it created its module manager, by every module it imported."""
        self.stdlib.close_all()
        if self._owns_module_manager:
            self.module_manager.close_all()

    def __enter__(self) -> "LogosInterpreter":
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    # --- Scope helpers shared with the bytecode VM ---

    def _push_block_scope(self) -> None:
        self.scope.push_frame({})
        self._type_stack.append({})

    def _pop_block_scope(self) -> None:
        self._type_stack.pop()
        self.scope.pop_frame()

    def _execute_start_tree(self, tree: Tree[Any]) -> Any:
        # Also done by parse_source; repeated for trees parsed with create_parser().
        check_loop_control(tree, self._current_file)
        engine = self.execution_engine
        if engine == "compiled":
            self._last_execution_backend = "compiled"
            return [run() for run in self._closure_compiler.compile_program(tree)]

        strict_vm = engine in {"vm", "bytecode", "vm-strict", "bytecode-strict"}
        try_vm = engine in {
            "vm",
            "bytecode",
            "vm-strict",
            "bytecode-strict",
            "vm-hybrid",
            "bytecode-hybrid",
        }

        if try_vm:
            try:
                program = self._bytecode_compiler.compile(tree)
            except BytecodeUnsupported as exc:
                if strict_vm:
                    raise LogosError(
                        "Bytecode VM strict mode rejected unsupported construct: "
                        f"{exc}"
                    ) from exc
            else:
                self._last_execution_backend = "vm"
                return self._bytecode_vm.run(program)

        self._last_execution_backend = "visitor"
        # Not Lark's visit_children: it bypasses `visit`, which records error locations.
        return [self.visit(statement) for statement in tree.children]

    def compile_bytecode(self, tree: Any) -> BytecodeProgram:
        if not isinstance(tree, Tree):
            raise LogosError("Bytecode compilation requires a parsed syntax tree.")
        expand_intonations(tree, self._current_file)
        return self._bytecode_compiler.compile(tree)

    def _prepare_static_type_elision(self, tree: Tree[Any]) -> None:
        self._elided_declared_types = {}
        if not self.enable_static_type_elision:
            return

        inferred = StaticTypeAnalyzer().analyze(tree)
        self._elided_declared_types.update(inferred.bindings)
        self._elided_declared_types.update(self.trusted_lsp_types)

    # --- Root Statements ---

    def proclaim(self, tree: Any) -> None:
        self._emit("☩", self._format_value(self.visit(tree.children[0])))

    @staticmethod
    def _format_value(val: Any) -> str:
        """Top-level ``proclaim`` text: Text prints raw, while Processions and Diptychs use
        the same Logos rendering at every depth (``[Verily, "x"]``, never Python's
        ``[True, 'x']``)."""
        if val is True:
            return "Verily"
        if val is False:
            return "Nay"
        if isinstance(val, (list, Diptych)):
            return logos_repr(val)
        return str(val)

    def _emit(self, symbol: str, message: str) -> None:
        try:
            self.io.emit(symbol, message)
        except Exception:
            try:
                _resolve_print()(f"{symbol} {message}")
            except Exception as exc:
                raise LogosError(
                    f"Anathema: Could not proclaim output: {type(exc).__name__}: {exc}"
                ) from exc

    def inscribe(self, tree: Any) -> Any:
        name = str(tree.children[0])
        declared_type = str(tree.children[1]) if len(tree.children) == 3 else None
        expr_idx = 2 if declared_type is not None else 1
        val = self.visit(tree.children[expr_idx])
        self._inscribe_value(name, declared_type, val)
        return val

    def _inscribe_value(self, name: str, declared_type: Optional[str], value: Any) -> None:
        """Declare ``name`` in the innermost scope (shared by both engines).

        An untyped ``inscribe`` that introduces a *new* local shadows any outer binding,
        including its declared type, so the shadow is untyped. Re-inscribing a name in the
        same scope keeps that scope's declared type.
        """
        if declared_type is not None:
            self._declare_type(name, declared_type)
        elif self.scope.stack and name not in self.scope.stack[-1]:
            self._type_stack[-1][name] = _UNTYPED
        self._enforce_declared_type(name, value)
        self.scope.declare(name, value)

    def amend(self, tree: Any) -> None:
        target_node, value_node = tree.children
        value = self.visit(value_node)
        self._perform_mutation(target_node, value)

    def expr_stmt(self, tree: Any) -> Any:
        return self.visit(tree.children[0])

    # --- Flow Control ---

    def block(self, tree: Any) -> Any:
        self._push_block_scope()
        try:
            result = None
            for stmt in tree.children:
                result = self.visit(stmt)
                if isinstance(result, (ReturnValue, LoopSignal)):
                    return result
            return result
        finally:
            self._pop_block_scope()

    def discernment(self, tree: Any) -> Any:
        cond_val = self.visit(tree.children[0])
        self._enforce_value_type(cond_val, "Bool", context="discern condition")
        if cond_val:
            return self.visit(tree.children[1])
        otherwise = tree.children[2] if len(tree.children) > 2 else None
        if otherwise is None:
            return None
        # Either an `otherwise` block or a chained `otherwise discern`.
        return self.visit(otherwise)

    def chant(self, tree: Any) -> Any:
        condition, body = tree.children
        while True:
            cond_val = self.visit(condition)
            self._enforce_value_type(cond_val, "Bool", context="chant condition")
            if not cond_val:
                break
            result = self.visit(body)
            if isinstance(result, ReturnValue):
                return result
            if result is DISMISS:
                break

    def litany(self, tree: Any) -> Any:
        """``litany x in xs { … } amen``: run the body once per item, ``x`` bound in a
        fresh scope each time. Iterates a snapshot, so the body may change ``xs``."""
        name_token, iterable_node, body = tree.children
        name = str(name_token)
        for item in self._litany_items(self.visit(iterable_node)):
            self._push_block_scope()
            try:
                self._inscribe_value(name, None, item)
                result = self.visit(body)
            finally:
                self._pop_block_scope()
            if isinstance(result, ReturnValue):
                return result
            if result is DISMISS:
                break
        return None

    @staticmethod
    def _litany_items(value: Any) -> List[Any]:
        """Items a litany walks (shared by both engines): a Procession's elements, a
        Text's characters, or a Diptych's keys, as a snapshot."""
        if isinstance(value, (list, str)):
            return list(value)
        if isinstance(value, Diptych):
            return list(value.keys())
        actual = TypeCanon.get_type_of_value(value)
        raise LogosError(
            f"Canon Error: litany walks a Procession, Text or Diptych, got {actual}."
        )

    def dismiss(self, _: Any) -> LoopSignal:
        return DISMISS

    def again(self, _: Any) -> LoopSignal:
        return AGAIN

    # --- Diptych (map) ---

    def diptych(self, tree: Any) -> Diptych:
        result = Diptych()
        for pair in tree.children:
            key = self._new_diptych_key(result, self.visit(pair.children[0]))
            result[key] = self.visit(pair.children[1])
        return result

    def _build_diptych(self, flat: List[Any]) -> Diptych:
        """VM helper: ``[k1, v1, k2, v2, …]`` → Diptych with the same checks."""
        result = Diptych()
        for i in range(0, len(flat), 2):
            key = self._new_diptych_key(result, flat[i])
            result[key] = flat[i + 1]
        return result

    def _new_diptych_key(self, entries: Diptych, key: Any) -> Any:
        """Validate a key of a ``diptych`` literal, which may not repeat an earlier one."""
        key = self._diptych_key(key)
        if key in entries:
            raise LogosError(f"Canon Error: Duplicate Diptych key {logos_repr(key)}.")
        return key

    @staticmethod
    def _diptych_key(key: Any) -> Any:
        if isinstance(key, bool) or not isinstance(key, (str, int)):
            actual = TypeCanon.get_type_of_value(key)
            raise LogosError(f"Canon Error: Diptych keys are Text or HolyInt, got {actual}.")
        return key

    def vigil(self, tree: Any) -> Any:
        try_blk, err_var, catch_blk = tree.children
        try:
            return self.visit(try_blk)
        except SecurityError:
            # Sandbox violations are terminal: scripts must not be able to catch and
            # probe policy boundaries.
            raise
        except Exception as e:
            # The confess variable is a fresh, untyped local of the confess block. Binding it
            # with `scope.set` overwrote any outer variable of the same name, ignoring its
            # declared type, and from inside a mystery could rewrite a global.
            self._push_block_scope()
            try:
                self._inscribe_value(str(err_var), None, str(e))
                return self.visit(catch_blk)
            finally:
                self._pop_block_scope()

    def offer(self, tree: Any) -> ReturnValue:
        expr = tree.children[0]
        if getattr(expr, "data", None) == "call":
            func_name = str(expr.children[0])
            args_node = expr.children[1] if len(expr.children) > 1 else None
            args = [self.visit(c) for c in args_node.children] if args_node else []
            spirit = self.scope.get(func_name)
            if isinstance(spirit, UserFunction) and spirit.owner in (None, self):
                return ReturnValue(TailCall(spirit, args))
            # Not trampolined (builtin, module or foreign function): call it with the
            # arguments already evaluated. Re-visiting `expr` evaluated them twice.
            return ReturnValue(self._call_value(spirit, args, func_name))
        return ReturnValue(self.visit(expr))

    def silence(self, tree: Any) -> None:
        return None

    # --- Functions & Traditions ---

    def tradition(self, tree: Any) -> Dict[str, Any]:
        rel_path = str(tree.children[0])[1:-1]
        alias = str(tree.children[1]) if len(tree.children) > 1 else None
        requestor = getattr(self, "_current_file", os.path.join(self.base_path, "__main__.lg"))
        module = self.module_manager.load_module(
            requestor_path=requestor, rel_path=rel_path, parent_interp=self
        )

        if alias:
            # An aliased import binds only the alias. The module's global types stay in its
            # own namespace (enforced on `amend Alias.x` via module.types), so two aliased
            # modules may declare the same global name with different types. Its icon
            # schemas are kept only as a fallback for checking icon values it hands out;
            # they never replace this program's own icons.
            for icon_name, schema in module.icons.items():
                self._foreign_icons.setdefault(icon_name, schema)
            self._enforce_binding_type(alias, module.exports)
            self.scope.declare(alias, module.exports)
            return module.exports

        for icon_name, schema in module.icons.items():
            existing = self._icons.get(icon_name)
            if existing is not None and existing != schema:
                raise LogosError(
                    f"Canon Error: Tradition '{rel_path}' defines icon '{icon_name}' "
                    "differently from this program; import it with an alias "
                    f"(tradition \"{rel_path}\" as Name;)."
                )
            self._icons[icon_name] = schema
        for name, type_name in module.types.items():
            self._declare_type(name, type_name)
        for name, value in module.exports.items():
            if name == "__icon__":
                continue
            # Like `inscribe`, an import binds in the innermost scope: inside a mystery or
            # block it is a local (with the module's type, or an untyped shadow), never a
            # write to an outer frame or a global.
            if (
                name not in module.types
                and self.scope.stack
                and name not in self._type_stack[-1]
            ):
                self._type_stack[-1][name] = _UNTYPED
            # An import rebinds the name, so it must honour a type already declared for it.
            self._enforce_binding_type(name, value)
            self.scope.declare(name, value)
        return module.exports

    def mystery_def(self, tree: Any) -> None:
        name = str(tree.children[0])
        self._define_mystery(name, self._build_function(name, tree.children[1:]))

    def _define_mystery(self, name: str, func: UserFunction) -> None:
        if not self._re_func.fullmatch(name):
            raise LogosError(f"Canon Error: Mystery name '{name}' must be snake_case.")
        # Defining a mystery binds its name like `inscribe`: a variable already declared
        # with a type (`inscribe f: HolyInt = 1;`) must not silently become a function.
        self._enforce_binding_type(name, func)
        self.scope.declare(name, func)

    def mystery_expr(self, tree: Any) -> UserFunction:
        """An anonymous ``mystery (params) { … } amen`` evaluates to a closure."""
        return self._build_function("anonymous", tree.children)

    def _build_function(self, name: str, parts: List[Any]) -> UserFunction:
        signature = self._read_signature(parts)
        code = None
        if self.execution_engine == "compiled":  # e.g. a mystery typed into the REPL
            code = self._closure_compiler.compile_body(signature.body)
        return self._close_over(name, signature, code)

    @staticmethod
    def _read_signature(parts: List[Any]) -> Signature:
        """Read ``[params?, return_type?, body]``."""
        idx = 0
        params = []
        param_types: Dict[str, Optional[str]] = {}
        if getattr(parts[idx], "data", "") == "params":
            for p in parts[idx].children:
                p_name = str(p.children[0])
                params.append(p_name)
                param_types[p_name] = str(p.children[1]) if len(p.children) > 1 else None
            idx += 1
        return_type = None
        if getattr(parts[idx], "type", "") == "NAME":
            return_type = str(parts[idx])
            idx += 1
        return Signature(params, param_types, return_type, parts[idx])

    def _close_over(self, name: str, signature: Signature, code: Optional[Thunk]) -> UserFunction:
        """Build a function closing over the current local frames (lexical scoping)."""
        return UserFunction(
            name,
            signature.params,
            signature.body,
            param_types=signature.param_types,
            return_type=signature.return_type,
            closure_frames=list(self.scope.stack),
            closure_types=list(self._type_stack),
            owner=self,
            code=code,
        )

    def apocrypha(self, tree: Any) -> None:
        lib_str = str(tree.children[0])[1:-1]
        func_name = str(tree.children[1])
        idx = 2
        arg_types = []
        untyped: List[str] = []
        if idx < len(tree.children) and getattr(tree.children[idx], "data", "") == "params":
            for p in tree.children[idx].children:
                if len(p.children) > 1:
                    arg_types.append(str(p.children[1]))
                else:
                    untyped.append(f"parameter '{p.children[0]}'")
                    arg_types.append("Float")
            idx += 1
        ret_type = "Float"
        if idx < len(tree.children) and getattr(tree.children[idx], "type", "") == "NAME":
            ret_type = str(tree.children[idx])
        else:
            untyped.append("return type")
        # An omitted type used to become Float silently, i.e. a guessed C signature, which
        # is exactly what the inferred-signature policy gates.
        if untyped and not self.security.allow_inferred_ffi_signatures:
            raise SecurityError(
                f"Security Violation: Apocrypha '{func_name}' has no declared "
                f"{', '.join(untyped)}; declare explicit types (e.g. "
                f"`apocrypha \"{lib_str}\" mystery {func_name}(x: Float) -> Float;`) or "
                "enable --allow-inferred-ffi-signatures."
            )
        func_def = self.ffi.bind_function(lib_str, func_name, arg_types, ret_type)
        if func_name in self._global_types:
            self._enforce_value_type(func_def, self._global_types[func_name], context=func_name)
        self.scope.register_builtin(func_name, func_def)

    def call(self, tree: Any) -> Any:
        func_name = str(tree.children[0])
        args_node = tree.children[1] if len(tree.children) > 1 else None
        args = [self.visit(c) for c in args_node.children] if args_node else []
        return self._call_by_name(func_name, args)

    def method_call(self, tree: Any) -> Any:
        """``receiver.name(args)``: call a function stored on a module alias or aggregate."""
        name = str(tree.children[1])
        spirit = self._callable_member(self.visit(tree.children[0]), name)
        args_node = tree.children[2] if len(tree.children) > 2 else None
        args = [self.visit(c) for c in args_node.children] if args_node else []
        return self._call_value(spirit, args, name)

    def _callable_member(self, receiver: Any, name: str) -> Any:
        # Only Logos aggregates (module aliases, icons) have callable members. Host values
        # such as lists, strings or function objects expose Python methods that must never
        # become callable from Logos code (`xs.append`, `"…".format`, `f.body…`).
        if not isinstance(receiver, dict):
            actual = TypeCanon.get_type_of_value(receiver)
            raise LogosError(f"Anathema: {actual} has no callable member '{name}'.")
        spirit = self._read_attr(receiver, name)
        if not isinstance(spirit, (UserFunction, ModuleFunction, ForeignFunction)):
            raise LogosError(f"Anathema: '{name}' is not callable.")
        return spirit

    def call_value(self, tree: Any) -> Any:
        """``expr(args)``: call the function an expression evaluates to, e.g. ``make()(2)``."""
        spirit = self.visit(tree.children[0])
        name = self._require_callable(spirit)
        args_node = tree.children[1] if len(tree.children) > 1 else None
        args = [self.visit(c) for c in args_node.children] if args_node else []
        return self._call_value(spirit, args, name)

    @staticmethod
    def _require_callable(spirit: Any) -> str:
        """Reject a non-callable callee before its arguments run; returns its display name."""
        if not isinstance(
            spirit, (UserFunction, ModuleFunction, ForeignFunction)
        ) and not _is_host_builtin(spirit):
            actual = TypeCanon.get_type_of_value(spirit)
            raise LogosError(f"Anathema: a {actual} value is not callable.")
        return spirit.name if isinstance(spirit, UserFunction) else "expression"

    def _call_by_name(self, func_name: str, args: List[Any]) -> Any:
        """Single call path for both engines (the VM's CALL opcode delegates here)."""
        return self._call_value(self.scope.get(func_name), args, func_name)

    def _call_value(self, spirit: Any, args: List[Any], func_name: str) -> Any:
        """Invoke any callable Logos value; ``func_name`` is used only in messages."""
        owner = spirit.owner if isinstance(spirit, UserFunction) else None
        if owner is not None and owner is not self:
            # Defined in another interpreter (a closure returned by a module, or a main-
            # program function passed into one): run it against its own globals.
            module = owner.module_manager._modules.get(owner._current_file)
            if module is not None and module.interpreter is owner:
                spirit = ModuleFunction(spirit, owner, module.exports)
            else:
                return owner._call_value(spirit, args, func_name)

        if isinstance(spirit, ModuleFunction):
            return self._invoke_module_function(spirit, args)

        if self._recursion_depth > self._max_recursion:
            raise LogosError("Pride: Recursion depth exceeded.")

        self._recursion_depth += 1
        try:
            if isinstance(spirit, UserFunction):
                return self._invoke_user_function(spirit, args)
            if isinstance(spirit, ForeignFunction):
                return self._invoke_foreign_function(spirit, args)
            # Of host callables, only the registered builtins may run: a host method read
            # off a value (`inscribe push = xs.append;`) must never become callable.
            if _is_host_builtin(spirit):
                return spirit(*args)
            raise LogosError(f"Anathema: '{func_name}' is not callable.")
        except RecursionError as e:
            raise LogosError("Pride: Host recursion limit reached.") from e
        finally:
            self._recursion_depth -= 1

    @staticmethod
    def _invoke_module_function(spirit: ModuleFunction, args: List[Any]) -> Any:
        """Run a function in its defining module, then publish the module globals it may have
        amended to the module's exports. (The other direction, ``amend Mod.x = ...``, reaches
        the module's globals at once: see ``_mutate_attr``.) Functions that the module re-exports from *other* modules keep their
        own owning interpreter.
        """
        owner = spirit.interpreter
        module = owner.module_manager._modules.get(owner._current_file)
        try:
            return owner._invoke_user_function(spirit.func, args)
        finally:
            if module is not None:
                module.sync_exports()

    def _invoke_user_function(self, func: UserFunction, args: List[Any]) -> Any:
        """Call a Logos function with lexical scoping.

        The body runs on the frames the function closed over plus a fresh frame for its
        parameters, never on the caller's frames, so a callee cannot see the caller's
        locals. The caller's frames are restored afterwards, including on errors.
        Tail calls (``offer f(...)``) are trampolined without growing the host stack.
        """
        current_func = func
        current_args = args
        tail_hops = 0
        # Return types of functions that handed their result over with a tail call: the
        # final value must satisfy each of them, not just the last callee's. Keyed by type,
        # so memory stays bounded by the number of distinct types (TCO stays O(1)).
        pending_returns: Dict[str, str] = {}
        tail_limit = self._max_tail_hops

        saved_frames = self.scope.stack
        saved_types = self._type_stack
        try:
            while True:
                if len(current_args) != len(current_func.params):
                    raise LogosError(
                        f"Invocation Error: {current_func.name} expects "
                        f"{len(current_func.params)} args, got {len(current_args)}.",
                        hint=f"call it as: {current_func.name}({', '.join(current_func.params)})",
                    )
                if tail_hops > tail_limit:
                    raise LogosError("Pride: Tail-call loop exceeded recursion policy.")

                if current_func.has_typed_params:
                    for p_name, arg_val in zip(current_func.params, current_args):
                        p_type = current_func.param_types.get(p_name)
                        if p_type and EXACT_HOST_TYPES.get(p_type) is not type(arg_val):
                            self._enforce_value_type(
                                arg_val, p_type, context=f"{current_func.name} param '{p_name}'"
                            )

                self.scope.stack = [
                    *current_func.closure_frames,
                    dict(zip(current_func.params, current_args)),
                ]
                # Parameters shadow outer names, including their declared types.
                self._type_stack = [
                    *current_func.closure_types,
                    current_func.param_type_frame.copy(),
                ]

                code = current_func.code
                result = code() if code is not None else self.visit(current_func.body)
                if isinstance(result, LoopSignal):  # pragma: no cover - rejected before run
                    raise LogosError(f"Canon Error: '{result.keyword}' outside of a loop.")

                if isinstance(result, ReturnValue):
                    if isinstance(result.value, TailCall):
                        if current_func.return_type:
                            pending_returns.setdefault(
                                current_func.return_type, current_func.name
                            )
                        tail_hops += 1
                        current_func = result.value.func
                        current_args = result.value.args
                        continue
                    res_val = result.value
                else:
                    res_val = result

                if current_func.return_type:
                    self._enforce_value_type(
                        res_val, current_func.return_type, context=f"{current_func.name} return"
                    )
                for return_type, owner_name in pending_returns.items():
                    self._enforce_value_type(res_val, return_type, context=f"{owner_name} return")
                return res_val
        finally:
            self.scope.stack = saved_frames
            self._type_stack = saved_types

    def _invoke_foreign_function(self, func: ForeignFunction, args: List[Any]) -> Any:
        if func.argtypes and len(args) != len(func.argtypes):
            raise LogosError(
                f"Invocation Error: Foreign function expects {len(func.argtypes)} args."
            )
        if not func.argtypes and args:
            if not self.security.allow_inferred_ffi_signatures:
                raise LogosError(
                    "Security Violation: Inferred Apocrypha signatures are disabled. "
                    "Declare explicit parameter types or enable inferred signatures explicitly."
                )
            inferred_argtypes = [self.ffi.infer_ctype_from_value(a) for a in args]
            func_ptr = ctypes.cast(func.func, ctypes.c_void_p).value
            if func_ptr is None:
                raise LogosError("Schism: Apocrypha symbol resolved to a null pointer.")
            proto = ctypes.CFUNCTYPE(func.restype, *inferred_argtypes)
            isolated_call = proto(func_ptr)
            inferred_def = ForeignFunction(isolated_call, func.restype, inferred_argtypes)
            c_args = self.ffi.marshal_args(args, inferred_def)
            return isolated_call(*c_args)
        c_args = self.ffi.marshal_args(args, func)
        return func.func(*c_args)

    # --- Structures (Icons) ---

    def icon_def(self, tree: Any) -> None:
        name = str(tree.children[0])
        if not self._re_icon.fullmatch(name):
            raise LogosError(f"Canon Error: Icon name '{name}' must be Capitalized.")
        if name in TypeCanon.KNOWN_DECL:
            # `icon Module {}` / `icon HolyInt {}` would let `write` forge built-in values.
            raise LogosError(
                f"Canon Error: '{name}' is a built-in type and cannot be declared as an icon."
            )
        fields: Dict[str, str] = {}
        for decl in tree.children[1:]:
            if getattr(decl, "data", None) == "field_decl":
                field_name = str(decl.children[0])
                if field_name.startswith("_"):
                    # Underscore names are runtime-reserved (the `__icon__` nominal tag).
                    raise LogosError(
                        f"Canon Error: Icon field '{field_name}' in '{name}' is reserved; "
                        "field names may not start with '_'."
                    )
                fields[field_name] = str(decl.children[1])
        self._icons[name] = fields

    def write_icon(self, tree: Any) -> Dict[str, Any]:
        name = str(tree.children[0])
        schema = self._icon_schema(name)
        assigns = self.visit(tree.children[1]) if len(tree.children) > 1 else []
        return self._construct_icon(name, schema, dict(assigns))

    def _icon_schema(self, name: str) -> Dict[str, str]:
        # Only declared icons can be written. Built-in type names (`write HolyInt {…}`,
        # `write Module {}`) used to pass here unchecked and forge values of those types.
        if name not in self._icons:
            if name in TypeCanon.KNOWN_DECL:
                raise LogosError(
                    f"Canon Error: '{name}' is a built-in type, not an icon; it cannot be written."
                )
            raise LogosError(
                f"Canon Error: Unknown icon type '{name}'.",
                hint=counsel_for_type(name, self._icons),
            )
        return self._icons[name]

    def _construct_icon(
        self, name: str, schema: Dict[str, str], values: Dict[str, Any]
    ) -> Dict[str, Any]:
        obj = {"__icon__": name}
        # An empty schema (`icon Empty {} amen`) is still a closed record.
        for field_name, field_type in schema.items():
            if field_name not in values:
                raise LogosError(
                    f"Canon Error: Missing field '{field_name}' when constructing icon '{name}'."
                )
            self._enforce_value_type(
                values[field_name], field_type, context=f"{name}.{field_name}"
            )
        for provided_field in values:
            if provided_field not in schema:
                raise LogosError(
                    f"Canon Error: Undeclared field '{provided_field}' in write {name}.",
                    hint=_did_you_mean(provided_field, schema),
                )
        obj.update(values)
        return obj

    def assign_list(self, tree: Any) -> List[tuple[str, Any]]:
        return [self.visit(c) for c in tree.children]

    def assign(self, tree: Any) -> tuple[str, Any]:
        return (str(tree.children[0]), self.visit(tree.children[1]))

    # --- Data Access & Mutation ---

    def _perform_mutation(self, node: Any, value: Any) -> None:
        rule = getattr(node, "data", None)
        if rule == "mut_var":
            name = str(node.children[0])
            self._enforce_declared_type(name, value)
            self.scope.mutate(name, value)
        elif rule == "mut_attr":
            container = self._evaluate_mutable_target(node.children[0])
            self._mutate_attr(container, str(node.children[1]), value)
        elif rule == "mut_item":
            container = self._evaluate_mutable_target(node.children[0])
            self._mutate_item(container, self.visit(node.children[1]), value)
        else:
            raise LogosError("Schism: Invalid mutation target.")

    def _mutate_attr(self, container: Any, name: str, value: Any) -> None:
        # Only Logos aggregates (icons, module aliases) are mutable; host objects never
        # are, and underscore names (e.g. the `__icon__` nominal tag) are reserved.
        if not isinstance(container, dict) or name.startswith("_"):
            raise LogosError("Anathema: Attribute mutation forbidden on this spirit.")
        if isinstance(container, Diptych):
            raise LogosError(
                f"Anathema: Diptych entries are set with [\"{name}\"], not .{name}."
            )
        if container.get("__icon__") == "Module" and name not in container:
            # A tradition's namespace is closed: adding a name (e.g. `measure`) would be
            # synced into the module's globals and shadow its builtins for every user.
            raise LogosError(
                f"Canon Error: Tradition has no export '{name}'; its namespace is closed.",
                hint=_did_you_mean(name, container),
            )
        self._enforce_icon_field_type(container, name, value)
        module = self._module_of(container)
        if module is None:
            container[name] = value
            return
        declared = module.types.get(name)
        if declared and module.interpreter is not None:
            # The write reaches the module's global, so it must honour that global's type.
            module.interpreter._enforce_value_type(value, declared, context=name)
        module.assign(name, value)

    def _mutate_item(self, container: Any, idx: Any, value: Any) -> None:
        if isinstance(container, Diptych):
            container[self._diptych_key(idx)] = value
            return
        if isinstance(container, list):
            position = self._sequence_index(container, idx)
            try:
                container[position] = value
            except IndexError as e:
                raise LogosError(f"Anathema: Invalid mutation access: {e}")
            return
        if isinstance(container, str):
            raise LogosError(
                "Anathema: Text is immutable; build a new Text instead of amending an index."
            )
        # Icons and module namespaces are plain dicts too, but `[]` would bypass the
        # `_` guard, field types, closed records and module global types of `.name`.
        raise LogosError(self._not_indexable_message(container, "amended"))

    # --- Type Enforcement ---

    def _declare_type(self, name: str, type_name: str) -> None:
        target = self._type_stack[-1] if self._type_stack else self._global_types
        existing = target.get(name)
        if existing and existing != type_name:
            raise LogosError(
                f"Canon Error: '{name}' was already declared as {existing}, cannot redeclare as {type_name}."
            )
        target[name] = type_name

    def _lookup_declared_type(self, name: str) -> Optional[str]:
        for frame in reversed(self._type_stack):
            if name in frame:
                return frame[name] or None  # _UNTYPED marks an untyped shadow
        return self._global_types.get(name)

    def _enforce_declared_type(self, name: str, value: Any) -> None:
        declared = self._lookup_declared_type(name)
        if declared:
            if not self._type_stack and self._elided_declared_types.get(name) == declared:
                return
            self._enforce_value_type(value, declared, context=name)

    def _enforce_binding_type(self, name: str, value: Any) -> None:
        """Type check for bindings the static analyzer does not model (imports, mystery
        definitions): never elided, so elision facts about ``name`` stay sound."""
        declared = self._lookup_declared_type(name)
        if declared:
            self._enforce_value_type(value, declared, context=name)

    def _enforce_icon_field_type(
        self, container: Dict[str, Any], field_name: str, value: Any
    ) -> None:
        icon_name = container.get("__icon__")
        if not icon_name:
            return
        schema = self._icons.get(str(icon_name)) or self._foreign_icons.get(str(icon_name))
        if schema is None:
            return
        field_type = schema.get(field_name)
        if field_type is None:
            raise LogosError(
                f"Canon Error: Icon '{icon_name}' has no field '{field_name}' (closed record).",
                hint=_did_you_mean(field_name, schema),
            )
        self._enforce_value_type(value, field_type, context=f"{icon_name}.{field_name}")

    def _module_of(self, container: Dict[str, Any]) -> Optional[Module]:
        """The loaded tradition whose namespace ``container`` is, if it is one."""
        if container.get("__icon__") != "Module":
            return None
        for module in self.module_manager._modules.values():
            if module.exports is container:
                return module
        return None

    def _enforce_value_type(self, value: Any, type_name: str, context: str) -> None:
        if EXACT_HOST_TYPES.get(type_name) is type(value):
            return
        if (
            type_name not in TypeCanon.KNOWN_DECL
            and type_name not in self._icons
            and type_name not in self._foreign_icons
        ):
            raise LogosError(
                f"Canon Error: Unknown type '{type_name}' for '{context}'.",
                hint=counsel_for_type(type_name, [*self._icons, *self._foreign_icons]),
            )

        actual_type = TypeCanon.get_type_of_value(value)
        if not TypeCanon.are_compatible(type_name, actual_type):
            raise LogosError(
                f"Canon Error: Type mismatch for '{context}': expected {type_name}, got {actual_type} ({value})."
            )

    def _evaluate_mutable_target(self, node: Any) -> Any:
        rule = getattr(node, "data", None)
        if rule == "mut_var":
            return self.scope.get(str(node.children[0]))
        if rule == "mut_attr":
            obj = self._evaluate_mutable_target(node.children[0])
            return self._read_attr(obj, str(node.children[1]))
        if rule == "mut_item":
            obj = self._evaluate_mutable_target(node.children[0])
            return self._read_item(obj, self.visit(node.children[1]))
        return self.visit(node)

    def get_attr(self, tree: Any) -> Any:
        return self._read_attr(self.visit(tree.children[0]), str(tree.children[1]))

    @staticmethod
    def _read_attr(obj: Any, name: str) -> Any:
        """Guarded attribute read shared by expression access and mutation targets."""
        # Function values are opaque: their captured frames, owner and body are runtime
        # internals that Logos code must not read or (through the result) mutate.
        if isinstance(
            obj, (UserFunction, ModuleFunction, ForeignFunction, ScopeManager, LogosInterpreter)
        ) or name.startswith("_"):
            raise LogosError("Anathema: Attribute access forbidden on this spirit.")
        if isinstance(obj, Diptych):
            raise LogosError(
                f"Anathema: Diptych entries are read with [\"{name}\"], not .{name}."
            )
        if isinstance(obj, dict):
            if "__icon__" in obj and name not in obj:
                raise LogosError(
                    f"Canon Error: Icon '{obj['__icon__']}' has no attribute '{name}'.",
                    hint=_did_you_mean(name, obj),
                )
            return obj.get(name)
        # Host values (Text, Procession, numbers, builtins) have no Logos attributes; reading
        # Python attributes off them leaked host internals such as bound methods.
        actual = TypeCanon.get_type_of_value(obj)
        raise LogosError(f"Anathema: {actual} has no attribute '{name}'.")

    def get_item(self, tree: Any) -> Any:
        return self._read_item(self.visit(tree.children[0]), self.visit(tree.children[1]))

    def _read_item(self, obj: Any, idx: Any) -> Any:
        """``obj[idx]`` for reads and for the containers of nested mutation targets."""
        if isinstance(obj, Diptych):
            key = self._diptych_key(idx)
            if key not in obj:
                raise LogosError(f"Anathema: Diptych has no key {logos_repr(key)}.")
            return obj[key]
        if isinstance(obj, (list, str)):
            position = self._sequence_index(obj, idx)
            try:
                return obj[position]
            except IndexError:
                raise LogosError(f"Anathema: Index {position} out of bounds.")
        raise LogosError(self._not_indexable_message(obj, "indexed"))

    @staticmethod
    def _sequence_index(container: Any, idx: Any) -> int:
        """A Procession/Text index must be a HolyInt: ``xs[Verily]`` (``int(True) == 1``)
        and ``xs[1.9]`` used to coerce silently, and ``xs["a"]`` raised a host error."""
        if isinstance(idx, bool) or not isinstance(idx, int):
            container_type = TypeCanon.get_type_of_value(container)
            actual = TypeCanon.get_type_of_value(idx)
            raise LogosError(
                f"Canon Error: {container_type} index must be HolyInt, got {actual}."
            )
        return idx

    @staticmethod
    def _not_indexable_message(obj: Any, verb: str) -> str:
        actual = TypeCanon.get_type_of_value(obj)
        hint = " (use .name for icon fields and tradition exports)" if isinstance(obj, dict) else ""
        return (
            f"Anathema: {actual} cannot be {verb} with []; only a Procession, Text "
            f"or Diptych can{hint}."
        )

    # --- Expressions & Atoms ---

    def var(self, tree: Any) -> Any:
        return self.scope.get(str(tree.children[0]))

    def number(self, tree: Any) -> int | float:
        s = str(tree.children[0])
        return float(s) if "." in s else int(s)

    def string(self, tree: Any) -> str:
        from .types import unescape_string
        raw_val = str(tree.children[0])[1:-1]
        return unescape_string(raw_val)

    def intone(self, tree: Any) -> str:
        """A raw node, met only when a subtree from ``create_parser()`` is visited alone."""
        expand_intonations(tree, self._current_file)
        return self.intonation(tree)

    def intonation(self, tree: Any) -> str:
        return "".join(self.visit(part) for part in tree.children)

    def intoned(self, tree: Any) -> str:
        return self._intone_value(self.visit(tree.children[0]), str(tree.children[1]))

    def _intone_value(self, value: Any, spec: str) -> str:
        """One ``{value:spec}`` of an ``intone`` text (shared by both engines)."""
        try:
            return render(value, self._format_value(value), spec)
        except ValueError as exc:  # e.g. an int beyond Python's digit limit
            raise LogosError(f"Canon Error: Cannot intone this value: {exc}") from exc

    def procession(self, tree: Any) -> List[Any]:
        return [self.visit(c) for c in tree.children]

    def verily(self, _: Any) -> bool:
        return True

    def nay(self, _: Any) -> bool:
        return False

    def wildcard(self, _: Any) -> Any:
        return WILDCARD_SENTINEL

    def atom(self, tree: Any) -> Any:
        return self.visit(tree.children[0]) if tree.children else None

    def _eval_binary_op(self, op: str, left_val: Any, right_val: Any) -> Any:
        left_t = TypeCanon.get_type_of_value(left_val)
        right_t = TypeCanon.get_type_of_value(right_val)
        res_type = TypeCanon.resolve_binary_op(op, left_t, right_t)
        if res_type is None:
            raise LogosError(
                f"Canon Error: Invalid operation '{OPERATOR_SYMBOLS.get(op, op)}' "
                f"between types {left_t} and {right_t}.",
                hint=counsel_for_operation(op, left_t, right_t),
            )
        try:
            return self._apply_binary_op(op, left_val, right_val)
        except OverflowError as exc:  # e.g. a huge HolyInt mixed with a HolyFloat
            raise LogosError(f"Anathema: Numeric overflow in '{op}': {exc}.") from exc

    @staticmethod
    def _apply_binary_op(op: str, left_val: Any, right_val: Any) -> Any:
        if op in ("add", "+"):
            return left_val + right_val
        if op in ("sub", "-"):
            return left_val - right_val
        if op in ("mul", "*"):
            return left_val * right_val
        if op in ("div", "/"):
            if right_val == 0:
                raise LogosError("Anathema: Division by zero.")
            return left_val / right_val
        if op in ("mod", "%"):
            if right_val == 0:
                raise LogosError("Anathema: Division by zero in modulo.")
            return left_val % right_val
        if op in ("lt", "<"):
            return bool(left_val < right_val)
        if op in ("gt", ">"):
            return bool(left_val > right_val)
        if op in ("le", "<="):
            return bool(left_val <= right_val)
        if op in ("ge", ">="):
            return bool(left_val >= right_val)
        raise LogosError(f"Schism: Unknown binary operator '{op}'.")

    def add(self, t: Any) -> Any:
        return self._eval_binary_op("add", self.visit(t.children[0]), self.visit(t.children[1]))

    def sub(self, t: Any) -> Any:
        return self._eval_binary_op("sub", self.visit(t.children[0]), self.visit(t.children[1]))

    def mul(self, t: Any) -> Any:
        return self._eval_binary_op("mul", self.visit(t.children[0]), self.visit(t.children[1]))

    def div(self, t: Any) -> Any:
        return self._eval_binary_op("div", self.visit(t.children[0]), self.visit(t.children[1]))

    def mod(self, t: Any) -> Any:
        return self._eval_binary_op("mod", self.visit(t.children[0]), self.visit(t.children[1]))

    def lt(self, t: Any) -> Any:
        return self._eval_binary_op("lt", self.visit(t.children[0]), self.visit(t.children[1]))

    def gt(self, t: Any) -> Any:
        return self._eval_binary_op("gt", self.visit(t.children[0]), self.visit(t.children[1]))

    def le(self, t: Any) -> Any:
        return self._eval_binary_op("le", self.visit(t.children[0]), self.visit(t.children[1]))

    def ge(self, t: Any) -> Any:
        return self._eval_binary_op("ge", self.visit(t.children[0]), self.visit(t.children[1]))

    def neg(self, t: Any) -> Any:
        return self._negate(self.visit(t.children[0]))

    @staticmethod
    def _negate(val: Any) -> Any:
        val_t = TypeCanon.get_type_of_value(val)
        if val_t not in TypeCanon.NUMERIC:
            raise LogosError(f"Canon Error: Unary '-' expects numeric type, got {val_t}.")
        return -val

    # --- Logic (short-circuit; operands must be Bool) ---

    def _require_bool(self, value: Any, operator: str) -> bool:
        if not isinstance(value, bool):
            actual = TypeCanon.get_type_of_value(value)
            raise LogosError(
                f"Canon Error: '{operator}' expects Bool operands, got {actual} ({value})."
            )
        return value

    def and_op(self, t: Any) -> bool:
        if not self._require_bool(self.visit(t.children[0]), "and"):
            return False
        return self._require_bool(self.visit(t.children[1]), "and")

    def or_op(self, t: Any) -> bool:
        if self._require_bool(self.visit(t.children[0]), "or"):
            return True
        return self._require_bool(self.visit(t.children[1]), "or")

    def not_op(self, t: Any) -> bool:
        return not self._require_bool(self.visit(t.children[0]), "not")

    def eq(self, t: Any) -> bool:
        return TypeCanon.values_equal(self.visit(t.children[0]), self.visit(t.children[1]))

    def ne(self, t: Any) -> bool:
        return not TypeCanon.values_equal(self.visit(t.children[0]), self.visit(t.children[1]))

    def transfigure(self, tree: Any) -> Any:
        val = self.visit(tree.children[0])
        target = str(tree.children[1])
        return self._cast_value(val, target)

    def _cast_value(self, val: Any, target: str) -> Any:
        if target in ("HolyInt", "Int"):
            try:
                return int(val)
            except (ValueError, TypeError, OverflowError) as exc:
                raise LogosError(f"Canon Error: Cannot transfigure {val} into {target}.") from exc
        if target in ("HolyFloat", "Float", "Double"):
            try:
                return float(val)
            except (ValueError, TypeError, OverflowError) as exc:
                raise LogosError(f"Canon Error: Cannot transfigure {val} into {target}.") from exc
        if target in ("Text", "String"):
            try:
                return str(val)
            except ValueError as exc:  # e.g. an int beyond Python's digit limit
                raise LogosError(f"Canon Error: Cannot transfigure value into {target}: {exc}") from exc
        if target in ("Bool", "Verily", "Nay"):
            return bool(val)
        raise LogosError(f"Canon Error: Unknown transfigure target type '{target}'.")

    def supplicate(self, tree: Any) -> str:
        prompt = str(self.visit(tree.children[0]))
        try:
            return self.io.read_input(prompt)
        except Exception:
            return input(prompt)

    def contemplation(self, tree: Any) -> Any:
        target = self.visit(tree.children[0])
        for case in tree.children[1:]:
            pattern = self.visit(case.children[0])
            if pattern is WILDCARD_SENTINEL or TypeCanon.values_equal(target, pattern):
                return self.visit(case.children[1])
        return None

    def case_clause(self, tree: Any) -> Any:
        return tree