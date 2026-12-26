"""``LogosInterpreter``: statements, control flow, traditions and the choice of engine.

The meaning of values, operators and calls lives in ``logos_lang.runtime``.
"""

import os
import sys
from typing import Any, Dict, List, Optional

from lark import Tree

from .bytecode import BytecodeCompiler, BytecodeProgram, BytecodeUnsupported, BytecodeVM
from .closures import ClosureCompiler
from .exceptions import OUT_OF_MEMORY, LogosError, SecurityError
from .ffi import FFIManager
from .grammar import check_loop_control, expand_intonations
from .interfaces import ConsoleIO, IOHandler, _resolve_print
from .models import (
    AGAIN,
    DISMISS,
    LoopSignal,
    ReturnValue,
    SecurityContext,
)
from .modules import ModuleManager
from .runtime.calls import Calls
from .runtime.operators import Operators
from .runtime.state import UNTYPED
from .scope import ScopeManager
from .static_analysis import StaticTypeAnalyzer
from .stdlib import StdLib
from .types import HOST_BUILTINS, TypeCanon

# What a `_` pattern evaluates to: it matches anything.
WILDCARD_SENTINEL = object()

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


class LogosInterpreter(Calls, Operators):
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
        for name, value in self._builtin_snapshot.items():
            if callable(value):
                HOST_BUILTINS.setdefault(value, name)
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
            except MemoryError:
                raise SecurityError(OUT_OF_MEMORY, source_file=self._current_file) from None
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

    def proclaim(self, tree: Any) -> None:
        self._emit("☩", self._format_value(self.visit(tree.children[0])))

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
            self._type_stack[-1][name] = UNTYPED
        self._enforce_declared_type(name, value)
        self.scope.declare(name, value)

    def amend(self, tree: Any) -> None:
        target_node, value_node = tree.children
        value = self.visit(value_node)
        self._perform_mutation(target_node, value)

    def expr_stmt(self, tree: Any) -> Any:
        return self.visit(tree.children[0])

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

    def dismiss(self, _: Any) -> LoopSignal:
        return DISMISS

    def again(self, _: Any) -> LoopSignal:
        return AGAIN

    def vigil(self, tree: Any) -> Any:
        try_blk, err_var, catch_blk = tree.children
        try:
            return self.visit(try_blk)
        except (SecurityError, MemoryError):
            # Terminal: scripts must not be able to catch and probe policy boundaries, nor
            # keep running once the host is out of memory.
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

    def silence(self, tree: Any) -> None:
        return None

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
                self._type_stack[-1][name] = UNTYPED
            # An import rebinds the name, so it must honour a type already declared for it.
            self._enforce_binding_type(name, value)
            self.scope.declare(name, value)
        return module.exports

    def var(self, tree: Any) -> Any:
        return self.scope.get(str(tree.children[0]))

    def wildcard(self, _: Any) -> Any:
        return WILDCARD_SENTINEL

    def atom(self, tree: Any) -> Any:
        return self.visit(tree.children[0]) if tree.children else None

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
