"""Mysteries, builtins, traditions' functions and native code: defining and calling."""

import ctypes
from typing import Any, Dict, List, Optional

from ..closures import Thunk
from ..exceptions import LogosError, SecurityError
from ..lexicon import is_mystery_name
from ..models import (
    ForeignFunction,
    LoopSignal,
    ModuleFunction,
    ReturnValue,
    Signature,
    TailCall,
    UserFunction,
)
from ..types import EXACT_HOST_TYPES, TypeCanon, is_host_builtin
from .aggregates import Aggregates


class Calls(Aggregates):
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

    def mystery_def(self, tree: Any) -> None:
        name = str(tree.children[0])
        self._define_mystery(name, self._build_function(name, tree.children[1:]))

    def _define_mystery(self, name: str, func: UserFunction) -> None:
        if not is_mystery_name(name):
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
        ) and not is_host_builtin(spirit):
            actual = TypeCanon.get_type_of_value(spirit)
            raise LogosError(f"Anathema: a {actual} value is not callable.")
        return spirit.name if isinstance(spirit, UserFunction) else "expression"

    def _call_by_name(self, func_name: str, args: List[Any]) -> Any:
        """Single call path for both engines (the VM's CALL opcode delegates here)."""
        return self._call_value(self.scope.get(func_name), args, func_name)

    def _call_value(self, spirit: Any, args: List[Any], func_name: str) -> Any:
        """Invoke any callable Logos value; ``func_name`` is used only in messages."""
        is_mystery = isinstance(spirit, UserFunction)
        owner = spirit.owner if is_mystery else None
        if owner is not None and owner is not self:
            # Defined in another interpreter (a closure returned by a module, or a main-
            # program function passed into one): run it against its own globals.
            module = owner.module_manager._modules.get(owner._current_file)
            defines_it = module is not None and module.interpreter is owner
            if module is not None and defines_it:
                return self._invoke_module_function(
                    ModuleFunction(spirit, owner, module.exports), args
                )
            return owner._call_value(spirit, args, func_name)

        if not is_mystery and isinstance(spirit, ModuleFunction):
            return self._invoke_module_function(spirit, args)

        if self._recursion_depth > self._max_recursion:
            raise LogosError("Pride: Recursion depth exceeded.")

        self._recursion_depth += 1
        try:
            if is_mystery:
                return self._invoke_user_function(spirit, args)
            if isinstance(spirit, ForeignFunction):
                return self._invoke_foreign_function(spirit, args)
            # Of host callables, only the registered builtins may run: a host method read
            # off a value (`inscribe push = xs.append;`) must never become callable.
            if is_host_builtin(spirit):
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

                declared = current_func.return_type
                if declared and EXACT_HOST_TYPES.get(declared) is not type(res_val):
                    self._enforce_value_type(
                        res_val, declared, context=f"{current_func.name} return"
                    )
                for return_type, owner_name in pending_returns.items():
                    self._enforce_value_type(res_val, return_type, context=f"{owner_name} return")
                return res_val
        except LogosError as exc:
            exc.leave(current_func.name)
            raise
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
