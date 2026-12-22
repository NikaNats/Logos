from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, Dict, List, Literal, Optional, Set

FFI_BACKEND_CTYPES: Literal["ctypes"] = "ctypes"
FFI_BACKEND_RUST: Literal["rust"] = "rust"
FFI_BACKEND_WASM: Literal["wasm"] = "wasm"
FFI_BACKEND = Literal["ctypes", "rust", "wasm"]

if TYPE_CHECKING:
    from .interpreter import LogosInterpreter


@dataclass
class SecurityContext:
    allow_ffi: bool = False
    whitelist: Dict[str, Set[str]] = field(default_factory=dict)
    allow_unsafe_pointers: bool = False
    allow_inferred_ffi_signatures: bool = False
    ffi_backend: FFI_BACKEND = FFI_BACKEND_CTYPES
    require_os_sandbox_for_ffi: bool = False
    sandbox_attestation_env: str = "LOGOS_OS_SANDBOX"
    # Extra directories `tradition` imports may resolve into, beyond the program's own
    # root and the bundled canon (`lib/`).
    import_roots: List[str] = field(default_factory=list)
    # Environment variables `env(...)` may read (`--allow-env`). Default-deny: any other
    # name reads as unset (""). "*" grants every variable.
    allowed_env: Set[str] = field(default_factory=set)
    denylisted_ffi_symbols: Set[str] = field(
        default_factory=lambda: {
            "system",
            "popen",
            "fork",
            "vfork",
            "execv",
            "execve",
            "execl",
            "execlp",
            "execvp",
            "execvpe",
            "dlopen",
            "dlsym",
            "mprotect",
            "virtualprotect",
            "winexec",
            "shellexecutea",
            "shellexecutew",
            "createprocessa",
            "createprocessw",
            "loadlibrarya",
            "loadlibraryw",
        }
    )

    @classmethod
    def strict(cls) -> "SecurityContext":
        return cls(
            allow_ffi=False,
            allow_unsafe_pointers=False,
            allow_inferred_ffi_signatures=False,
            ffi_backend=FFI_BACKEND_CTYPES,
            require_os_sandbox_for_ffi=False,
        )

    @classmethod
    def permissive(cls) -> "SecurityContext":
        math_funcs = {"cos", "sin", "tan", "sqrt", "pow", "abs", "floor", "ceil"}
        return cls(
            allow_ffi=True,
            whitelist={
                "m": math_funcs,
                "libm": math_funcs,
                "libc": math_funcs,
                "c": math_funcs,
                "msvcrt": math_funcs | {"puts"},
            },
            allow_unsafe_pointers=False,
            allow_inferred_ffi_signatures=False,
            ffi_backend=FFI_BACKEND_CTYPES,
            require_os_sandbox_for_ffi=False,
        )

    @classmethod
    def hardened(cls) -> "SecurityContext":
        return cls(
            allow_ffi=False,
            allow_unsafe_pointers=False,
            allow_inferred_ffi_signatures=False,
            ffi_backend=FFI_BACKEND_WASM,
            require_os_sandbox_for_ffi=True,
        )


@dataclass(frozen=True)
class Signature:
    """The parts of a mystery that are fixed by its source, whatever it closes over."""

    params: List[str]
    param_types: Dict[str, Optional[str]]
    return_type: Optional[str]
    body: Any


# eq=False: function values are equal only to themselves (`f is f`), never to another
# closure built from the same source with different captured state.
@dataclass(frozen=True, repr=False, eq=False)
class UserFunction:
    name: str
    params: List[str]
    body: Any
    param_types: Dict[str, Optional[str]] = field(default_factory=dict)
    return_type: Optional[str] = None
    # Lexical environment captured where the mystery was defined: the enclosing local
    # frames (shared, not copied, so closures see later writes) and their declared types.
    # Globals are not captured; they are always visible. Excluded from repr because a
    # frame can contain the function itself.
    closure_frames: List[Dict[str, Any]] = field(default_factory=list, repr=False)
    closure_types: List[Dict[str, str]] = field(default_factory=list, repr=False)
    # The interpreter whose globals the body sees (a module's own, for module functions
    # and closures created inside a module). None means "whoever calls it".
    owner: Optional["LogosInterpreter"] = field(default=None, repr=False)
    # The body lowered by the `compiled` engine; None runs `body` on the visitor.
    code: Optional[Callable[[], Any]] = field(default=None, repr=False)
    # Derived once, because every call needs them. The frame maps each parameter to its
    # declared type, or "" for an untyped one, which still shadows outer declarations.
    has_typed_params: bool = field(init=False, repr=False)
    param_type_frame: Dict[str, str] = field(init=False, repr=False)

    def __post_init__(self) -> None:
        frame = {name: self.param_types.get(name) or "" for name in self.params}
        object.__setattr__(self, "param_type_frame", frame)
        object.__setattr__(self, "has_typed_params", any(frame.values()))

    def __repr__(self) -> str:
        return f"<mystery {self.name}>"


@dataclass(frozen=True, repr=False)
class ModuleFunction:
    func: UserFunction
    interpreter: "LogosInterpreter"
    exports: Dict[str, Any]

    def __repr__(self) -> str:
        return repr(self.func)


# One of each is created per call, and creating a frozen dataclass is several times slower.
@dataclass(slots=True)
class TailCall:
    func: UserFunction
    args: List[Any]


@dataclass(slots=True)
class ReturnValue:
    value: Any


class LoopSignal:
    """``dismiss`` / ``again``: returned (not raised) up through blocks to the nearest loop,
    like ``ReturnValue``, so ``vigil`` never intercepts them."""

    __slots__ = ("keyword",)

    def __init__(self, keyword: str) -> None:
        self.keyword = keyword

    def __repr__(self) -> str:
        return f"<{self.keyword}>"


DISMISS = LoopSignal("dismiss")
AGAIN = LoopSignal("again")


@dataclass
class ForeignFunction:
    func: Any
    restype: Any
    argtypes: List[Any]