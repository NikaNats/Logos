import ctypes
import ctypes.util
import os
import re
import sys
from typing import Any, Dict, List

from .exceptions import LogosError, SecurityError
from .models import ForeignFunction, SecurityContext

# A logical library name: optional `lib` prefix, a base name, and an optional shared-library
# suffix (`.so`, `.so.6`, `.dll`, `.dylib`). Anything else (e.g. `libc.evil.so`) is rejected,
# because the whitelist is matched on the base name while the loader uses the full name.
_INT_RANGES = {
    ctypes.c_int: (-(2 ** (8 * ctypes.sizeof(ctypes.c_int) - 1)),
                   2 ** (8 * ctypes.sizeof(ctypes.c_int) - 1) - 1),
    ctypes.c_longlong: (-(2**63), 2**63 - 1),
}


def _type_name(value: Any) -> str:
    from .types import TypeCanon

    return TypeCanon.get_type_of_value(value)


_LIB_NAME = re.compile(r"(?:lib)?([A-Za-z0-9_+-]+)(?:\.so(?:\.\d+)*|\.dll|\.dylib)?", re.IGNORECASE)


class FFIManager:
    _SANDBOX_ATTESTED_VALUES = {
        "1",
        "true",
        "yes",
        "seccomp",
        "ebpf",
        "landlock",
        "pledge",
        "appcontainer",
        "jobobject",
        "sandbox-exec",
    }

    def __init__(self, security: SecurityContext):
        self.security = security
        self.libs: Dict[str, ctypes.CDLL] = {}
        self._denylisted_symbols_lower = {
            name.lower() for name in self.security.denylisted_ffi_symbols
        }

    def _ensure_ffi_runtime_policy(self) -> None:
        if self.security.ffi_backend != "ctypes":
            raise SecurityError(
                "Security Violation: Raw ctypes FFI is disabled for this backend policy. "
                "Use a memory-safe Rust/WASM bridge for Apocrypha in hardened mode."
            )

        if self.security.require_os_sandbox_for_ffi and not self._is_os_sandbox_attested():
            raise SecurityError(
                "Security Violation: FFI requires OS-level sandbox attestation "
                f"via {self.security.sandbox_attestation_env}."
            )

    def _is_os_sandbox_attested(self) -> bool:
        raw = os.environ.get(self.security.sandbox_attestation_env, "")
        return raw.strip().lower() in self._SANDBOX_ATTESTED_VALUES

    @staticmethod
    def _reject_path_like_library_names(lib_name: str) -> None:
        if any(sep in lib_name for sep in ("/", "\\")) or ":" in lib_name:
            raise SecurityError(
                "Security Violation: Path-like Apocrypha library names are forbidden. "
                "Only logical library identifiers are permitted."
            )

    def _ensure_pointer_policy(self, c_type: Any) -> None:
        if c_type == ctypes.c_char_p and not self.security.allow_unsafe_pointers:
            raise SecurityError(
                "Security Violation: Inferred raw pointer argument is forbidden in safe mode."
            )

    def _clean_lib_name(self, lib_name: str) -> str:
        self._reject_path_like_library_names(lib_name)
        match = _LIB_NAME.fullmatch(lib_name)
        if match is None:
            raise SecurityError(
                f"Security Violation: Apocrypha library name '{lib_name}' is not a plain "
                "library identifier (expected e.g. 'm', 'libm.so.6', 'msvcrt.dll')."
            )
        base = lib_name.split(".")[0]
        if base.startswith("lib"):
            return base[3:]
        return base

    def get_ctype(self, type_name: str) -> Any:
        unsafe_types = {"Text", "String", "void_p", "char_p"}
        if not self.security.allow_unsafe_pointers and type_name in unsafe_types:
            raise SecurityError(
                f"Security Violation: Type '{type_name}' involves raw pointers and is forbidden in safe mode."
            )
        mapping = {
            "HolyFloat": ctypes.c_double,
            "Float": ctypes.c_double,
            "Double": ctypes.c_double,
            # HolyInt is a 64-bit C `long long`; Int is a C `int` (32-bit on every
            # supported ABI), so `abs(n: Int) -> Int` matches `int abs(int)`.
            "HolyInt": ctypes.c_longlong,
            "Int": ctypes.c_int,
            "Bool": ctypes.c_bool,
            "Verily": ctypes.c_bool,
            "Nay": ctypes.c_bool,
            "Text": ctypes.c_char_p,
            "String": ctypes.c_char_p,
            "Void": None,
            "None": None,
        }
        if type_name not in mapping:
            raise SecurityError(
                f"Security Violation: Unknown or unsupported FFI type '{type_name}'."
            )
        return mapping[type_name]

    def load_library(self, lib_name: str) -> str:
        if not self.security.allow_ffi:
            raise SecurityError("Apocrypha (FFI) is disabled by system dogma.")

        self._ensure_ffi_runtime_policy()
        self._reject_path_like_library_names(lib_name)

        clean = self._clean_lib_name(lib_name)
        if lib_name not in self.security.whitelist and clean not in self.security.whitelist:
            raise SecurityError(f"Security Violation: Library '{lib_name}' is not permitted.")

        if lib_name.lower().endswith((".dll", ".so", ".dylib")):
            filename = lib_name
        elif os.name == "nt":
            filename = f"{lib_name}.dll"
        else:
            # Resolve the real shared object via the system's library search (e.g. "m" ->
            # "libm.so.6"). The bare "libm.so" is often a linker script, not loadable.
            suffix = "dylib" if sys.platform == "darwin" else "so"
            filename = ctypes.util.find_library(clean) or f"lib{clean}.{suffix}"

        if filename not in self.libs:
            try:
                self.libs[filename] = ctypes.CDLL(filename)
            except OSError as e:
                raise LogosError(f"Schism: Could not bind Apocrypha '{filename}': {e}")

        return filename

    def bind_function(
        self, lib_name: str, func_name: str, arg_types: List[str], ret_type: str
    ) -> ForeignFunction:
        if func_name.lower() in self._denylisted_symbols_lower:
            raise SecurityError(
                f"Security Violation: Function '{func_name}' is denylisted for safety compliance."
            )

        clean = self._clean_lib_name(lib_name)
        allowed_funcs = (
            self.security.whitelist.get(lib_name) or self.security.whitelist.get(clean) or set()
        )
        if func_name not in allowed_funcs:
            raise SecurityError(
                f"Security Violation: Function '{func_name}' in '{lib_name}' is forbidden."
            )

        filename = self.load_library(lib_name)
        lib = self.libs[filename]
        try:
            raw_func = getattr(lib, func_name)
        except AttributeError:
            raise LogosError(f"Schism: Symbol '{func_name}' not found in '{filename}'.")

        c_restype = self.get_ctype(ret_type)
        c_argtypes = [self.get_ctype(t) for t in arg_types]

        # Always wrap in an isolated CFUNCTYPE prototype to ensure return type is enforced correctly
        func_ptr = ctypes.cast(raw_func, ctypes.c_void_p).value
        if func_ptr is None:
            raise LogosError(f"Schism: Symbol '{func_name}' in '{filename}' resolved to null.")
        proto = ctypes.CFUNCTYPE(c_restype, *c_argtypes)
        bound_func = proto(func_ptr)

        return ForeignFunction(bound_func, c_restype, c_argtypes)

    def marshal_args(self, args: List[Any], definition: ForeignFunction) -> List[Any]:
        c_args: List[Any] = []
        for val, c_type in zip(args, definition.argtypes):
            self._ensure_pointer_policy(c_type)
            if c_type == ctypes.c_char_p:
                if isinstance(val, (bytes, bytearray)):
                    c_args.append(bytes(val))
                else:
                    c_args.append(str(val).encode("utf-8"))
            elif c_type == ctypes.c_double:
                if isinstance(val, bool) or not isinstance(val, (int, float)):
                    raise LogosError(
                        f"Canon Error: Apocrypha expects a number, got {_type_name(val)}."
                    )
                c_args.append(float(val))
            elif c_type in _INT_RANGES:
                if isinstance(val, bool) or not isinstance(val, int):
                    raise LogosError(
                        f"Canon Error: Apocrypha expects a whole number, got {_type_name(val)}."
                    )
                low, high = _INT_RANGES[c_type]
                if not low <= val <= high:
                    # ctypes would truncate silently.
                    raise LogosError(
                        f"Canon Error: {val} does not fit the Apocrypha C integer parameter."
                    )
                c_args.append(val)
            else:
                c_args.append(val)
        return c_args

    def infer_ctype_from_value(self, val: Any) -> Any:
        if isinstance(val, (bytes, bytearray, str)):
            self._ensure_pointer_policy(ctypes.c_char_p)
            return ctypes.c_char_p
        if isinstance(val, bool):
            return ctypes.c_bool
        if isinstance(val, int):
            return ctypes.c_longlong
        if isinstance(val, float):
            return ctypes.c_double
        raise LogosError(
            f"Canon Error: Cannot pass a {_type_name(val)} to an Apocrypha function; "
            "declare explicit parameter types."
        )