"""Command-line interface and REPL (`logos` console script, `python -m logos_lang`)."""

from __future__ import annotations

import argparse
import json
import os
import sys
import threading
from collections.abc import Callable
from pathlib import Path
from typing import Any

from logos_lang import (
    LOGOS_GRAMMAR,
    ConsoleIO,
    FFIManager,
    ForeignFunction,
    IOHandler,
    LogosError,
    LogosExit,
    LogosInterpreter,
    Module,
    ModuleFunction,
    ModuleManager,
    ReturnValue,
    ScopeManager,
    SecurityContext,
    SecurityError,
    StdLib,
    TailCall,
    TypeCanon,
    UserFunction,
    WasiArtifact,
    WasiExecutionBridge,
    __version__,
    parse_source,
)
from logos_lang.repl import run_repl
from logos_lang.report import describe_error, display_path

__all__ = [
    "LOGOS_GRAMMAR",
    "LogosError",
    "SecurityError",
    "IOHandler",
    "ConsoleIO",
    "SecurityContext",
    "UserFunction",
    "ModuleFunction",
    "TailCall",
    "ReturnValue",
    "ForeignFunction",
    "ScopeManager",
    "FFIManager",
    "StdLib",
    "Module",
    "ModuleManager",
    "TypeCanon",
    "LogosInterpreter",
    "run_repl",
    "main",
]


def _load_trusted_lsp_types(path: str | Path | None) -> dict[str, str]:
    """Load and validate type facts emitted by the Language Server Protocol."""
    if not path:
        return {}

    file_path = Path(path)
    if not file_path.exists():
        raise LogosError(f"LSP type-elision file not found: {file_path}")

    try:
        payload = json.loads(file_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise LogosError(f"Invalid JSON in LSP type-elision file: {exc}") from exc

    if not isinstance(payload, dict):
        raise LogosError("LSP type-elision file must be a JSON object of {name: type}.")

    return {
        key: value
        for key, value in payload.items()
        if isinstance(key, str) and isinstance(value, str)
    }


def _default_bytecode_path(entry_path: str | Path) -> str:
    """Generate the default bytecode artifact output path."""
    source = Path(entry_path)
    out_dir = source.parent / ".logos"
    out_dir.mkdir(parents=True, exist_ok=True)
    return str(out_dir / f"{source.stem}.bytecode.json")


def _positive[T: (int, float)](kind: type[T]) -> Callable[[str], T]:
    """An argparse type: a number above zero."""

    def read(text: str) -> T:
        value = kind(text)
        if not 0 < value < float("inf"):
            raise argparse.ArgumentTypeError(f"must be above zero, got {text}")
        return value

    return read


def _limit_memory(megabytes: int) -> Callable[[], None]:
    """Cap the address space, so that asking for more raises MemoryError.

    Returns a function that lifts the cap: without it there is no memory left to report with.
    """
    if sys.platform != "linux":
        raise LogosError("--max-memory is available on Linux only.")
    import resource

    limit = megabytes * 1024 * 1024
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        limit = min(limit, hard)
    resource.setrlimit(resource.RLIMIT_AS, (limit, hard))
    # Lifting the cap needs a little memory itself, so some is kept aside for it.
    reserve = [bytearray(1024 * 1024)]

    def lift() -> None:
        reserve.clear()
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))

    return lift


def _limit_time(seconds: float) -> threading.Timer:
    """End the process after ``seconds``, whatever it is doing then."""

    def stop() -> None:
        sys.stdout.flush()
        print(
            f"☨ FATAL ERROR ☨\nAnathema: The program exceeded its time limit of {seconds:g} s.",
            file=sys.stderr,
            flush=True,
        )
        os._exit(124)

    timer = threading.Timer(seconds, stop)
    timer.daemon = True
    timer.start()
    return timer


def _build_arg_parser() -> argparse.ArgumentParser:
    """Construct the CLI argument parser."""
    parser = argparse.ArgumentParser(
        prog="logos",
        description="Logos Liturgical Programming Language Interpreter",
    )
    parser.add_argument("script", nargs="?", help="Path to the liturgy script (.lg)")
    parser.add_argument(
        "script_args",
        nargs="*",
        help="Arguments for the script, visible to it as `argv`. Flags may come before or "
        "after the script; put script arguments that start with '-' after '--'.",
    )
    parser.add_argument("--version", action="version", version=f"Logos {__version__}")
    parser.add_argument(
        "--time-limit",
        type=_positive(float),
        metavar="SECONDS",
        help="Stop the program after this long (exit code 124).",
    )
    parser.add_argument(
        "--max-memory",
        type=_positive(int),
        metavar="MB",
        help="Stop the program when it needs more memory than this (Linux only).",
    )
    parser.add_argument("--unsafe-ffi", action="store_true", help="Enable permissive FFI bindings")
    parser.add_argument(
        "--allow-lib",
        action="append",
        default=[],
        help="Allow an FFI library (its functions still need --allow-func).",
    )
    parser.add_argument(
        "--allow-func",
        action="append",
        default=[],
        metavar="LIB:FUNC",
        help="Whitelist one FFI function, e.g. --allow-func m:cos (implies --allow-lib m).",
    )
    parser.add_argument(
        "--allow-env",
        action="append",
        default=[],
        metavar="NAME",
        help="Let env()/get_env read this environment variable ('*' for all). "
        "Default: none; ungranted names read as unset.",
    )
    parser.add_argument(
        "--allow-unsafe-pointers",
        action="store_true",
        help="Allow pointer-like FFI types such as Text/String",
    )
    parser.add_argument(
        "--allow-inferred-ffi-signatures",
        action="store_true",
        help="Allow runtime inference of Apocrypha arg types when no signature is declared.",
    )
    parser.add_argument(
        "--require-os-sandbox-for-ffi",
        action="store_true",
        help="Require OS-level sandbox attestation before any Apocrypha library can load.",
    )
    parser.add_argument(
        "--sandbox-attestation-env",
        default="LOGOS_OS_SANDBOX",
        help="Environment variable used to attest OS-level sandboxing when required.",
    )
    parser.add_argument(
        "--import-root",
        action="append",
        default=[],
        help="Extra directory `tradition` imports may resolve into "
        "(the script's directory and the bundled lib/ are always allowed).",
    )
    parser.add_argument(
        "--execution-engine",
        choices=["compiled", "visitor", "vm-hybrid", "vm", "vm-strict"],
        default="compiled",
        help="Execution engine: compiled closures (default, fastest), classic AST visitor, "
        "or the experimental bytecode VM with (vm-hybrid) or without (vm-strict) visitor fallback.",
    )
    parser.add_argument(
        "--disable-static-type-elision",
        action="store_true",
        help="Disable static pre-pass that elides provably safe global type checks.",
    )
    parser.add_argument(
        "--lsp-type-elision-file",
        default="",
        help="JSON map of trusted {variable: type} facts from LSP validation.",
    )
    parser.add_argument(
        "--emit-bytecode",
        default="",
        help="Experimental: write the program's bytecode as JSON (see --execution-engine vm).",
    )
    parser.add_argument(
        "--execution-target",
        choices=["python", "wasi"],
        default="python",
        help="Experimental: 'wasi' hands the bytecode to a WASI runtime that you supply; "
        "Logos ships none.",
    )
    parser.add_argument(
        "--wasi-module",
        default="",
        help="Path to WASI runtime module (.wasm) used when --execution-target wasi.",
    )
    return parser


def _configure_security(args: argparse.Namespace) -> SecurityContext:
    """Build and configure the SecurityContext from CLI flags."""
    security = SecurityContext.permissive() if args.unsafe_ffi else SecurityContext.strict()

    for spec in args.allow_func:
        lib, sep, func = spec.partition(":")
        if not sep or not lib or not func:
            raise LogosError(f"--allow-func expects LIB:FUNC (e.g. m:cos), got {spec!r}.")
        security.allow_ffi = True
        security.whitelist.setdefault(lib, set()).add(func)

    if args.allow_lib:
        security.allow_ffi = True
        for lib in args.allow_lib:
            security.whitelist.setdefault(lib, set())
        if any(len(security.whitelist.get(lib, set())) == 0 for lib in args.allow_lib):
            print(
                "☩ Warning: Library allowed via CLI but no functions whitelisted; "
                "add --allow-func LIB:FUNC."
            )

    security.allowed_env = set(args.allow_env)

    if args.allow_unsafe_pointers:
        security.allow_unsafe_pointers = True

    security.allow_inferred_ffi_signatures = args.allow_inferred_ffi_signatures
    security.require_os_sandbox_for_ffi = args.require_os_sandbox_for_ffi
    security.sandbox_attestation_env = args.sandbox_attestation_env
    security.import_roots = [os.path.abspath(root) for root in args.import_root]
    return security


def _read_script(path: str) -> str:
    name = display_path(path)
    try:
        return Path(path).read_text(encoding="utf-8")
    except FileNotFoundError:
        raise LogosError(
            f"Schism: There is no script '{name}'.", hint="check the path and the '.lg' ending"
        ) from None
    except IsADirectoryError:
        raise LogosError(f"Schism: '{name}' is a directory, not a script.") from None
    except UnicodeDecodeError:
        raise LogosError(f"Schism: '{name}' is not UTF-8 encoded Logos source.") from None
    except OSError as exc:
        raise LogosError(f"Schism: '{name}' could not be read: {exc.strerror}.") from None


def main() -> None:
    """Entrypoint for the Logos interpreter CLI."""
    parser = _build_arg_parser()
    # Intermixed: interpreter flags may appear before or after the script and its arguments.
    args = parser.parse_intermixed_args()

    try:
        security = _configure_security(args)
    except LogosError as exc:
        parser.error(str(exc))
    trusted_lsp_types = _load_trusted_lsp_types(args.lsp_type_elision_file)

    interpreter = LogosInterpreter(
        security=security,
        io_handler=ConsoleIO(),
        execution_engine=args.execution_engine,
        enable_static_type_elision=not args.disable_static_type_elision,
        trusted_lsp_types=trusted_lsp_types,
        script_args=args.script_args,
    )

    if not args.script:
        run_repl(interpreter)
        return

    entry_path = os.path.abspath(args.script)
    interpreter.base_path = os.path.dirname(entry_path)
    interpreter.stdlib.base_path = interpreter.base_path
    interpreter._current_file = entry_path

    timer: threading.Timer | None = None
    lift_memory_limit: Callable[[], None] | None = None
    try:
        if args.max_memory:
            lift_memory_limit = _limit_memory(args.max_memory)
        if args.time_limit:
            timer = _limit_time(args.time_limit)
        source = _read_script(entry_path)
        tree = parse_source(source, source_file=entry_path)

        bytecode_output_path = args.emit_bytecode or ""
        compiled_program: Any = None

        if bytecode_output_path or args.execution_target == "wasi":
            compiled_program = interpreter.compile_bytecode(tree)
            if not bytecode_output_path:
                bytecode_output_path = _default_bytecode_path(entry_path)
            if compiled_program is not None:
                WasiExecutionBridge.emit_bytecode(compiled_program, bytecode_output_path)

        if args.execution_target == "wasi":
            if compiled_program is None:
                raise LogosError("WASI execution requires a compiled bytecode program.")
            bridge = WasiExecutionBridge(module_path=args.wasi_module or None)
            artifact = WasiArtifact(
                bytecode_path=bytecode_output_path,
                module_path=bridge.module_path,
            )
            bridge.execute(artifact, entry_path)
            return

        interpreter.visit(tree)

        try:
            main_func = interpreter.scope.get("main")
        except LogosError:
            main_func = None

        if isinstance(main_func, UserFunction):
            interpreter._invoke_user_function(main_func, [])

    except LogosExit as halt:
        sys.exit(halt.code)
    except Exception as exc:
        if lift_memory_limit is not None:
            lift_memory_limit()
        sys.stdout.flush()
        message = describe_error(exc)
        try:
            print(f"☨ FATAL ERROR ☨\n{message}", file=sys.stderr)
        except UnicodeEncodeError:
            # A console that cannot show the cross may not show the source line either.
            encoding = sys.stderr.encoding or "ascii"
            text = f"FATAL ERROR\n{message}".encode(encoding, "replace").decode(encoding)
            print(text, file=sys.stderr)
        sys.exit(1)
    finally:
        if timer is not None:
            timer.cancel()
        interpreter.close()


if __name__ == "__main__":
    main()