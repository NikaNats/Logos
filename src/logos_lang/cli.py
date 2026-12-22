"""Command-line interface and REPL (`logos` console script, `python -m logos_lang`)."""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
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
    parse_source,
)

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


def run_repl(interpreter: LogosInterpreter) -> None:  # pragma: no cover
    """Launch the interactive Logos confessional (REPL)."""
    print("☩ Logos Interactive Confessional v2.0 ☩")
    print("☩ Type 'silence;' to pass, 'exit' to depart.")
    while True:
        try:
            text = interpreter.io.read_input(">> ").strip()
            if not text:
                continue
            if text in ("exit", "quit", "depart(0);"):
                break
            tree = parse_source(text, start="statement")
            result = interpreter.visit(tree)
            if isinstance(result, ReturnValue):
                result = result.value
            if result is not None:
                interpreter.io.emit("=>", str(result))
        except LogosExit:
            break
        except Exception as e:
            interpreter.io.emit("☨", _with_counsel(str(e), e))
    interpreter.close()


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
    parser.add_argument(
        "--unsafe-ffi", action="store_true", help="Enable permissive FFI bindings"
    )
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
        "--ffi-backend",
        choices=["ctypes", "rust", "wasm"],
        default="ctypes",
        help="Select Apocrypha backend policy (default: ctypes).",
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
        "bytecode VM with visitor fallback, or strict VM-only mode.",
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
        help="Optional output path to write lowered Logos bytecode JSON.",
    )
    parser.add_argument(
        "--execution-target",
        choices=["python", "wasi"],
        default="python",
        help="Execution target backend. 'wasi' emits bytecode and invokes an external WASI runtime.",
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

    security.ffi_backend = args.ffi_backend
    security.allow_inferred_ffi_signatures = args.allow_inferred_ffi_signatures
    security.require_os_sandbox_for_ffi = args.require_os_sandbox_for_ffi
    security.sandbox_attestation_env = args.sandbox_attestation_env
    security.import_roots = [os.path.abspath(root) for root in args.import_root]
    return security


def _display_path(path: str | None) -> str | None:
    """Show a source path relative to the working directory when possible."""
    if not path:
        return None
    try:
        return os.path.relpath(path)
    except ValueError:  # different drive on Windows
        return os.path.basename(path)


_WORD = re.compile(r'"(?:[^"\\]|\\.)*"|\w+|[^\s\w]+')


def _excerpt(source: str, line: int, column: int) -> str:
    """The offending line with the word at ``column`` underlined."""
    rows = source.split("\n")
    if not 1 <= line <= len(rows):
        return ""
    row = rows[line - 1].rstrip("\r")
    at = max(column - 1, 0)
    word = _WORD.match(row, at)
    # Tabs are kept in the margin so the carets stay under the word.
    margin = "".join("\t" if ch == "\t" else " " for ch in row[:at])
    gutter = " " * len(str(line))
    carets = "^" * (len(word.group()) if word else 1)
    return f"  {line} | {row}\n  {gutter} | {margin}{carets}"


def _with_counsel(message: str, exc: BaseException) -> str:
    hint = getattr(exc, "hint", None)
    return f"{message}\n  Counsel: {hint}" if hint else message


def _format_fatal(exc: BaseException) -> str:
    """``file:line:col: message``, then the source line and any counsel."""
    if not isinstance(exc, LogosError):
        return str(exc)
    message = exc.describe(_display_path(exc.source_file))
    if exc.source_file and exc.line is not None:
        try:
            source = Path(exc.source_file).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            source = ""
        excerpt = _excerpt(source, exc.line, exc.column or 1)
        if excerpt:
            message = f"{message}\n{excerpt}"
    return _with_counsel(message, exc)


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

    try:
        source = Path(entry_path).read_text(encoding="utf-8")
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
        message = _format_fatal(exc)
        try:
            print(f"☨ FATAL ERROR ☨\n{message}")
        except UnicodeEncodeError:
            # A console that cannot show the cross may not show the source line either.
            encoding = sys.stdout.encoding or "ascii"
            print(f"FATAL ERROR\n{message}".encode(encoding, "replace").decode(encoding))
        sys.exit(1)
    finally:
        interpreter.close()


if __name__ == "__main__":
    main()