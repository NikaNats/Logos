# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

Logos is an esoteric, liturgy-themed programming language (`.lg` files) implemented in Python 3.12+ on top of Lark, plus a Python language server and a VS Code extension that starts it.

## Commands

Python tooling is managed with `uv` (dev deps, including `pygls` for the LSP tests, live in the `dev` dependency group).

```bash
uv sync --group dev                        # full dev environment
uv run pytest -q                           # full suite
uv run pytest tests/canon_runner.py::CanonTests::test_variable_shadowing   # single test
uv run pytest tests/test_security.py -k symlink                            # filter by name
uv run ruff check .                        # lint (rules E4,E7,E9,F,I; line length 100)
uv run mypy                                # strict mypy: src/logos_lang/ + the extension's launch.py
uv run coverage run -m pytest && uv run coverage combine && uv run coverage report   # [tool.coverage] enforces fail_under = 90
uv run mutmut run && uv run mutmut results # mutation testing over src/logos_lang/

uv run logos examples/smoke_test.lg      # smoke test — required gate when runtime or the canon changes
uv run logos                              # REPL (also: python -m logos_lang)
uv run logos prog.lg --execution-engine vm-strict   # fail instead of falling back to the visitor
uv run logos prog.lg --emit-bytecode out.json       # dump lowered bytecode
```

VS Code extension (`packages/logos-vscode`): `npm ci`, `npm run compile` (tsc → `dist/`), `npm run test:unit` (plain-Node mocha, no VS Code needed), `npm run bundle:server` (copies Logos and its locked dependencies into `server/libs`), `npm run package` (compile + bundle + `.vsix`), `npm run test:extension-host`. F5 in VS Code launches the extension dev host.

Tests are `unittest.TestCase` classes collected by pytest. Opt-in env flags: `LOGOS_ENABLE_DESTRUCTIVE_FFI_TESTS=1` (segfault isolation probe). Pass env overrides to fixtures via `_execute_fixture(env=...)` (it uses `mock.patch.dict`); never write `os.environ` directly in tests.

## Architecture

**Layout.** Standard `src/` layout: the only Python package is `src/logos_lang/` (installed editable by `uv sync`); the bundled canon is package data in `src/logos_lang/lib/`; docs live in `docs/`. Don't add top-level modules or a root `lib/` — they would not ship in the wheel (verify packaging with `uv build` + a clean-venv install).

**Execution pipeline.** `src/logos_lang/cli.py` (`logos` console script and `python -m logos_lang`; builds a `SecurityContext` from flags) → `create_parser()` (`src/logos_lang/grammar.py`; always use it — it enables `propagate_positions`, which runtime error locations depend on) → `LogosInterpreter.visit(start_tree)` (`src/logos_lang/interpreter.py`). After the top-level program runs, a user-defined `main` mystery is invoked automatically if one exists. `cli.py` owns the CLI parser, flag → `SecurityContext` mapping, `--time-limit`/`--max-memory` and WASI dispatch; `repl.py` is the REPL; `report.py` is how an error is shown (excerpt, calls, counsel; fatal errors go to stderr). None of them holds language logic; tests import `logos_lang` directly (tests replicate the run-then-`main` sequence themselves, see `tests/canon_runner.py`).

**Runtime layers.** `LogosInterpreter` (`interpreter.py`: statements, control flow, engine choice) is built from `runtime/`: `state.py` (what every layer shares) ← `enforcement.py` (declared types) ← `aggregates.py` (icons, items, attributes) ← `calls.py` (mysteries, builtins, modules, FFI), and `operators.py`. Put a new helper in the lowest layer that has what it needs.

**Parser tables.** `parser_tables.bin` holds the LALR tables, so that starting up need not derive them. After any change to `LOGOS_GRAMMAR` or the locked Lark version run `uv run python scripts/build_parser_tables.py`; a test fails if they are stale, and stale tables are ignored at run time.

**Playground.** `playground/` is a static page that runs this package on Pyodide; `scripts/build_playground.py` writes it to `site/` and `.github/workflows/pages.yml` publishes it.

**WASI target.** Experimental. `--emit-bytecode` / `--execution-target wasi` serialize the compiled `BytecodeProgram` to JSON and `WasiExecutionBridge` (`src/logos_lang/wasi.py`) hands it to an external `wasmtime` + runtime module (`--wasi-module` or `LOGOS_WASI_MODULE`, binary via `LOGOS_WASMTIME_BIN`). No WASM runtime ships in this repo; changes to opcodes or `BytecodeProgram.to_dict` change that artifact format.

**Three execution engines, one semantics.** `LogosInterpreter` is a Lark `Interpreter` whose methods are named after grammar rules (`inscribe`, `amend`, `chant`, `vigil`, `mystery_def`, …). This visitor is the reference semantics.

- `compiled` (default): `ClosureCompiler` (`src/logos_lang/closures.py`) turns each AST node into a Python closure once, so loops and mysteries skip tree dispatch. Its fast paths cover only operands that cannot differ from the visitor (`int + int`, …); everything else, including every error message, goes through the same interpreter helpers (`_eval_binary_op`, `_mutate_item`, `_construct_icon`, `_call_value`, …). A rule with no `_c_<rule>` method runs on the visitor, so new grammar works before it is compiled. When you change the semantics of a rule in the visitor, check its `_c_<rule>` method; when you add a statement that can bind a name, leave it out of `_NON_BINDING`. `tests/test_compiled_engine.py` compares output, error text and error location with the visitor over all fixtures and examples.
- `visitor`: walks the AST directly.
- `vm` / `vm-strict` / `vm-hybrid`: the bytecode VM, described below.

With a VM engine, `_execute_start_tree` first tries to lower the whole program with `BytecodeCompiler` (`src/logos_lang/bytecode.py`) and run it on the stack-based `BytecodeVM`. Any construct the compiler hasn't lowered raises `BytecodeUnsupported`; in `vm-hybrid` that silently falls back to the AST visitor, in `vm`/`vm-strict` it becomes a `LogosError`. The VM owns only control flow and the operand stack: operators (`_eval_binary_op`), equality (`TypeCanon.values_equal`), casts, calls (`_call_by_name`, which also handles module functions), output formatting and block scopes (`_push_block_scope`/`_pop_block_scope`) are interpreter methods it delegates to — put new semantics there, not in an opcode handler. Only a subset is lowered (`proclaim`, `inscribe`, direct-variable `amend`, blocks, `discern`, `chant`, `litany`, `dismiss`/`again`, and expressions including `and`/`or`/`not`, index reads `x[i]`, `intone` texts and `diptych` literals, but not attribute access, member calls, function definitions or `vigil`), so under `vm-hybrid` most real programs run on the visitor; lowering a new construct means adding compiler + opcode support. Test under every engine (`"compiled"`, `"visitor"` and `"vm-strict"`, or `"vm-hybrid"` when the program uses unlowered constructs) — the dogma suites loop over `ENGINES`.

**Error boundary.** Everything surfaced to Logos code must be a `LogosError` (or its subclass `SecurityError`) from `src/logos_lang/exceptions.py`. Top-level `visit` wraps any leaked host exception into `LogosError("Anathema: Unhandled host exception…")`; the fuzz suite (`tests/fuzz/test_fuzz_parser.py`, Hypothesis) asserts no native exception escapes. `vigil`/`confess` (visitor only; the bytecode compiler does not lower it) catches any `Exception` except `SecurityError` and `MemoryError`, which are terminal, and binds `str(e)` to the confess variable. `depart`/`__sys_exit` raise `LogosExit` (a `BaseException`), which halts the interpreter without killing the host and is never caught by `vigil`; the CLI maps it to the exit code. `LogosError` carries `line`/`column`/`source_file`, filled by `visit` (innermost node wins) and by the VM from per-instruction positions; the CLI prints `file:line:col: message`, the source line with the word underlined, and `Counsel: …`. The counsel is `LogosError.hint`: how to mend the error, for the author only — never put it in `message`, which is what `confess` binds. The glossary behind it (`src/logos_lang/lexicon.py`: every keyword, words of other languages, canon books) is shared with the language server; a new keyword needs an entry there. `ReturnValue`/`TailCall` (`models.py`) are plain dataclasses that are *returned* up through `block`/visit, not raised, so `offer` inside a vigil is unaffected by the `except`.

**Functions, TCO, recursion.** `_invoke_user_function` trampolines `TailCall` objects (bounded by `LOGOS_MAX_TCO`); non-tail recursion is capped by `LOGOS_MAX_RECURSION` (default 1000) and reports "Pride".

**Intoned text.** The grammar sees `intone STRING`; `expand_intonations` (`grammar.py`) then parses each `{…}` hole and rewrites the node, in place, to `intonation` before any analysis runs. `intonation.py` owns hole splitting and format specs.

**Types.** Optional annotations (`HolyInt`, `HolyFloat`, `Text`, `Bool`, `Procession`, icon names) are enforced at runtime via `TypeCanon` (`types.py`). `StaticTypeAnalyzer` (`static_analysis.py`) is a conservative pre-pass that elides provably redundant *global* type checks; it can also ingest trusted facts from the LSP (`--lsp-type-elision-file`). If you change typing rules, keep the analyzer conservative — an unsound elision is a type-safety hole.

**Stdlib = two layers.** `src/logos_lang/stdlib.py` registers Python builtins into the global scope (`__sys_open`, `__sys_time`, `measure`, `passage`, `append`, …). The Logos-level books in `src/logos_lang/lib/*.lg` (`genesis`, `numeri`, `psalms`, `processions`, `diptychs`, `scriptorium`, `canon`) are thin wrappers over those builtins, imported as `tradition "std:genesis";` (the `std:` scheme resolves to `BUNDLED_LIB_DIR` regardless of where the program lives). Constitution rule: every canon mystery must map to a real runtime builtin. `docs/CANON_API_REFERENCE.md` documents the contracts — update it with any stdlib change.

**Modules (`tradition`).** `ModuleManager` (`modules.py`) loads each imported file in a child `LogosInterpreter` that inherits the parent's security context, IO handler, engine and type-elision settings; modules are cached by realpath; a cyclic importer receives the same `Module` object that is filled in place once loading finishes. `amend Mod.x` writes the module's global at once (`Module.assign`); after a module function call, the globals the module can rebind (`Module.rebindable`, computed from its source) are published back to `exports`. Imports must resolve inside the program root (`base_path`), the bundled canon (`BUNDLED_LIB_DIR`), or `SecurityContext.import_roots` (`--import-root`); anything else raises `SecurityError`.

**Security posture.** `SecurityContext` (`models.py`) is strict by default: FFI (`apocrypha`, `ffi.py`, ctypes backend) is denied unless `--unsafe-ffi`/`--allow-lib`; pointer-like types need `--allow-unsafe-pointers`; inferred signatures need `--allow-inferred-ffi-signatures`; `--require-os-sandbox-for-ffi` gates on an env-var attestation. File I/O in `stdlib.py` is realpath-contained to `base_path`, refuses writes to executable/source suffixes, caps open scrolls at 64, and is released by `LogosInterpreter.close()` (context manager; the CLI calls it). Underscore attribute reads and writes are blocked, and only Logos aggregates (dicts) are mutable via `amend obj.attr`. Icons are closed records on both construction and mutation.

**Language server.** One, in `src/logos_lang/lsp/` (`python -m logos_lang.lsp`, needs the `lsp` extra): `analysis.py` is protocol-free (scopes, types, problems, tokens, hover, completion) and built on the runtime's own parser, `TypeCanon`, builtins and glossary, so it follows the grammar without a second copy; `server.py` is pygls wiring and UTF-16 conversion. It reports only what is sure to fail at runtime (`SoundnessTests` checks this against the interpreter; a problem inside a `vigil` is a warning). A new grammar rule needs a `_do_<rule>` (statement) or `_of_<rule>` (expression) method if it declares names or has a type; keywords also go in `syntaxes/logos.tmLanguage.json`. The extension (`packages/logos-vscode/src/extension.ts`) only finds Python (`src/python.ts`) and starts `server/launch.py lsp|run`, which prefers this checkout's `src/`, then the bundled `server/libs`, then the installed package.

**Reference docs** (in `docs/`). `FIRST_STEPS.md` (tutorial; a test runs its programs), `FORMAL_LANGUAGE_SPEC.md` (grammar, typing, execution model), `CANON_API_REFERENCE.md` (stdlib), `PILGRIMS_PATH.md` (idioms), `TESTING_ARCHITECTURE.md` (which suite covers which domain). Keep the spec in sync with grammar/semantic changes.

## Project rules (from `.specify/memory/constitution.md`)

- Brownfield: preserve observable behavior; minimal, scoped diffs; keep bug fixes separate from refactors.
- Every bug fix adds or updates a regression test. Security-sensitive changes (FFI, file I/O, imports, attribute access) need a failing-before/passing-after test — security fixtures live in `tests/fixtures/security/` and `.lg` fixtures generally in `tests/fixtures/`.
- Done means: targeted tests + full suite green, plus the smoke test when the runtime or the canon is touched; CI (`.github/workflows/ci.yml`) runs the same gates; CLI and VS Code/LSP tooling must still work.
- Non-trivial features follow the spec-kit flow (`.specify/` templates and scripts; prompts in `.github/prompts/speckit.*`): constitution → specify → plan → tasks → implement.
- Error messages should be actionable and point at the real failing surface; new failure modes should assert on message text where reasonable.

## Tooling notes

- `ruff check .` and `mypy` are expected to be clean; keep them that way.
- `mypy --strict` is the authoritative type checker. The pyright LSP (`[tool.pyright]` in `pyproject.toml`) is there for navigation; its diagnostics differ from mypy's (notably on ctypes), so don't "fix" pyright-only complaints.
- `.claude/hooks/ruff_check.py` runs after every Python edit and reports only ruff violations that are new relative to the file's `HEAD` version, so pre-existing lint never needs to be touched in unrelated changes.
- The `logos-testing` project skill covers Hypothesis-based differential testing (visitor vs compiled closures vs bytecode VM, elision on vs off).
