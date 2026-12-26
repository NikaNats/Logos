# Logos Testing Architecture (Advanced)

This document maps production-hardening test domains to concrete suites in this repository.

## 1) Formal Language Conformance (Spectest-style)

- File: `tests/test_conformance_spectest.py`
- Coverage:
  - Operator precedence and associativity validated via `ScopeManager` state assertions.
  - Function frame push/pop and shadowing rules validated via final scope + empty frame stack.
  - Type coercion matrix over `TypeCanon.resolve_binary_op` for numeric/text/bool combinations.
  - Runtime invalid-coercion path asserted to emit `LogosError`.

### 1.1) Control flow, logic, member calls and syntax errors

- File: `tests/test_control_flow_and_logic_dogma.py`
- Coverage:
  - `and`/`or`/`not` truth tables, precedence, short-circuiting and Bool-only operands on
    the visitor and `vm-strict` (proving the VM lowering), plus static-analysis typing.
  - `otherwise discern` chains and optional `otherwise`, under both engines.
  - Alias member calls (`Numeri.max(...)`), call chaining and member-call error paths.
  - `parse_source` syntax errors: location, readable expectations, missing-`;` hint.
- File: `tests/test_error_messages.py`
- Coverage: counsel for misspelt and foreign words, canon names, unclosed blocks and wrong
  calls on both engines; syntax fixes that really mend the source; the CLI's source excerpt.

### 1.1a) What an author sees

- File: `tests/test_printing_and_repl.py`
- Coverage: printed values, names in any script, call traces, `quotient`, limits, the prebuilt
  parser tables, the REPL (through a scripted reader) and the command line (as a process).
- File: `tests/test_documentation.py`: every program in `docs/FIRST_STEPS.md` prints what the
  guide says.
- File: `tests/test_playground.py`: the interpreter packed for the browser runs its examples.

### 1.2) Lexical scoping and closures

- File: `tests/test_lexical_scope_dogma.py`
- Coverage:
  - Callees cannot read or amend caller locals; globals stay visible; untyped shadows.
  - Closures (independent counters, later writes, per-iteration captures), anonymous
    mysteries, calling returned values, tail calls through closures.
  - Cross-module closures keep their defining file's globals in both directions.
  - Every run asserts no frames leak (`scope.stack` and `_type_stack` end empty).

### 1.3) Loops, Diptychs and collection books

- File: `tests/test_litany_and_diptych_dogma.py`
- Coverage:
  - `litany` over Processions, Text and Diptych keys; snapshot iteration; scoping.
  - `dismiss`/`again` in both loop kinds on the visitor and `vm-strict` (including scope
    cleanup when jumping out of nested blocks) and the outside-a-loop syntax error.
  - Diptych literals, reads, item mutation, key rules, error messages, type identity.
  - `std:processions`, `std:diptychs` and the new `std:psalms` text helpers.

### 1.4) Intoned text and the scriptorium

- File: `tests/test_intone_and_scriptorium_dogma.py`
- Coverage:
  - `intone` holes, escapes, nesting, format specs and located syntax errors on both engines.
  - `std:scriptorium` round trips, catchable failures, and sandbox escapes through paths and links.

## 2) AST-Aware Property-Based Testing

- File: `tests/fuzz/test_fuzz_parser.py`
- Coverage:
  - Grammar-aware recursive generation for syntactically valid, semantically chaotic programs.
  - Interpreter invariant: valid generated programs may fail with `LogosError`/`SecurityError`, but must not leak unhandled native exceptions.
  - Structured generator (`_structured_program_strategy`): icons and `write` (also of built-in type names), `amend`/read through `.attr` and `[]` on icons, module aliases, Text, numbers and collections with ill-typed indices, typed mysteries and closures whose `offer` tail-calls builtins or other mysteries, `vigil`, `contemplate`, cyclic values and amended builtins; checked for no host-exception leaks and elision on/off parity.

## 3) Out-of-Process FFI Resilience

- File: `tests/test_ffi_resilience.py`
- Coverage:
  - Subprocess isolation harness for foreign binding failures.
  - Optional destructive segfault probe (`LOGOS_ENABLE_DESTRUCTIVE_FFI_TESTS=1`) to verify crash isolation.
  - Memory growth probe for repeated ctypes calls (Windows + `psutil`).

## 4) End-to-End LSP Verification

- Files:
  - `tests/test_lsp.py` (analysis, without the protocol)
  - `tests/test_lsp_jsonrpc.py` (real JSON-RPC over stdio, started through the extension's
    `packages/logos-vscode/server/launch.py`)
- Coverage:
  - Every kind of problem, and programs that must have none (`examples/`, `programs/`, the canon).
  - Soundness: an error reported for a generated straight-line program is always raised when
    the interpreter runs it.
  - Imports (names, icons, cycles, broken files, unsaved copies), tokens, hints, hover,
    completion, quick fixes, navigation, UTF-16 positions.
- Extension:
  - `npm run test:unit` in `packages/logos-vscode`: finding a suitable Python, in plain Node.
  - `npm run test:extension-host`: activation and diagnostics inside a real VS Code.

## 5) Advanced Sandbox Penetration

- File: `tests/test_security.py`
- Coverage:
  - Existing reflection/private-attribute and traversal fixtures.
  - Symlink escape scenario against `__sys_open` realpath enforcement.
  - Poisoned host builtins environment check to ensure no runtime escape via interpreter namespace.

## 5b) Runtime Hardening Regressions

- File: `tests/test_runtime_hardening.py`
- Coverage: VM block-scope/type-stack parity and frame cleanup, static elision soundness under
  shadowing, module export sync and cyclic imports, import-root containment, closed icon
  records, Bool/number equality, `vigil` vs `SecurityError`, `depart` as `LogosExit`, scroll
  limits/modes/protected writes, and error source locations on both engines.
- File: `tests/test_audit_hardening.py` (with `tests/fixtures/security/*_bypass.lg`,
  `write_builtin_forgery.lg`, `icon_reserved_field.lg`, `module_export_injection.lg`)
- Coverage: `[]` cannot bypass icon/module guards, `write` cannot forge built-in values,
  tail calls keep every return type, `offer` evaluates arguments once, amended builtins are
  not trusted by static elision, aliased imports do not leak types/icons, closed module
  namespaces, a program-wide scroll quota closed with the program, directory/binary imports,
  default-deny `env`, recursion-policy bounds, cyclic values, HolyInt-only indices, FFI
  signatures (`Int` = C `int`), `--allow-func`/`--allow-env`/`argv` CLI handling.
- Engine parity: `tests/test_scoping_and_icons_dogma.py` and `tests/test_type_enforcement_dogma.py`
  run every dogma under `compiled`, `visitor` and `vm-hybrid`.
- `tests/test_compiled_engine.py`: the default `compiled` engine matches the visitor's output,
  error text and error location on every fixture and example; module globals stay in sync.

## 6) Mutation Testing

- Config: `[tool.mutmut]` in `pyproject.toml`
- Guide: `tests/mutation/README.md`
- Run:

```bash
uv sync --group dev
uv run mutmut run
uv run mutmut results
```

## Runtime Invariant Guard

- File: `src/logos_lang/interpreter.py`
- Top-level `visit(start)` now traps unexpected host exceptions and re-raises as `LogosError`,
  preserving language-level error boundaries for adversarial workloads.
