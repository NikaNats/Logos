# Implementation Plan: Lexical scoping, closures and function values

**Branch**: `002-lexical-scope-closures` | **Date**: 2026-12-20 | **Spec**: [spec.md](spec.md)

## Summary

Keep `ScopeManager`'s frame stack, but make it per-function: a `UserFunction` captures the
current frame list (references) and type-frame list when it is built, and
`_invoke_user_function` swaps the interpreter's stacks to `captured + [param frame]` for the
call, restoring them in a `finally`. This gives lexical scoping and closures without a new
environment data structure, and the bytecode VM, blocks and `vigil` keep working unchanged.

## Constitution Check

- Minimal diff: no new modules; `ScopeManager` API unchanged. ✅
- Separate bug fix: the host-method call hole is its own commit with a security fixture. ✅
- Tests on both engines; frame-leak assertion on every run. ✅
- Docs: spec §7.1 rewritten, EBNF, idioms guide §1.4, README, testing map. ✅

## Design

| Area | Change |
|---|---|
| `models.UserFunction` | `closure_frames`, `closure_types`, `owner` (excluded from eq/repr); readable `repr`. |
| `interpreter._build_function` | Shared by `mystery_def` and new `mystery_expr`; captures stacks and owner. |
| `interpreter._invoke_user_function` | Stack swap per call / tail hop; restore in `finally`. |
| `interpreter._call_value` | Functions owned by another interpreter run there (wrapped as `ModuleFunction` when the owner is a module, so export syncing still happens). |
| `interpreter.offer` | Trampolines only functions owned by this interpreter. |
| `interpreter._inscribe_value` | Shared by visitor and VM `INSCRIBE`; untyped new local marks an untyped shadow. |
| `grammar.py` | `mystery_expr` atom; `call_value` postfix. |
| `analysis.ts` | Anonymous mystery infers `Mystery` (inlay hints). |

## Complexity Tracking

None.
