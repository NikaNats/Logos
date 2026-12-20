# Implementation Plan: Litanies, loop control, Diptychs and collection books

**Branch**: `003-litanies-and-diptychs` | **Date**: 2026-12-20 | **Spec**: [spec.md](spec.md)

## Summary

`dismiss`/`again` are values (`LoopSignal` singletons) returned up through `block`, like
`ReturnValue`, never raised, so `vigil` cannot swallow them. A parse-time pass
(`check_loop_control`) rejects them outside loops, so the runtime never sees a stray signal.
`Diptych` is a `dict` subclass, which keeps it distinct from icons and plain module dicts.

## Constitution Check

- Minimal diff: no new Python modules; two new canon books are package data. ✅
- Semantics live in interpreter methods (`_litany_items`, `_build_diptych`, `_read_item`);
  VM opcodes delegate to them. ✅
- Tests on both engines; security-relevant attribute paths covered. ✅
- Docs: spec, canon reference, idioms guide, README, testing map. ✅

## Design

| Area | Change |
|---|---|
| `grammar.py` | `litany`, `dismiss`, `again` statements; `diptych` atom; `check_loop_control`. |
| `models.py` | `LoopSignal`, `DISMISS`, `AGAIN`. |
| `types.py` | `Diptych`, `logos_repr`, `Diptych` type name, Procession concatenation. |
| `interpreter.py` | `litany`, loop signals in `block`/`chant`, Diptych build/read/write. |
| `bytecode.py` | `ITER_INIT`, `ITER_NEXT`, `BUILD_DIPTYCH`, `GET_ITEM`; loop contexts with scope depth for break/continue. |
| `static_analysis.py` | Diptych literal type; litany variable scope. |
| `stdlib.py` + `lib/` | New builtins; `processions.lg`, `diptychs.lg`, `psalms.lg` additions. |
| LSPs / TextMate | Keywords, Diptych type, unreachable code after `dismiss`/`again`. |

## Complexity Tracking

None.
