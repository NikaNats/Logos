# Implementation Plan: Control flow, logic, member calls and readable syntax errors

**Branch**: `001-liturgical-control-flow` | **Date**: 2026-12-20 | **Spec**: [spec.md](spec.md)

## Summary

Extend the LALR grammar with logical operators, optional/chained `otherwise`, and postfix
member calls; route all parsing through a new `parse_source` that produces located
`LogosSyntaxError`s; lower the new control flow to bytecode; update docs and both LSPs.

## Technical Context

**Language/Version**: Python 3.12+ (Lark LALR), TypeScript for the VS Code extension
**Primary Dependencies**: lark, pygls (LSP tests), hypothesis (fuzz)
**Testing**: pytest over unittest classes; Hypothesis differential fuzzing
**Constraints**: one semantics for both engines; semantics live in interpreter methods, the VM
only owns control flow; static elision must stay conservative.

## Constitution Check

- Brownfield / minimal diff: existing programs keep working except code that used `and`,
  `or`, `not` as names (only the removed `std:canon` helpers did). ✅
- Regression tests for every behavior: new dogma suite + LSP tests + fuzz extension. ✅
- Engine parity: lowered features tested on visitor and `vm-strict`. ✅
- Docs in sync: spec EBNF, precedence, semantics; idioms guide; canon reference; README. ✅

## Design

| Area | Change |
|---|---|
| `grammar.py` | `disjunction` → `conjunction` → `negation` above `equality`; `[otherwise_clause]` with `discern_chain` aliased to `discernment`; `call`, `method_call`, `get_attr`, `get_item` in one left-recursive `access` rule; `parse_source` + `LogosSyntaxError` with readable terminal names and a missing-`;` hint. |
| `interpreter.py` | `and_op`/`or_op`/`not_op` with `_require_bool`; `discernment` handles `None`/chained else; `method_call`; `_call_by_name` split into `_call_value`. |
| `bytecode.py` | `NOT`, `ASSERT_BOOL`; short-circuit lowering with existing jumps; optional/chained else. |
| `static_analysis.py` | Logical expressions infer `Bool`. |
| `cli.py`, `modules.py` | Use `parse_source` (file-located errors). |
| LSPs, tmLanguage | Keywords `and`/`or`; pygls type-checks logical operands and reports readable syntax errors. |

## Project Structure

```text
src/logos_lang/{grammar,interpreter,bytecode,static_analysis,cli,modules,__init__}.py
src/logos_lang/lib/canon.lg                      # removed and/or/not helpers
tests/test_control_flow_and_logic_dogma.py       # new
tests/test_lsp.py, tests/fuzz/test_fuzz_parser.py
packages/logos-vscode/{server/lsp_server.py,src/analysis.ts,syntaxes/logos.tmLanguage.json}
docs/*.md, README.md
```

## Complexity Tracking

None: no new modules, no new dependencies.
