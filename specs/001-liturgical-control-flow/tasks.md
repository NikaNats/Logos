# Tasks: Control flow, logic, member calls and readable syntax errors

**Input**: [spec.md](spec.md), [plan.md](plan.md)

## Phase 1: Foundational

- [x] T001 Baseline: full suite, ruff and mypy green on `main`
- [x] T002 Grammar: logical precedence levels, `[otherwise_clause]`, postfix call chain in `src/logos_lang/grammar.py`

## Phase 2: User Story 1 – member calls (P1)

- [x] T003 [US1] Tests: alias calls on `std:numeri` and a user module, chaining, non-callable and underscore members
- [x] T004 [US1] `method_call` and `_call_value` in `src/logos_lang/interpreter.py`

## Phase 3: User Story 2 – syntax errors (P1)

- [x] T005 [US2] Tests: location, readable expectations, missing `;`, EOF, bad character, module file
- [x] T006 [US2] `parse_source` / `LogosSyntaxError` in `grammar.py`; use it in `cli.py`, `modules.py`, `lsp_server.py`

## Phase 4: User Story 3 – logical operators (P1)

- [x] T007 [US3] Tests: truth tables, precedence, short-circuit, Bool-only operands, bytecode opcodes, static typing
- [x] T008 [US3] Visitor `and_op`/`or_op`/`not_op`; VM `NOT`/`ASSERT_BOOL` lowering; analyzer typing
- [x] T009 [US3] Remove `and`/`or`/`not` helpers from `std:canon`

## Phase 5: User Story 4 – `otherwise discern` (P2)

- [x] T010 [US4] Tests: chain, chain without final `otherwise`, bare `discern`, Bool conditions, nested form
- [x] T011 [US4] Visitor and bytecode support for optional and chained `otherwise`

## Phase 6: Polish

- [x] T012 Fuzz: generate `and`/`or`/`not`, bare and chained `discern`
- [x] T013 LSP: keywords in `analysis.ts` and tmLanguage; pygls logical-operand diagnostics
- [x] T014 Docs: formal spec, idioms guide, canon reference, testing architecture, README
- [x] T015 Gates: full suite, ruff, mypy, smoke test, extension unit tests
