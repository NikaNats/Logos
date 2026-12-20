# Tasks: Lexical scoping, closures and function values

- [x] T001 Audit: run the suite with dynamic scoping removed; nothing in the repo relied on it
- [x] T002 [Security] Fixture + test: host method read off a value is not callable; fix in `_call_value` (separate commit)
- [x] T003 [US1] Tests: caller locals invisible/unamendable, globals visible, nested and mutual recursion, frames restored after errors
- [x] T004 [US1] Capture frames in `_build_function`; swap stacks in `_invoke_user_function`
- [x] T005 [US2] Tests: counters, returned functions, function arguments, per-iteration captures, later writes, typed anonymous mysteries, TCO through closures, cross-module globals
- [x] T006 [US2] Grammar `mystery_expr` and `call_value`; interpreter `mystery_expr`, `call_value`, owner-aware calls
- [x] T007 [US3] Tests and `_inscribe_value` for untyped shadows (visitor and VM)
- [x] T008 Readable function `repr`; TS inlay type for anonymous mysteries
- [x] T009 Docs: spec §7.1 and EBNF, idioms guide, README, testing map
- [x] T010 Gates: full suite, ruff, mypy, smoke, examples/programs output unchanged, extension unit tests
- [x] T011 Code review follow-ups: opaque function values, identity equality, parameter type frames, builtins across modules, foreign-owned functions in module exports
