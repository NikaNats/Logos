# Feature Specification: Lexical scoping, closures and function values

**Feature Branch**: `002-lexical-scope-closures`
**Created**: 2026-12-20
**Status**: Implemented
**Input**: Phase 2 of the language refinement (see `specs/001-liturgical-control-flow/spec.md`,
*Roadmap*). Owner's answer: "if lexical scoping is better in most respects, switch".

## User Scenarios & Testing *(mandatory)*

### User Story 1 - A mystery only sees what surrounds its definition (Priority: P1)

**Why**: With dynamic scoping a callee read and amended its caller's locals, so a function's
behaviour depended on who called it, names leaked across calls, and closures were impossible.

**Independent Test**: `tests/test_lexical_scope_dogma.py::LexicalScopeDogmaTests`

**Acceptance Scenarios**:

1. `peek()` reading a local of its caller fails with `Heresy: Unknown spirit 'secret'`
   (it printed `leaked` before).
2. Globals stay readable and amendable from any mystery, including globals defined after it.
3. Nested and mutually recursive inner mysteries see the enclosing function's locals.
4. After an error inside a call, the caller's frames are intact.

### User Story 2 - Closures and anonymous mysteries (Priority: P1)

**Why**: Higher-order code (counters, callbacks, `map`-style helpers in phase 3) needs
function values that keep their environment.

**Independent Test**: `ClosureDogmaTests`

**Acceptance Scenarios**:

1. Two counters from `make_counter()` keep independent state.
2. `adder(10)(5)` and `(mystery (a, b) { offer a * b; } amen)(6, 7)` work.
3. A closure created in a `chant` iteration keeps that iteration's block variables.
4. A closure returned by a module keeps the module's globals; a main-program function
   passed into a module keeps the main program's globals.
5. Tail calls through closures do not grow the host stack.

### User Story 3 - Untyped shadows (Priority: P2)

**Why**: `inscribe x = "shadow";` inside a block failed with a type mismatch when an outer
`x: HolyInt` existed, although the spec allows shadowing.

**Acceptance**: the shadow is untyped; re-inscribing in the *same* scope keeps its type.

### Edge Cases

- Calling a non-function value: `Anathema: a HolyInt value is not callable.`
- Host methods read off values are not callable, by name or by expression (security fix,
  separate commit; fixture `tests/fixtures/security/host_method_call.lg`).
- Function values print as `<mystery name>` / `<mystery anonymous>` instead of a dataclass dump.
- Function values are opaque: `f.closure_frames`, `f.owner`, `f.body` are forbidden
  (fixture `tests/fixtures/security/closure_internals.lg`).
- Function equality is identity: two closures from the same source are not equal.
- Parameters shadow outer names *and their declared types*; typed parameters are enforced on
  `amend`.
- Stdlib builtins stay callable when passed into or out of modules; a main-program callback
  stored in a module global keeps the main program's globals.

## Requirements *(mandatory)*

- **FR-001**: A function call MUST run on the function's captured local frames plus a fresh
  parameter frame, then restore the caller's frames (also on error and across tail calls).
- **FR-002**: Captured frames MUST be shared references, not copies.
- **FR-003**: Each function MUST resolve globals in the interpreter (file) that defined it.
- **FR-004**: The grammar MUST accept anonymous `mystery (…) [-> T] Block amen` as an atom and
  `expr(args)` as a postfix call.
- **FR-005**: Declared parameter and return types MUST be enforced for anonymous mysteries.
- **FR-006**: Static elision MUST stay sound: function and closure bodies always run with a
  non-empty type stack, where runtime checks are never elided.

## Success Criteria *(mandatory)*

- **SC-001**: Full suite, ruff, strict mypy, smoke test and extension unit tests green.
- **SC-002**: Every program in `examples/` and `programs/` gives the same output as before
  (verified by running both versions; only the smoke test's timestamp differs).

## Assumptions

- Breaking change accepted (0.x): code that relied on reading a caller's locals must pass
  values as parameters. No program in the repository did.
- Functions are not lowered to bytecode yet; the VM keeps delegating calls to the interpreter.
