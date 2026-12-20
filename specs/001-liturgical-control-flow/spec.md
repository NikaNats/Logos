# Feature Specification: Control flow, logic, member calls and readable syntax errors

**Feature Branch**: `001-liturgical-control-flow`
**Created**: 2026-12-20
**Status**: Implemented
**Input**: "How can we refine this language?" A review of the language found that the
features that make small real programs practical are missing or broken. This is the first of
three planned phases (see *Roadmap*).

## User Scenarios & Testing *(mandatory)*

### User Story 1 - Call functions from an aliased tradition (Priority: P1)

A pilgrim follows the documented advice to import modules under an alias
(`tradition "std:numeri" as Numeri;`) and then calls `Numeri.max(1, 2)`.

**Why this priority**: The docs recommend alias imports, but the grammar rejected every call
through an alias, so the recommended style could not call a single function.

**Independent Test**: `tests/test_control_flow_and_logic_dogma.py::AliasCallDogmaTests`.

**Acceptance Scenarios**:

1. **Given** `tradition "std:numeri" as Numeri;`, **When** the program runs
   `proclaim Numeri.max(3, 9);`, **Then** it prints `☩ 9`.
2. **Given** a module function returning an icon, **When** the program runs
   `Monks.make("Seraphim").name`, **Then** postfix calls and accesses chain.
3. **Given** a member that is not a function, **When** it is called, **Then** the error names it.

---

### User Story 2 - Readable syntax errors (Priority: P1)

A pilgrim forgets a `;` and is told where and what, not shown a Lark parser dump.

**Why this priority**: Every newcomer hits syntax errors first; the old output listed raw
terminal names such as `LESSTHAN` and `Token('NAME', 'max')`.

**Independent Test**: `SyntaxErrorDogmaTests`; `tests/test_lsp.py` for the editor.

**Acceptance Scenarios**:

1. **Given** `inscribe a = 1` followed by `proclaim a;` on the next line, **Then** the CLI prints
   `prog.lg:2:1: Syntax Heresy: missing ';' at the end of line 1 (found 'proclaim' on line 2)`.
2. **Given** an unclosed block, **Then** the message says *unexpected end of file* and lists `'}'` first.
3. **Given** a syntax error inside an imported file, **Then** the location names that file.

---

### User Story 3 - Logical operators (Priority: P1)

A pilgrim writes `discern (n > 0 and not is_even(n))` instead of nesting `discern` blocks
or calling the `and(...)` helper from `std:canon`.

**Why this priority**: Without `and`/`or`/`not` every compound condition needed nested blocks.

**Independent Test**: `LogicalOperatorDogmaTests` (visitor and `vm-strict`).

**Acceptance Scenarios**:

1. Truth tables hold for `and`, `or`, `not` on both engines.
2. `Nay and e` and `Verily or e` never evaluate `e`.
3. `1 and Verily` fails with `Canon Error: 'and' expects Bool operands, got HolyInt (1).`

---

### User Story 4 - `otherwise discern` chains and optional `otherwise` (Priority: P2)

A pilgrim writes FizzBuzz as one flat chain rather than three nested `discern ... amen` blocks,
and writes a one-armed `discern` without the `otherwise { silence; }` filler.

**Independent Test**: `DiscernChainDogmaTests` (visitor and `vm-strict`).

**Acceptance Scenarios**:

1. Only the first true branch of a chain runs; the trailing `otherwise` runs when none is true.
2. `discern (c) { ... } amen` is valid and does nothing when `c` is `Nay`.
3. The classic nested form keeps working unchanged.

### Edge Cases

- Chained conditions must still be Bool (`otherwise discern (1)` is a Canon Error).
- `not a is b` is `not (a is b)`; `a or b and c` is `a or (b and c)`; `x is not y` keeps its meaning.
- Underscore members stay forbidden through member calls (`N.__class__()`).
- `and`, `or`, `not` are now reserved words.

## Requirements *(mandatory)*

### Functional Requirements

- **FR-001**: The grammar MUST accept `expr.name(args)` and let calls, member calls, `.` and
  `[]` chain as one postfix level.
- **FR-002**: Member calls MUST use the same guarded attribute read as `x.name`.
- **FR-003**: All parsing in the CLI, REPL, module loader and pygls LSP MUST go through
  `parse_source`, which raises `LogosSyntaxError` (a `LogosError`) with line, column and file.
- **FR-004**: `and`/`or`/`not` MUST take Bool operands only, short-circuit, and bind looser
  than equality (`not` > `and` > `or`).
- **FR-005**: `discern` MUST accept zero or one `otherwise` clause, which is a block or a
  chained `discern` sharing the closing `amen`.
- **FR-006**: The new expressions and conditionals MUST be lowered to bytecode so they run
  under `vm-strict`; member calls may fall back to the visitor like other attribute access.
- **FR-007**: The static elision pre-pass MAY type logical expressions as Bool (they yield
  Bool or raise) and MUST stay sound.

### Key Entities

- `LogosSyntaxError`: new `LogosError` subclass, category `SyntaxError`.
- Bytecode opcodes `NOT` and `ASSERT_BOOL` (this changes the WASI bytecode artifact format).

## Success Criteria *(mandatory)*

- **SC-001**: Full test suite, ruff and strict mypy green; smoke test runs.
- **SC-002**: The differential fuzzer (visitor vs VM, elision on vs off) also generates
  `and`/`or`/`not`, bare `discern` and chained `discern`, and finds no divergence.
- **SC-003**: README tour program runs unchanged in output.

## Assumptions

- Breaking changes are acceptable in 0.x (owner's answer). Removed: the `and`, `or`, `not`
  helper mysteries in `std:canon`, which were undocumented and unused in the repository.
- Logical operators use plain `and`/`or`/`not`, matching the existing plain-English `is not`;
  the liturgical vocabulary is spent on statements, where it carries meaning.

## Roadmap (later phases, separate specs)

- **Phase 2 – lexical scoping and closures.** Today a callee sees its caller's locals
  (dynamic scoping). Functions will capture their defining environment; anonymous mysteries
  become values.
- **Phase 3 – collections and loops.** `dismiss;` (break) and `again;` (continue), a
  `litany x in xs { } amen` for-each loop, a `Diptych` map type, Procession concatenation,
  and a larger standard library (sort, map/filter, split/join).
