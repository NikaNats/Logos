# Feature Specification: Litanies, loop control, Diptychs and collection books

**Feature Branch**: `003-litanies-and-diptychs`
**Created**: 2026-12-20
**Status**: Implemented
**Input**: Phase 3 of the language refinement (see `specs/001-liturgical-control-flow/spec.md`,
*Roadmap*). Owner's goal: a fun esolang in which small real programs can still be written.

## User Scenarios & Testing *(mandatory)*

### User Story 1 - Walk a collection with `litany` (Priority: P1)

**Why**: The only loop was `chant` (while), so walking a Procession meant index bookkeeping
with `measure` and `passage`.

**Independent Test**: `tests/test_litany_and_diptych_dogma.py::LitanyDogmaTests`

**Acceptance Scenarios**:

1. `litany saint in saints { ... } amen` visits each element of a Procession, each character
   of a Text, and each key of a Diptych, in order.
2. The loop variable is a fresh binding per iteration (closures capture each value) and is
   gone after the loop; it may shadow a typed outer name.
3. The walk uses a snapshot, so amending the collection inside the body does not change the
   number of iterations.
4. Anything else fails with `Canon Error: litany walks a Procession, Text or Diptych, got X.`

### User Story 2 - `dismiss` and `again` (Priority: P1)

**Independent Test**: `LoopControlDogmaTests`

1. `dismiss;` leaves the innermost `chant`/`litany`; `again;` starts its next iteration.
2. Block scopes opened inside the loop body are closed on the way out (visitor and VM).
3. `dismiss`/`again` outside a loop, or inside a mystery nested in a loop, is a
   `Syntax Heresy` at parse time with line and column.
4. Both loops and loop control are lowered to bytecode (`vm-strict` runs them).

### User Story 3 - `Diptych` key/value records (Priority: P1)

**Independent Test**: `DiptychDogmaTests`

1. `diptych { "a": 1, 2: "b" }` builds a map with Text or HolyInt keys; `d["a"]` reads,
   `amend d["c"] = 3;` adds or replaces.
2. Duplicate literal keys, Bool/Float keys and missing keys fail with actionable messages.
3. `.attr` reads/writes on a Diptych are refused and point at `["key"]` syntax.
4. `Diptych` is a type annotation; a Diptych never equals an icon or other dict.

### User Story 4 - Collection books (Priority: P2)

**Independent Test**: `ProcessionConcatDogmaTests`, `CollectionBooksDogmaTests`

1. `Procession + Procession` builds a new Procession.
2. `std:processions`: `span`, `sort`, `reverse`, `map`, `filter`, `fold`, `sum`, `holds`.
3. `std:diptychs`: `keys`, `values`, `has_key`, `remove_key`, `get_or`.
4. `std:psalms` gains `split`, `join`, `upper`, `lower`, `trim`, `replace`.
5. Every book mystery maps to a runtime builtin (constitution) and type errors name it.

## Requirements

- FR-001 Visitor and VM produce identical output for every lowered construct.
- FR-002 `span` refuses ranges over 1,000,000 items.
- FR-003 Both LSPs, the TextMate grammar, the formal spec, the canon reference and the idioms
  guide describe the new keywords and books.

## Breaking changes

`litany`, `in`, `dismiss`, `again` and `diptych` are now reserved words.
