# Feature Specification: Intoned text and the Scriptorium

**Feature Branch**: `feature/intone-and-scriptorium`
**Created**: 2026-12-22
**Status**: Implemented
**Input**: Owner's request for string formatting and better file handling, in the Orthodox
liturgical vocabulary the language already uses.

## User Scenarios & Testing *(mandatory)*

### User Story 1 - Weave values into text with `intone` (Priority: P1)

**Why**: Output needed `"a" + (transfigure n into Text) + "b"`, with no way to align or round.

**Independent Test**: `tests/test_intone_and_scriptorium_dogma.py::IntoneDogmaTests`

1. `intone "Peace, {name}"` yields a Text; any expression may stand in a hole and reads as
   `proclaim` prints it. Ordinary strings are unchanged.
2. `{x:spec}` supports fill and alignment, width, zero padding, thousands and fixed decimals.
3. Malformed holes are syntax errors at their exact column, found before the program runs.
4. The visitor and the bytecode VM agree.

### User Story 2 - Whole scrolls by name (Priority: P1)

**Why**: Reading a file took a descriptor, a mode number, a check for `0` and a close.

**Independent Test**: `ScriptoriumDogmaTests`

1. `std:scriptorium`: `recite`, `verses`, `transcribe`, `transcribe_verses`, `add_verse`,
   `is_kept`, `catalogue`, `found_skete`, `bury`.
2. Routine failures are catchable and name the path the program wrote, not the host's.
3. The existing sandbox holds for every mystery, links included.

## Breaking changes

- `intone` is now a reserved word.
- Bytecode artifact format version 3 (opcodes `INTONE`, `JOIN_TEXT`).
