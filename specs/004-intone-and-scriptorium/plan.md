# Implementation Plan: Intoned text and the Scriptorium

**Spec**: [spec.md](spec.md)

The lexer keeps seeing `intone` followed by an ordinary string, so editors need only a new
keyword. `expand_intonations` parses the holes with the same grammar and rewrites the tree
before the loop-control check and type elision, so both see what the holes contain.

| Area | Change |
|---|---|
| `intonation.py` (new) | Hole splitting, format specs, rendering. |
| `grammar.py` | `intone` atom; `expand_intonations`; source positions for holes. |
| `interpreter.py` / `bytecode.py` | `_intone_value` shared by the visitor and opcode `INTONE`. |
| `static_analysis.py` | Intoned text is Text. |
| `stdlib.py` + `lib/scriptorium.lg` | Whole-file builtins; path containment shared with `_open`. |
| LSPs / TextMate | Keyword and Text inference. |
