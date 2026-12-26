"""The words of Logos: what each means, and what a mistaken word was probably meant to be.

One glossary shared by the runtime's error messages and the language server, so the editor
and the command line give the same counsel.
"""

from __future__ import annotations

import os
import re
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from difflib import get_close_matches
from functools import lru_cache
from typing import NamedTuple


@dataclass(frozen=True)
class Word:
    """A keyword or type: how it is written, what it does, and where the word comes from."""

    usage: str
    meaning: str
    origin: str


KEYWORDS: dict[str, Word] = {
    "proclaim": Word(
        "proclaim expr;",
        "Prints a value.",
        "The deacon proclaims the petitions aloud for all to hear.",
    ),
    "inscribe": Word(
        "inscribe name: Type = expr;",
        "Declares a variable. The type is optional and is enforced once given.",
        "The name of the saint is inscribed upon the icon.",
    ),
    "amend": Word(
        "amend name = expr;",
        "Changes a variable, field or entry that already exists.",
        "Repentance is the amendment of life.",
    ),
    "apocrypha": Word(
        'apocrypha "lib" mystery name(x: Float) -> Float;',
        "Binds a native C function. Denied unless granted with `--allow-func`.",
        "Writings that stand outside the canon.",
    ),
    "tradition": Word(
        'tradition "std:psalms" as Psalms;',
        "Imports another Logos file, or a book of the bundled canon (`std:`).",
        "What has been handed down is received, not invented.",
    ),
    "as": Word(
        'tradition "file.lg" as Name;', "Names the imported tradition.", "A name is given."
    ),
    "chant": Word(
        "chant condition { … } amen",
        "Repeats its block while the condition is Verily.",
        "The chant continues until the service is fulfilled.",
    ),
    "litany": Word(
        "litany item in items { … } amen",
        "Runs its block once for each item of a Procession, Text or Diptych.",
        "A litany is a series of petitions, each offered in turn.",
    ),
    "in": Word(
        "litany item in items { … } amen", "Names what the litany walks.", "Part of `litany`."
    ),
    "dismiss": Word(
        "dismiss;",
        "Leaves the nearest chant or litany.",
        "The Dismissal brings the service to its end.",
    ),
    "again": Word(
        "again;",
        "Goes straight to the next round of the nearest chant or litany.",
        "“Again and again, in peace let us pray to the Lord.”",
    ),
    "discern": Word(
        "discern (condition) { … } otherwise { … } amen",
        "Chooses a path by a Bool condition.",
        "The discernment of spirits.",
    ),
    "otherwise": Word(
        "discern (a) { … } otherwise discern (b) { … } otherwise { … } amen",
        "The path taken when the condition is Nay.",
        "Part of `discern`.",
    ),
    "vigil": Word(
        "vigil { … } confess sin { … } amen",
        "Watches a block; if it fails, the confess block runs with the error's text.",
        "The all-night vigil is kept in watchfulness.",
    ),
    "confess": Word(
        "vigil { … } confess sin { … } amen",
        "Receives the error caught by the vigil.",
        "What is confessed can be healed.",
    ),
    "amen": Word(
        "{ … } amen",
        "Closes a mystery, icon, chant, litany, discern, vigil or contemplate.",
        "“So be it” — the people seal the prayer.",
    ),
    "contemplate": Word(
        "contemplate (value) { aspect 1: …; aspect _: …; } amen",
        "Compares a value with each aspect and runs the first that matches.",
        "Theoria, the contemplation of what is.",
    ),
    "aspect": Word(
        "aspect pattern: statement",
        "One case of a contemplate; `_` matches anything.",
        "Part of `contemplate`.",
    ),
    "silence": Word("silence;", "Does nothing.", "Hesychia, holy stillness."),
    "offer": Word(
        "offer expr;",
        "Returns a value from a mystery. `offer f(…);` does not grow the stack.",
        "“Thine own of Thine own we offer unto Thee.”",
    ),
    "transfigure": Word(
        "transfigure expr into Type",
        "Converts a value to another type.",
        "The Transfiguration upon Mount Tabor.",
    ),
    "into": Word(
        "transfigure expr into Type", "Names the type to convert to.", "Part of `transfigure`."
    ),
    "supplicate": Word(
        'supplicate "prompt"',
        "Asks the user for a line of Text.",
        "A supplication asks and waits for an answer.",
    ),
    "write": Word(
        "write Monk { name = \"Paisios\" }",
        "Creates an icon value. Every declared field must be given.",
        "An icon is written, not painted.",
    ),
    "mystery": Word(
        "mystery name(param: Type) -> Type { … } amen",
        "Defines a function. Without a name it is a function value.",
        "The Mysteries are the sacraments of the Church.",
    ),
    "icon": Word(
        "icon Name { field: Type; } amen",
        "Declares a record type with a closed set of typed fields.",
        "An icon makes its prototype present.",
    ),
    "diptych": Word(
        'diptych { "key": value }',
        "Creates a map from Text or HolyInt keys to values.",
        "The Diptychs hold the names of those commemorated.",
    ),
    "intone": Word(
        'intone "Peace be with {name}."',
        "Text with values woven in. `{x:>8}` aligns, `{x:03}` pads with zeros and `{x:,.2}` "
        "rounds; `{{` is a literal brace.",
        "Scripture is intoned at the services, not merely spoken.",
    ),
    "is": Word("a is b", "Equality, for values of any type. `is not` is its denial.", "It is."),
    "not": Word("not a, a is not b", "Denies a Bool.", "Part of `is not`, or alone."),
    "and": Word("a and b", "Verily when both are; stops at the first Nay.", "Both together."),
    "or": Word("a or b", "Verily when either is; stops at the first Verily.", "One or other."),
    "Verily": Word("Verily", "The true Bool.", "“Verily, verily, I say unto you.”"),
    "Nay": Word("Nay", "The false Bool.", "“Let your yea be yea, and your nay, nay.”"),
}

TYPES: dict[str, Word] = {
    "HolyInt": Word("HolyInt", "A whole number of any size.", "Also written `Int`."),
    "HolyFloat": Word(
        "HolyFloat", "A number with a fraction; also accepts a HolyInt.", "Also `Float`, `Double`."
    ),
    "Text": Word("Text", "Unicode text, written in double quotes.", "Also written `String`."),
    "Bool": Word("Bool", "`Verily` or `Nay`.", "Yea or nay."),
    "Procession": Word(
        "Procession", "An ordered list: `[1, 2, 3]`.", "The faithful walk one after another."
    ),
    "Diptych": Word(
        "Diptych", 'A map: `diptych { "a": 1 }`.', "The tablets of names read at the Liturgy."
    ),
    "Mystery": Word("Mystery", "A function, or any value at all.", "What is not disclosed."),
    "Void": Word("Void", "The absence of a value.", "Apophatic: known by what it is not."),
}


@dataclass(frozen=True)
class Builtin:
    signature: str
    meaning: str
    returns: str | None = None


BUILTINS: dict[str, Builtin] = {
    "measure": Builtin(
        "measure(value)", "Length of a Text, Procession or Diptych.", "HolyInt"
    ),
    "passage": Builtin(
        "passage(text, start, length)", "Part of a Text; a negative start counts from the end.",
        "Text",
    ),
    "append": Builtin("append(items, item)", "Adds an item to the end of a Procession."),
    "adorn": Builtin("adorn(items, item)", "Adds an item to the end of a Procession."),
    "extract": Builtin("extract(items)", "Removes and returns a Procession's last item."),
    "purge": Builtin("purge(items)", "Empties a Procession."),
    "now": Builtin("now()", "Milliseconds since the Unix epoch.", "HolyInt"),
    "env": Builtin(
        "env(name)", "An environment variable granted with `--allow-env`, or empty Text.", "Text"
    ),
    "argv": Builtin("argv", "The Procession of arguments given to the script."),
}

# Statement openers of other languages, and what a Logos author writes in their place.
FOREIGN_STATEMENTS: dict[str, str] = {
    "if": "discern (…) { … } amen",
    "else": "otherwise { … }",
    "elif": "otherwise discern (…) { … }",
    "elseif": "otherwise discern (…) { … }",
    "while": "chant condition { … } amen",
    "for": "litany item in items { … } amen",
    "foreach": "litany item in items { … } amen",
    "break": "dismiss;",
    "continue": "again;",
    "pass": "silence;",
    "return": "offer expr;",
    "function": "mystery name(…) { … } amen",
    "func": "mystery name(…) { … } amen",
    "fn": "mystery name(…) { … } amen",
    "def": "mystery name(…) { … } amen",
    "let": "inscribe name = expr;",
    "var": "inscribe name = expr;",
    "const": "inscribe name = expr;",
    "set": "amend name = expr;",
    "struct": "icon Name { field: Type; } amen",
    "class": "icon Name { field: Type; } amen",
    "record": "icon Name { field: Type; } amen",
    "try": "vigil { … } confess sin { … } amen",
    "catch": "confess sin { … }",
    "except": "confess sin { … }",
    "import": 'tradition "std:psalms";',
    "include": 'tradition "std:psalms";',
    "from": 'tradition "std:psalms";',
    "require": 'tradition "std:psalms";',
    "switch": "contemplate (value) { aspect _: …; } amen",
    "match": "contemplate (value) { aspect _: …; } amen",
    "case": "aspect pattern: …",
    "print": "proclaim expr;",
    "echo": "proclaim expr;",
    "end": "amen",
}

# The same for words that are used as values or called.
FOREIGN_NAMES: dict[str, str] = {
    **FOREIGN_STATEMENTS,
    "true": "Verily",
    "True": "Verily",
    "yes": "Verily",
    "false": "Nay",
    "False": "Nay",
    "no": "Nay",
    "println": "proclaim expr;",
    "printf": "proclaim expr;",
    "input": 'supplicate "prompt"',
    "len": "measure(value)",
    "length": "measure(value)",
    "size": "measure(value)",
    "push": "append(items, item)",
    "pop": "extract(items)",
    "substring": "passage(text, start, length)",
    "slice": "passage(text, start, length)",
    "str": "transfigure value into Text",
    "int": "transfigure value into HolyInt",
    "float": "transfigure value into HolyFloat",
    "range": 'span(start, end) from tradition "std:processions"',
    "exit": 'depart(code) from tradition "std:genesis"',
    "sleep": 'rest(ms) from tradition "std:genesis"',
}

FOREIGN_TYPES: dict[str, str] = {
    "int": "HolyInt",
    "integer": "HolyInt",
    "number": "HolyInt",
    "float": "HolyFloat",
    "double": "HolyFloat",
    "str": "Text",
    "string": "Text",
    "bool": "Bool",
    "boolean": "Bool",
    "list": "Procession",
    "array": "Procession",
    "dict": "Diptych",
    "map": "Diptych",
    "object": "Diptych",
    "void": "Void",
    "null": "Void",
    "function": "Mystery",
    "any": "Mystery",
}

# How each operator is written, for messages about the grammar rule of the same name.
OPERATOR_SYMBOLS: dict[str, str] = {
    "add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%",
    "lt": "<", "gt": ">", "le": "<=", "ge": ">=", "eq": "is", "ne": "is not",
}

_LIB_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lib")
_MYSTERY_LINE = re.compile(r"^mystery\s+([a-z][a-z0-9_]*)\s*\(", re.MULTILINE)


def closest(word: str, candidates: Iterable[str]) -> str | None:
    """The candidate ``word`` is most likely a misspelling of, if any is close enough."""
    if len(word) < 3:
        return None
    by_lower: dict[str, str] = {}
    for candidate in candidates:
        if candidate != word and len(candidate) >= 3:
            by_lower.setdefault(candidate.lower(), candidate)
    matches = get_close_matches(word.lower(), by_lower, n=1, cutoff=0.75)
    return by_lower[matches[0]] if matches else None


@lru_cache(maxsize=1)
def canon_books() -> dict[str, tuple[str, ...]]:
    """The mysteries of each bundled book: ``{"psalms": ("is_empty", …), …}``."""
    books: dict[str, tuple[str, ...]] = {}
    for entry in sorted(os.listdir(_LIB_DIR)):
        stem, suffix = os.path.splitext(entry)
        if suffix == ".lg":
            with open(os.path.join(_LIB_DIR, entry), encoding="utf-8") as handle:
                books[stem] = tuple(_MYSTERY_LINE.findall(handle.read()))
    return books


def book_of(name: str) -> str | None:
    """The canon book that defines ``name``; the legacy ``canon`` book is the last resort."""
    books = canon_books()
    for book in sorted(books, key=lambda b: (b == "canon", b)):
        if name in books[book]:
            return book
    return None


def counsel_for_name(name: str, known: Iterable[str]) -> str | None:
    """Counsel for a name nothing declares."""
    near = closest(name, (k for k in known if not k.startswith("__")))
    if near:
        return f"did you mean '{near}'?"
    book = book_of(name)
    if book:
        return f"'{name}' is in a canon book; add: tradition \"std:{book}\";"
    if name in FOREIGN_NAMES:
        return f"in Logos, '{name}' is written: {FOREIGN_NAMES[name]}"
    word = closest(name, KEYWORDS)
    return f"did you mean '{word}'?" if word else None


def did_you_mean(name: str, candidates: Iterable[object]) -> str | None:
    """Counsel for a misspelt member: the closest one, or else all there are."""
    names = [str(c) for c in candidates if not str(c).startswith("_")]
    near = closest(name, names)
    if near:
        return f"did you mean '{near}'?"
    return f"it has: {', '.join(names)}" if 0 < len(names) <= 8 else None


def is_mystery_name(name: str) -> bool:
    """snake_case, in any script: no capitals and no leading underscore."""
    return name[:1].isalpha() and name == name.lower()


def is_icon_name(name: str) -> bool:
    """Capitalized. A script without capitals (Georgian, Hebrew) has nothing to capitalize."""
    return name[:1].isalpha() and name[0] == name[0].title()


def counsel_for_type(name: str, icons: Iterable[str]) -> str | None:
    """Counsel for a type name that is neither built in nor a declared icon."""
    if name.lower() in FOREIGN_TYPES:
        return f"did you mean '{FOREIGN_TYPES[name.lower()]}'?"
    near = closest(name, [*TYPES, *icons])
    if near:
        return f"did you mean '{near}'?"
    return f"declare it first: icon {name} {{ field: Type; }} amen"


def counsel_for_operation(op: str, left: str, right: str) -> str | None:
    """Counsel for an operator applied to types it does not join."""
    if op in ("add", "+") and "Text" in (left, right):
        return "join Text only with Text, or weave the value in: intone \"… {value}\""
    if left == right == "Text" and op in ("lt", "gt", "le", "ge", "<", ">", "<=", ">="):
        return "Text has no order; compare it with 'is', or sort with std:processions"
    if "Text" in (left, right):
        return "make a number of the Text first: (transfigure text into HolyInt)"
    return None


def counsel_for_mismatch(declared: str, actual: str) -> str | None:
    """Counsel for a value whose type is not the declared one."""
    if declared in ("HolyInt", "Int") and actual == "HolyFloat":
        return (
            "'/' always gives a HolyFloat; for a whole number use quotient(a, b) "
            'from tradition "std:numeri"'
        )
    if declared in ("Text", "String"):
        return "make Text of it first: (transfigure value into Text)"
    return None


class Lexeme(NamedTuple):
    """A token found without the parser, for source the grammar rejects. 1-based position."""

    kind: str  # comment, string, number, name, op
    text: str
    line: int
    column: int


_LEXEME = re.compile(
    r"""(?P<comment>\#.*|//.*)
      | (?P<string>"(?:[^"\\\n]|\\.)*")
      | (?P<number>\d+(?:\.\d+)?)
      | (?P<name>[^\W\d][\w\u0300-\u036f\u0483-\u0487]*)
      | (?P<op>->|<=|>=|[^\s])""",
    re.VERBOSE,
)


def lexemes(source: str) -> Iterator[Lexeme]:
    """Split source into tokens, tolerating anything."""
    for number, line in enumerate(source.split("\n"), start=1):
        for match in _LEXEME.finditer(line):
            yield Lexeme(match.lastgroup or "op", match.group(), number, match.start() + 1)
