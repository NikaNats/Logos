import hashlib
import io
import unicodedata
import zlib
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any

from lark import Lark, Token, Tree
from lark import __version__ as lark_version
from lark.exceptions import UnexpectedCharacters, UnexpectedEOF, UnexpectedInput, UnexpectedToken

from .exceptions import LogosError
from .intonation import Hole, IntonationError, split_intonation
from .lexicon import FOREIGN_STATEMENTS, KEYWORDS, Lexeme, closest, lexemes

LOGOS_GRAMMAR = r"""
    start: statement*

    // --- LITURGY (Statements) ---
    statement: "proclaim" expr ";"                                   -> proclaim
             | "inscribe" NAME (":" NAME)? "=" expr ";"              -> inscribe
             | "amend" mutable "=" expr ";"                          -> amend
             | "apocrypha" STRING "mystery" NAME "(" params? ")" ("->" NAME)? ";" -> apocrypha
             | "tradition" STRING ("as" NAME)? ";"                  -> tradition
             | "chant" expr block "amen"                             -> chant
             | "litany" NAME "in" expr block "amen"                  -> litany
             | "dismiss" ";"                                         -> dismiss
             | "again" ";"                                           -> again
             | "discern" "(" expr ")" block [otherwise_clause] "amen" -> discernment
             | "vigil" block "confess" NAME block "amen"             -> vigil
             | "mystery" NAME "(" params? ")" ("->" NAME)? block "amen" -> mystery_def
             | "icon" NAME "{" field_decl* "}" "amen"                -> icon_def
             | "contemplate" "(" expr ")" "{" case_clause+ "}" "amen" -> contemplation
             | "offer" expr ";"                                      -> offer
             | "silence" ";"                                         -> silence
             | expr ";"                                              -> expr_stmt

    block: "{" statement* "}"                                        -> block

    // `otherwise discern (...) { }` chains without nesting another `amen`.
    ?otherwise_clause: "otherwise" block
                     | "otherwise" discern_chain
    discern_chain: "discern" "(" expr ")" block [otherwise_clause]  -> discernment

    field_decl: NAME ":" NAME ";"
    params: param ("," param)*
    param: NAME (":" NAME)?

    case_clause: "aspect" pattern ":" case_body
    ?case_body: block | statement
    ?pattern: "_" -> wildcard | expr

    ?expr: disjunction

    // Logical operators bind looser than equality and short-circuit.
    ?disjunction: conjunction
                | disjunction "or" conjunction        -> or_op
    ?conjunction: negation
                | conjunction "and" negation          -> and_op
    ?negation: equality
             | "not" negation                         -> not_op

    ?equality: comparison
             | equality "is" comparison               -> eq
             | equality "is" "not" comparison         -> ne

    ?comparison: sum
               | comparison "<" sum  -> lt
               | comparison ">" sum  -> gt
               | comparison "<=" sum -> le
               | comparison ">=" sum -> ge

    ?sum: product
        | sum "+" product -> add
        | sum "-" product -> sub

    ?product: unary
            | product "*" unary -> mul
            | product "/" unary -> div
            | product "%" unary -> mod

    ?unary: "-" unary                          -> neg
          | call
          | "transfigure" expr "into" NAME     -> transfigure
          | "supplicate" expr                  -> supplicate

    // Calls are postfix like attribute and index access, so they chain:
    // `Psalms.upper(name)[0]`, `make_monk().name`.
    ?call: access

    ?access: atom
            | NAME "(" args? ")"                -> call
            | access "." NAME "(" args? ")"     -> method_call
            | access "." NAME                   -> get_attr
            | access "[" expr "]"               -> get_item
            | access "(" args? ")"              -> call_value

    ?mutable: NAME                  -> mut_var
             | mutable "." NAME      -> mut_attr
             | mutable "[" expr "]"  -> mut_item

    args: expr ("," expr)*

    atom: NUMBER  -> number
        | STRING  -> string
        | "intone" STRING -> intone
        | "Verily" -> verily
        | "Nay"    -> nay
        | "[" (expr ("," expr)*)? "]"        -> procession
        | "write" NAME "{" assign_list? "}" -> write_icon
        | "mystery" "(" params? ")" ("->" NAME)? block "amen" -> mystery_expr
        | "diptych" "{" (diptych_pair ("," diptych_pair)* ","?)? "}" -> diptych
        | NAME    -> var
        | "(" expr ")"

    diptych_pair: expr ":" expr

    assign_list: assign ("," assign)* ","?
    assign: NAME "=" expr

    // Any script. The ranges are combining marks (accents, the Slavonic titlo), which \w omits.
    NAME: /[^\W\d][\w\u0300-\u036f\u0483-\u0487]*/
    STRING: /"([^"\\\n]|\\.)*"/
    NUMBER: /\d+(\.\d+)?/

    %import common.WS
    %ignore WS
    %ignore /#.*/
    %ignore /\/\/.*/
"""

# Parse tables for LOGOS_GRAMMAR, built ahead of time by scripts/build_parser_tables.py:
# deriving them takes longer than the rest of a short program's run. The first line names the
# grammar and Lark version they belong to; tables that do not match are ignored.
PARSER_TABLES = Path(__file__).with_name("parser_tables.bin")
_STARTS = ["start", "statement", "expr"]


def parser_tables_key() -> bytes:
    digest = hashlib.sha256(LOGOS_GRAMMAR.encode()).hexdigest()
    return f"{digest} lark-{lark_version}".encode()


def build_parser() -> Lark:
    """Derive the parser from the grammar, for every start rule in use."""
    # ``propagate_positions`` is required so runtime errors can report line/column.
    return Lark(LOGOS_GRAMMAR, parser="lalr", start=_STARTS, propagate_positions=True)


def _load_parser() -> Lark:
    try:
        key, _, packed = PARSER_TABLES.read_bytes().partition(b"\n")
        if key == parser_tables_key():
            return Lark.load(io.BytesIO(zlib.decompress(packed)))
    except Exception:  # missing or damaged tables only cost time
        pass
    return build_parser()


def create_parser(start: str = "start") -> Lark:
    """The canonical LALR parser. ``parse`` begins at the rule ``start``."""
    if start not in _STARTS:
        raise ValueError(f"start must be one of {', '.join(_STARTS)}, not {start!r}")
    parser = _load_parser()
    # Lark has no public way to pick a default among several start rules.
    frontend: Any = parser.parser
    frontend.parser_conf.start = [start]
    return parser


@dataclass(frozen=True)
class SourceFix:
    """An edit that mends a syntax error: replace ``length`` characters with ``text``."""

    title: str
    line: int
    column: int
    length: int
    text: str


class LogosSyntaxError(LogosError):
    """A program that the grammar rejects, reported at the offending line and column."""

    fix: SourceFix | None = None
    # The source is a sound beginning that stops too soon; more text could complete it.
    incomplete: bool = False


# Terminals Lark names after their shape rather than their text.
_TERMINAL_LABELS = {
    "NAME": "a name",
    "NUMBER": "a number",
    "STRING": "a string",
    "$END": "end of file",
}
_MAX_EXPECTED_SHOWN = 8


@lru_cache(maxsize=None)
def _cached_parser(start: str) -> Lark:
    return create_parser(start)


def _describe_terminal(parser: Lark, name: str) -> str:
    if name in _TERMINAL_LABELS:
        return _TERMINAL_LABELS[name]
    try:
        pattern = parser.get_terminal(name).pattern
    except KeyError:
        return name
    if pattern.type == "str":
        return f"'{pattern.value}'"
    return name.lower()


# Structural tokens are the usual culprits, so they are listed first.
_PRIORITY_LABELS = ("';'", "'}'", "'amen'", "')'", "']'")


def _label_order(label: str) -> tuple[int, str]:
    if label in _PRIORITY_LABELS:
        return (_PRIORITY_LABELS.index(label), label)
    return (len(_PRIORITY_LABELS), label)


# Sets of terminals that always arrive together, and what an author calls them. Listing
# each member buried the one that mattered: "expected ';', '%', '(', '*' (and 12 more)".
_STATEMENT_LABELS = {
    f"'{word}'"
    for word in (
        "proclaim", "inscribe", "amend", "chant", "litany", "discern", "vigil", "icon", "offer",
        "silence", "contemplate", "tradition", "apocrypha", "dismiss", "again",
    )
}
_EXPRESSION_LABELS = {
    "a name", "a number", "a string", "'('", "'['", "'-'", "'Verily'", "'Nay'", "'write'",
    "'mystery'", "'diptych'", "'intone'", "'transfigure'", "'supplicate'", "'not'",
}
_OPERATOR_LABELS = {
    "'+'", "'-'", "'*'", "'/'", "'%'", "'<'", "'>'", "'<='", "'>='", "'is'", "'and'", "'or'",
}
_POSTFIX_LABELS = {"'('", "'['", "'.'"}


def _group_labels(labels: set[str]) -> set[str]:
    if _STATEMENT_LABELS <= labels:
        return (labels - _STATEMENT_LABELS - _EXPRESSION_LABELS) | {"a statement"}
    # `not` cannot follow an operator, so it may be absent.
    if _EXPRESSION_LABELS - {"'not'"} <= labels:
        return (labels - _EXPRESSION_LABELS) | {"an expression"}
    if len(_OPERATOR_LABELS & labels) > 5:
        return (labels - _OPERATOR_LABELS - _POSTFIX_LABELS) | {"an operator"}
    return labels


def _describe_expected(parser: Lark, names: Any) -> str:
    described = {_describe_terminal(parser, str(n)) for n in names or ()}
    labels = sorted(_group_labels(described), key=_label_order)
    if not labels:
        return ""
    shown = labels[:_MAX_EXPECTED_SHOWN]
    more = len(labels) - len(shown)
    tail = f" (and {more} more)" if more > 0 else ""
    return f"; expected {', '.join(shown)}{tail}"


# Operators of other languages, by the characters the Logos grammar trips over.
_FOREIGN_OPERATORS = {
    "==": "equality is written: a is b",
    "!=": "inequality is written: a is not b",
    "&&": "both conditions are joined with: a and b",
    "||": "either condition is joined with: a or b",
    "++": "to add one, write: amend x = x + 1;",
    "--": "to take one away, write: amend x = x - 1;",
    "+=": "to add in place, write: amend x = x + value;",
    "-=": "to subtract in place, write: amend x = x - value;",
    "*=": "to multiply in place, write: amend x = x * value;",
    "/=": "to divide in place, write: amend x = x / value;",
    "=>": "a mystery's type follows '->', and its body stands in { … } amen",
}
_STATEMENT_WORDS = tuple(word for word in KEYWORDS if KEYWORDS[word].usage.startswith(word))
_STATEMENT_ENDS = {";", "{", "}", "amen", ":"}


def _statement_start(before: list[Lexeme]) -> Lexeme | None:
    """First token of the statement that the last of ``before`` belongs to."""
    start: Lexeme | None = None
    for token in reversed(before):
        if token.kind != "string" and token.text in _STATEMENT_ENDS:
            break
        start = token
    return start


def _open_braces(before: list[Lexeme]) -> list[Lexeme]:
    stack: list[Lexeme] = []
    for token in before:
        if token.kind == "op" and token.text == "{":
            stack.append(token)
        elif token.kind == "op" and token.text == "}" and stack:
            stack.pop()
    return stack


def _closed_brace(before: list[Lexeme]) -> Lexeme | None:
    """The ``{`` matching a final ``}``."""
    if not before or before[-1].text != "}":
        return None
    still_open = _open_braces(before[:-1])
    return still_open[-1] if still_open else None


def _syntax_counsel(
    source: str, line: int | None, column: int | None, expected: Any
) -> tuple[str | None, SourceFix | None]:
    """What the author most likely meant, judged from the tokens around the error.

    ``line``/``column`` are None when the source ended too soon.
    """
    tokens = [t for t in lexemes(source) if t.kind != "comment"]
    if line is None or column is None:
        before, here = tokens, None
    else:
        before = [t for t in tokens if (t.line, t.column) < (line, column)]
        here = next((t for t in tokens if (t.line, t.column) >= (line, column)), None)

    if here is not None:
        if here.text == '"':
            return 'this Text is never closed; end it with " on the same line', None
        if here.text == "'":
            return 'Text is written in double quotes: "…"', None
        rows = source.split("\n")
        row = rows[here.line - 1] if here.line <= len(rows) else ""
        at = here.column - 1
        for pair in (row[at : at + 2], row[max(at - 1, 0) : at + 1]):
            if pair in _FOREIGN_OPERATORS:
                return _FOREIGN_OPERATORS[pair], None
        if here.text == "!":
            return "denial is written: not a", None

    start = _statement_start(before)
    if start is None and here is not None and here.kind == "name":
        start = here
    if start is not None and start.kind == "name" and start.text not in KEYWORDS:
        if start.text in FOREIGN_STATEMENTS:
            return f"in Logos, '{start.text}' is written: {FOREIGN_STATEMENTS[start.text]}", None
        if here is not None and here.text == "=" and before and start == before[-1]:
            return (
                f"use 'inscribe {start.text} = …;' to declare it, "
                f"or 'amend {start.text} = …;' to change it",
                None,
            )
        meant = closest(start.text, _STATEMENT_WORDS)
        # `proclam x`: two names in a row can only be a misspelt keyword.
        if meant and here is not None and (here is start or here.kind != "op" or here.text == "{"):
            fix = SourceFix(
                f"Change to '{meant}'", start.line, start.column, len(start.text), meant
            )
            return f"did you mean '{meant}'?", fix

    if "AMEN" in expected:
        opener = _closed_brace(before)
        if opener is not None:
            closing = before[-1]
            fix = SourceFix("Add 'amen'", closing.line, closing.column + 1, 0, " amen")
            return f"seal the block opened on line {opener.line} with 'amen'", fix
    if here is None:
        still_open = _open_braces(before)
        if still_open:
            return f"the '{{' on line {still_open[-1].line} is never closed", None
    return None, None


def _syntax_error(
    parser: Lark, err: UnexpectedInput, source_file: str | None, source: str
) -> LogosSyntaxError:
    line = getattr(err, "line", None)
    column = getattr(err, "column", None)
    expected: Any = getattr(err, "allowed", None) or ()
    fix: SourceFix | None = None
    if isinstance(err, UnexpectedEOF):
        expected = err.expected
        message = "Syntax Heresy: unexpected end of file" + _describe_expected(
            parser, err.expected
        )
        line = column = None
    elif isinstance(err, UnexpectedToken):
        token = err.token
        if token.type == "$END":
            found = "end of file"
        else:
            found = f"'{token}'"
        expected = err.accepts or err.expected
        message = f"Syntax Heresy: unexpected {found}" + _describe_expected(parser, expected)
        previous = (err.token_history or [None])[-1]
        prev_line = getattr(previous, "end_line", None)
        if (
            "SEMICOLON" in expected
            and isinstance(prev_line, int)
            and isinstance(token.line, int)
            and token.line > prev_line
        ):
            message = (
                f"Syntax Heresy: missing ';' at the end of line {prev_line} "
                f"(found {found} on line {token.line})"
            )
            end_column = getattr(previous, "end_column", None)
            if isinstance(end_column, int):
                fix = SourceFix("Add ';'", prev_line, end_column, 0, ";")
    elif isinstance(err, UnexpectedCharacters):
        message = f"Syntax Heresy: unexpected character '{err.char}'" + _describe_expected(
            parser, err.allowed
        )
    else:  # pragma: no cover - Lark has no other UnexpectedInput subclasses today
        message = f"Syntax Heresy: {err}"
    if isinstance(line, int) and line < 0:
        line = column = None
    at_end = isinstance(err, UnexpectedToken) and err.token.type == "$END"
    here_ended = at_end or isinstance(err, UnexpectedEOF)
    hint, mend = _syntax_counsel(
        source, None if at_end else line, None if at_end else column, expected
    )
    error = LogosSyntaxError(
        message,
        category="SyntaxError",
        line=line,
        column=column,
        source_file=source_file,
        hint=hint,
    )
    error.incomplete = here_ended
    # A misspelt or foreign word explains more than the ';' that is missing after it.
    error.fix = mend or (fix if hint is None else None)
    return error


_LOOP_RULES = {"chant", "litany"}
_FUNCTION_RULES = {"mystery_def", "mystery_expr"}
_LOOP_CONTROL = {"dismiss", "again"}


def check_loop_control(tree: Any, source_file: str | None = None) -> None:
    """Reject ``dismiss`` / ``again`` outside a ``chant`` or ``litany`` of the same mystery.

    A loop does not reach into mysteries defined inside it, so a ``dismiss`` in a nested
    mystery body cannot leave the loop that encloses the mystery's definition.
    """
    # Iterative walk: (node, inside_loop). Programs can nest deeply.
    stack: list[tuple[Any, bool]] = [(tree, False)]
    while stack:
        node, in_loop = stack.pop()
        if not isinstance(node, Tree):
            continue
        rule = node.data
        if rule in _LOOP_CONTROL and not in_loop:
            meta = node.meta
            raise LogosSyntaxError(
                f"Syntax Heresy: '{rule}' outside of a chant or litany",
                category="SyntaxError",
                line=None if meta.empty else meta.line,
                column=None if meta.empty else meta.column,
                source_file=source_file,
            )
        if rule in _FUNCTION_RULES:
            child_in_loop = False
        elif rule in _LOOP_RULES:
            child_in_loop = True
        else:
            child_in_loop = in_loop
        if rule in _LOOP_RULES:
            # Only the body is inside the loop; the condition / iterable is not.
            *heads, body = node.children
            stack.extend((child, in_loop) for child in heads)
            stack.append((body, True))
        else:
            stack.extend((child, child_in_loop) for child in node.children)


def _parse_hole(hole: Hole, source_file: str | None) -> Tree[Any]:
    """Parse the expression of one ``{…}``, positioned relative to the hole's own text."""
    parser = _cached_parser("expr")
    try:
        tree = parser.parse(hole.source)
    except UnexpectedInput as err:
        error = _syntax_error(parser, err, source_file, hole.source)
        # Inside a hole the text ends at the closing brace, not at the end of the file.
        error.message = error.message.replace("end of file", "'}'")
        error.args = (error.message,)
        if getattr(getattr(err, "token", None), "type", "$END") == "$END":
            error.column = len(hole.source) + 1
        raise error from None
    expand_intonations(tree, source_file)
    return tree


def _relocate(tree: Tree[Any], line: int, columns: list[int]) -> None:
    """Move positions counted within a hole (always one line) to where the hole stands."""

    def move(column: Any) -> Any:
        return columns[min(column - 1, len(columns) - 1)] if isinstance(column, int) else column

    seen: set[int] = set()
    for node in tree.iter_subtrees():
        spots: list[Any] = [c for c in node.children if isinstance(c, Token)]
        if not node.meta.empty:
            spots.append(node.meta)
        for spot in spots:
            if id(spot) in seen:
                continue
            seen.add(id(spot))
            spot.line = spot.end_line = line
            spot.column = move(spot.column)
            spot.end_column = move(spot.end_column)


def _expand_intonation(node: Tree[Any], source_file: str | None) -> None:
    token: Any = node.children[0]
    line = token.line or 1
    first = (token.column or 1) + 1  # just past the opening quote

    def fail(message: str, column: int, hint: str | None = None) -> LogosSyntaxError:
        return LogosSyntaxError(
            message,
            category="SyntaxError",
            line=line,
            column=column,
            source_file=source_file,
            hint=hint,
        )

    try:
        parts = split_intonation(str(token)[1:-1])
    except IntonationError as exc:
        raise fail(f"Syntax Heresy: in intone, {exc.message}", first + exc.offset) from None

    children: list[Any] = []
    for part in parts:
        if not isinstance(part, Hole):
            literal = Token("STRING", f'"{part.raw}"', line=line, column=first + part.offset)
            children.append(Tree("string", [literal]))
            continue
        columns = [first + offset for offset in part.columns]
        try:
            expr = _parse_hole(part, source_file)
        except LogosSyntaxError as exc:
            column = min((exc.column or 1) - 1, len(columns) - 1)
            raise fail(exc.message, columns[column], exc.hint) from None
        _relocate(expr, line, columns)
        children.append(Tree("intoned", [expr, Token("SPEC", part.spec)]))
    node.data = "intonation"
    node.children = children


def expand_intonations(tree: Any, source_file: str | None = None) -> None:
    """Replace each raw ``intone "…"`` node, in place, by an ``intonation`` node whose
    children are ``string`` passages and ``intoned`` (expression, spec) holes.

    Runs before any analysis, so holes are ordinary syntax to everything downstream.
    Expanding an already expanded tree does nothing.
    """
    if isinstance(tree, Tree):
        for node in list(tree.find_data("intone")):
            _expand_intonation(node, source_file)


def _compose_names(tree: Tree[Any]) -> None:
    """Make names equal however their accents were typed (one character, or letter + mark)."""
    for node in tree.iter_subtrees():
        for i, child in enumerate(node.children):
            if isinstance(child, Token) and child.type == "NAME":
                node.children[i] = child.update(value=unicodedata.normalize("NFC", child))


def parse_source(source: str, start: str = "start", source_file: str | None = None) -> Tree[Any]:
    """Parse Logos source, turning Lark's errors into a located ``LogosSyntaxError``.

    Also parses the ``{…}`` holes of ``intone`` texts, and rejects ``dismiss`` / ``again``
    outside a loop, which the grammar cannot express.
    """
    parser = _cached_parser(start)
    try:
        tree = parser.parse(source)
    except UnexpectedInput as err:
        raise _syntax_error(parser, err, source_file, source) from None
    expand_intonations(tree, source_file)
    if not unicodedata.is_normalized("NFC", source):
        _compose_names(tree)
    check_loop_control(tree, source_file)
    return tree
