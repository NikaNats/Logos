from functools import lru_cache
from typing import Any

from lark import Lark, Token, Tree
from lark.exceptions import UnexpectedCharacters, UnexpectedEOF, UnexpectedInput, UnexpectedToken

from .exceptions import LogosError
from .intonation import Hole, IntonationError, split_intonation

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

    NAME: /[a-zA-Z_]\w*/
    STRING: /"([^"\\\n]|\\.)*"/
    NUMBER: /\d+(\.\d+)?/

    %import common.WS
    %ignore WS
    %ignore /#.*/
    %ignore /\/\/.*/
"""

def create_parser(start: str = "start") -> Lark:
    """Build the canonical LALR parser.

    ``propagate_positions`` is required so runtime errors can report line/column.
    """
    return Lark(LOGOS_GRAMMAR, parser="lalr", start=start, propagate_positions=True)


class LogosSyntaxError(LogosError):
    """A program that the grammar rejects, reported at the offending line and column."""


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


def _describe_expected(parser: Lark, names: Any) -> str:
    labels = sorted({_describe_terminal(parser, str(n)) for n in names or ()}, key=_label_order)
    if not labels:
        return ""
    shown = labels[:_MAX_EXPECTED_SHOWN]
    more = len(labels) - len(shown)
    tail = f" (and {more} more)" if more > 0 else ""
    return f"; expected {', '.join(shown)}{tail}"


def _syntax_error(parser: Lark, err: UnexpectedInput, source_file: str | None) -> LogosSyntaxError:
    line = getattr(err, "line", None)
    column = getattr(err, "column", None)
    if isinstance(err, UnexpectedEOF):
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
    elif isinstance(err, UnexpectedCharacters):
        message = f"Syntax Heresy: unexpected character '{err.char}'" + _describe_expected(
            parser, err.allowed
        )
    else:  # pragma: no cover - Lark has no other UnexpectedInput subclasses today
        message = f"Syntax Heresy: {err}"
    if isinstance(line, int) and line < 0:
        line = column = None
    return LogosSyntaxError(
        message, category="SyntaxError", line=line, column=column, source_file=source_file
    )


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
        error = _syntax_error(parser, err, source_file)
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

    def fail(message: str, column: int) -> LogosSyntaxError:
        return LogosSyntaxError(
            message, category="SyntaxError", line=line, column=column, source_file=source_file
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
            raise fail(exc.message, columns[column]) from None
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


def parse_source(source: str, start: str = "start", source_file: str | None = None) -> Tree[Any]:
    """Parse Logos source, turning Lark's errors into a located ``LogosSyntaxError``.

    Also parses the ``{…}`` holes of ``intone`` texts, and rejects ``dismiss`` / ``again``
    outside a loop, which the grammar cannot express.
    """
    parser = _cached_parser(start)
    try:
        tree = parser.parse(source)
    except UnexpectedInput as err:
        raise _syntax_error(parser, err, source_file) from None
    expand_intonations(tree, source_file)
    check_loop_control(tree, source_file)
    return tree
