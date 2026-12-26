"""Static analysis of a Logos document, free of any editor protocol.

Built on the runtime's own parser, type rules, builtins and glossary, so the editor cannot
drift from what running the program does. It reports only what is sure to fail (or, inside a
``vigil``, sure to be confessed): anything it cannot know is left to the runtime.

Positions are 0-based lines and code-point columns; ``server.py`` converts them.
"""

from __future__ import annotations

import inspect
import os
import re
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Any, NamedTuple

from lark import Token, Tree

from ..exceptions import LogosError
from ..grammar import LogosSyntaxError, create_parser, parse_source
from ..lexicon import (
    BUILTINS,
    KEYWORDS,
    OPERATOR_SYMBOLS,
    TYPES,
    Lexeme,
    book_of,
    canon_books,
    closest,
    counsel_for_name,
    counsel_for_operation,
    counsel_for_type,
    is_icon_name,
    is_mystery_name,
    lexemes,
)
from ..modules import BUNDLED_LIB_DIR, _counsel_for_path, _resolve_import_path
from ..scope import ScopeManager
from ..stdlib import StdLib
from ..types import TypeCanon

ReadFile = Callable[[str], str]


class Span(NamedTuple):
    line: int
    start: int
    end_line: int
    end: int

    def contains(self, line: int, column: int) -> bool:
        return (self.line, self.start) <= (line, column) <= (self.end_line, self.end)


@dataclass(frozen=True)
class Fix:
    title: str
    span: Span
    text: str


@dataclass
class Problem:
    span: Span
    message: str
    severity: str = "error"  # or "warning"
    hint: str | None = None
    fixes: list[Fix] = field(default_factory=list)
    unreachable: bool = False


@dataclass
class Symbol:
    name: str
    kind: str  # variable, parameter, mystery, icon, field, alias, builtin
    span: Span | None = None
    extent: Span | None = None  # the whole declaration, for the outline
    path: str | None = None
    declared: str | None = None
    inferred: str | None = None
    params: list[tuple[str, str | None]] | None = None  # None when not known to be callable
    returns: str | None = None
    doc: str = ""
    members: dict[str, "Symbol"] = field(default_factory=dict)
    closed: bool = True  # False when some members could not be determined

    @property
    def signature(self) -> str:
        if self.kind == "builtin" and self.name in BUILTINS:
            return BUILTINS[self.name].signature
        if self.kind == "icon":
            fields = " ".join(f"{m.name}: {m.declared};" for m in self.members.values())
            return f"icon {self.name} {{ {fields} }}"
        if self.kind == "alias":
            return f"tradition … as {self.name}"
        if self.params is not None:
            params = ", ".join(f"{n}: {t}" if t else n for n, t in self.params)
            tail = f" -> {self.returns}" if self.returns else ""
            return f"mystery {self.name}({params}){tail}"
        kind = self.declared or display_type(self.inferred)
        return f"{self.name}: {kind}" if kind else self.name


@dataclass
class Scope:
    parent: "Scope | None"
    span: Span
    symbols: dict[str, list[Symbol]] = field(default_factory=dict)
    open_world: bool = False  # an import into this scope could not be read

    def chain(self) -> Iterable["Scope"]:
        scope: Scope | None = self
        while scope is not None:
            yield scope
            scope = scope.parent

    def lookup(self, name: str) -> list[Symbol]:
        for scope in self.chain():
            if name in scope.symbols:
                return scope.symbols[name]
        return []


@dataclass
class Reference:
    span: Span
    symbol: Symbol


@dataclass
class SemanticToken:
    span: Span
    kind: str
    modifiers: tuple[str, ...] = ()


@dataclass
class Analysis:
    source: str
    path: str | None
    tree: Tree[Any] | None
    problems: list[Problem] = field(default_factory=list)
    scopes: list[Scope] = field(default_factory=list)
    references: list[Reference] = field(default_factory=list)
    icons: dict[str, Symbol] = field(default_factory=dict)
    hints: list[tuple[Span, str]] = field(default_factory=list)  # name span, inferred type

    def scope_at(self, line: int, column: int) -> Scope:
        """The innermost scope around a position (scopes are recorded outermost first)."""
        found = self.scopes[0]
        for scope in self.scopes:
            if scope.span.contains(line, column):
                found = scope
        return found

    def reference_at(self, line: int, column: int) -> Reference | None:
        return next((r for r in self.references if r.span.contains(line, column)), None)

    def visible(self, line: int, column: int) -> dict[str, Symbol]:
        names: dict[str, Symbol] = {}
        for scope in self.scope_at(line, column).chain():
            for name, symbols in scope.symbols.items():
                names.setdefault(name, symbols[-1])
        return names


# --- Types ------------------------------------------------------------------------------

# A variable declared HolyFloat may hold a HolyInt, which then passes where a HolyInt is
# required. This marks such "float or int" results, so they are never reported there.
_EITHER_NUMBER = "HolyFloat~"
_CANONICAL = {
    "Int": "HolyInt", "HolyFloat": _EITHER_NUMBER, "Float": _EITHER_NUMBER,
    "Double": _EITHER_NUMBER, "String": "Text", "Verily": "Bool", "Nay": "Bool",
    "Mystery": None,  # accepts any value, so it says nothing about the one it holds
}


def display_type(name: str | None) -> str | None:
    return name.rstrip("~") if name else None


def _held_type(declared: str | None) -> str | None:
    """What is known of a value that was accepted as ``declared``."""
    return _CANONICAL.get(declared, declared) if declared else None


def _accepts(expected: str, actual: str) -> bool:
    if actual == _EITHER_NUMBER:
        return expected == "Mystery" or expected in TypeCanon.NUMERIC
    return TypeCanon.are_compatible(expected, actual)


# --- Tree helpers -----------------------------------------------------------------------


def _token_span(token: Token) -> Span:
    line, column = (token.line or 1) - 1, (token.column or 1) - 1
    end_line = (token.end_line or token.line or 1) - 1
    end_column = (token.end_column or column + len(token) + 1) - 1
    return Span(line, column, end_line, end_column)


def _node_span(node: Any) -> Span:
    if isinstance(node, Token):
        return _token_span(node)
    meta = node.meta
    if meta.empty:
        return Span(0, 0, 0, 0)
    return Span(meta.line - 1, meta.column - 1, meta.end_line - 1, meta.end_column - 1)


def _is_tree(node: Any, rule: str) -> bool:
    return isinstance(node, Tree) and node.data == rule


def _mystery_parts(
    parts: list[Any],
) -> tuple[list[tuple[Token, Token | None]], Token | None, Tree[Any]]:
    """``[params?, return type?, body]`` of a mystery, named or anonymous."""
    params: list[tuple[Token, Token | None]] = []
    returns: Token | None = None
    for part in parts:
        if _is_tree(part, "params"):
            params = [
                (p.children[0], p.children[1] if len(p.children) > 1 else None)
                for p in part.children
            ]
        elif isinstance(part, Token):
            returns = part
    return params, returns, parts[-1]


def _doc_comments(source: str) -> dict[int, str]:
    """Comment text by 0-based line, for lines that hold nothing else."""
    comments: dict[int, str] = {}
    for number, line in enumerate(source.split("\n")):
        text = line.strip()
        if text.startswith(("//", "#")):
            comments[number] = text.lstrip("/#").strip()
    return comments


def _doc_for(comments: dict[int, str], span: Span, body: bool = False) -> str:
    """The comment block above a declaration, or else the one opening its body."""
    rows: list[str] = []
    line = span.line - 1
    while line in comments:
        rows.insert(0, comments[line])
        line -= 1
    line = span.line + 1
    while body and not rows and line in comments:
        while line in comments:
            rows.append(comments[line])
            line += 1
    return "\n".join(rows).strip()


# --- Builtins and traditions ------------------------------------------------------------


def _arity(function: Any) -> list[tuple[str, str | None]] | None:
    try:
        parameters = inspect.signature(function).parameters.values()
    except (TypeError, ValueError):
        return None
    if any(p.default is not p.empty or p.kind is not p.POSITIONAL_OR_KEYWORD for p in parameters):
        return None
    return [(p.name, None) for p in parameters]


@lru_cache(maxsize=1)
def builtin_symbols() -> dict[str, Symbol]:
    """The names every program starts with, read from the runtime's own registration."""
    scope = ScopeManager()
    StdLib(".").register_into(scope)
    symbols: dict[str, Symbol] = {}
    for name, value in scope.globals.items():
        known = BUILTINS.get(name)
        symbols[name] = Symbol(
            name,
            "builtin",
            params=_arity(value) if callable(value) and value is not str else None,
            declared=None if callable(value) else TypeCanon.get_type_of_value(value),
            returns=known.returns if known else None,
            doc=known.meaning if known else "",
        )
    return symbols


@lru_cache(maxsize=64)
def _parse(source: str) -> Tree[Any] | LogosError:
    try:
        return parse_source(source)
    except LogosError as error:
        return error


def read_from_disk(path: str) -> str:
    with open(path, encoding="utf-8") as handle:
        return handle.read()


@dataclass
class _Tradition:
    """What an import brings in; ``known`` is False when that cannot be determined."""

    path: str
    exports: dict[str, Symbol] = field(default_factory=dict)
    icons: dict[str, Symbol] = field(default_factory=dict)
    known: bool = True
    error: LogosError | None = None


def _load_tradition(path: str, read: ReadFile, loading: frozenset[str]) -> _Tradition:
    real = os.path.normcase(os.path.realpath(path))
    if real in loading:  # a cycle: its exports depend on which file runs first
        return _Tradition(path, known=False)
    try:
        source = read(path)
    except (OSError, UnicodeDecodeError):
        return _Tradition(path, known=False)
    tree = _parse(source)
    if isinstance(tree, LogosError):
        return _Tradition(path, known=False, error=tree)
    walker = _Walker(source, path, read, loading | {real}, exports_only=True)
    analysis = walker.run(tree)
    top = analysis.scopes[1]
    exports = {name: symbols[-1] for name, symbols in top.symbols.items()}
    return _Tradition(path, exports, analysis.icons, known=not top.open_world)


# --- The walk ---------------------------------------------------------------------------


class _Walker:
    """One pass over the tree: scopes, references, types and problems.

    Statements are walked in execution order, so a name counts as declared only from its
    ``inscribe`` on. Mystery bodies run later, when called, and are walked last: they see
    every name of the scopes that enclose them.
    """

    def __init__(
        self,
        source: str,
        path: str | None,
        read: ReadFile,
        loading: frozenset[str] = frozenset(),
        exports_only: bool = False,
    ) -> None:
        end = Span(0, 0, source.count("\n") + 1, 0)
        self.read = read
        self.loading = loading
        self.exports_only = exports_only
        self.comments = _doc_comments(source)
        self.analysis = Analysis(source, path, None)
        builtins = {name: [symbol] for name, symbol in builtin_symbols().items()}
        self.builtins = Scope(None, end, builtins)
        self.scope = Scope(self.builtins, end)
        self.analysis.scopes = [self.builtins, self.scope]
        self.pending: list[tuple[Scope, Callable[[], None]]] = []
        self.unknown: list[tuple[Token, Scope, str, bool]] = []
        self.typed: list[tuple[Token, bool]] = []
        self.amended: set[str] = set()
        self.returns: list[tuple[str, Token | None]] = []
        self.vigils = 0
        self.icons_known = True

    def run(self, tree: Tree[Any]) -> Analysis:
        self.analysis.tree = tree
        for node in tree.iter_subtrees():
            if node.data == "amend":
                target = node.children[0]
                if isinstance(target, Tree) and target.data in ("mut_var", "mut_attr"):
                    self.amended.add(str(target.children[-1]))
            elif node.data == "icon_def":
                self._collect_icon(node)
        self._statements(tree.children)
        while self.pending and not self.exports_only:
            self.scope, body = self.pending.pop(0)
            body()
        if not self.exports_only:
            self._report_unknown()
        self.analysis.problems.sort(key=lambda p: p.span)
        return self.analysis

    # Reporting

    def _problem(
        self, where: Any, message: str, hint: str | None = None, fixes: Iterable[Fix] = ()
    ) -> None:
        span = where if isinstance(where, Span) else _node_span(where)
        severity = "warning" if self.vigils else "error"  # a vigil expects it
        self.analysis.problems.append(Problem(span, message, severity, hint, list(fixes)))

    def _check(self, expected: str | None, actual: str | None, node: Any, what: str) -> None:
        if not expected or not actual:
            return
        if expected not in TypeCanon.KNOWN_DECL and expected not in self.analysis.icons:
            return  # reported once, where the type is named
        if not _accepts(expected, actual):
            hint = None
            if actual.rstrip("~") in TypeCanon.NUMERIC | {"Text"} and expected in (
                TypeCanon.NUMERIC | TypeCanon.TEXT
            ):
                hint = f"convert it: (transfigure value into {expected})"
            self._problem(
                node,
                f"Canon Error: Type mismatch for '{what}': expected {expected}, "
                f"got {display_type(actual)}.",
                hint,
            )

    def _report_unknown(self) -> None:
        icons = self.analysis.icons
        for token, scope, purpose, in_vigil in self.unknown:
            if any(s.open_world for s in scope.chain()):
                continue
            name = str(token)
            self.vigils = int(in_vigil)
            later = next((s.symbols[name][0] for s in scope.chain() if name in s.symbols), None)
            if later is not None and later.span is not None:
                hint: str | None = f"it is declared only later, on line {later.span.line + 1}"
                fixes = []
            else:
                known = [n for s in scope.chain() for n in s.symbols]
                hint = counsel_for_name(name, known)
                fixes = self._name_fixes(token, hint)
            self._problem(token, f"Heresy: Unknown spirit '{name}'{purpose}", hint, fixes)
        for token, in_vigil in self.typed:
            name = str(token)
            if name in TypeCanon.KNOWN_DECL or name in icons or not self.icons_known:
                continue
            self.vigils = int(in_vigil)
            hint = counsel_for_type(name, icons)
            self._problem(
                token, f"Canon Error: Unknown type '{name}'.", hint, self._name_fixes(token, hint)
            )

    @staticmethod
    def _name_fixes(token: Token, hint: str | None) -> list[Fix]:
        if hint and hint.startswith("did you mean '"):
            word = hint.split("'")[1]
            return [Fix(f"Change to '{word}'", _token_span(token), word)]
        book = book_of(str(token)) if hint and "canon book" in hint else None
        if book:
            line = f'tradition "std:{book}";'
            return [Fix(f"Add {line}", Span(0, 0, 0, 0), line + "\n")]
        return []

    # Names

    def _refer(self, token: Token, symbol: Symbol) -> None:
        self.analysis.references.append(Reference(_token_span(token), symbol))

    def _declare(self, token: Token, symbol: Symbol, extent: Any = None) -> Symbol:
        symbol.span = _token_span(token)
        symbol.extent = _node_span(extent) if extent is not None else symbol.span
        symbol.path = self.analysis.path
        earlier = self.scope.symbols.setdefault(symbol.name, [])
        settled = next((s.declared for s in earlier if s.declared), None)
        if settled and symbol.declared and settled != symbol.declared:
            self._problem(
                token,
                f"Canon Error: '{symbol.name}' was already declared as {settled}, "
                f"cannot redeclare as {symbol.declared}.",
            )
        if symbol.kind == "variable" and not symbol.declared:
            symbol.declared = settled  # re-inscribing keeps the scope's declared type
        earlier.append(symbol)
        self._refer(token, symbol)
        return symbol

    def _resolve(self, token: Token, purpose: str = "") -> Symbol | None:
        """The symbol a name stands for; None when unknown or declared more than once."""
        symbols = self.scope.lookup(str(token))
        if not symbols:
            self.unknown.append((token, self.scope, purpose, self.vigils > 0))
            return None
        self._refer(token, symbols[-1])
        return symbols[-1] if len(symbols) == 1 else None

    def _type_name(self, token: Token | None) -> str | None:
        if token is None:
            return None
        self.typed.append((token, self.vigils > 0))
        icon = self.analysis.icons.get(str(token))
        if icon is not None:
            self._refer(token, icon)
        return str(token)

    def _push(self, node: Any) -> Scope:
        self.scope = Scope(self.scope, _node_span(node))
        self.analysis.scopes.append(self.scope)
        return self.scope

    def _pop(self) -> None:
        assert self.scope.parent is not None
        self.scope = self.scope.parent

    # Statements

    def _statements(self, nodes: Iterable[Any]) -> None:
        ended: str | None = None
        warned = False
        for node in nodes:
            if ended and not warned:
                warned = True
                self.analysis.problems.append(
                    Problem(
                        _node_span(node),
                        f"Unreachable code after '{ended}'.",
                        "warning",
                        unreachable=True,
                    )
                )
            self._statement(node)
            if isinstance(node, Tree) and node.data in ("offer", "dismiss", "again"):
                ended = ended or str(node.data)

    def _statement(self, node: Any) -> None:
        if not isinstance(node, Tree):
            return
        handler = getattr(self, f"_do_{node.data}", None)
        if handler is not None:
            handler(node)
        elif node.data in ("proclaim", "expr_stmt"):
            self._infer(node.children[0])

    def _do_block(self, node: Any) -> None:
        self._push(node)
        self._statements(node.children)
        self._pop()

    def _do_inscribe(self, node: Any) -> None:
        name, *kind, expr = node.children
        declared = self._type_name(kind[0]) if kind else None
        actual = self._infer(expr)
        symbol = Symbol(
            str(name), "variable", declared=declared, inferred=actual,
            doc=_doc_for(self.comments, _node_span(node)),
        )
        self._declare(name, symbol, node)
        self._check(symbol.declared, actual, expr, str(name))
        if not kind and actual:
            self.analysis.hints.append((_token_span(name), display_type(actual) or ""))

    def _do_amend(self, node: Any) -> None:
        target, expr = node.children
        actual = self._infer(expr)
        if target.data == "mut_var":
            token = target.children[0]
            self._resolve(token, " for amendment")
            declared = next(
                (s.declared for s in self.scope.lookup(str(token)) if s.declared), None
            )
            self._check(declared, actual, expr, str(token))
        elif target.data == "mut_attr":
            member = self._member(target, amending=True)
            if member is not None:
                self._check(member.declared, actual, expr, member.name)
        else:
            container = self._target(target.children[0])
            index = self._infer(target.children[1])
            if container == "Text":
                self._problem(
                    target,
                    "Anathema: Text is immutable; build a new Text instead of amending an index.",
                )
            else:
                self._check_index(container, index, target, "amended")

    def _do_tradition(self, node: Any) -> None:
        literal = node.children[0]
        alias = node.children[1] if len(node.children) > 1 else None
        tradition = self._import(literal)
        known = tradition is not None and tradition.known
        if tradition is not None:
            for name, icon in tradition.icons.items():
                self.analysis.icons.setdefault(name, icon)
        if not known:
            self.icons_known = False
        exports = tradition.exports if tradition is not None else {}
        if alias is not None:
            symbol = Symbol(str(alias), "alias", inferred="Module", members=exports, closed=known)
            self._declare(alias, symbol, node)
            return
        if not known:
            self.scope.open_world = True
        for name, symbol in exports.items():
            self.scope.symbols.setdefault(name, []).append(symbol)

    def _import(self, literal: Token) -> _Tradition | None:
        rel_path = str(literal)[1:-1]
        base = os.path.dirname(self.analysis.path) if self.analysis.path else None
        if base is None and not rel_path.startswith("std:"):
            return None  # an unsaved document has no folder to resolve against
        try:
            path = _resolve_import_path(base or BUNDLED_LIB_DIR, rel_path)
        except LogosError as error:
            self._problem(literal, error.message, _counsel_for_path(rel_path))
            return None
        if not os.path.isfile(path):
            hint = _counsel_for_path(rel_path)
            fixes = []
            if hint and hint.startswith(("did you mean", "for the canon")):
                word = hint.split("'")[1]
                fixes = [Fix(f'Change to "{word}"', _token_span(literal), f'"{word}"')]
            self._problem(literal, f"Schism: Tradition not found: {rel_path}", hint, fixes)
            return None
        tradition = _load_tradition(path, self.read, self.loading)
        if tradition.error is not None:
            where = f" on line {tradition.error.line}" if tradition.error.line else ""
            self._problem(
                literal, f"Schism: '{rel_path}' has an error{where}: {tradition.error.message}"
            )
        self._refer(
            literal,
            Symbol(rel_path, "alias", Span(0, 0, 0, 0), path=path, members=tradition.exports),
        )
        return tradition

    def _do_chant(self, node: Any) -> None:
        self._check("Bool", self._infer(node.children[0]), node.children[0], "chant condition")
        self._statement(node.children[1])

    def _do_discernment(self, node: Any) -> None:
        self._check("Bool", self._infer(node.children[0]), node.children[0], "discern condition")
        for branch in node.children[1:]:
            self._statement(branch)

    def _do_litany(self, node: Any) -> None:
        name, items, body = node.children
        walked = self._infer(items)
        if walked and walked not in ("Procession", "Text", "Diptych"):
            self._problem(
                items,
                "Canon Error: litany walks a Procession, Text or Diptych, "
                f"got {display_type(walked)}.",
            )
        self._push(node)
        inferred = "Text" if walked == "Text" else None
        self._declare(name, Symbol(str(name), "variable", inferred=inferred))
        self._statement(body)
        self._pop()

    def _do_vigil(self, node: Any) -> None:
        guarded, sin, confession = node.children
        self.vigils += 1
        self._statement(guarded)
        self.vigils -= 1
        self._push(confession)
        self._declare(sin, Symbol(str(sin), "variable", inferred="Text"))
        self._statement(confession)
        self._pop()

    def _do_contemplation(self, node: Any) -> None:
        self._infer(node.children[0])
        for case in node.children[1:]:
            pattern, body = case.children
            if not _is_tree(pattern, "wildcard"):
                self._infer(pattern)
            self._statement(body)

    def _do_offer(self, node: Any) -> None:
        actual = self._infer(node.children[0])
        if self.returns:
            name, returns = self.returns[-1]
            if returns is not None:
                self._check(str(returns), actual, node.children[0], f"{name} return")

    def _do_mystery_def(self, node: Any) -> None:
        name = node.children[0]
        if not is_mystery_name(str(name)):
            lowered = "".join(f"_{c.lower()}" if c.isupper() else c for c in str(name)).strip("_")
            self._problem(
                name,
                f"Canon Error: Mystery name '{name}' must be snake_case.",
                fixes=[Fix(f"Rename to '{lowered}'", _token_span(name), lowered)],
            )
        params, returns = self._mystery(str(name), node.children[1:], node)
        self._declare(
            name,
            Symbol(
                str(name),
                "mystery",
                params=params,
                returns=returns,
                doc=_doc_for(self.comments, _node_span(node), body=True),
            ),
            node,
        )

    def _mystery(
        self, name: str, parts: list[Any], node: Any
    ) -> tuple[list[tuple[str, str | None]], str | None]:
        params, returns, body = _mystery_parts(parts)
        for _, kind in params:
            self._type_name(kind)
        self._type_name(returns)
        enclosing, vigils = self.scope, self.vigils

        def walk_body() -> None:
            self.vigils = vigils
            self._push(node)
            for param, kind in params:
                self._declare(
                    param,
                    Symbol(str(param), "parameter", declared=str(kind) if kind else None),
                )
            self.returns.append((name, returns))
            self._statement(body)
            self.returns.pop()

        self.pending.append((enclosing, walk_body))
        return (
            [(str(p), str(k) if k else None) for p, k in params],
            str(returns) if returns else None,
        )

    def _do_apocrypha(self, node: Any) -> None:
        name = node.children[1]
        params: list[tuple[Token, Token | None]] = []
        returns: Token | None = None
        for part in node.children[2:]:
            if _is_tree(part, "params"):
                params = _mystery_parts([part])[0]
            else:
                returns = part
        # FFI types are C types (Int, Float, …) with their own rules; only names matter here.
        symbol = Symbol(
            str(name),
            "mystery",
            params=[(str(p), str(k) if k else None) for p, k in params] or None,
            returns=str(returns) if returns else None,
            doc=f"Bound from the native library {node.children[0]}.",
        )
        here, self.scope = self.scope, self.analysis.scopes[1]  # always binds a global
        self._declare(name, symbol, node)
        self.scope = here

    def _collect_icon(self, node: Any) -> None:
        name = node.children[0]
        icon = Symbol(
            str(name), "icon", _token_span(name), _node_span(node), self.analysis.path,
            doc=_doc_for(self.comments, _node_span(node)),
        )
        for decl in node.children[1:]:
            if _is_tree(decl, "field_decl"):
                label, kind = decl.children
                icon.members[str(label)] = Symbol(
                    str(label), "field", _token_span(label), _node_span(decl),
                    self.analysis.path, declared=str(kind),
                )
        self.analysis.icons[str(name)] = icon

    def _do_icon_def(self, node: Any) -> None:
        name = node.children[0]
        icon = self.analysis.icons[str(name)]
        self._refer(name, icon)
        if str(name) in TypeCanon.KNOWN_DECL:
            self._problem(
                name,
                f"Canon Error: '{name}' is a built-in type and cannot be declared as an icon.",
            )
        elif not is_icon_name(str(name)):
            proper = str(name)[0].upper() + str(name)[1:]
            self._problem(
                name,
                f"Canon Error: Icon name '{name}' must be Capitalized.",
                fixes=[Fix(f"Rename to '{proper}'", _token_span(name), proper)],
            )
        for decl in node.children[1:]:
            if _is_tree(decl, "field_decl"):
                label, kind = decl.children
                if str(label) in icon.members:
                    self._refer(label, icon.members[str(label)])
                self._type_name(kind)

    # Expressions: walks every part exactly once and returns the type, when certain

    def _infer(self, node: Any) -> str | None:
        if not isinstance(node, Tree):
            return None
        rule = str(node.data)
        if rule in OPERATOR_SYMBOLS:
            return self._binary(rule, node)
        handler = getattr(self, f"_of_{rule}", None)
        if handler is not None:
            result: str | None = handler(node)
            return result
        for child in node.children:
            self._infer(child)
        return {
            "string": "Text",
            "intonation": "Text",
            "verily": "Bool",
            "nay": "Bool",
            "procession": "Procession",
            "supplicate": "Text",
        }.get(rule)

    def _binary(self, op: str, node: Any) -> str | None:
        left, right = (self._infer(child) for child in node.children)
        if op in ("eq", "ne"):
            return "Bool"
        if not left or not right:
            return "Bool" if op in ("lt", "gt", "le", "ge") else None
        numbers = TypeCanon.NUMERIC | {_EITHER_NUMBER}
        either = _EITHER_NUMBER in (left, right) and "HolyFloat" not in (left, right)
        if op == "mod" and either and left in numbers and right in numbers:
            return _EITHER_NUMBER
        left, right = left.rstrip("~"), right.rstrip("~")
        result = TypeCanon.resolve_binary_op(op, left, right)
        if result is None:
            self._problem(
                node,
                f"Canon Error: Invalid operation '{OPERATOR_SYMBOLS[op]}' "
                f"between types {left} and {right}.",
                counsel_for_operation(op, left, right),
            )
        elif either and result == "HolyFloat" and op != "div":
            return _EITHER_NUMBER
        return result

    def _of_number(self, node: Any) -> str:
        return "HolyFloat" if "." in str(node.children[0]) else "HolyInt"

    def _of_neg(self, node: Any) -> str | None:
        kind = self._infer(node.children[0])
        if kind and kind.rstrip("~") not in TypeCanon.NUMERIC:
            self._problem(node, f"Canon Error: Unary '-' expects numeric type, got {kind}.")
            return None
        return kind

    def _logic(self, node: Any) -> str:
        operator = str(node.data).removesuffix("_op")
        for operand in node.children:
            kind = self._infer(operand)
            if kind and kind != "Bool":
                self._problem(
                    operand,
                    f"Canon Error: '{operator}' expects Bool operands, got {display_type(kind)}.",
                )
        return "Bool"

    _of_and_op = _of_or_op = _of_not_op = _logic

    def _of_var(self, node: Any) -> str | None:
        token = node.children[0]
        symbol = self._resolve(token)
        if symbol is None:
            return None
        if symbol.kind in ("variable", "parameter") or symbol.declared:
            return _held_type(symbol.declared)
        if str(token) in self.amended:
            return None
        return "Module" if symbol.kind == "alias" else "Mystery"

    def _of_transfigure(self, node: Any) -> str | None:
        self._infer(node.children[0])
        target = node.children[1]
        castable = TypeCanon.NUMERIC | TypeCanon.TEXT | TypeCanon.BOOL
        if str(target) not in castable:
            near = counsel_for_type(str(target), ())
            hint = near if near and near.startswith("did") else "HolyInt, HolyFloat, Text or Bool"
            self._problem(
                target,
                f"Canon Error: Unknown transfigure target type '{target}'.",
                hint,
                self._name_fixes(target, hint),
            )
            return None
        return display_type(_held_type(str(target)))

    def _of_diptych(self, node: Any) -> str:
        for pair in node.children:
            key = self._infer(pair.children[0])
            if key and key not in ("Text", "HolyInt", _EITHER_NUMBER):
                self._problem(
                    pair.children[0],
                    f"Canon Error: Diptych keys are Text or HolyInt, got {display_type(key)}.",
                )
            self._infer(pair.children[1])
        return "Diptych"

    def _of_mystery_expr(self, node: Any) -> str:
        self._mystery("anonymous", node.children, node)
        return "Mystery"

    def _of_write_icon(self, node: Any) -> str | None:
        name = node.children[0]
        icon = self.analysis.icons.get(str(name))
        assigns = node.children[1].children if len(node.children) > 1 else []
        given: dict[str, tuple[Token, Any, str | None]] = {}
        for assign in assigns:
            label, expr = assign.children
            given[str(label)] = (label, expr, self._infer(expr))
        if icon is None:
            if str(name) in TypeCanon.KNOWN_DECL:
                self._problem(
                    name,
                    f"Canon Error: '{name}' is a built-in type, not an icon; "
                    "it cannot be written.",
                )
            else:
                self.typed.append((name, self.vigils > 0))
            return None
        self._refer(name, icon)
        for field_name, (label, expr, actual) in given.items():
            member = icon.members.get(field_name)
            if member is None:
                near = closest(field_name, icon.members)
                self._problem(
                    label,
                    f"Canon Error: Undeclared field '{field_name}' in write {name}.",
                    f"did you mean '{near}'?" if near else f"declared as: {icon.signature}",
                    [Fix(f"Change to '{near}'", _token_span(label), near)] if near else (),
                )
                continue
            self._refer(label, member)
            self._check(member.declared, actual, expr, f"{name}.{field_name}")
        missing = [m for m in icon.members if m not in given]
        if missing:
            self._problem(
                name,
                f"Canon Error: Missing field '{missing[0]}' when constructing icon '{name}'.",
                f"declared as: {icon.signature}",
            )
        return str(name)

    # Calls and members

    def _arguments(self, node: Any, index: int) -> list[tuple[Any, str | None]]:
        args = node.children[index].children if len(node.children) > index else []
        return [(arg, self._infer(arg)) for arg in args]

    def _check_call(
        self, symbol: Symbol, token: Token, arguments: list[tuple[Any, str | None]]
    ) -> str | None:
        """Check arguments against a known signature; returns the result's type."""
        if str(token) in self.amended:
            return None
        if symbol.params is None:
            held = _held_type(symbol.declared)
            if held and symbol.kind != "mystery":
                self._problem(token, f"Anathema: '{token}' is not callable.", f"it is a {held}")
            return _held_type(symbol.returns)
        if len(arguments) != len(symbol.params):
            self._problem(
                token,
                f"Invocation Error: {token} expects {len(symbol.params)} args, "
                f"got {len(arguments)}.",
                f"call it as: {symbol.signature.removeprefix('mystery ')}",
            )
        else:
            for (arg, actual), (param, expected) in zip(arguments, symbol.params):
                self._check(expected, actual, arg, f"{token} param '{param}'")
        return _held_type(symbol.returns)

    def _of_call(self, node: Any) -> str | None:
        token = node.children[0]
        arguments = self._arguments(node, 1)
        symbol = self._resolve(token)
        return self._check_call(symbol, token, arguments) if symbol is not None else None

    def _of_method_call(self, node: Any) -> str | None:
        member = self._member(node, calling=True)
        arguments = self._arguments(node, 2)
        if member is None or member.kind == "field":
            return None
        return self._check_call(member, node.children[1], arguments)

    def _of_call_value(self, node: Any) -> str | None:
        kind = self._infer(node.children[0])
        self._arguments(node, 1)
        if kind and kind != "Mystery":
            self._problem(node, f"Anathema: a {display_type(kind)} value is not callable.")
        return None

    def _of_get_attr(self, node: Any) -> str | None:
        member = self._member(node)
        if member is None or str(node.children[1]) in self.amended and not member.declared:
            return None
        if member.kind == "mystery":
            return "Mystery"
        return _held_type(member.declared)

    def _target(self, node: Any) -> str | None:
        """Type of a mutation target's container (``mut_*`` mirrors the read rules)."""
        if _is_tree(node, "mut_var"):
            return self._of_var(node)
        if _is_tree(node, "mut_attr"):
            return self._of_get_attr(node)
        if _is_tree(node, "mut_item"):
            container = self._target(node.children[0])
            self._check_index(container, self._infer(node.children[1]), node, "indexed")
            return "Text" if container == "Text" else None
        return self._infer(node)

    def _member(
        self, node: Any, amending: bool = False, calling: bool = False
    ) -> Symbol | None:
        """Resolve ``receiver.name``, reporting a member that cannot exist."""
        receiver, token = node.children[0], node.children[1]
        name = str(token)
        kind = self._target(receiver)
        owner: Symbol | None = None
        if kind == "Module" and _is_tree(receiver, "var") or _is_tree(receiver, "mut_var"):
            symbols = self.scope.lookup(str(receiver.children[0]))
            if len(symbols) == 1 and symbols[0].kind == "alias":
                owner = symbols[0]
        if owner is None and kind:
            owner = self.analysis.icons.get(kind)
        if owner is not None:
            member = owner.members.get(name)
            if member is not None:
                self._refer(token, member)
            elif owner.closed:
                near = closest(name, owner.members)
                noun = "Tradition" if owner.kind == "alias" else "Icon"
                self._problem(
                    token,
                    f"Canon Error: {noun} '{owner.name}' has no attribute '{name}'.",
                    f"did you mean '{near}'?" if near else None,
                    [Fix(f"Change to '{near}'", _token_span(token), near)] if near else (),
                )
            return member
        if kind == "Diptych":
            verb = "set" if amending else "read"
            self._problem(
                token, f"Anathema: Diptych entries are {verb} with [\"{name}\"], not .{name}."
            )
        elif kind and (kind in TypeCanon.KNOWN_DECL or kind == _EITHER_NUMBER):
            if kind != "Module":
                what = "callable member" if calling else "attribute"
                self._problem(token, f"Anathema: {display_type(kind)} has no {what} '{name}'.")
        return None

    def _of_get_item(self, node: Any) -> str | None:
        container = self._infer(node.children[0])
        self._check_index(container, self._infer(node.children[1]), node, "indexed")
        return "Text" if container == "Text" else None

    def _check_index(
        self, container: str | None, index: str | None, node: Any, verb: str
    ) -> None:
        if not container:
            return
        if container in ("Text", "Procession"):
            if index and index not in ("HolyInt", _EITHER_NUMBER):
                self._problem(
                    node.children[1],
                    f"Canon Error: {container} index must be HolyInt, got {display_type(index)}.",
                )
        elif container != "Diptych":
            self._problem(
                node,
                f"Anathema: {display_type(container)} cannot be {verb} with []; "
                "only a Procession, Text or Diptych can.",
            )


# --- Entry points -----------------------------------------------------------------------


def _syntax_problem(source: str, error: LogosError) -> Problem:
    rows = source.split("\n")
    if error.line is None:
        line, column = len(rows) - 1, len(rows[-1])
    else:
        line, column = error.line - 1, (error.column or 1) - 1
    found = next(
        (t for t in lexemes(source) if (t.line - 1, t.column - 1) == (line, column)), None
    )
    end = column + (len(found.text) if found else 1)
    fixes = []
    if isinstance(error, LogosSyntaxError) and error.fix is not None:
        fix = error.fix
        start = fix.column - 1
        where = Span(fix.line - 1, start, fix.line - 1, start + fix.length)
        fixes = [Fix(fix.title, where, fix.text)]
    return Problem(Span(line, column, line, end), error.message, hint=error.hint, fixes=fixes)


def analyze(source: str, path: str | None = None, read: ReadFile = read_from_disk) -> Analysis:
    """Analyse one document. ``read`` supplies imported files (the editor's open copies)."""
    source = source.replace("\r\n", "\n")
    tree = _parse(source)
    if isinstance(tree, LogosError):
        analysis = Analysis(source, path, None, [_syntax_problem(source, tree)])
        everything = Span(0, 0, source.count("\n") + 1, 0)
        builtins = {name: [symbol] for name, symbol in builtin_symbols().items()}
        analysis.scopes = [Scope(None, everything, builtins)]
        return analysis
    loading = frozenset({os.path.normcase(os.path.realpath(path))}) if path else frozenset()
    return _Walker(source, path, read, loading).run(tree)


@lru_cache(maxsize=1)
def _token_parser() -> Any:
    return create_parser()


def _parsed_tokens(source: str) -> list[Token]:
    """Tokens as the parser itself reads them, up to the first error.

    The lexer is contextual: `chant` is a keyword at the start of a statement and an
    ordinary name in `Canon.chant(…)`, which no list of reserved words can tell apart.
    """
    tokens: list[Token] = []
    try:
        for token in _token_parser().parse_interactive(source).iter_parse():
            tokens.append(token)
    except Exception:  # the rest is coloured without the parser
        pass
    return tokens


_WORD_KINDS = {"mystery": "function", "builtin": "function", "icon": "type", "alias": "namespace",
               "parameter": "parameter", "field": "property", "variable": "variable"}


def _with_holes_opened(
    tokens: Iterable[Lexeme], references: list[Reference]
) -> Iterable[Lexeme]:
    """Split each intoned Text around the names in its ``{…}`` holes."""
    inside: dict[int, list[Span]] = {}
    for reference in references:
        inside.setdefault(reference.span.line, []).append(reference.span)
    for token in tokens:
        if token.kind != "string":
            yield token
            continue
        at, end = token.column - 1, token.column - 1 + len(token.text)
        # A `tradition` path is referred to as a whole, quotes included, so it stays whole.
        names = sorted(s for s in inside.get(token.line - 1, ()) if at < s.start and s.end < end)
        for name in names:
            before = token.text[at - token.column + 1 : name.start - token.column + 1]
            word = token.text[name.start - token.column + 1 : name.end - token.column + 1]
            yield Lexeme("string", before, token.line, at + 1)
            yield Lexeme("name", word, token.line, name.start + 1)
            at = name.end
        yield Lexeme("string", token.text[at - token.column + 1 :], token.line, at + 1)


def semantic_tokens(analysis: Analysis) -> list[SemanticToken]:
    source = analysis.source
    symbols = {(r.span.line, r.span.start): r.symbol for r in analysis.references}
    parsed = {
        ((t.line or 1) - 1, (t.column or 1) - 1): t.type for t in _parsed_tokens(source)
    }
    result: list[SemanticToken] = []
    for token in _with_holes_opened(lexemes(source), analysis.references):
        line, start = token.line - 1, token.column - 1
        kind: str | None = token.kind if token.kind != "op" else None
        modifiers: tuple[str, ...] = ()
        if token.kind == "name":
            symbol = symbols.get((line, start))
            terminal = parsed.get((line, start))
            if symbol is not None:
                kind = _WORD_KINDS[symbol.kind]
                if symbol.params is not None:
                    kind = "function"
                if symbol.span and (symbol.span.line, symbol.span.start) == (line, start):
                    modifiers = ("declaration",) if symbol.path == analysis.path else ()
                if symbol.kind == "builtin":
                    modifiers = ("defaultLibrary",)
            elif terminal != "NAME" and token.text in KEYWORDS:
                kind = "keyword"
            elif token.text in TypeCanon.KNOWN_DECL:
                kind = "type"
            else:
                kind = None
        if kind is not None:
            span = Span(line, start, line, start + len(token.text))
            result.append(SemanticToken(span, kind, modifiers))
    return result


@dataclass
class Completion:
    label: str
    kind: str  # a Symbol kind, or keyword, type, file
    detail: str = ""
    doc: str = ""


def _symbol_completion(symbol: Symbol) -> Completion:
    return Completion(symbol.name, symbol.kind, symbol.signature, symbol.doc)


def completions(
    analysis: Analysis, row: str, line: int, column: int
) -> list[Completion]:
    """Completions at a position; ``row`` is the text of that line as it is *now*, since
    ``analysis`` may describe the last version of the document that could be parsed."""
    before = row[:column]
    intoning = re.search(r'\bintone\s*"(?:[^"\\]|\\.)*$', before)
    if intoning:
        hole = re.search(r"(?<!\{)(?:\{\{)*\{([^{}]*)$", intoning.group())
        if hole is None:
            return []
        before = hole.group(1)  # an ordinary expression, whatever text surrounds it
    tokens = list(lexemes(before))
    if tokens and tokens[-1].kind == "comment":
        return []
    opening = before.rfind('"')
    if before.count('"') % 2 and before[:opening].strip() == "tradition":
        return _tradition_completions(analysis.path)
    if before.count('"') % 2:
        return []
    if tokens and tokens[-1].kind == "name" and before.endswith(tokens[-1].text):
        tokens.pop()  # the word being typed says nothing about its context
    previous = tokens[-1].text if tokens else ""
    if previous == "." and len(tokens) > 1:
        return _member_completions(analysis, tokens[-2].text, line, column)
    icons = [_symbol_completion(icon) for icon in analysis.icons.values()]
    if previous == "write":
        return icons
    typed = previous == ":" and len(tokens) > 1 and tokens[-2].kind == "name"
    if typed or previous in ("->", "into"):
        types = [Completion(name, "type", doc=word.meaning) for name, word in TYPES.items()]
        return types if previous == "into" else types + icons
    names = [
        _symbol_completion(symbol)
        for name, symbol in analysis.visible(line, column).items()
        if not name.startswith("__")
    ]
    words = [Completion(w, "keyword", word.usage, word.meaning) for w, word in KEYWORDS.items()]
    return names + words


def _member_completions(
    analysis: Analysis, receiver: str, line: int, column: int
) -> list[Completion]:
    symbol = analysis.visible(line, column).get(receiver)
    if symbol is None:
        return []
    if symbol.kind != "alias":
        kind = symbol.declared or symbol.inferred or ""
        symbol = analysis.icons.get(kind)
    return [_symbol_completion(m) for m in symbol.members.values()] if symbol else []


def _tradition_completions(path: str | None) -> list[Completion]:
    books = [
        Completion(f"std:{book}", "file", "canon book", ", ".join(names))
        for book, names in canon_books().items()
    ]
    folder = os.path.dirname(path) if path else ""
    if not os.path.isdir(folder):
        return books
    own = os.path.basename(path or "")
    files = [f for f in sorted(os.listdir(folder)) if f.endswith(".lg") and f != own]
    return books + [Completion(name, "file", "tradition") for name in files]


def hover(analysis: Analysis, line: int, column: int) -> tuple[Span, str] | None:
    """Markdown for the word at a position."""
    reference = analysis.reference_at(line, column)
    if reference is not None:
        symbol = reference.symbol
        lines = [f"```logos\n{symbol.signature}\n```"]
        if symbol.kind == "alias" and symbol.members:
            lines.append("Exports: " + ", ".join(f"`{name}`" for name in symbol.members))
        if symbol.doc:
            lines.append(symbol.doc)
        return reference.span, "\n\n".join(lines)
    for token in lexemes(analysis.source):
        span = Span(token.line - 1, token.column - 1, token.line - 1,
                    token.column - 1 + len(token.text))
        if token.kind == "name" and span.contains(line, column):
            word = KEYWORDS.get(token.text) or TYPES.get(token.text)
            if word is not None:
                return span, f"```logos\n{word.usage}\n```\n\n{word.meaning}\n\n*{word.origin}*"
    return None


def call_at(source: str, line: int, column: int) -> tuple[str, str | None, int] | None:
    """The call being written at a position: name, receiver, and the argument's index."""
    tokens = [
        t for t in lexemes(source) if (t.line - 1, t.column - 1) < (line, column)
        and t.kind != "comment"
    ]
    depth = 0
    argument = 0
    for i in range(len(tokens) - 1, 0, -1):
        text = tokens[i].text
        if tokens[i].kind != "op":
            continue
        if text in ")]}":
            depth += 1
        elif text in "([{" and depth:
            depth -= 1
        elif text == "(":
            if tokens[i - 1].kind != "name":
                return None
            dotted = i > 2 and tokens[i - 2].text == "."
            return tokens[i - 1].text, tokens[i - 3].text if dotted else None, argument
        elif text in "[{;":
            return None
        elif text == "," and not depth:
            argument += 1
    return None
