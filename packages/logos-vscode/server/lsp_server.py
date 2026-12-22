from __future__ import annotations

import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any


def _fatal(msg: str) -> None:
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


try:
    try:
        from pygls.lsp.server import LanguageServer
    except Exception:
        from pygls.server import LanguageServer  # type: ignore[attr-defined,no-redef]
    from lsprotocol.types import (
        TEXT_DOCUMENT_DID_CHANGE,
        TEXT_DOCUMENT_DID_OPEN,
        Diagnostic,
        DiagnosticSeverity,
        DidChangeTextDocumentParams,
        DidOpenTextDocumentParams,
        Position,
        PublishDiagnosticsParams,
        Range,
    )
except Exception as e:
    _fatal(f"LOGOS Iconostasis: Failed to import LSP dependencies: {e}")
    raise

try:
    from lark import Lark, Tree
    from lark.lexer import Token
except Exception as e:
    _fatal(f"LOGOS Iconostasis: Missing Lark: {e}")
    raise


SERVER = LanguageServer("logos-server", "v0.2")

# --- PATH SETUP ---
# Prefer an installed logos_lang (uv sync / pip install); when running straight from a
# source checkout, fall back to the repository's src/ directory.
SERVER_DIR = Path(__file__).resolve().parent
SRC_DIR = SERVER_DIR.parents[2] / "src"
try:
    import logos_lang  # noqa: F401
except ImportError:
    if SRC_DIR.is_dir() and str(SRC_DIR) not in sys.path:
        sys.path.append(str(SRC_DIR))

try:
    from logos_lang import LOGOS_GRAMMAR, LogosSyntaxError, TypeCanon, parse_source
except ImportError:
    _fatal(
        "LOGOS Iconostasis: Could not import 'logos_lang'. "
        "Install the project (uv sync) or run from a source checkout."
    )
    raise

# --- PARSER CACHING ---
_PARSER: Lark | None = None


def get_parser() -> Lark:
    """Lazily construct and cache the Logos grammar parser using the canonical definition."""
    global _PARSER
    if _PARSER is None:
        # Use the grammar string from the package, not a separate file
        _PARSER = Lark(LOGOS_GRAMMAR, parser="lalr", propagate_positions=True)
    return _PARSER


class _ParserProxy:
    def parse(self, *args: Any, **kwargs: Any) -> Tree[Token]:
        return get_parser().parse(*args, **kwargs)


PARSER = _ParserProxy()

# --- DIAGNOSTICS LOGIC ---

FuncSigs = dict[str, tuple[list[tuple[str, str | None]], str | None]]
VarLookup = Callable[[str], str | None]


def _make_diag(line0: int, col0: int, msg: str) -> Diagnostic:
    start = Position(line=max(line0, 0), character=max(col0, 0))
    end = Position(line=max(line0, 0), character=max(col0, 0) + 10)
    return Diagnostic(
        range=Range(start=start, end=end),
        message=f"Heresy: {msg}",
        severity=DiagnosticSeverity.Error,
        source="LOGOS Diakrisis",
    )


def _publish_diags(ls: LanguageServer, uri: str, diagnostics: list[Diagnostic]) -> None:
    publish_direct = getattr(ls, "publish_diagnostics", None)
    if callable(publish_direct):
        publish_direct(uri, diagnostics)
        return

    publish_text_document = getattr(ls, "text_document_publish_diagnostics", None)
    if callable(publish_text_document):
        publish_text_document(PublishDiagnosticsParams(uri=uri, diagnostics=diagnostics))
        return

    protocol = getattr(ls, "protocol", None)
    if protocol is None:
        return

    notifier = getattr(protocol, "notify", None) or getattr(protocol, "send_notification", None)
    if not callable(notifier):
        return

    params = PublishDiagnosticsParams(uri=uri, diagnostics=diagnostics)
    try:
        notifier("textDocument/publishDiagnostics", params)
    except Exception:
        notifier(
            "textDocument/publishDiagnostics",
            {
                "uri": uri,
                "diagnostics": diagnostics,
            },
        )


def _infer_literal_type(expr: object) -> str | None:
    if isinstance(expr, Tree):
        rule = expr.data
        if rule == "number":
            s = str(expr.children[0])
            return "HolyFloat" if "." in s else "HolyInt"
        if rule in ("string", "intonation"):
            return "Text"
        if rule in ("verily", "nay"):
            return "Bool"
        if rule == "procession":
            return "Procession"
        if rule == "diptych":
            return "Diptych"
    return None


def _diag_from_node(node: Tree[Any], msg: str, severity: DiagnosticSeverity) -> Diagnostic:
    meta = getattr(node, "meta", None)
    line0 = (getattr(meta, "line", 1) - 1) if meta else 0
    col0 = (getattr(meta, "column", 1) - 1) if meta else 0
    d = _make_diag(line0, col0, msg)
    d.severity = severity
    return d


def _collect_var_types(tree: Tree[Any]) -> dict[str, str]:
    """Types of *global* declarations only: top-level typed ``inscribe`` statements.

    Declarations inside mysteries and blocks are locals; flattening them into this map
    leaked a function's local types into the global scope (and into other functions).
    """
    types: dict[str, str] = {}
    for node in tree.children:
        if isinstance(node, Tree) and node.data == "inscribe" and len(node.children) == 3:
            types[str(node.children[0])] = str(node.children[1])
    return types


def _collect_function_sigs(tree: Tree[Any]) -> FuncSigs:
    sigs: FuncSigs = {}

    def walk(node: object) -> None:
        if not isinstance(node, Tree):
            return
        if node.data == "mystery_def":
            name = str(node.children[0])
            idx = 1
            params: list[tuple[str, str | None]] = []
            params_node = node.children[idx] if idx < len(node.children) else None
            if isinstance(params_node, Tree) and params_node.data == "params":
                for p in params_node.children:
                    if isinstance(p, Tree) and p.data == "param":
                        p_name = str(p.children[0])
                        p_type = str(p.children[1]) if len(p.children) >= 2 else None
                        params.append((p_name, p_type))
                idx += 1
            ret_type = None
            ret_node = node.children[idx] if idx < len(node.children) else None
            if isinstance(ret_node, Token) and ret_node.type == "NAME":
                ret_type = str(ret_node)
            sigs[name] = (params, ret_type)
        for c in node.children:
            walk(c)

    walk(tree)
    return sigs


def _infer_expr_type(
    expr: object,
    lookup_var_type: VarLookup,
    func_sigs: FuncSigs,
    diags: list[Diagnostic],
) -> str | None:
    literal = _infer_literal_type(expr)
    if literal:
        return literal
    if not isinstance(expr, Tree):
        return None
    rule = expr.data

    if rule == "var":
        return lookup_var_type(str(expr.children[0]))
    if rule == "transfigure" and len(expr.children) >= 2:
        return str(expr.children[1])

    if rule in ("add", "sub", "mul", "div", "eq", "ne", "lt", "gt", "le", "ge"):
        left_type = _infer_expr_type(expr.children[0], lookup_var_type, func_sigs, diags)
        right_type = _infer_expr_type(expr.children[1], lookup_var_type, func_sigs, diags)
        if not left_type or not right_type:
            return None
        res = TypeCanon.resolve_binary_op(rule, left_type, right_type)
        if not res:
            diags.append(
                _diag_from_node(
                    expr,
                    f"Type mismatch: cannot {rule} {left_type} and {right_type}.",
                    DiagnosticSeverity.Error,
                )
            )
            return None
        return res

    if rule == "neg":
        t = _infer_expr_type(expr.children[0], lookup_var_type, func_sigs, diags)
        if t and t not in TypeCanon.NUMERIC:
            diags.append(
                _diag_from_node(
                    expr,
                    f"Type mismatch: - expects numeric, got {t}.",
                    DiagnosticSeverity.Error,
                )
            )
        return t

    if rule in ("and_op", "or_op", "not_op"):
        operator = rule.removesuffix("_op")
        for operand in expr.children:
            t = _infer_expr_type(operand, lookup_var_type, func_sigs, diags)
            if t and t not in TypeCanon.BOOL:
                diags.append(
                    _diag_from_node(
                        expr,
                        f"Type mismatch: '{operator}' expects Bool, got {t}.",
                        DiagnosticSeverity.Error,
                    )
                )
        return "Bool"

    if rule == "call":
        fname = str(expr.children[0])
        args = (
            list(expr.children[1].children)
            if len(expr.children) > 1 and isinstance(expr.children[1], Tree)
            else []
        )
        sig = func_sigs.get(fname)
        if not sig:
            return None
        params, ret = sig
        for i, arg in enumerate(args):
            if i >= len(params):
                break
            expected = params[i][1]
            if not expected:
                continue
            actual = _infer_expr_type(arg, lookup_var_type, func_sigs, diags)
            if actual and not TypeCanon.are_compatible(expected, actual):
                diags.append(
                    _diag_from_node(
                        expr,
                        f"Type mismatch: call '{fname}' arg {i + 1} expects {expected} got {actual}.",
                        DiagnosticSeverity.Error,
                    )
                )
        return ret
    return None


def _typecheck(tree: Tree[Any]) -> list[Diagnostic]:
    diags: list[Diagnostic] = []
    mod_types = _collect_var_types(tree)
    sigs = _collect_function_sigs(tree)
    # A ``None`` entry is a local whose type is unknown (e.g. a litany variable).
    scope_stack: list[dict[str, str | None]] = []

    def lookup(name: str) -> str | None:
        for s in reversed(scope_stack):
            if name in s:
                return s[name]
        return mod_types.get(name)

    def walk(node: object) -> None:
        if not isinstance(node, Tree):
            return

        if node.data == "block":
            dead: str | bool = False
            for stmt in node.children:
                if dead and isinstance(stmt, Tree):
                    diags.append(
                        _diag_from_node(
                            stmt,
                            f"Unreachable code after {dead}.",
                            DiagnosticSeverity.Warning,
                        )
                    )
                if isinstance(stmt, Tree) and stmt.data in ("offer", "dismiss", "again"):
                    dead = dead or str(stmt.data)
                walk(stmt)
            return

        if node.data == "mystery_def":
            local_types: dict[str, str | None] = {}
            # (Simplistic param extraction for scope seeding)
            params_node = node.children[1] if len(node.children) > 1 else None
            if isinstance(params_node, Tree) and params_node.data == "params":
                for p in params_node.children:
                    if isinstance(p, Tree) and len(p.children) >= 2:
                        local_types[str(p.children[0])] = str(p.children[1])
            scope_stack.append(local_types)
            for c in node.children:
                walk(c)
            scope_stack.pop()
            return

        if node.data == "litany":
            # The loop variable is untyped and shadows any outer declaration.
            walk(node.children[1])
            scope_stack.append({str(node.children[0]): None})
            walk(node.children[2])
            scope_stack.pop()
            return

        if node.data == "inscribe" and len(node.children) == 3:
            var, decl, expr = (
                str(node.children[0]),
                str(node.children[1]),
                node.children[2],
            )
            if scope_stack:
                scope_stack[-1][var] = decl
            actual = _infer_expr_type(expr, lookup, sigs, diags)
            if actual and not TypeCanon.are_compatible(decl, actual):
                diags.append(
                    _diag_from_node(
                        node,
                        f"Type mismatch: declared {decl} but assigned {actual}.",
                        DiagnosticSeverity.Error,
                    )
                )

        if node.data == "amend":
            target, val_node = node.children[0], node.children[1]
            actual = _infer_expr_type(val_node, lookup, sigs, diags)
            if actual and isinstance(target, Tree) and target.data == "mut_var":
                vname = str(target.children[0])
                declared = lookup(vname)
                if declared and not TypeCanon.are_compatible(declared, actual):
                    diags.append(
                        _diag_from_node(
                            node,
                            f"Type mismatch: '{vname}' is {declared} but amended with {actual}.",
                            DiagnosticSeverity.Error,
                        )
                    )

        # Check standalone expressions
        if node.data in (
            "call",
            "add",
            "sub",
            "mul",
            "div",
            "lt",
            "gt",
            "le",
            "ge",
            "neg",
        ):
            _infer_expr_type(node, lookup, sigs, diags)

        for c in node.children:
            walk(c)

    walk(tree)
    # A nested expression is checked both as part of its parent and on its own; report
    # each problem once.
    unique: list[Diagnostic] = []
    seen: set[tuple[int, int, int, int, str]] = set()
    for d in diags:
        key = (
            d.range.start.line,
            d.range.start.character,
            d.range.end.line,
            d.range.end.character,
            d.message,
        )
        if key not in seen:
            seen.add(key)
            unique.append(d)
    return unique


def validate(ls: LanguageServer, uri: str) -> None:
    workspace = ls.workspace
    doc = None

    get_document = getattr(workspace, "get_document", None)
    if callable(get_document):
        doc = get_document(uri)

    if doc is None:
        get_text_document = getattr(workspace, "get_text_document", None)
        if callable(get_text_document):
            doc = get_text_document(uri)

    if doc is None:
        text_documents = getattr(workspace, "text_documents", None)
        if isinstance(text_documents, dict):
            doc = text_documents.get(uri)

    if doc is None:
        _publish_diags(ls, uri, [_make_diag(0, 0, f"No text document found for {uri}")])
        return

    source = getattr(doc, "source", None)
    if source is None:
        source = getattr(doc, "text", "")

    try:
        tree = parse_source(str(source))
        diags = _typecheck(tree)
    except LogosSyntaxError as e:
        line = (e.line or 1) - 1
        col = (e.column or 1) - 1
        diags = [_make_diag(line, col, e.message)]
    except Exception as e:
        # LogosError carries line/column attributes that may be None.
        line = max((getattr(e, "line", None) or 1) - 1, 0)
        col = max((getattr(e, "column", None) or 1) - 1, 0)
        diags = [_make_diag(line, col, str(e).split("\n")[0])]
    _publish_diags(ls, uri, diags)


@SERVER.feature(TEXT_DOCUMENT_DID_OPEN)
def did_open(ls: LanguageServer, params: DidOpenTextDocumentParams) -> None:
    validate(ls, params.text_document.uri)


@SERVER.feature(TEXT_DOCUMENT_DID_CHANGE)
def did_change(ls: LanguageServer, params: DidChangeTextDocumentParams) -> None:
    validate(ls, params.text_document.uri)


if __name__ == "__main__":
    SERVER.start_io()
