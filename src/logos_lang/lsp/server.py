"""Protocol wiring for the Logos language server; the thinking is in ``analysis.py``."""

from __future__ import annotations

import asyncio
import os
from dataclasses import dataclass

from lsprotocol import types as lsp
from pygls import uris
from pygls.lsp.server import LanguageServer
from pygls.workspace import ServerTextPosition, ServerTextRange, TextDocument

from . import analysis as an

SOURCE = "Logos"
# How long typing must pause before a document is examined again.
_PAUSE_SECONDS = 0.15

_TOKEN_TYPES = [
    "keyword", "type", "function", "variable", "parameter", "property", "namespace",
    "comment", "string", "number",
]
_TOKEN_MODIFIERS = ["declaration", "defaultLibrary"]

_COMPLETION_KINDS = {
    "keyword": lsp.CompletionItemKind.Keyword,
    "type": lsp.CompletionItemKind.Class,
    "file": lsp.CompletionItemKind.File,
    "variable": lsp.CompletionItemKind.Variable,
    "parameter": lsp.CompletionItemKind.Variable,
    "mystery": lsp.CompletionItemKind.Function,
    "builtin": lsp.CompletionItemKind.Function,
    "icon": lsp.CompletionItemKind.Struct,
    "field": lsp.CompletionItemKind.Field,
    "alias": lsp.CompletionItemKind.Module,
}
_OUTLINE_KINDS = {
    "variable": lsp.SymbolKind.Variable,
    "mystery": lsp.SymbolKind.Function,
    "icon": lsp.SymbolKind.Struct,
    "field": lsp.SymbolKind.Field,
    "alias": lsp.SymbolKind.Module,
}


@dataclass
class _Examined:
    version: int | None
    latest: an.Analysis
    # The last version that could be parsed: names to offer while a line is half written.
    parsed: an.Analysis


class LogosServer(LanguageServer):
    def __init__(self) -> None:
        super().__init__("logos-server", "1.0")
        self._examined: dict[str, _Examined] = {}

    def read(self, path: str) -> str:
        """An imported file: the editor's open copy if there is one."""
        wanted = os.path.normcase(os.path.realpath(path))
        for uri, document in self.workspace.text_documents.items():
            open_path = uris.to_fs_path(uri)
            if open_path and os.path.normcase(os.path.realpath(open_path)) == wanted:
                return str(document.source)
        return an.read_from_disk(path)

    def examine(self, uri: str, again: bool = False) -> _Examined:
        document = self.workspace.get_text_document(uri)
        held = self._examined.get(uri)
        if held is not None and held.version == document.version and not again:
            return held
        path = uris.to_fs_path(uri) if uri.startswith("file:") else None
        latest = an.analyze(document.source, path, self.read)
        parsed = latest if latest.tree is not None or held is None else held.parsed
        held = _Examined(document.version, latest, parsed)
        self._examined[uri] = held
        return held

    def publish(self, uri: str, again: bool = False) -> None:
        document = self.workspace.get_text_document(uri)
        problems = self.examine(uri, again).latest.problems
        self.text_document_publish_diagnostics(
            lsp.PublishDiagnosticsParams(
                uri=uri,
                version=document.version,
                diagnostics=[_diagnostic(document, problem) for problem in problems],
            )
        )

    def forget(self, uri: str) -> None:
        self._examined.pop(uri, None)
        self.text_document_publish_diagnostics(
            lsp.PublishDiagnosticsParams(uri=uri, diagnostics=[])
        )


SERVER = LogosServer()


# --- Conversions (analysis counts code points; editors count UTF-16 units) ---------------


def _range(document: TextDocument, span: an.Span) -> lsp.Range:
    return document.range_to_client_units(
        ServerTextRange(
            start=ServerTextPosition(span.line, span.start),
            end=ServerTextPosition(span.end_line, span.end),
        )
    )


def _place(document: TextDocument, position: lsp.Position) -> tuple[int, int]:
    found = document.position_from_client_units(
        lsp.Position(line=position.line, character=position.character)
    )
    return found.line, found.character


def _row(document: TextDocument, line: int) -> str:
    lines = document.lines
    return lines[line].rstrip("\r\n") if line < len(lines) else ""


def _diagnostic(document: TextDocument, problem: an.Problem) -> lsp.Diagnostic:
    message = problem.message
    if problem.hint:
        message += f"\nCounsel: {problem.hint}"
    return lsp.Diagnostic(
        range=_range(document, problem.span),
        message=message,
        severity=lsp.DiagnosticSeverity.Error
        if problem.severity == "error"
        else lsp.DiagnosticSeverity.Warning,
        source=SOURCE,
        tags=[lsp.DiagnosticTag.Unnecessary] if problem.unreachable else None,
    )


def _markdown(text: str) -> lsp.MarkupContent:
    return lsp.MarkupContent(kind=lsp.MarkupKind.Markdown, value=text)


# --- Document lifecycle -------------------------------------------------------------------


@SERVER.feature(lsp.TEXT_DOCUMENT_DID_OPEN)
def did_open(ls: LogosServer, params: lsp.DidOpenTextDocumentParams) -> None:
    ls.publish(params.text_document.uri)


@SERVER.feature(lsp.TEXT_DOCUMENT_DID_CHANGE)
async def did_change(ls: LogosServer, params: lsp.DidChangeTextDocumentParams) -> None:
    uri, version = params.text_document.uri, params.text_document.version
    await asyncio.sleep(_PAUSE_SECONDS)
    document = ls.workspace.text_documents.get(uri)
    if document is not None and document.version == version:
        ls.publish(uri)


@SERVER.feature(lsp.TEXT_DOCUMENT_DID_SAVE)
def did_save(ls: LogosServer, params: lsp.DidSaveTextDocumentParams) -> None:
    """Other open files may import the one just saved."""
    for uri in list(ls.workspace.text_documents):
        ls.publish(uri, again=True)


@SERVER.feature(lsp.TEXT_DOCUMENT_DID_CLOSE)
def did_close(ls: LogosServer, params: lsp.DidCloseTextDocumentParams) -> None:
    ls.forget(params.text_document.uri)


# --- Features -----------------------------------------------------------------------------


@SERVER.feature(
    lsp.TEXT_DOCUMENT_SEMANTIC_TOKENS_FULL,
    lsp.SemanticTokensLegend(token_types=_TOKEN_TYPES, token_modifiers=_TOKEN_MODIFIERS),
)
def semantic_tokens(ls: LogosServer, params: lsp.SemanticTokensParams) -> lsp.SemanticTokens:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    data: list[int] = []
    last_line = last_start = 0
    for token in an.semantic_tokens(ls.examine(uri).latest):
        place = _range(document, token.span)
        line, start = place.start.line, place.start.character
        bits = sum(1 << _TOKEN_MODIFIERS.index(name) for name in token.modifiers)
        data += [
            line - last_line,
            start - last_start if line == last_line else start,
            place.end.character - start,
            _TOKEN_TYPES.index(token.kind),
            bits,
        ]
        last_line, last_start = line, start
    return lsp.SemanticTokens(data=data)


@SERVER.feature(lsp.TEXT_DOCUMENT_INLAY_HINT)
def inlay_hints(ls: LogosServer, params: lsp.InlayHintParams) -> list[lsp.InlayHint]:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    return [
        lsp.InlayHint(
            position=_range(document, span).end,
            label=f": {kind}",
            kind=lsp.InlayHintKind.Type,
        )
        for span, kind in ls.examine(uri).latest.hints
        if params.range.start.line <= span.line <= params.range.end.line
    ]


@SERVER.feature(lsp.TEXT_DOCUMENT_HOVER)
def hover(ls: LogosServer, params: lsp.HoverParams) -> lsp.Hover | None:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    found = an.hover(ls.examine(uri).latest, *_place(document, params.position))
    if found is None:
        return None
    span, text = found
    return lsp.Hover(contents=_markdown(text), range=_range(document, span))


@SERVER.feature(
    lsp.TEXT_DOCUMENT_COMPLETION, lsp.CompletionOptions(trigger_characters=[".", '"', ":"])
)
def completion(ls: LogosServer, params: lsp.CompletionParams) -> list[lsp.CompletionItem]:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    line, column = _place(document, params.position)
    row = _row(document, line)
    items = an.completions(ls.examine(uri).parsed, row, line, column)
    # A path such as `std:psalms` is not one word to the editor, so say what to replace.
    path_start = row.rfind('"', 0, column) + 1
    return [
        lsp.CompletionItem(
            label=item.label,
            kind=_COMPLETION_KINDS[item.kind],
            detail=item.detail or None,
            documentation=_markdown(item.doc) if item.doc else None,
            text_edit=lsp.TextEdit(
                range=_range(document, an.Span(line, path_start, line, column)),
                new_text=item.label,
            )
            if item.kind == "file"
            else None,
        )
        for item in items
    ]


@SERVER.feature(
    lsp.TEXT_DOCUMENT_SIGNATURE_HELP, lsp.SignatureHelpOptions(trigger_characters=["(", ","])
)
def signature_help(
    ls: LogosServer, params: lsp.SignatureHelpParams
) -> lsp.SignatureHelp | None:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    line, column = _place(document, params.position)
    call = an.call_at(document.source, line, column)
    if call is None:
        return None
    name, receiver, argument = call
    names = ls.examine(uri).parsed.visible(line, column)
    if receiver is not None:
        owner = names.get(receiver)
        names = owner.members if owner is not None else {}
    symbol = names.get(name)
    if symbol is None or symbol.params is None:
        return None
    label = symbol.signature.removeprefix("mystery ")
    parts = label[label.find("(") + 1 : label.rfind(")")].split(", ") if symbol.params else []
    return lsp.SignatureHelp(
        signatures=[
            lsp.SignatureInformation(
                label=label,
                documentation=_markdown(symbol.doc) if symbol.doc else None,
                parameters=[lsp.ParameterInformation(label=part) for part in parts],
            )
        ],
        active_signature=0,
        active_parameter=argument,
    )


def _location(ls: LogosServer, symbol: an.Symbol, uri: str) -> lsp.Location | None:
    if symbol.span is None:
        return None
    target = uris.from_fs_path(symbol.path) if symbol.path else uri
    if target is None:
        return None
    if symbol.path and ls.workspace.get_text_document(uri).path == symbol.path:
        target = uri
    return lsp.Location(
        uri=target, range=_range(ls.workspace.get_text_document(target), symbol.span)
    )


@SERVER.feature(lsp.TEXT_DOCUMENT_DEFINITION)
def definition(ls: LogosServer, params: lsp.DefinitionParams) -> lsp.Location | None:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    found = ls.examine(uri).latest.reference_at(*_place(document, params.position))
    return _location(ls, found.symbol, uri) if found is not None else None


@SERVER.feature(lsp.TEXT_DOCUMENT_REFERENCES)
def references(ls: LogosServer, params: lsp.ReferenceParams) -> list[lsp.Location]:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    analysis = ls.examine(uri).latest
    found = analysis.reference_at(*_place(document, params.position))
    if found is None:
        return []
    return [
        lsp.Location(uri=uri, range=_range(document, reference.span))
        for reference in analysis.references
        if reference.symbol is found.symbol
        and (params.context.include_declaration or reference.span != found.symbol.span)
    ]


@SERVER.feature(lsp.TEXT_DOCUMENT_DOCUMENT_SYMBOL)
def document_symbols(
    ls: LogosServer, params: lsp.DocumentSymbolParams
) -> list[lsp.DocumentSymbol]:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    analysis = ls.examine(uri).latest

    def outline(symbol: an.Symbol) -> lsp.DocumentSymbol:
        assert symbol.span is not None and symbol.extent is not None
        members = symbol.members.values() if symbol.kind == "icon" else ()
        return lsp.DocumentSymbol(
            name=symbol.name,
            detail=symbol.signature,
            kind=_OUTLINE_KINDS[symbol.kind],
            range=_range(document, symbol.extent),
            selection_range=_range(document, symbol.span),
            children=[outline(member) for member in members],
        )

    own = [
        symbol
        for scope in analysis.scopes[1:2]
        for symbols in scope.symbols.values()
        for symbol in symbols
        if symbol.span is not None and symbol.path == analysis.path
    ]
    icons = [icon for icon in analysis.icons.values() if icon.path == analysis.path]
    return [outline(s) for s in sorted([*own, *icons], key=lambda s: s.span or an.Span(0, 0, 0, 0))]


@SERVER.feature(
    lsp.TEXT_DOCUMENT_CODE_ACTION,
    lsp.CodeActionOptions(code_action_kinds=[lsp.CodeActionKind.QuickFix]),
)
def code_actions(ls: LogosServer, params: lsp.CodeActionParams) -> list[lsp.CodeAction]:
    uri = params.text_document.uri
    document = ls.workspace.get_text_document(uri)
    actions: list[lsp.CodeAction] = []
    for problem in ls.examine(uri).latest.problems:
        if not params.range.start.line <= problem.span.end_line:
            continue
        if not problem.span.line <= params.range.end.line:
            continue
        for fix in problem.fixes:
            edit = lsp.TextEdit(range=_range(document, fix.span), new_text=fix.text)
            actions.append(
                lsp.CodeAction(
                    title=fix.title,
                    kind=lsp.CodeActionKind.QuickFix,
                    diagnostics=[_diagnostic(document, problem)],
                    edit=lsp.WorkspaceEdit(changes={uri: [edit]}),
                    is_preferred=len(problem.fixes) == 1,
                )
            )
    return actions


def main() -> None:
    SERVER.start_io()
