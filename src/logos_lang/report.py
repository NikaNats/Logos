"""How an error is shown to the author: where, the line itself, how it got there, counsel."""

from __future__ import annotations

import os
import re
from pathlib import Path

from .exceptions import OUT_OF_MEMORY, CallSite, LogosError
from .modules import BUNDLED_LIB_DIR, STD_PREFIX

_WORD = re.compile(r'"(?:[^"\\]|\\.)*"|\w+|[^\s\w]+')
# A deep recursion passes through one call site a thousand times.
_MAX_SITES_SHOWN = 6


def _is_canon(path: str | None) -> bool:
    if not path:
        return False
    parent = os.path.realpath(os.path.dirname(path))
    return os.path.normcase(parent) == os.path.normcase(os.path.realpath(BUNDLED_LIB_DIR))


def display_path(path: str | None) -> str | None:
    """A canon book by its import name, any other file relative to the working directory."""
    if not path:
        return None
    if _is_canon(path):
        return STD_PREFIX + Path(path).stem
    try:
        return os.path.relpath(path)
    except ValueError:  # different drive on Windows
        return os.path.basename(path)


def excerpt(source: str, line: int, column: int) -> str:
    """The offending line with the word at ``column`` underlined."""
    rows = source.split("\n")
    if not 1 <= line <= len(rows):
        return ""
    row = rows[line - 1].rstrip("\r")
    at = max(column - 1, 0)
    word = _WORD.match(row, at)
    # Tabs are kept in the margin so the carets stay under the word.
    margin = "".join("\t" if ch == "\t" else " " for ch in row[:at])
    gutter = " " * len(str(line))
    carets = "^" * (len(word.group()) if word else 1)
    return f"  {line} | {row}\n  {gutter} | {margin}{carets}"


def _file_excerpt(path: str | None, line: int | None, column: int | None) -> str:
    if not path or line is None:
        return ""
    try:
        source = Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return ""
    return excerpt(source, line, column or 1)


def with_counsel(message: str, exc: BaseException) -> str:
    hint = getattr(exc, "hint", None)
    return f"{message}\n  Counsel: {hint}" if hint else message


def _call_lines(exc: LogosError) -> list[str]:
    """``in f, called at file:line:col`` for each mystery the error passed through."""
    sites = [site for site in exc.call_sites if site.line is not None]
    lines = []
    # An error inside a canon book is nearly always about the call that reached it, so the
    # author's own line is quoted too.
    quote = _is_canon(exc.source_file)
    shown = sites
    if len(sites) > _MAX_SITES_SHOWN:
        shown = [*sites[: _MAX_SITES_SHOWN - 1], sites[-1]]
    for index, site in enumerate(shown):
        if index == len(shown) - 1 and len(sites) > len(shown):
            lines.append(f"  … {len(sites) - len(shown)} more calls …")
        lines.append(f"  in {site.mystery}, called at {_place(site)}")
        if quote and not _is_canon(site.source_file):
            quote = False
            shown_line = _file_excerpt(site.source_file, site.line, site.column)
            if shown_line:
                lines.append(shown_line)
    return lines


def _place(site: CallSite) -> str:
    parts = (display_path(site.source_file), site.line, site.column)
    return ":".join(str(part) for part in parts if part is not None)


def describe_error(exc: BaseException) -> str:
    """``file:line:col: message``, the source line, the calls that led there, any counsel."""
    if isinstance(exc, MemoryError):
        return OUT_OF_MEMORY
    if not isinstance(exc, LogosError):
        return str(exc) or type(exc).__name__
    lines = [exc.describe(display_path(exc.source_file))]
    quoted = _file_excerpt(exc.source_file, exc.line, exc.column)
    if quoted:
        lines.append(quoted)
    lines.extend(_call_lines(exc))
    return with_counsel("\n".join(lines), exc)
