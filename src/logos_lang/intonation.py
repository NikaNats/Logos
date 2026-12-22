"""``intone "Peace be with {name}."``: Text with expressions woven into it.

This module knows the shape of the text between the quotes (literal passages, ``{…}`` holes
and their format specs) and how a value is rendered. Parsing the expression inside a hole
belongs to ``grammar.py``; evaluating it belongs to the execution engines.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, List

from .exceptions import LogosError
from .types import TypeCanon

MAX_WIDTH = 1000
MAX_PRECISION = 100

_SPEC = re.compile(
    r"(?:(?P<fill>.)?(?P<align>[<>^]))?"
    r"(?P<zero>0)?(?P<width>[0-9]+)?(?P<comma>,)?(?:\.(?P<precision>[0-9]+))?",
    re.DOTALL,
)


class IntonationError(ValueError):
    """Malformed intoned text; ``offset`` is where, counted from the first character."""

    def __init__(self, message: str, offset: int) -> None:
        super().__init__(message)
        self.message = message
        self.offset = offset


@dataclass(frozen=True)
class IntoneSpec:
    fill: str = " "
    align: str = ""
    zero: bool = False
    width: int = 0
    comma: bool = False
    precision: int | None = None

    @property
    def numeric_only(self) -> bool:
        return self.zero or self.comma or self.precision is not None


@dataclass(frozen=True)
class Passage:
    """Literal text between holes, still in source (escaped) form."""

    raw: str
    offset: int


@dataclass(frozen=True)
class Hole:
    """One ``{expression:spec}``. ``columns[i]`` is the offset of ``source[i]`` in the text;
    it has one extra entry for the position just after the expression."""

    source: str
    columns: List[int]
    spec: str
    offset: int


@lru_cache(maxsize=256)
def parse_spec(spec: str) -> IntoneSpec:
    """Read ``[[fill]align][0][width][,][.precision]``; raises ValueError if malformed."""
    match = _SPEC.fullmatch(spec)
    if match is None or not spec:
        raise ValueError(
            f"unknown format '{spec}'; expected [[fill]align][0][width][,][.decimals], "
            "e.g. {x:>8}, {x:03} or {x:,.2}"
        )
    width = int(match["width"] or 0)
    precision = int(match["precision"]) if match["precision"] is not None else None
    if width > MAX_WIDTH:
        raise ValueError(f"format width {width} is over the limit of {MAX_WIDTH}")
    if precision is not None and precision > MAX_PRECISION:
        raise ValueError(f"{precision} decimals are over the limit of {MAX_PRECISION}")
    zero = match["zero"] is not None
    if zero and (match["align"] or match["comma"]):
        raise ValueError(f"format '{spec}' cannot combine zero padding with alignment or ','")
    return IntoneSpec(
        fill=match["fill"] or " ",
        align=match["align"] or "",
        zero=zero,
        width=width,
        comma=match["comma"] is not None,
        precision=precision,
    )


def split_intonation(raw: str) -> List[Passage | Hole]:
    """Split the source text between the quotes into passages and holes."""
    parts: List[Passage | Hole] = []
    literal: List[str] = []
    literal_start = 0
    i = 0
    while i < len(raw):
        ch = raw[i]
        if ch == "\\" and raw[i + 1 : i + 2] not in ("", "{", "}"):
            literal.append(raw[i : i + 2])
            i += 2
        elif ch in "{}" and raw[i + 1 : i + 2] == ch:
            literal.append(ch)
            i += 2
        elif ch == "}":
            raise IntonationError("'}' without a matching '{'; write '}}' for a literal brace", i)
        elif ch == "{":
            if literal:
                parts.append(Passage("".join(literal), literal_start))
                literal = []
            hole, i = _read_hole(raw, i)
            parts.append(hole)
            literal_start = i
        else:
            literal.append(ch)
            i += 1
    if literal:
        parts.append(Passage("".join(literal), literal_start))
    return parts


def _read_hole(raw: str, start: int) -> tuple[Hole, int]:
    # Inside the quotes, a hole's own quotes and backslashes are escaped once more.
    chars: List[tuple[str, int]] = []
    i = start + 1
    while i < len(raw):
        if raw[i] == "\\" and raw[i + 1 : i + 2] in ('"', "\\"):
            chars.append((raw[i + 1], i))
            i += 2
        else:
            chars.append((raw[i], i))
            i += 1

    depth = 0
    in_string = False
    colon: int | None = None
    k = 0
    while k < len(chars):
        ch = chars[k][0]
        if in_string:
            if ch == "\\":
                k += 1
            elif ch == '"':
                in_string = False
        elif colon is None and ch == '"':
            in_string = True
        elif colon is None and (ch == "#" or "".join(c for c, _ in chars[k : k + 2]) == "//"):
            raise IntonationError("a comment cannot stand inside '{…}'", chars[k][1])
        elif colon is None and ch in "([{":
            depth += 1
        elif ch == "}" and depth == 0:
            return _build_hole(chars[:k], colon, start, chars[k][1]), chars[k][1] + 1
        elif colon is None and ch in ")]}":
            depth = max(depth - 1, 0)
        elif colon is None and ch == ":" and depth == 0:
            colon = k
        k += 1
    raise IntonationError("'{' is never closed; write '{{' for a literal brace", start)


def _build_hole(
    chars: List[tuple[str, int]], colon: int | None, start: int, end: int
) -> Hole:
    body = chars if colon is None else chars[:colon]
    source = "".join(ch for ch, _ in body)
    if not source.strip():
        raise IntonationError("'{}' is empty; name what to intone, or write '{{}}'", start)
    after = end if colon is None else chars[colon][1]
    spec = ""
    if colon is not None:
        spec = "".join(ch for ch, _ in chars[colon + 1 :])
        try:
            parse_spec(spec)
        except ValueError as exc:
            raise IntonationError(str(exc), after) from None
    return Hole(source, [column for _, column in body] + [after], spec, start)


def render(value: Any, plain: str, spec: str) -> str:
    """Render ``value`` under ``spec``; ``plain`` is its ordinary ``proclaim`` text."""
    if not spec:
        return plain
    fmt = parse_spec(spec)
    is_number = isinstance(value, (int, float)) and not isinstance(value, bool)
    text = plain
    if fmt.numeric_only:
        if not is_number:
            raise LogosError(
                f"Canon Error: format '{spec}' needs a number, got "
                f"{TypeCanon.get_type_of_value(value)}."
            )
        grouping = "," if fmt.comma else ""
        if isinstance(value, int):
            # Never through float, which would round a large HolyInt.
            text = format(value, grouping)
            if fmt.precision:
                text += "." + "0" * fmt.precision
        elif fmt.precision is not None:
            text = format(value, f"{grouping}.{fmt.precision}f")
        else:
            text = format(value, grouping)
    if fmt.zero:
        return text.zfill(fmt.width)
    align = fmt.align or (">" if is_number else "<")
    if align == "<":
        return text.ljust(fmt.width, fmt.fill)
    if align == ">":
        return text.rjust(fmt.width, fmt.fill)
    return format(text, f"{fmt.fill}^{fmt.width}") if fmt.width else text
