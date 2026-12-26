"""Draw docs/brand/demo.svg, the README's animation, from a program and what it really prints:

uv run python scripts/build_demo.py
"""

import contextlib
import io
import re
from pathlib import Path
from xml.sax.saxutils import escape

from logos_lang import LogosInterpreter, parse_source
from logos_lang.lexicon import BUILTINS, KEYWORDS, TYPES

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = ROOT / "examples" / "pascha.lg"
TARGET = ROOT / "docs" / "brand" / "demo.svg"

LINE, TOP, LEFT, WIDTH = 22, 46, 32, 820
_WORDS = {*KEYWORDS, *TYPES, *BUILTINS}
_TOKEN = re.compile(r'//.*|"[^"]*"|\w+|\s+|.')

STYLE = """
.leaf{fill:#fff;stroke:#c5bfcf}text{fill:#241d2a;white-space:pre}
.r{fill:#bd3824}.n{fill:#6c6374}
.c{font:14px ui-monospace,'Cascadia Code',Menlo,Consolas,'DejaVu Sans Mono',monospace}
.o{font:18px 'Iowan Old Style',Palatino,'Noto Serif',Georgia,serif;animation:said .5s both}
@keyframes said{from{opacity:0}to{opacity:1}}
@media(prefers-color-scheme:dark){
.leaf{fill:#2c2433;stroke:#493e54}text{fill:#fff8eb}.r{fill:#ff8266}.n{fill:#b0a6ba}}
@media(prefers-reduced-motion:reduce){.o{animation:none}}
"""


def _coloured(line: str) -> str:
    parts = []
    for token in _TOKEN.findall(line):
        kind = "n" if token.startswith("//") else "r" if token in _WORDS else None
        text = escape(token)
        parts.append(f'<tspan class="{kind}">{text}</tspan>' if kind else text)
    return "".join(parts)


def draw() -> str:
    source = PROGRAM.read_text(encoding="utf-8").strip()
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        LogosInterpreter().visit(parse_source(source))

    y, rows = TOP, []
    for line in source.splitlines():
        rows.append(f'<text class="c" x="{LEFT}" y="{y}">{_coloured(line)}</text>')
        y += LINE
    rows.append(f'<path class="leaf" d="M0 {y}H{WIDTH}"/>')
    y += LINE + 14
    for index, line in enumerate(printed.getvalue().splitlines()):
        cross, text = line[0], escape(line[1:])
        rows.append(
            f'<text class="o" x="{LEFT}" y="{y}" style="animation-delay:{1 + index * 0.7:.1f}s">'
            f'<tspan class="r">{cross}</tspan>{text}</text>'
        )
        y += LINE + 6
    height = y + 4
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" role="img" aria-label="A Logos program that works out '
        f'the date of Pascha, and the dates it prints"><style>{STYLE}</style>'
        f'<rect class="leaf" x=".5" y=".5" width="{WIDTH - 1}" height="{height - 1}" rx="6"/>'
        + "\n".join(rows)
        + "</svg>\n"
    )


if __name__ == "__main__":
    TARGET.write_text(draw(), encoding="utf-8")
    print(TARGET)
