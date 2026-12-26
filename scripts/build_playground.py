"""Build the browser playground into site/ (published by .github/workflows/pages.yml):

uv run python scripts/build_playground.py && python -m http.server -d site
"""

import json
import shutil
import zipfile
from pathlib import Path

import lark

from logos_lang.lexicon import BUILTINS, KEYWORDS, TYPES

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"

# title, example, lines for `supplicate`
PROGRAMS = [
    ("The date of Pascha", "pascha", ""),
    ("A greeting", "hello", ""),
    ("A guided tour", "tour", ""),
    ("Lists and loops", "litany", ""),
    ("Records", "iconography", ""),
    ("Questions and answers", "pilgrim", "Anthony\ntwelve\n12"),
]


def words() -> dict[str, dict[str, str]]:
    glossary = {
        word: {"usage": entry.usage, "meaning": entry.meaning, "origin": entry.origin}
        for word, entry in {**KEYWORDS, **TYPES}.items()
    }
    for word, builtin in BUILTINS.items():
        glossary[word] = {"usage": builtin.signature, "meaning": builtin.meaning, "origin": ""}
    return glossary


def programs() -> list[dict[str, str]]:
    return [
        {
            "title": title,
            "source": (ROOT / "examples" / f"{name}.lg").read_text(encoding="utf-8"),
            "answers": answers,
        }
        for title, name, answers in PROGRAMS
    ]


def pack_runtime(target: Path) -> None:
    """The interpreter and its one dependency, as plain packages for Pyodide to unpack."""
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for package in (ROOT / "src" / "logos_lang", Path(lark.__file__).parent):
            for file in sorted(package.rglob("*")):
                inside = file.relative_to(package.parent)
                if file.is_file() and not {"__pycache__", "lsp"} & set(inside.parts):
                    archive.write(file, inside.as_posix())


def main() -> None:
    shutil.rmtree(SITE, ignore_errors=True)
    shutil.copytree(ROOT / "playground", SITE)
    for logo in ("logos.svg", "logos-dark.svg", "favicon.svg"):
        shutil.copy(ROOT / "docs" / "brand" / logo, SITE)
    content = {"words": words(), "programs": programs()}
    (SITE / "content.json").write_text(json.dumps(content, ensure_ascii=False), encoding="utf-8")
    pack_runtime(SITE / "runtime.zip")
    print(f"{SITE}: {sum(f.stat().st_size for f in SITE.iterdir()) // 1024} KB")


if __name__ == "__main__":
    main()
