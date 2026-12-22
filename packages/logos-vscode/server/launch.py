"""Starts Logos for the VS Code extension.

    python launch.py lsp              the language server, over stdio
    python launch.py run [ARGS…]      the interpreter, with the arguments of `logos`

Logos is taken from the source checkout this extension sits in, else from the copy bundled
with the packaged extension (`libs/`), else from the Python environment. The editor and the
Run button use the same copy, so what is checked is what runs.
"""

import sys
from pathlib import Path

if sys.version_info < (3, 12):
    sys.exit(f"Logos needs Python 3.12 or newer; this is {sys.version.split()[0]}.")

HERE = Path(__file__).resolve().parent


def _source_checkout() -> Path | None:
    parents = HERE.parents
    src = parents[2] / "src" if len(parents) > 2 else None
    return src if src is not None and (src / "logos_lang").is_dir() else None


def _prepare_path() -> None:
    bundled = HERE / "libs"
    # Python put this folder first; nothing here is meant to be imported.
    sys.path[:] = [p for p in sys.path if Path(p or ".").resolve() != HERE]
    if bundled.is_dir():
        sys.path.insert(0, str(bundled))
    checkout = _source_checkout()
    if checkout is not None:
        sys.path.insert(0, str(checkout))


def main() -> None:
    command = sys.argv[1] if len(sys.argv) > 1 else ""
    if command not in ("lsp", "run"):
        sys.exit("usage: launch.py lsp | run [logos arguments]")
    _prepare_path()
    try:
        if command == "lsp":
            from logos_lang.lsp.server import main as start
        else:
            from logos_lang.cli import main as start
    except ImportError as error:
        sys.exit(
            f"Logos could not be loaded ({error}). In a source checkout, run `uv sync`; "
            'elsewhere, install it with: pip install "logos-lang[lsp]"'
        )
    sys.argv = ["logos", *sys.argv[2:]]
    start()


if __name__ == "__main__":
    main()
