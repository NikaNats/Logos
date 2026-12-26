"""The interactive confessional: ``logos`` without a script."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

from lark import Tree

from .exceptions import LogosExit
from .grammar import LogosSyntaxError, parse_source
from .interpreter import LogosInterpreter
from .lexicon import BUILTINS, KEYWORDS, TYPES
from .report import with_counsel
from .types import logos_repr
from .version import __version__

PROMPT = ">> "
MORE = ".. "
_DEPARTURES = {"exit", "quit", "depart"}

_HELP = """\
Write a statement or an expression; the closing ';' may be left out on one line.
An open block continues on the next line until it is sealed with 'amen'.

  help chant   what a word means and where it comes from
  words        every word of the language
  exit         leave (or Ctrl+D); Ctrl+C drops what you were writing"""


def read_statement(text: str) -> Tree[Any] | None:
    """Parse what has been typed so far; None means that it needs more lines."""
    try:
        return parse_source(text)
    except LogosSyntaxError as error:
        if not error.incomplete:
            raise
    try:
        return parse_source(text + "\n;")
    except LogosSyntaxError:
        return None


def _help(word: str) -> str:
    entry = KEYWORDS.get(word) or TYPES.get(word)
    if entry is not None:
        return f"{entry.usage}\n  {entry.meaning}\n  {entry.origin}"
    if word in BUILTINS:
        return f"{BUILTINS[word].signature}\n  {BUILTINS[word].meaning}"
    return f"There is no word '{word}'. Type 'words' to see them all."


def _answer(command: str) -> str | None:
    """The reply to a REPL command, or None when the line is Logos code."""
    parts = command.split()
    if parts == ["help"]:
        return _HELP
    if len(parts) == 2 and parts[0] == "help":
        return _help(parts[1])
    if parts == ["words"]:
        return "\n".join(
            f"{title}: {', '.join(words)}"
            for title, words in (("Words", KEYWORDS), ("Types", TYPES), ("Mysteries", BUILTINS))
        )
    return None


def _run(interpreter: LogosInterpreter, tree: Tree[Any]) -> None:
    results = interpreter.visit(tree)
    for statement, result in zip(tree.children, results or ()):
        # Only an expression answers; a declaration has nothing more to say.
        if getattr(statement, "data", None) == "expr_stmt" and result is not None:
            interpreter.io.emit("=>", logos_repr(result))


def run_repl(interpreter: LogosInterpreter, read: Callable[[str], str] = input) -> None:
    """Read, run and answer until the author departs. ``read`` raises EOFError at the end."""
    try:
        import readline  # noqa: F401 - gives input() line editing and history
    except ImportError:
        pass
    # Each entry is analysed alone, so facts about earlier ones would be guesses.
    interpreter.enable_static_type_elision = False
    print(f"☩ Logos {__version__} — the interactive confessional ☩")
    print("☩ Type 'help' for guidance, 'exit' to depart.")
    pending = ""
    while True:
        try:
            line = read(MORE if pending else PROMPT)
            if not pending:
                command = line.strip().rstrip(";")
                if not command:
                    continue
                if command in _DEPARTURES:
                    break
                reply = _answer(command)
                if reply is not None:
                    print(reply)
                    continue
            pending = f"{pending}\n{line}" if pending else line
            tree = read_statement(pending)
            if tree is None:
                continue
            pending = ""
            _run(interpreter, tree)
        except EOFError:
            print()
            break
        except LogosExit:
            break
        except KeyboardInterrupt:
            pending = ""
            print()
        except Exception as error:
            pending = ""
            interpreter.io.emit("☨", with_counsel(str(error), error))
    interpreter.close()
