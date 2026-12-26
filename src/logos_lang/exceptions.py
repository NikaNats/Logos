from __future__ import annotations

from dataclasses import dataclass

OUT_OF_MEMORY = "Anathema: The program ran out of memory."


@dataclass
class CallSite:
    """A mystery the error passed through on its way out, and where it had been called."""

    mystery: str
    line: int | None = None
    column: int | None = None
    source_file: str | None = None


class LogosError(Exception):
    """Base exception for the Logos runtime."""

    def __init__(
        self,
        message: str,
        category: str = "RuntimeError",
        line: int | None = None,
        column: int | None = None,
        source_file: str | None = None,
        hint: str | None = None,
    ) -> None:
        super().__init__(message)
        self.message = message
        self.category = category
        self.line = line
        self.column = column
        self.source_file = source_file
        # How to mend the error, shown after it as "Counsel: …". Kept out of ``message``
        # (and so out of what ``confess`` binds): it is for the author, not the program.
        self.hint = hint
        # Innermost first. A site is unplaced until the caller's node attaches its position.
        self.call_sites: list[CallSite] = []

    def leave(self, mystery: str) -> None:
        """Record that the error is leaving the body of ``mystery``.

        An error without a line did not arise in the body: it is about the call itself (a
        wrong argument or result), and is about to be located there.
        """
        if self.line is not None:
            self.call_sites.append(CallSite(mystery))

    def attach_location(
        self, line: int | None, column: int | None, source_file: str | None
    ) -> None:
        """Record where the error surfaced, keeping the innermost location if already set."""
        if self.line is None and line is not None:
            self.line = line
            self.column = column
        elif line is not None and self.call_sites and self.call_sites[-1].line is None:
            site = self.call_sites[-1]
            site.line, site.column, site.source_file = line, column, source_file
        if self.source_file is None and source_file is not None:
            self.source_file = source_file

    def describe(self, display_file: str | None = None) -> str:
        """Render ``file:line:col: message`` using whatever location is known."""
        file_part = display_file if display_file is not None else self.source_file
        parts = [p for p in (file_part, self.line, self.column) if p is not None]
        prefix = ":".join(str(p) for p in parts)
        return f"{prefix}: {self.message}" if prefix else self.message


class LogosExit(BaseException):
    """Raised by ``depart``/``__sys_exit`` to halt the interpreter, not the host process.

    Derives from ``BaseException`` (like ``SystemExit``) so neither ``vigil`` nor the
    host-exception trap in ``LogosInterpreter.visit`` can swallow it. Embedders catch it
    and decide what halting means; the CLI turns it into a process exit code.
    """

    def __init__(self, code: int) -> None:
        super().__init__(code)
        self.code = code


class SecurityError(LogosError):
    """Raised when a program attempts a forbidden action."""

    def __init__(
        self,
        message: str,
        line: int | None = None,
        column: int | None = None,
        source_file: str | None = None,
        hint: str | None = None,
    ) -> None:
        super().__init__(
            message,
            category="SecurityError",
            line=line,
            column=column,
            source_file=source_file,
            hint=hint,
        )
