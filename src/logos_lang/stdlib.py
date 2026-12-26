import os
import time
from pathlib import PurePath
from typing import IO, TYPE_CHECKING, Any, Dict, List, Optional, Union

from .exceptions import LogosError, LogosExit, SecurityError
from .types import display_text, guard_length

if TYPE_CHECKING:
    from .models import SecurityContext
    from .scope import ScopeManager


_SCROLL_MODES = {0: "r", 1: "w", 2: "a"}

# Scripts may write data files next to themselves, but never code the host could later
# execute or load (Logos/Python sources, native libraries, scripts, WASM modules).
_WRITE_PROTECTED_SUFFIXES = frozenset(
    {
        ".lg", ".py", ".pyc", ".pyd", ".pth",
        ".dll", ".so", ".dylib", ".exe", ".com", ".scr", ".msi", ".wasm",
        ".bat", ".cmd", ".ps1", ".psm1", ".sh", ".vbs", ".js", ".mjs", ".cjs",
    }
)


def _is_write_protected(path: str) -> bool:
    """Whether writing ``path`` could plant executable code.

    Closes filename tricks a plain ``splitext`` misses: case (``.PY``), Windows trailing
    dots/spaces (``evil.py.`` is created as ``evil.py``), NTFS alternate data streams
    (``name:stream``) and versioned shared libraries (``libx.so.6``).
    """
    name = os.path.basename(path)
    if os.name == "nt":
        if ":" in name:
            return True
        name = name.rstrip(". ")
    suffixes = [s.lower() for s in PurePath(name).suffixes]
    for i, suffix in enumerate(suffixes):
        trailing_versions = all(v[1:].isdigit() for v in suffixes[i + 1 :])
        if suffix in _WRITE_PROTECTED_SUFFIXES and trailing_versions:
            return True
    return False


def _whole(value: Any, mystery: str) -> int:
    """Lenient integer argument (accepts what ``int()`` accepts, as before), but a value
    that cannot be one is a LogosError naming the mystery, not a raw host exception."""
    try:
        return int(value)
    except (TypeError, ValueError, OverflowError):
        raise LogosError(
            f"Canon Error: {mystery} expects a whole number, got {_type_name(value)}."
        ) from None


def _exit(code: Any) -> None:
    raise LogosExit(_whole(code, "depart"))


def _sleep(ms: Any) -> None:
    try:
        seconds = float(ms) / 1000.0
    except (TypeError, ValueError, OverflowError):
        raise LogosError(f"Canon Error: rest expects milliseconds, got {_type_name(ms)}.") from None
    if not seconds >= 0:  # also rejects NaN
        raise LogosError("Canon Error: rest expects a non-negative number of milliseconds.")
    time.sleep(seconds)


# --- Collection and text builtins -------------------------------------------------------
# Every argument is checked: these are reached from Logos code, so a wrong type must be a
# LogosError naming the mystery, never a host exception.

MAX_SPAN = 1_000_000


def _type_name(value: Any) -> str:
    from .types import TypeCanon

    return TypeCanon.get_type_of_value(value)


def _int(value: Any, mystery: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise LogosError(f"Canon Error: {mystery} expects HolyInt, got {_type_name(value)}.")
    return value


def _text(value: Any, mystery: str) -> str:
    if not isinstance(value, str):
        raise LogosError(f"Canon Error: {mystery} expects Text, got {_type_name(value)}.")
    return value


def _procession(value: Any, mystery: str) -> list[Any]:
    if not isinstance(value, list):
        raise LogosError(
            f"Canon Error: {mystery} expects a Procession, got {_type_name(value)}."
        )
    return value


def _diptych(value: Any, mystery: str) -> dict[Any, Any]:
    from .types import Diptych

    if not isinstance(value, Diptych):
        raise LogosError(f"Canon Error: {mystery} expects a Diptych, got {_type_name(value)}.")
    return value


def _quotient(a: Any, b: Any) -> int:
    dividend, divisor = _int(a, "quotient"), _int(b, "quotient")
    if divisor == 0:
        raise LogosError("Anathema: Division by zero.")
    return dividend // divisor


def _span(start: Any, end: Any) -> list[int]:
    first, last = _int(start, "span"), _int(end, "span")
    if last - first > MAX_SPAN:
        raise LogosError(f"Anathema: span is limited to {MAX_SPAN} numbers.")
    return list(range(first, last))


def _sort(items: Any) -> list[Any]:
    values = list(_procession(items, "sort"))
    numbers = all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in values)
    texts = all(isinstance(v, str) for v in values)
    if not (numbers or texts):
        raise LogosError("Canon Error: sort needs a Procession of only numbers or only Text.")
    return sorted(values)


def _reverse(items: Any) -> list[Any]:
    return list(reversed(_procession(items, "reverse")))


def _split(text: Any, separator: Any) -> list[str]:
    sep = _text(separator, "split")
    if not sep:
        raise LogosError("Canon Error: split needs a non-empty separator.")
    return _text(text, "split").split(sep)


def _join(items: Any, separator: Any) -> str:
    values = _procession(items, "join")
    for value in values:
        _text(value, "join")
    glue = _text(separator, "join")
    guard_length(sum(map(len, values)) + len(glue) * len(values))
    return glue.join(values)


def _replace(text: Any, old: Any, new: Any) -> str:
    target = _text(old, "replace")
    if not target:
        raise LogosError("Canon Error: replace needs a non-empty text to find.")
    source, fresh = _text(text, "replace"), _text(new, "replace")
    guard_length(len(source) + source.count(target) * (len(fresh) - len(target)))
    return source.replace(target, fresh)


def _key(key: Any, mystery: str) -> Any:
    if isinstance(key, bool) or not isinstance(key, (str, int)):
        raise LogosError(
            f"Canon Error: {mystery} expects a Text or HolyInt key, got {_type_name(key)}."
        )
    return key


def _has_key(d: Any, key: Any) -> bool:
    entries = _diptych(d, "has_key")
    return _key(key, "has_key") in entries


def _remove_key(d: Any, key: Any) -> Any:
    from .types import logos_repr

    entries = _diptych(d, "remove_key")
    key = _key(key, "remove_key")
    if key not in entries:
        raise LogosError(f"Anathema: Diptych has no key {logos_repr(key)}.")
    return entries.pop(key)


def _scroll_error(name: str, deed: str, exc: OSError) -> LogosError:
    """Names the path as the program wrote it, never the resolved host path."""
    if isinstance(exc, FileNotFoundError):
        return LogosError(f"Anathema: Scroll '{name}' was not found.")
    return LogosError(f"Anathema: '{name}' could not be {deed}: {exc.strerror or 'I/O error'}.")


class ScrollQuota:
    """Open-scroll budget shared by a program and every module it imports.

    Each module runs in its own interpreter (and StdLib); without a shared budget every
    module got its own 64-scroll allowance.
    """

    def __init__(self, limit: int) -> None:
        self.limit = limit
        self.open = 0


class StdLib:
    MAX_OPEN_SCROLLS = 64

    def __init__(
        self,
        base_path: str,
        security: Optional["SecurityContext"] = None,
        script_args: Optional[List[str]] = None,
        quota: Optional[ScrollQuota] = None,
    ) -> None:
        self.base_path = base_path
        self.security = security
        self.script_args = list(script_args or [])
        self.quota = quota if quota is not None else ScrollQuota(self.MAX_OPEN_SCROLLS)
        self._fds: Dict[int, IO[str]] = {}
        self._next_fd = 3

    def _env_allowed(self, key: str) -> bool:
        """Environment reads are default-deny: only names granted by
        ``SecurityContext.allowed_env`` (``--allow-env``; ``*`` grants all) are visible."""
        if self.security is None:
            return False
        allowed = self.security.allowed_env
        return "*" in allowed or key in allowed

    def register_into(self, scope: "ScopeManager") -> None:
        def now_fn() -> int:
            return int(time.time() * 1000)

        def env_fn(key: Any) -> str:
            name = _text(key, "env")
            # A name that is not granted reads exactly like an unset variable, so scripts
            # can neither read secrets (tokens, cloud keys) nor probe which ones exist.
            if not self._env_allowed(name):
                return ""
            return os.environ.get(name, "")

        scope.register_builtin("now", now_fn)
        scope.register_builtin("env", env_fn)
        # Backward-compatible aliases used by canonical .lg modules.
        scope.register_builtin("__sys_time", now_fn)
        scope.register_builtin("__sys_env", env_fn)
        scope.register_builtin("__sys_sleep", _sleep)
        scope.register_builtin("__sys_exit", _exit)
        scope.register_builtin("__sys_open", self._open)
        scope.register_builtin("__sys_close", self._close)
        scope.register_builtin("__sys_write", self._write)
        scope.register_builtin("__sys_read", self._read)
        scope.register_builtin("passage", self._passage)
        scope.register_builtin("measure", self._measure)
        scope.register_builtin("append", self._append)
        scope.register_builtin("adorn", self._append)
        scope.register_builtin("extract", self._extract)
        scope.register_builtin("purge", self._purge)
        scope.register_builtin("__sys_str", lambda value: display_text(value))
        scope.register_builtin("__quotient", _quotient)
        # Collections and text (wrapped by std:processions, std:diptychs, std:psalms).
        scope.register_builtin("__span", _span)
        scope.register_builtin("__sort", _sort)
        scope.register_builtin("__reverse", _reverse)
        scope.register_builtin("__split", _split)
        scope.register_builtin("__join", _join)
        scope.register_builtin("__upper", lambda text: _text(text, "upper").upper())
        scope.register_builtin("__lower", lambda text: _text(text, "lower").lower())
        scope.register_builtin("__trim", lambda text: _text(text, "trim").strip())
        scope.register_builtin("__replace", _replace)
        scope.register_builtin("__keys", lambda d: list(_diptych(d, "keys").keys()))
        scope.register_builtin("__values", lambda d: list(_diptych(d, "values").values()))
        scope.register_builtin("__has_key", _has_key)
        scope.register_builtin("__remove_key", _remove_key)
        # Whole scrolls by name (wrapped by std:scriptorium).
        scope.register_builtin("__recite", self._recite)
        scope.register_builtin("__verses", self._verses)
        scope.register_builtin("__transcribe", self._transcribe)
        scope.register_builtin("__add_verse", self._add_verse)
        scope.register_builtin("__is_kept", self._is_kept)
        scope.register_builtin("__catalogue", self._catalogue)
        scope.register_builtin("__found_skete", self._found_skete)
        scope.register_builtin("__bury", self._bury)
        scope.register_builtin("argv", list(self.script_args))

    def _resolve(self, path: str) -> str:
        """The real path of ``path``, which must lie inside the program's directory."""
        if "\0" in path:
            raise LogosError("Canon Error: A scroll's path may not contain a NUL character.")
        base = os.path.realpath(os.path.abspath(self.base_path))
        resolved = os.path.realpath(os.path.abspath(os.path.join(base, path)))
        try:
            if os.path.commonpath([base, resolved]) != base:
                raise SecurityError("Security Violation: Path traversal blocked.")
        except ValueError:
            raise SecurityError("Security Violation: Path traversal blocked.")
        return resolved

    @staticmethod
    def _guard_write(path: str, resolved: str) -> None:
        if _is_write_protected(path) or _is_write_protected(resolved):
            raise SecurityError("Security Violation: Writing executable or source files is blocked.")

    # --- Whole scrolls (std:scriptorium). Unlike descriptors, every failure is raised. ---

    def _recite(self, path: Any) -> str:
        name = _text(path, "recite")
        resolved = self._resolve(name)
        try:
            with open(resolved, "r", encoding="utf-8") as scroll:
                return scroll.read()
        except UnicodeDecodeError:
            raise LogosError(f"Anathema: Scroll '{name}' is not UTF-8 text.") from None
        except OSError as exc:
            raise _scroll_error(name, "read", exc) from None

    def _verses(self, path: Any) -> list[str]:
        lines = self._recite(_text(path, "verses")).split("\n")
        if not lines[-1]:
            lines.pop()  # the last line's own ending does not begin another verse
        return lines

    def _write_scroll(self, path: str, text: str, mode: str) -> None:
        resolved = self._resolve(path)
        self._guard_write(path, resolved)
        try:
            # Checked first: opening for writing already empties the old scroll.
            text.encode("utf-8")
        except UnicodeEncodeError:
            raise LogosError(
                f"Canon Error: The text for scroll '{path}' cannot be written as UTF-8."
            ) from None
        try:
            with open(resolved, mode, encoding="utf-8") as scroll:
                scroll.write(text)
        except OSError as exc:
            raise _scroll_error(path, "written", exc) from None

    def _transcribe(self, path: Any, text: Any) -> None:
        self._write_scroll(_text(path, "transcribe"), _text(text, "transcribe"), "w")

    def _add_verse(self, path: Any, line: Any) -> None:
        self._write_scroll(_text(path, "add_verse"), _text(line, "add_verse") + "\n", "a")

    def _is_kept(self, path: Any) -> bool:
        return os.path.exists(self._resolve(_text(path, "is_kept")))

    def _catalogue(self, path: Any) -> list[str]:
        name = _text(path, "catalogue")
        resolved = self._resolve(name)
        try:
            with os.scandir(resolved) as entries:
                # A link is listed by name only: following it could look outside the sandbox.
                return sorted(
                    e.name + ("/" if e.is_dir(follow_symlinks=False) else "") for e in entries
                )
        except OSError as exc:
            raise _scroll_error(name, "catalogued", exc) from None

    def _found_skete(self, path: Any) -> None:
        name = _text(path, "found_skete")
        resolved = self._resolve(name)
        try:
            os.makedirs(resolved, exist_ok=True)
        except OSError as exc:
            raise _scroll_error(name, "founded", exc) from None

    def _bury(self, path: Any) -> None:
        name = _text(path, "bury")
        resolved = self._resolve(name)
        self._guard_write(name, resolved)
        # Remove the named entry itself, so burying a link never deletes what it points to.
        lexical = os.path.join(os.path.realpath(self.base_path), name)
        parent, entry = os.path.split(os.path.abspath(lexical))
        target = os.path.join(self._resolve(parent), entry)
        if os.path.isdir(target) and not os.path.islink(target):
            raise LogosError(f"Anathema: '{name}' is a skete, not a scroll; it cannot be buried.")
        try:
            os.remove(target)
        except OSError as exc:
            raise _scroll_error(name, "buried", exc) from None

    # --- Scrolls by descriptor (std:genesis) ---

    def _open(self, path: str, mode: Union[int, str]) -> int:
        resolved = self._resolve(str(path))

        try:
            # Only a HolyInt selects a mode: Verily/Nay or 1.9 used to coerce silently.
            if isinstance(mode, bool) or not isinstance(mode, int):
                raise TypeError(mode)
            mode_str = _SCROLL_MODES[mode]
        except (KeyError, TypeError):
            raise LogosError(
                f"Anathema: Invalid scroll mode {mode!r}; expected 0 (read), 1 (write) or 2 (append)."
            ) from None

        if mode_str != "r":
            self._guard_write(str(path), resolved)

        if len(self._fds) >= self.MAX_OPEN_SCROLLS or self.quota.open >= self.quota.limit:
            raise LogosError(
                f"Anathema: Too many open scrolls (limit {self.quota.limit} per program, "
                "imported traditions included); close some first."
            )

        try:
            handle = open(resolved, mode_str, encoding="utf-8")
        except OSError:
            # Documented contract: a scroll that cannot be opened yields descriptor 0.
            return 0
        fd = self._next_fd
        self._fds[fd] = handle
        self._next_fd += 1
        self.quota.open += 1
        return fd

    def close_all(self) -> None:
        """Close every scroll still open (called when an interpreter run ends)."""
        while self._fds:
            _, handle = self._fds.popitem()
            self.quota.open -= 1
            handle.close()

    def _close(self, fd: int) -> None:
        f = self._fds.pop(_whole(fd, "close_scroll"), None)
        if f:
            self.quota.open -= 1
            f.close()

    def _write(self, fd: int, content: str) -> bool:
        f = self._fds.get(_whole(fd, "write_line"))
        if f:
            f.write(display_text(content))
            f.flush()
            return True
        return False

    def _read(self, fd: int, length: int) -> str:
        f = self._fds.get(_whole(fd, "read_passage"))
        n = _whole(length, "read_passage")
        if not f:
            return ""
        return f.read() if n < 0 else f.read(n)

    @staticmethod
    def _passage(text: Any, start: int, length: int) -> str:
        s = display_text(text)
        i = _whole(start, "passage")
        n = _whole(length, "passage")
        if n <= 0:
            return ""
        if i < 0:
            i = max(len(s) + i, 0)
        return s[i : i + n]

    @staticmethod
    def _measure(x: Any) -> int:
        return len(x) if hasattr(x, "__len__") else 0

    @staticmethod
    def _append[T](lst: list[T], item: T) -> list[T]:
        _procession(lst, "append").append(item)
        return lst

    @staticmethod
    def _extract[T](lst: list[T]) -> T | None:
        return lst.pop() if _procession(lst, "extract") else None

    @staticmethod
    def _purge[T](lst: list[T]) -> None:
        _procession(lst, "purge").clear()