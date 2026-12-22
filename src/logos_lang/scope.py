from typing import Any, Dict, List

from .exceptions import LogosError
from .lexicon import counsel_for_name


class ScopeManager:
    def __init__(self) -> None:
        self.globals: Dict[str, Any] = {}
        self.stack: List[Dict[str, Any]] = []

    def push_frame(self, frame: Dict[str, Any]) -> None:
        self.stack.append(frame)

    def pop_frame(self) -> None:
        if self.stack:
            self.stack.pop()

    def _unknown(self, name: str, purpose: str = "") -> LogosError:
        known = [n for frame in (*self.stack, self.globals) for n in frame]
        return LogosError(
            f"Heresy: Unknown spirit '{name}'{purpose}", hint=counsel_for_name(name, known)
        )

    def get(self, name: str) -> Any:
        for frame in reversed(self.stack):
            if name in frame:
                return frame[name]
        if name in self.globals:
            return self.globals[name]
        raise self._unknown(name)

    def set(self, name: str, value: Any) -> None:
        for frame in reversed(self.stack):
            if name in frame:
                frame[name] = value
                return
        if name in self.globals:
            self.globals[name] = value
            return
        if self.stack:
            self.stack[-1][name] = value
        else:
            self.globals[name] = value

    def mutate(self, name: str, value: Any) -> None:
        for frame in reversed(self.stack):
            if name in frame:
                frame[name] = value
                return
        if name in self.globals:
            self.globals[name] = value
            return
        raise self._unknown(name, " for amendment")

    def declare(self, name: str, value: Any) -> None:
        if self.stack:
            self.stack[-1][name] = value
        else:
            self.globals[name] = value

    def register_builtin(self, name: str, value: Any) -> None:
        self.globals[name] = value
