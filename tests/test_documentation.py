"""The programs printed in the guides do what the guides say."""

from __future__ import annotations

import re
import unittest

from tests.canon_runner import ROOT
from tests.test_printing_and_repl import _run

_PROGRAM_AND_OUTPUT = re.compile(r"```logos\n(.*?)```\n\n```text\n(.*?)```", re.DOTALL)


class GuideTests(unittest.TestCase):
    def test_first_steps(self) -> None:
        guide = (ROOT / "docs" / "FIRST_STEPS.md").read_text(encoding="utf-8")
        pairs = _PROGRAM_AND_OUTPUT.findall(guide)
        self.assertEqual(len(pairs), guide.count("```logos"))
        for program, output in pairs:
            with self.subTest(program=program):
                self.assertEqual("".join(f"☩ {line}\n" for line in _run(program)), output)


if __name__ == "__main__":
    unittest.main()
