"""What an author reads when a program fails: location, source excerpt and counsel."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import logos_lang
from logos_lang import cli, lexicon

ENGINES = ("compiled", "visitor", "vm-hybrid")


def _error(source: str, engine: str = "visitor") -> logos_lang.LogosError:
    interp = logos_lang.LogosInterpreter(execution_engine=engine)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            interp.visit(logos_lang.parse_source(source))
    except logos_lang.LogosError as error:
        return error
    raise AssertionError(f"No error from: {source}")


class CounselTests(unittest.TestCase):
    def _expect(self, cases: dict[str, str]) -> None:
        for source, counsel in cases.items():
            for engine in ENGINES:
                with self.subTest(source=source, engine=engine):
                    self.assertIn(counsel, _error(source, engine).hint or "")

    def test_words_of_other_languages(self) -> None:
        self._expect(
            {
                "if (x) { silence; }": "'if' is written: discern",
                "while x < 3 { silence; }": "'while' is written: chant",
                "for (i in xs) { silence; }": "'for' is written: litany",
                "let x = 1;": "'let' is written: inscribe",
                "return 5;": "'return' is written: offer",
                "discern (Verily) { silence; } else { silence; } amen": "'else' is written: otherwise",
                "proclaim true;": "'true' is written: Verily",
                "print(1);": "'print' is written: proclaim",
                "proclaim 1 == 1;": "a is b",
                "proclaim 1 != 1;": "a is not b",
                "proclaim Verily && Nay;": "a and b",
                "inscribe x = 1; amend x += 1;": "amend x = x + value;",
                "proclaim 'a';": "double quotes",
            }
        )

    def test_misspelt_words(self) -> None:
        self._expect(
            {
                'proclam "hi";': "did you mean 'proclaim'?",
                "inscribe prayers = 1; proclaim prayrs;": "did you mean 'prayers'?",
                "inscribe prayers = 1; amend prayrs = 2;": "did you mean 'prayers'?",
                "inscribe x: int = 1;": "did you mean 'HolyInt'?",
                "inscribe x: Procesion = [];": "did you mean 'Procession'?",
                'tradition "std:psalm";': "did you mean 'std:psalms'?",
                'tradition "psalms.lg";': "write 'std:psalms'",
                'icon Monk { name: Text; } amen inscribe m = write Monk { name = "P" };'
                " proclaim m.nme;": "did you mean 'name'?",
                'icon Monk { name: Text; } amen inscribe m = write Monk { name = "P", nam = 1 };':
                    "did you mean 'name'?",
            }
        )

    def test_names_of_the_canon_name_their_book(self) -> None:
        self._expect({'proclaim upper("a");': 'add: tradition "std:psalms";'})
        self.assertEqual(lexicon.book_of("max"), "numeri")  # not the legacy `canon` book

    def test_calls_and_operators(self) -> None:
        self._expect(
            {
                "mystery f(a, b) { offer a; } amen f(1);": "call it as: f(a, b)",
                'proclaim "a" + 1;': "weave the value in: intone",
                'proclaim "3" * 2;': "transfigure text into HolyInt",
            }
        )
        self.assertIn("expects 2 args, got 1", str(_error("mystery f(a, b) { offer a; } amen f(1);")))

    def test_unclosed_constructs_name_the_line_that_opened(self) -> None:
        self._expect(
            {
                "chant Nay {\n  silence;\n}\nproclaim 1;": "block opened on line 1 with 'amen'",
                "mystery f() {\n  proclaim 1;\n": "'{' on line 1 is never closed",
                'proclaim "abc;': "never closed",
                'inscribe prayers = 1; proclaim intone "{prayrs}";': "did you mean 'prayers'?",
                'proclaim intone "{1 == 1}";': "a is b",
                "x = 5;": "'inscribe x = …;' to declare it",
            }
        )

    def test_no_counsel_when_nothing_is_close(self) -> None:
        self.assertIsNone(_error("proclaim zzqx;").hint)

    def test_confess_binds_the_message_without_counsel(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            logos_lang.LogosInterpreter().visit(
                logos_lang.parse_source("vigil { proclaim true; } confess sin { proclaim sin; } amen")
            )
        self.assertEqual(out.getvalue().strip(), "☩ Heresy: Unknown spirit 'true'")

    def test_every_keyword_is_explained(self) -> None:
        parser = logos_lang.create_parser()
        words = {
            t.pattern.value
            for t in parser.terminals
            if t.pattern.type == "str" and t.pattern.value.isalpha()
        }
        self.assertEqual(words, set(lexicon.KEYWORDS))


class SyntaxFixTests(unittest.TestCase):
    def _mend(self, source: str) -> str:
        with self.assertRaises(logos_lang.LogosSyntaxError) as caught:
            logos_lang.parse_source(source)
        fix = caught.exception.fix
        assert fix is not None
        rows = source.split("\n")
        row = rows[fix.line - 1]
        at = fix.column - 1
        rows[fix.line - 1] = row[:at] + fix.text + row[at + fix.length :]
        return "\n".join(rows)

    def test_applying_the_fix_makes_the_program_parse(self) -> None:
        for source in (
            "inscribe a = 1\nproclaim a;",
            "chant Nay {\n  silence;\n}\nproclaim 1;",
            'proclam "hi";',
        ):
            with self.subTest(source=source):
                logos_lang.parse_source(self._mend(source))


class LocationTests(unittest.TestCase):
    def test_both_engines_point_at_the_expression(self) -> None:
        for source, place in {
            'proclaim 1 + ("a" - 2);': (1, 15),
            "inscribe a = 1;\nproclaim a + oops;": (2, 14),
            'proclaim intone "so {1 + oops}";': (1, 26),
            'proclaim intone "so {Verily:03}";': (1, 10),
        }.items():
            for engine in ENGINES:
                with self.subTest(source=source, engine=engine):
                    error = _error(source, engine)
                    self.assertEqual((error.line, error.column), place)

    def test_a_failing_top_level_statement_has_a_location(self) -> None:
        error = _error('proclaim 1;\ntradition "absent.lg";')
        self.assertEqual((error.line, error.column), (2, 1))


class CliReportTests(unittest.TestCase):
    def _run(self, source: str) -> str:
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text(source, encoding="utf-8")
            out = io.StringIO()
            with (
                mock.patch.object(sys, "argv", ["logos", str(script)]),
                contextlib.redirect_stdout(out),
                self.assertRaises(SystemExit) as halted,
            ):
                cli.main()
            self.assertEqual(halted.exception.code, 1)
        return out.getvalue()

    def test_report_shows_the_line_the_word_and_the_counsel(self) -> None:
        report = self._run("inscribe prayers = 1;\n\tproclaim prayrs;\n")
        self.assertTrue(
            report.endswith(
                "prog.lg:2:11: Heresy: Unknown spirit 'prayrs'\n"
                "  2 | \tproclaim prayrs;\n"
                "    | \t         ^^^^^^\n"
                "  Counsel: did you mean 'prayers'?\n"
            ),
            report,
        )

    def test_console_without_unicode_still_gets_the_report(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text('proclaim "ლოცვა" - 1;\n', encoding="utf-8")
            raw = io.BytesIO()
            console = io.TextIOWrapper(raw, encoding="ascii")
            with (
                mock.patch.object(sys, "argv", ["logos", str(script)]),
                mock.patch.object(sys, "stdout", console),
                self.assertRaises(SystemExit),
            ):
                cli.main()
            console.flush()
        self.assertIn(b"Invalid operation '-'", raw.getvalue())


if __name__ == "__main__":
    unittest.main()
