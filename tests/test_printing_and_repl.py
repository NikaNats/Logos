"""What an author sees: printed values, names in any script, limits, the REPL and the CLI."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unicodedata
import unittest
from collections.abc import Iterator
from pathlib import Path
from unittest import mock

import logos_lang
from logos_lang import grammar, repl, types
from logos_lang.lsp import analysis

ENGINES = ("compiled", "visitor", "vm-hybrid")
ROOT = Path(__file__).resolve().parents[1]


def _run(source: str, engine: str = "compiled") -> list[str]:
    out = io.StringIO()
    interp = logos_lang.LogosInterpreter(execution_engine=engine)
    with contextlib.redirect_stdout(out):
        interp.visit(logos_lang.parse_source(source))
    return [line.removeprefix("☩ ") for line in out.getvalue().splitlines()]


class _EveryEngine(unittest.TestCase):
    def _prints(self, source: str, *lines: str) -> None:
        for engine in ENGINES:
            with self.subTest(source=source, engine=engine):
                self.assertEqual(_run(source, engine), list(lines))


class PrintingTests(_EveryEngine):
    def test_values_are_shown_in_the_words_of_the_language(self) -> None:
        self._prints("mystery f() { silence; } amen proclaim Verily; proclaim f();", "Verily", "Void")
        self._prints("mystery f() { silence; } amen proclaim [f(), Nay];", "[Void, Nay]")
        self._prints('proclaim transfigure Verily into Text + "!";', "Verily!")
        self._prints('inscribe v = Nay; proclaim intone "{v}";', "Nay")
        self._prints("proclaim measure;", "<mystery measure>")
        self._prints("mystery f() { silence; } amen proclaim f;", "<mystery f>")

    def test_an_icon_is_written_as_it_was_constructed(self) -> None:
        icon = "icon Monk { name: Text; age: HolyInt; } amen "
        self._prints(
            icon + 'proclaim write Monk { name = "Antony", age = 80 };',
            'Monk { name = "Antony", age = 80 }',
        )


class QuotientTests(_EveryEngine):
    def test_rounds_down_and_agrees_with_the_remainder(self) -> None:
        self._prints(
            'tradition "std:numeri"; proclaim [quotient(7, 2), quotient(-7, 2), quotient(7, -2)];',
            "[3, -4, -4]",
        )
        self._prints(
            'tradition "std:numeri"; inscribe a = -7; '
            "proclaim quotient(a, 2) * 2 + a % 2 is a;",
            "Verily",
        )

    def test_is_exact_for_numbers_a_float_cannot_hold(self) -> None:
        big = 10**40 + 7
        self._prints(f'tradition "std:numeri"; proclaim quotient({big}, 10);', str(big // 10))


class NameTests(_EveryEngine):
    def test_any_script(self) -> None:
        self._prints(
            "mystery ჯამი(ა, ბ) { offer ა + ბ; } amen inscribe სული = 2; proclaim ჯამი(სული, 3);",
            "5",
        )
        self._prints('icon Λόγος { ὄνομα: Text; } amen proclaim (write Λόγος { ὄνομα = "α" }).ὄνομα;', "α")
        self._prints("icon ბერი { ასაკი: HolyInt; } amen proclaim write ბერი { ასაკი = 3 };", "ბერი { ასაკი = 3 }")

    def test_one_name_however_its_accents_were_typed(self) -> None:
        composed = unicodedata.normalize("NFC", "λόγος")
        apart = unicodedata.normalize("NFD", "λόγος")
        self.assertNotEqual(composed, apart)
        self._prints(f"inscribe {composed} = 1; proclaim {apart};", "1")

    def test_capitals_are_judged_in_every_script(self) -> None:
        for source in ("mystery Ψαλμός() { silence; } amen", "icon λόγος { a: Text; } amen"):
            with self.subTest(source=source), self.assertRaises(logos_lang.LogosError):
                _run(source)
            self.assertTrue(analysis.analyze(source).problems)

    def test_the_editor_accepts_what_the_interpreter_accepts(self) -> None:
        source = "mystery ჯამი(ა) { offer ა; } amen icon ბერი { ა: Text; } amen proclaim ჯამი(1);"
        self.assertEqual(analysis.analyze(source).problems, [])


class CallTraceTests(unittest.TestCase):
    def test_a_canon_error_leads_back_to_the_authors_line(self) -> None:
        source = (
            'tradition "std:numeri";\n'
            "mystery share(n) {\n    offer quotient(n, 0);\n} amen\n"
            "proclaim share(3);\n"
        )
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text(source, encoding="utf-8")
            for engine in ("compiled", "visitor"):
                with self.subTest(engine=engine):
                    report = _logos("--execution-engine", engine, str(script)).stderr
                    self.assertRegex(report, r"std:numeri:\d+:\d+: Anathema: Division by zero")
                    self.assertRegex(report, r"in quotient, called at .*prog\.lg:3:\d+")
                    self.assertIn("  3 |     offer quotient(n, 0);", report)
                    self.assertRegex(report, r"in share, called at .*prog\.lg:5:10")

    def test_a_long_trace_is_shortened(self) -> None:
        source = "mystery f(n) { discern (n is 0) { offer 1 % 0; } amen offer 1 + f(n - 1); } amen f(50);"
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text(source, encoding="utf-8")
            report = _logos(str(script)).stderr
        self.assertIn("45 more calls", report)
        self.assertLess(len(report.splitlines()), 14)


class LimitTests(unittest.TestCase):
    def test_a_text_cannot_outgrow_the_limit(self) -> None:
        grow = 'inscribe s = "aaaaaaaaaa"; chant Verily { amend s = s + s; } amen'
        for engine in ENGINES:
            with (
                self.subTest(engine=engine),
                mock.patch.object(types, "MAX_LENGTH", 1000),
                self.assertRaisesRegex(logos_lang.LogosError, "limited to 1,000 items"),
            ):
                _run(grow, engine)

    def test_running_out_of_memory_cannot_be_confessed(self) -> None:
        def exhausted(_: str) -> str:
            raise MemoryError

        source = 'vigil { ask("?"); } confess e { proclaim "caught"; } amen'
        for engine in ENGINES:
            interp = logos_lang.LogosInterpreter(execution_engine=engine)
            types.HOST_BUILTINS[exhausted] = "ask"
            interp.scope.register_builtin("ask", exhausted)
            out = io.StringIO()
            with (
                self.subTest(engine=engine),
                contextlib.redirect_stdout(out),
                self.assertRaisesRegex(logos_lang.LogosError, "ran out of memory"),
            ):
                interp.visit(logos_lang.parse_source(source))
            self.assertEqual(out.getvalue(), "")


class ParserTableTests(unittest.TestCase):
    def test_the_shipped_tables_belong_to_this_grammar(self) -> None:
        key, _, _ = grammar.PARSER_TABLES.read_bytes().partition(b"\n")
        self.assertEqual(
            key, grammar.parser_tables_key(), "run: uv run python scripts/build_parser_tables.py"
        )

    def test_they_parse_as_the_grammar_does(self) -> None:
        tour = (ROOT / "examples" / "tour.lg").read_text(encoding="utf-8")
        shipped = grammar.create_parser().parse(tour)
        self.assertEqual(shipped, grammar.build_parser().parse(tour, start="start"))

    def test_foreign_or_missing_tables_are_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            for name, content in (("old", b"other key\nxx"), ("missing", None)):
                path = Path(folder) / name
                if content is not None:
                    path.write_bytes(content)
                with mock.patch.object(grammar, "PARSER_TABLES", path):
                    tree = grammar.create_parser("expr").parse("1 + 2")
                    self.assertEqual(tree.data, "add")


class ReplTests(unittest.TestCase):
    def _converse(self, *lines: str | type[BaseException]) -> str:
        waiting: Iterator[str | type[BaseException]] = iter(lines)
        self.prompts: list[str] = []

        def read(prompt: str) -> str:
            self.prompts.append(prompt)
            line = next(waiting, EOFError)
            if isinstance(line, str):
                return line
            raise line

        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            repl.run_repl(logos_lang.LogosInterpreter(), read)
        return out.getvalue()

    def test_a_block_may_span_lines(self) -> None:
        said = self._converse("mystery twice(n) {", "  offer n * 2;", "} amen", "twice(21)")
        self.assertIn("=> 42", said)
        self.assertEqual(self.prompts, [">> ", ".. ", ".. ", ">> ", ">> "])

    def test_answers_in_the_words_of_the_language(self) -> None:
        said = self._converse("1 is 1", "proclaim purge([1], 0)", "[1, Nay]", '"a"')
        self.assertIn("=> Verily", said)
        self.assertIn("=> [1, Nay]", said)
        self.assertIn('=> "a"', said)
        self.assertNotIn("None", said)

    def test_an_error_does_not_end_the_session(self) -> None:
        said = self._converse("inscribe prayers = 3;", "prayrs", "discern )", "prayers")
        self.assertIn("Unknown spirit 'prayrs'", said)
        self.assertIn("did you mean 'prayers'?", said)
        self.assertIn("=> 3", said)

    def test_interrupt_drops_the_unfinished_entry(self) -> None:
        said = self._converse("mystery f() {", KeyboardInterrupt, "7")
        self.assertIn("=> 7", said)

    def test_help(self) -> None:
        said = self._converse("help", "help chant", "help measure", "help nonsense", "words", "exit", "1")
        self.assertIn("chant condition", said)
        self.assertIn("There is no word 'nonsense'", said)
        self.assertNotIn("=> 1", said)


def _logos(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-X", "utf8", "-m", "logos_lang", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )


class CommandLineTests(unittest.TestCase):
    def _script(self, source: str, *flags: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text(source, encoding="utf-8")
            return _logos(*flags, str(script))

    def test_version(self) -> None:
        self.assertEqual(_logos("--version").stdout.strip(), f"Logos {logos_lang.__version__}")

    def test_errors_go_to_stderr(self) -> None:
        result = self._script('proclaim "before";\nproclaim oops;')
        self.assertEqual((result.returncode, result.stdout), (1, "☩ before\n"))
        self.assertIn("Unknown spirit 'oops'", result.stderr)

    def test_a_missing_script_is_not_a_traceback(self) -> None:
        result = _logos("absent.lg")
        self.assertEqual(result.returncode, 1)
        self.assertIn("There is no script 'absent.lg'", result.stderr)
        self.assertNotIn("Errno", result.stderr)

    def test_time_limit(self) -> None:
        result = self._script("chant Verily { silence; } amen", "--time-limit", "0.5")
        self.assertEqual(result.returncode, 124)
        self.assertIn("exceeded its time limit of 0.5 s", result.stderr)
        self.assertEqual(self._script("proclaim 1;", "--time-limit", "30").returncode, 0)
        self.assertEqual(self._script("proclaim 1;", "--time-limit", "0").returncode, 2)

    @unittest.skipUnless(sys.platform == "linux", "RLIMIT_AS")
    def test_memory_limit(self) -> None:
        hoard = (
            "vigil { inscribe all = []; chant Verily { adorn(all, [all, 1, 2, 3]); } amen }"
            ' confess e { proclaim "caught"; } amen'
        )
        # Coverage's C tracer itself crashes when an allocation fails, so it stays out.
        plain = {k: v for k, v in os.environ.items() if not k.startswith("COVERAGE")}
        with mock.patch.dict(os.environ, plain, clear=True):
            result = self._script(hoard, "--max-memory", "200", "--time-limit", "50")
        self.assertEqual((result.returncode, result.stdout), (1, ""))
        self.assertIn("ran out of memory", result.stderr)


if __name__ == "__main__":
    unittest.main()
