"""Dogmas for ``intone`` texts (interpolation and format specs) and for whole-scroll file
handling (std:scriptorium)."""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import logos_lang

PARSER = logos_lang.create_parser()
LOWERED_ENGINES = ("visitor", "vm-strict")


def _run(source: str, engine: str, base: str | None = None) -> list[str]:
    buf = io.StringIO()
    with logos_lang.LogosInterpreter(base_path=base, execution_engine=engine) as interp:
        with redirect_stdout(buf):
            interp.visit(PARSER.parse(source))
        assert interp.scope.stack == [] and interp._type_stack == [], "frames leaked"
    return buf.getvalue().splitlines()


class IntoneDogmaTests(unittest.TestCase):
    def expect(self, source: str, expected: list[str], engines=LOWERED_ENGINES) -> None:
        for engine in engines:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), [f"☩ {line}" for line in expected])

    def expect_error(self, source: str, fragment: str) -> None:
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, engine)
                self.assertIn(fragment, str(ctx.exception))

    def syntax_error(self, source: str) -> logos_lang.LogosSyntaxError:
        with self.assertRaises(logos_lang.LogosSyntaxError) as ctx:
            logos_lang.parse_source(source, source_file="prog.lg")
        # Trees parsed without parse_source are checked before anything runs.
        for engine in LOWERED_ENGINES:
            with self.assertRaises(logos_lang.LogosSyntaxError):
                _run(source, engine)
        return ctx.exception

    def test_weaves_values_as_proclaim_prints_them(self) -> None:
        self.expect(
            'inscribe name = "პაისი"; inscribe n = 3;\n'
            'proclaim intone "{name} prayed {n + 1} times: {n > 2}, {[Verily, name]}.";\n'
            'proclaim intone "{diptych {\\"a\\": 1}} {2.5}{n}";\n'
            'proclaim intone "";\n'
            'proclaim measure(intone "{n}{n}") + 1;\n',
            [
                'პაისი prayed 4 times: Verily, [Verily, "პაისი"].',
                'diptych {"a": 1} 2.53',
                "",
                "3",
            ],
        )

    def test_braces_escapes_and_ordinary_strings(self) -> None:
        self.expect(
            'inscribe x = 1;\n'
            'proclaim intone "{{x}} is {x}, {{{x}}} \\"q\\" \\\\{x} \\u007bx}}";\n'
            'proclaim "{x}";\n',
            ['{x} is 1, {1} "q" \\1 {x}', "{x}"],
        )

    def test_quotes_and_nested_intone_inside_a_hole(self) -> None:
        self.expect(
            'inscribe d = diptych { "a:}": 7 };\n'
            'proclaim intone "{d[\\"a:}\\"]} {intone \\"<{d[\\\\\\"a:}\\\\\\"]}>\\"}";\n',
            ["7 <7>"],
        )

    def test_format_specs(self) -> None:
        self.expect(
            'inscribe n = 7; inscribe pi = 3.14159; inscribe t = "ab";\n'
            'proclaim intone "[{n:4}] [{n:<4}] [{n:^5}] [{n:03}] [{-n:03}] [{n:.2}]";\n'
            'proclaim intone "[{pi:.2}] [{pi:8.1}] [{1234567.891:,.1}] [{1234567:,}] [{pi:.0}]";\n'
            'proclaim intone "[{t:4}] [{t:>4}] [{t:.^6}] [{t:0<4}] [{Verily:>7}] [{t:1}]";\n',
            [
                "[   7] [7   ] [  7  ] [007] [-07] [7.00]",
                "[3.14] [     3.1] [1,234,567.9] [1,234,567] [3]",
                "[ab  ] [  ab] [..ab..] [ab00] [ Verily] [ab]",
            ],
        )

    def test_large_holy_int_keeps_every_digit(self) -> None:
        self.expect('proclaim intone "{12345678901234567891:.1}";', ["12345678901234567891.0"])

    def test_numeric_spec_refuses_other_types(self) -> None:
        self.expect_error('proclaim intone "{\\"a\\":.2}";', "format '.2' needs a number, got Text")
        self.expect_error('proclaim intone "{Verily:03}";', "format '03' needs a number, got Bool")

    def test_works_inside_mysteries_and_closures(self) -> None:
        self.expect(
            "mystery greet(name: Text) -> Text {\n"
            '  inscribe f = mystery () { offer intone "Peace, {name}"; } amen;\n'
            "  offer f();\n"
            "} amen\n"
            'proclaim intone "{greet(\\"Mary\\")}!";',
            ["Peace, Mary!"],
            engines=("visitor", "vm-hybrid"),
        )

    def test_malformed_holes_are_located_syntax_errors(self) -> None:
        cases = {
            '"{}"': (11, "is empty"),
            '"ab{ }"': (13, "is empty"),
            '"a } b"': (13, "without a matching '{'"),
            '"ab {x"': (14, "never closed"),
            '"{1:zz}"': (13, "unknown format 'zz'"),
            '"{1:}"': (13, "unknown format ''"),
            '"{1:1001}"': (13, "over the limit of 1000"),
            '"{1:.101}"': (13, "over the limit of 100"),
            '"{1:<03}"': (13, "cannot combine"),
            '"{7 // 2}"': (14, "comment cannot stand inside"),
            '"{1 +}"': (15, "unexpected '}'"),
            '"{a b}"': (14, "unexpected 'b'"),
            '"{\\"q\\" b}"': (18, "unexpected 'b'"),
            '"{intone \\"{1 +}\\"}"': (25, "unexpected '}'"),
        }
        for text, (column, fragment) in cases.items():
            with self.subTest(text=text):
                # `  intone ` puts the opening quote at column 10 of line 2.
                error = self.syntax_error(f"silence;\n  intone {text};")
                self.assertIn(fragment, str(error))
                self.assertEqual((error.line, error.column), (2, column))

    def test_runtime_error_points_into_the_text(self) -> None:
        with self.assertRaises(logos_lang.LogosError) as ctx:
            _run('proclaim 1;\nproclaim intone "ab {1 + nope}";', "visitor")
        self.assertEqual((ctx.exception.line, ctx.exception.column), (2, 26))

    def test_loop_control_inside_a_hole_is_checked(self) -> None:
        error = self.syntax_error(
            'chant Nay { proclaim intone "{mystery () { dismiss; } amen}"; } amen'
        )
        self.assertIn("'dismiss' outside of a chant or litany", str(error))

    def test_a_hole_that_rebinds_a_builtin_defeats_type_elision(self) -> None:
        source = (
            'proclaim intone "{(mystery () { amend measure = mystery (x) '
            '{ offer \\"t\\"; } amen; offer 1; } amen)()}";\n'
            "inscribe n: HolyInt = measure([1]);"
        )
        for engine in ("visitor", "vm-hybrid"):
            with self.subTest(engine=engine):
                with self.assertRaisesRegex(logos_lang.LogosError, "expected HolyInt, got Text"):
                    _run(source, engine)

    def test_is_text_and_serializes_as_bytecode(self) -> None:
        source = 'inscribe t: Text = intone "a{1:03}";'
        tree = logos_lang.parse_source(source)
        interp = logos_lang.LogosInterpreter()
        payload = json.dumps(interp.compile_bytecode(tree).to_dict())
        raw = json.dumps(interp.compile_bytecode(PARSER.parse(source)).to_dict())
        self.assertEqual(payload, raw)
        interp.visit(tree)
        self.assertEqual(interp._elided_declared_types.get("t"), "Text")


class ScriptoriumDogmaTests(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        # The program's directory is a child, so escapes land in a place the test owns.
        self.outside = Path(folder.name)
        self.base = self.outside / "program"
        self.base.mkdir()

    def run_source(self, body: str, engine: str = "vm-hybrid") -> list[str]:
        source = 'tradition "std:scriptorium" as S;\n' + body
        return [line.removeprefix("☩ ") for line in _run(source, engine, str(self.base))]

    def error(self, body: str) -> logos_lang.LogosError:
        with self.assertRaises(logos_lang.LogosError) as ctx:
            self.run_source(body)
        return ctx.exception

    def test_writes_adds_and_reads_whole_scrolls(self) -> None:
        for engine in ("visitor", "vm-hybrid"):
            with self.subTest(engine=engine):
                lines = self.run_source(
                    'S.transcribe("a.txt", "old"); S.transcribe("a.txt", "უფალო\\n\\nტ");\n'
                    'proclaim S.verses("a.txt");\n'
                    'S.transcribe_verses("a.txt", ["one", "two"]); S.add_verse("a.txt", "three");\n'
                    'proclaim S.verses("a.txt"); proclaim measure(S.recite("a.txt"));\n'
                    'S.transcribe_verses("a.txt", []); proclaim S.verses("a.txt");\n'
                    'S.add_verse("new.txt", "first"); proclaim S.verses("new.txt");\n'
                    'S.bury("new.txt");',
                    engine,
                )
                self.assertEqual(
                    lines,
                    ['["უფალო", "", "ტ"]', '["one", "two", "three"]', "14", "[]", '["first"]'],
                )

    def test_sketes_catalogue_and_burial(self) -> None:
        lines = self.run_source(
            'S.found_skete("cells/north"); S.found_skete("cells/north");\n'
            'S.transcribe("cells/b.txt", ""); S.transcribe("cells/a.txt", "");\n'
            'proclaim S.catalogue("."); proclaim S.catalogue("cells");\n'
            'S.bury("cells/a.txt");\n'
            'proclaim [S.is_kept("cells/a.txt"), S.is_kept("cells/b.txt"), S.is_kept("cells")];'
        )
        self.assertEqual(
            lines, ['["cells/"]', '["a.txt", "b.txt", "north/"]', "[Nay, Verily, Verily]"]
        )
        self.assertFalse((self.base / "cells/a.txt").exists())

    def test_failures_can_be_confessed_and_hide_the_host_path(self) -> None:
        (self.base / "bytes.dat").write_bytes(b"\xff\xfe\x00")
        (self.base / "cell").mkdir()
        cases = {
            'S.recite("no.txt");': "Scroll 'no.txt' was not found.",
            'S.verses("no.txt");': "Scroll 'no.txt' was not found.",
            'S.bury("no.txt");': "Scroll 'no.txt' was not found.",
            'S.catalogue("no");': "Scroll 'no' was not found.",
            'S.transcribe("no/x.txt", "");': "Scroll 'no/x.txt' was not found.",
            'S.recite("bytes.dat");': "'bytes.dat' is not UTF-8 text.",
            'S.recite("cell");': "'cell' could not be read",
            'S.bury("cell");': "'cell' is a skete, not a scroll",
            'S.found_skete("bytes.dat");': "'bytes.dat' could not be founded",
            'S.recite("a\\u0000b");': "NUL character",
            "S.recite(1);": "recite expects Text, got HolyInt.",
            'S.transcribe("a.txt", 1);': "transcribe expects Text, got HolyInt.",
            'S.transcribe_verses("a.txt", [1]);': "join expects Text, got HolyInt.",
        }
        for body, fragment in cases.items():
            with self.subTest(body=body):
                (line,) = self.run_source(f"vigil {{ {body} }} confess e {{ proclaim e; }} amen")
                self.assertIn(fragment, line)
                self.assertNotIn(str(self.base), line)

    def test_unwritable_text_leaves_the_old_scroll_intact(self) -> None:
        (self.base / "a.txt").write_text("kept", encoding="utf-8")
        self.assertIn("as UTF-8", str(self.error('S.transcribe("a.txt", "\\ud800");')))
        self.assertEqual((self.base / "a.txt").read_text(encoding="utf-8"), "kept")

    def test_paths_outside_the_program_are_terminal(self) -> None:
        secret = self.outside / "secret.txt"
        secret.write_text("secret", encoding="utf-8")
        for path in ("../secret.txt", secret.as_posix()):
            for call in (
                'recite("{}")', 'verses("{}")', 'transcribe("{}", "x")', 'add_verse("{}", "x")',
                'transcribe_verses("{}", [])', 'is_kept("{}")', 'catalogue("{}")',
                'found_skete("{}")', 'bury("{}")',
            ):  # fmt: skip
                with self.subTest(call=call, path=path):
                    error = self.error(
                        f"vigil {{ S.{call.format(path)}; }} confess e {{ silence; }} amen"
                    )
                    self.assertIsInstance(error, logos_lang.SecurityError)
        self.assertEqual(secret.read_text(encoding="utf-8"), "secret")

    def test_code_files_cannot_be_written_or_buried(self) -> None:
        (self.base / "tool.py").write_text("pass", encoding="utf-8")
        for call in ('transcribe("tool.py", "x")', 'add_verse("tool.py", "x")', 'bury("tool.py")',
                     'transcribe("new.lg", "")'):
            with self.subTest(call=call):
                self.assertIsInstance(self.error(f"S.{call};"), logos_lang.SecurityError)
        self.assertEqual((self.base / "tool.py").read_text(encoding="utf-8"), "pass")
        self.assertFalse((self.base / "new.lg").exists())

    def _link(self, name: str, target: Path) -> None:
        try:
            (self.base / name).symlink_to(target, target_is_directory=target.is_dir())
        except (OSError, NotImplementedError):
            self.skipTest("Symlink creation is not permitted on this host")

    def test_links_cannot_escape_and_burying_one_spares_its_target(self) -> None:
        (self.outside / "secret.txt").write_text("secret", encoding="utf-8")
        (self.base / "real.txt").write_text("real", encoding="utf-8")
        self._link("portal", self.outside)
        self._link("alias.txt", self.base / "real.txt")
        for call in ('recite("portal/secret.txt")', 'bury("portal/secret.txt")',
                     'catalogue("portal")', 'found_skete("portal/x")', 'bury("portal")'):
            with self.subTest(call=call):
                self.assertIsInstance(self.error(f"S.{call};"), logos_lang.SecurityError)
        self.assertEqual(
            self.run_source('S.bury("alias.txt"); proclaim S.catalogue(".");'),
            ['["portal", "real.txt"]'],
        )
        self.assertEqual((self.outside / "secret.txt").read_text(encoding="utf-8"), "secret")


if __name__ == "__main__":
    unittest.main()
