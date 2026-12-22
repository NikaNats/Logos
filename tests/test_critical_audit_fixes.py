"""Regression tests for the top-10 critical audit fixes: type-safety holes (static
elision, vigil, imports, mystery definitions, module aliases), the recursion limit,
host exceptions and host attributes leaking into Logos, and the FFI library-name check."""

from __future__ import annotations

import io
import os
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import logos_lang
from logos_lang.ffi import FFIManager

PARSER = logos_lang.create_parser()
ENGINES = ("compiled", "visitor", "vm-hybrid")


def run(
    source: str, engine: str = "visitor", *, base_path: str | None = None, elision: bool = True
) -> str:
    interp = logos_lang.LogosInterpreter(
        base_path=base_path, execution_engine=engine, enable_static_type_elision=elision
    )
    if base_path:
        interp._current_file = os.path.join(base_path, "main.lg")
    buf = io.StringIO()
    with interp, redirect_stdout(buf):
        interp.visit(PARSER.parse(source))
    return buf.getvalue()


def proclaimed(out: str) -> list[str]:
    return [line.split(" ", 1)[1] for line in out.splitlines() if line.strip()]


class TypeSafetyHoleTests(unittest.TestCase):
    def assert_type_error(self, source: str, needle: str, **kwargs: object) -> None:
        for engine in ENGINES:
            for elision in (True, False):
                with self.subTest(engine=engine, elision=elision):
                    with self.assertRaises(logos_lang.LogosError) as ctx:
                        run(source, engine, elision=elision, **kwargs)  # type: ignore[arg-type]
                    self.assertIn(needle, str(ctx.exception))

    def test_elision_does_not_trust_a_rebound_builtin(self) -> None:
        # The analyzer assumed `measure` returns HolyInt and skipped the check.
        self.assert_type_error(
            'mystery measure(x) { offer "not a number"; } amen\n'
            "inscribe n: HolyInt = measure(1);\n",
            "Type mismatch for 'n': expected HolyInt, got Text",
        )

    def test_elision_still_applies_to_untouched_builtins(self) -> None:
        from logos_lang.static_analysis import StaticTypeAnalyzer

        plan = StaticTypeAnalyzer().analyze(PARSER.parse('inscribe n: HolyInt = measure("ab");'))
        self.assertEqual(plan.bindings, {"n": "HolyInt"})
        plan = StaticTypeAnalyzer().analyze(
            PARSER.parse('tradition "x.lg";\ninscribe n: HolyInt = measure("ab");')
        )
        self.assertEqual(plan.bindings, {})

    def test_confess_variable_does_not_overwrite_typed_outer_variable(self) -> None:
        src = (
            "inscribe sin: HolyInt = 5;\n"
            'vigil { proclaim 1 / 0; } confess sin { proclaim "caught: " + sin; } amen\n'
            "proclaim sin + 1;\n"
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(
                    proclaimed(run(src, engine)),
                    ["caught: Anathema: Division by zero.", "6"],
                )

    def test_confess_inside_mystery_does_not_write_globals(self) -> None:
        src = (
            "inscribe e: HolyInt = 5;\n"
            "mystery f() { vigil { proclaim 1 / 0; } confess e { silence; } amen offer 0; } amen\n"
            "f();\n"
            "proclaim e;\n"
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(proclaimed(run(src, engine)), ["5"])

    def test_confess_variable_is_scoped_to_the_confess_block(self) -> None:
        with self.assertRaises(logos_lang.LogosError) as ctx:
            run('vigil { proclaim 1 / 0; } confess oops { silence; } amen\nproclaim oops;')
        self.assertIn("Unknown spirit 'oops'", str(ctx.exception))

    def test_unaliased_import_honours_declared_type(self) -> None:
        with tempfile.TemporaryDirectory() as base:
            Path(base, "m.lg").write_text('inscribe x = "text";\n', encoding="utf-8")
            self.assert_type_error(
                'inscribe x: HolyInt = 1;\ntradition "m.lg";\ninscribe y: HolyInt = x;\n',
                "Type mismatch for 'x': expected HolyInt, got Text",
                base_path=base,
            )

    def test_mystery_definition_honours_declared_type(self) -> None:
        self.assert_type_error(
            "inscribe f: HolyInt = 1;\nmystery f() { offer 2; } amen\ninscribe g: HolyInt = f;\n",
            "Type mismatch for 'f': expected HolyInt, got Mystery",
        )

    def test_module_alias_mutation_honours_module_declared_type(self) -> None:
        with tempfile.TemporaryDirectory() as base:
            Path(base, "m.lg").write_text(
                "inscribe count: HolyInt = 0;\n"
                "mystery bump() { amend count = count + 1; offer count; } amen\n",
                encoding="utf-8",
            )
            self.assert_type_error(
                'tradition "m.lg" as M;\namend M.count = "oops";\n',
                "Type mismatch for 'count': expected HolyInt, got Text",
                base_path=base,
            )
            # A well-typed write still reaches the module.
            out = run('tradition "m.lg" as M;\namend M.count = 41;\nproclaim M.bump();\n',
                      base_path=base)
            self.assertEqual(proclaimed(out), ["42"])


class RecursionLimitTests(unittest.TestCase):
    def test_non_tail_recursion_reaches_documented_depth(self) -> None:
        # Previously failed below depth 100 with "Host recursion limit reached".
        src = (
            "mystery down(n) { discern (n is 0) { offer 0; } otherwise {\n"
            "    inscribe r = down(n - 1); offer r + 1; } amen } amen\n"
            "proclaim down(900);\n"
        )
        self.assertEqual(proclaimed(run(src)), ["900"])


class HostLeakTests(unittest.TestCase):
    def caught(self, statement: str) -> str:
        out = run(f"vigil {{ {statement} }} confess e {{ proclaim e; }} amen")
        return proclaimed(out)[0]

    def test_builtins_reject_wrong_argument_types_with_logos_errors(self) -> None:
        cases = {
            "append(5, 1);": "append expects a Procession, got HolyInt",
            "extract(\"abc\");": "extract expects a Procession, got Text",
            "purge(3);": "purge expects a Procession, got HolyInt",
            'proclaim passage("abc", "x", 1);': "passage expects a whole number, got Text",
            'proclaim __sys_read("q", 1);': "read_passage expects a whole number, got Text",
            '__sys_close("q");': "close_scroll expects a whole number, got Text",
            '__sys_sleep("soon");': "rest expects milliseconds, got Text",
            "__sys_sleep(0 - 5);": "rest expects a non-negative number",
        }
        for statement, message in cases.items():
            with self.subTest(statement=statement):
                self.assertIn(message, self.caught(statement))

    def test_lenient_integer_arguments_still_work(self) -> None:
        self.assertEqual(proclaimed(run('proclaim passage("abcdef", "1", 2.0);')), ["bc"])

    def test_host_attributes_are_not_readable(self) -> None:
        self.assertEqual(
            self.caught('proclaim "abc".upper;'), "Anathema: Text has no attribute 'upper'."
        )
        self.assertEqual(
            self.caught("proclaim (1.5).real;"), "Anathema: HolyFloat has no attribute 'real'."
        )

    def test_numeric_overflow_is_a_logos_error(self) -> None:
        inf = 'transfigure "inf" into HolyFloat'
        for engine in ("visitor", "vm-strict"):
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    run(f"proclaim transfigure ({inf}) into HolyInt;", engine)
                self.assertIn("Cannot transfigure inf into HolyInt", str(ctx.exception))
                self.assertNotIn("Unhandled host exception", str(ctx.exception))
        big = "inscribe big = 1;\n" + "amend big = big * 100000000000000000000;\n" * 20
        with self.assertRaises(logos_lang.LogosError) as ctx:
            run(big + "proclaim big + 0.5;")
        self.assertIn("Numeric overflow in 'add'", str(ctx.exception))


class FFILibraryNameTests(unittest.TestCase):
    def test_dotted_name_cannot_borrow_a_whitelisted_base_name(self) -> None:
        security = logos_lang.SecurityContext(allow_ffi=True, whitelist={"c": {"cos"}})
        ffi = FFIManager(security)
        for name in ("libc.evil.so", "c.payload", "libc.so.6.x"):
            with self.subTest(name=name):
                with self.assertRaises(logos_lang.SecurityError) as ctx:
                    ffi.bind_function(name, "cos", ["HolyFloat"], "HolyFloat")
                self.assertIn("not a plain library identifier", str(ctx.exception))

    def test_plain_library_names_are_still_accepted(self) -> None:
        ffi = FFIManager(logos_lang.SecurityContext.strict())
        for name in ("m", "libm", "libm.so.6", "msvcrt.dll", "libSystem.dylib"):
            with self.subTest(name=name):
                ffi._clean_lib_name(name)


if __name__ == "__main__":
    unittest.main()
