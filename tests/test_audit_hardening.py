"""Regression tests for the second audit: `[]` bypassing icon/module guards, `write`
forging built-in values, tail calls dropping return types, `offer` evaluating arguments
twice, `amend` on builtins fooling static elision, aliased imports leaking types and
icons, module namespace injection, scroll quotas and descriptor leaks across modules,
environment default-deny, recursion policy bounds, cyclic values, index types, FFI
signatures and CLI flags."""

from __future__ import annotations

import ctypes
import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

import logos_lang
from logos_lang import cli
from logos_lang.bytecode import BYTECODE_FORMAT_VERSION
from logos_lang.ffi import FFIManager
from logos_lang.static_analysis import StaticTypeAnalyzer

PARSER = logos_lang.create_parser()
ROOT = Path(__file__).resolve().parents[1]
SECURITY_FIXTURES = ROOT / "tests" / "fixtures" / "security"
ENGINES = ("compiled", "visitor", "vm-hybrid")


def run(
    source: str,
    engine: str = "visitor",
    *,
    base_path: str | None = None,
    elision: bool = True,
    security: logos_lang.SecurityContext | None = None,
) -> list[str]:
    interp = logos_lang.LogosInterpreter(
        base_path=base_path or str(ROOT),
        execution_engine=engine,
        enable_static_type_elision=elision,
        security=security,
    )
    interp._current_file = os.path.join(base_path or str(ROOT), "main.lg")
    buf = io.StringIO()
    with interp, redirect_stdout(buf):
        interp.visit(PARSER.parse(source))
    return [line.split(" ", 1)[1] for line in buf.getvalue().splitlines() if line.strip()]


class _Case(unittest.TestCase):
    def assert_rejected(self, source: str, needle: str, **kwargs: object) -> None:
        for engine in ENGINES:
            for elision in (True, False):
                with self.subTest(engine=engine, elision=elision):
                    with self.assertRaises(logos_lang.LogosError) as ctx:
                        run(source, engine, elision=elision, **kwargs)  # type: ignore[arg-type]
                    self.assertIn(needle, str(ctx.exception))


class IndexAccessGuardTests(_Case):
    ICON = 'icon Monk { name: Text; } amen\ninscribe m = write Monk { name = "Paisios" };\n'

    def test_security_fixtures_are_rejected(self) -> None:
        expected = {
            "icon_index_bypass.lg": "Monk cannot be amended with []",
            "module_index_bypass.lg": "Module cannot be amended with []",
            "write_builtin_forgery.lg": "'HolyInt' is a built-in type, not an icon",
            "icon_reserved_field.lg": "Icon field '__icon__' in 'Foo' is reserved",
            "module_export_injection.lg": "Tradition has no export 'measure'",
        }
        for name, needle in expected.items():
            with self.subTest(fixture=name):
                source = (SECURITY_FIXTURES / name).read_text(encoding="utf-8")
                self.assert_rejected(source, needle)

    def test_icon_item_mutation_cannot_bypass_field_checks(self) -> None:
        for stmt in (
            'amend m["__icon__"] = "Saint";',
            'amend m["name"] = 12345;',
            'amend m["extra"] = "hack";',
        ):
            with self.subTest(stmt=stmt):
                self.assert_rejected(self.ICON + stmt, "Monk cannot be amended with []")

    def test_icon_and_module_item_reads_are_rejected(self) -> None:
        self.assert_rejected(self.ICON + 'proclaim m["__icon__"];', "Monk cannot be indexed")
        self.assert_rejected(
            'tradition "std:numeri" as N;\nproclaim N["__icon__"];', "Module cannot be indexed"
        )
        self.assert_rejected('amend N["count"] = "x";'.join(
            ['tradition "std:numeri" as N;\n', ""]
        ), "Module cannot be amended")

    def test_index_must_be_holy_int(self) -> None:
        for expr, needle in (
            ("[1, 2][Verily]", "Procession index must be HolyInt, got Bool"),
            ("[1, 2][1.9]", "Procession index must be HolyInt, got HolyFloat"),
            ('[1, 2]["abc"]', "Procession index must be HolyInt, got Text"),
            ('"abc"[Nay]', "Text index must be HolyInt, got Bool"),
            ("5[0]", "HolyInt cannot be indexed with []"),
        ):
            with self.subTest(expr=expr):
                self.assert_rejected(f"proclaim {expr};", needle)

    def test_item_mutation_type_errors_are_logos_errors(self) -> None:
        self.assert_rejected(
            'inscribe s = "abc";\namend s[0] = "x";', "Text is immutable"
        )
        self.assert_rejected(
            "inscribe xs = [1];\namend xs[Verily] = 2;", "Procession index must be HolyInt"
        )
        self.assert_rejected("inscribe n = 5;\namend n[0] = 2;", "HolyInt cannot be amended")

    def test_valid_indexing_still_works(self) -> None:
        source = (
            'inscribe xs = [1, 2, 3];\namend xs[0] = 9;\nproclaim xs[0];\nproclaim xs[-1];\n'
            'proclaim "abc"[1];\ninscribe d = diptych { "a": 1 };\namend d["b"] = 2;\n'
            'proclaim d["b"];\n'
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(run(source, engine), ["9", "3", "b", "2"])


class WriteIconForgeryTests(_Case):
    def test_builtin_type_names_cannot_be_written(self) -> None:
        for name in ("HolyInt", "Text", "Procession", "Diptych", "Module", "Mystery"):
            with self.subTest(name=name):
                self.assert_rejected(
                    f"inscribe v = write {name} {{}};", f"'{name}' is a built-in type"
                )

    def test_builtin_type_names_cannot_be_icons(self) -> None:
        self.assert_rejected("icon Module { x: HolyInt; } amen", "cannot be declared as an icon")

    def test_underscore_fields_are_reserved(self) -> None:
        self.assert_rejected("icon Foo { _secret: Text; } amen", "is reserved")


class TailCallReturnTypeTests(_Case):
    def test_tail_call_honours_caller_return_type(self) -> None:
        self.assert_rejected(
            'mystery get_text() -> Text { offer "hello"; } amen\n'
            "mystery must_return_int() -> HolyInt { offer get_text(); } amen\n"
            "inscribe x: HolyInt = must_return_int();\n",
            "Type mismatch for 'must_return_int return': expected HolyInt, got Text",
        )

    def test_compatible_tail_calls_still_trampoline(self) -> None:
        source = (
            "mystery count(n: HolyInt) -> HolyInt {\n"
            "  discern (n is 0) { offer 0; } amen\n"
            "  offer count(n - 1);\n"
            "} amen\n"
            "proclaim count(20000);\n"
        )
        self.assertEqual(run(source, "vm-hybrid"), ["0"])

    def test_tail_call_into_untyped_function_is_checked(self) -> None:
        self.assert_rejected(
            'mystery anything() { offer "x"; } amen\n'
            "mystery wants_bool() -> Bool { offer anything(); } amen\n"
            "proclaim wants_bool();\n",
            "Type mismatch for 'wants_bool return'",
        )


class OfferEvaluatesOnceTests(_Case):
    def test_offer_of_builtin_call_evaluates_arguments_once(self) -> None:
        source = (
            "inscribe n = 0;\n"
            "mystery bump() { amend n = n + 1; offer n; } amen\n"
            "mystery f() { offer measure([bump()]); } amen\n"
            "proclaim f();\n"
            "proclaim n;\n"
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(run(source, engine), ["1", "1"])

    def test_offer_of_module_function_evaluates_arguments_once(self) -> None:
        source = (
            'tradition "std:psalms" as P;\n'
            "inscribe n = 0;\n"
            'mystery bump() { amend n = n + 1; offer "a"; } amen\n'
            "mystery f() { offer P.upper(bump()); } amen\n"
            "proclaim f();\n"
            "proclaim n;\n"
        )
        self.assertEqual(run(source, "vm-hybrid"), ["A", "1"])


class StaticElisionAmendTests(_Case):
    def test_amended_builtin_is_not_trusted(self) -> None:
        source = (
            'amend measure = mystery (x) { offer "not an int"; } amen;\n'
            "inscribe n: HolyInt = measure(1);\n"
            "proclaim n;\n"
        )
        plan = StaticTypeAnalyzer().analyze(PARSER.parse(source))
        self.assertNotIn("n", plan.bindings)
        self.assert_rejected(source, "Type mismatch for 'n': expected HolyInt, got Text")


class AliasedImportIsolationTests(_Case):
    def _write(self, td: str, files: dict[str, str]) -> None:
        for name, text in files.items():
            Path(td, name).write_text(text, encoding="utf-8")

    def test_aliased_modules_may_share_global_names(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._write(
                td,
                {
                    "a.lg": "inscribe count: HolyInt = 0;\n",
                    "b.lg": 'inscribe count: Text = "";\n',
                },
            )
            out = run(
                'tradition "a.lg" as A;\ntradition "b.lg" as B;\nproclaim A.count;\n'
                "inscribe count: Bool = Verily;\nproclaim count;\n",
                base_path=td,
            )
            self.assertEqual(out, ["0", "Verily"])

    def test_aliased_module_does_not_replace_program_icons(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._write(
                td,
                {
                    "m.lg": "icon Monk { age: HolyInt; } amen\n"
                    "mystery make() { offer write Monk { age = 1 }; } amen\n"
                },
            )
            out = run(
                "icon Monk { name: Text; } amen\n"
                'tradition "m.lg" as M;\n'
                'inscribe p = write Monk { name = "Paisios" };\n'
                "proclaim p.name;\n",
                base_path=td,
            )
            self.assertEqual(out, ["Paisios"])

    def test_aliased_module_icons_stay_closed_records(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._write(
                td,
                {
                    "m.lg": "icon Relic { age: HolyInt; } amen\n"
                    "mystery make() { offer write Relic { age = 1 }; } amen\n"
                },
            )
            self.assert_rejected(
                'tradition "m.lg" as M;\ninscribe r = M.make();\namend r.extra = 1;\n',
                "Icon 'Relic' has no field 'extra'",
                base_path=td,
            )
            self.assert_rejected(
                'tradition "m.lg" as M;\ninscribe r = M.make();\namend r.age = "old";\n',
                "Type mismatch for 'Relic.age'",
                base_path=td,
            )

    def test_unaliased_icon_conflict_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._write(td, {"m.lg": "icon Monk { age: HolyInt; } amen\n"})
            self.assert_rejected(
                'icon Monk { name: Text; } amen\ntradition "m.lg";\n',
                "defines icon 'Monk' differently",
                base_path=td,
            )

    def test_unaliased_import_inside_mystery_binds_locally(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._write(td, {"m.lg": "inscribe value = 7;\n"})
            out = run(
                'inscribe value = "outer";\n'
                'mystery load() { tradition "m.lg"; offer value; } amen\n'
                "proclaim load();\nproclaim value;\n",
                base_path=td,
            )
            self.assertEqual(out, ["7", "outer"])


class ModuleLoadingTests(_Case):
    def test_directory_and_binary_imports_are_logos_errors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            Path(td, "sub").mkdir()
            Path(td, "bin.lg").write_bytes(b"\xff\xfe\x00\x80")
            self.assert_rejected('tradition "sub";', "is not a file", base_path=td)
            self.assert_rejected('tradition "bin.lg";', "is not UTF-8", base_path=td)

    def test_scroll_quota_is_shared_with_modules_and_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            Path(td, "opener.lg").write_text(
                'mystery open_one(name) { offer __sys_open(name, 1); } amen\n', encoding="utf-8"
            )
            interp = logos_lang.LogosInterpreter(base_path=td)
            interp._current_file = os.path.join(td, "main.lg")
            limit = logos_lang.StdLib.MAX_OPEN_SCROLLS
            source = (
                'tradition "opener.lg" as O;\n'
                f'litany i in __span(0, {limit}) {{ O.open_one("f" + (transfigure i into Text) + ".txt"); }} amen\n'
                'inscribe fd = __sys_open("main_extra.txt", 1);\n'
            )
            with redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(logos_lang.LogosError, "Too many open scrolls"):
                    interp.visit(PARSER.parse(source))
            module = next(iter(interp.module_manager._modules.values()))
            assert module.interpreter is not None
            handles = list(module.interpreter.stdlib._fds.values())
            self.assertEqual(len(handles), limit)
            interp.close()
            self.assertTrue(all(h.closed for h in handles))
            self.assertEqual(interp.module_manager.scroll_quota.open, 0)


class EnvironmentPolicyTests(_Case):
    def test_env_is_default_deny(self) -> None:
        with mock.patch.dict(os.environ, {"LOGOS_SECRET_PROBE": "hunter2"}):
            self.assertEqual(run('proclaim measure(env("LOGOS_SECRET_PROBE"));'), ["0"])
            security = logos_lang.SecurityContext.strict()
            security.allowed_env = {"LOGOS_SECRET_PROBE"}
            self.assertEqual(
                run('proclaim env("LOGOS_SECRET_PROBE");', security=security), ["hunter2"]
            )
            security.allowed_env = {"*"}
            self.assertEqual(
                run('proclaim __sys_env("LOGOS_SECRET_PROBE");', security=security), ["hunter2"]
            )

    def test_env_key_must_be_text(self) -> None:
        self.assert_rejected("proclaim env(1);", "env expects Text")


class RecursionPolicyTests(unittest.TestCase):
    def test_invalid_and_excessive_limits_are_actionable(self) -> None:
        for value, needle in (
            ("lots", "LOGOS_MAX_RECURSION must be a whole number"),
            ("10000000", "LOGOS_MAX_RECURSION must be between 1 and 10000"),
            ("0", "LOGOS_MAX_RECURSION must be between 1 and 10000"),
        ):
            with self.subTest(value=value), mock.patch.dict(
                os.environ, {"LOGOS_MAX_RECURSION": value}
            ):
                with self.assertRaisesRegex(logos_lang.LogosError, needle):
                    logos_lang.LogosInterpreter()

    def test_tco_limit_is_read_once(self) -> None:
        with mock.patch.dict(os.environ, {"LOGOS_MAX_TCO": "5", "LOGOS_MAX_RECURSION": "1"}):
            interp = logos_lang.LogosInterpreter()
        self.assertEqual(interp._max_tail_hops, 100)


class CyclicValueTests(_Case):
    def test_cyclic_values_print_and_compare(self) -> None:
        source = (
            'inscribe d = diptych { "a": 1 };\namend d["self"] = d;\nproclaim d;\n'
            "inscribe xs = [1];\nappend(xs, xs);\nproclaim xs;\n"
            "inscribe ys = [1];\nappend(ys, ys);\nproclaim xs is ys;\nproclaim xs is [1];\n"
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(
                    run(source, engine),
                    ['diptych {"a": 1, "self": diptych {...}}', "[1, [...]]", "Verily", "Nay"],
                )

    def test_proclaim_uses_logos_rendering(self) -> None:
        for engine in ("visitor", "vm-strict"):
            with self.subTest(engine=engine):
                self.assertEqual(
                    run('proclaim [Verily, "x"];\nproclaim "plain";', engine),
                    ['[Verily, "x"]', "plain"],
                )


class EngineParityTests(_Case):
    def test_vm_condition_errors_name_the_construct(self) -> None:
        for source, needle in (
            ("discern (1) { proclaim 1; } amen", "'discern condition'"),
            ("chant (1) { dismiss; } amen", "'chant condition'"),
        ):
            for engine in ("visitor", "vm-strict"):
                with self.subTest(source=source, engine=engine):
                    with self.assertRaises(logos_lang.LogosError) as ctx:
                        run(source, engine)
                    self.assertIn(needle, str(ctx.exception))

    def test_bytecode_artifact_has_version_and_columns(self) -> None:
        interp = logos_lang.LogosInterpreter()
        payload = interp.compile_bytecode(PARSER.parse("proclaim 1;")).to_dict()
        self.assertEqual(payload["version"], BYTECODE_FORMAT_VERSION)
        self.assertIn("column", payload["instructions"][0])
        self.assertIsNotNone(payload["instructions"][0]["column"])


class FFISignatureTests(_Case):
    def _security(self, inferred: bool = False) -> logos_lang.SecurityContext:
        security = logos_lang.SecurityContext.permissive()
        security.allow_inferred_ffi_signatures = inferred
        return security

    def test_untyped_apocrypha_needs_inference_policy(self) -> None:
        for decl, needle in (
            ('apocrypha "m" mystery cos(x) -> Float;', "no declared parameter 'x'"),
            ('apocrypha "m" mystery cos(x: Float);', "no declared return type"),
        ):
            with self.subTest(decl=decl):
                with self.assertRaises(logos_lang.SecurityError) as ctx:
                    run(decl, security=self._security())
                self.assertIn(needle, str(ctx.exception))

    def test_int_is_c_int_and_range_checked(self) -> None:
        ffi = FFIManager(self._security())
        self.assertIs(ffi.get_ctype("Int"), ctypes.c_int)
        self.assertIs(ffi.get_ctype("HolyInt"), ctypes.c_longlong)
        definition = logos_lang.ForeignFunction(None, ctypes.c_int, [ctypes.c_int])
        self.assertEqual(ffi.marshal_args([5], definition), [5])
        with self.assertRaisesRegex(logos_lang.LogosError, "does not fit"):
            ffi.marshal_args([2**40], definition)
        with self.assertRaisesRegex(logos_lang.LogosError, "expects a whole number"):
            ffi.marshal_args([1.5], definition)

    @unittest.skipIf(sys.platform == "win32", "libm naming differs on Windows")
    def test_declared_int_abi_calls_c_abs(self) -> None:
        security = self._security()
        security.whitelist["c"] = {"abs"}
        try:
            out = run(
                'apocrypha "c" mystery abs(n: Int) -> Int;\nproclaim abs(-7);', security=security
            )
        except logos_lang.LogosError as exc:  # pragma: no cover - libc not loadable
            self.skipTest(str(exc))
        self.assertEqual(out, ["7"])


class CLIFlagTests(unittest.TestCase):
    def _security(self, *flags: str) -> logos_lang.SecurityContext:
        args = cli._build_arg_parser().parse_intermixed_args(["prog.lg", *flags])
        return cli._configure_security(args)

    def test_allow_func_whitelists_functions(self) -> None:
        security = self._security("--allow-func", "m:cos", "--allow-func", "m:sin")
        self.assertTrue(security.allow_ffi)
        self.assertEqual(security.whitelist["m"], {"cos", "sin"})

    def test_allow_func_rejects_malformed_specs(self) -> None:
        with self.assertRaisesRegex(logos_lang.LogosError, "LIB:FUNC"):
            self._security("--allow-func", "cos")

    def test_allow_env(self) -> None:
        self.assertEqual(self._security().allowed_env, set())
        self.assertEqual(self._security("--allow-env", "HOME").allowed_env, {"HOME"})

    def test_script_arguments_reach_argv(self) -> None:
        parser = cli._build_arg_parser()
        for argv in (
            ["--execution-engine", "visitor", "prog.lg", "a", "b"],
            ["prog.lg", "a", "--execution-engine", "visitor", "b"],
        ):
            with self.subTest(argv=argv):
                args = parser.parse_intermixed_args(argv)
                self.assertEqual(args.script, "prog.lg")
                self.assertEqual(args.script_args, ["a", "b"])
                self.assertEqual(args.execution_engine, "visitor")
        args = parser.parse_intermixed_args(["prog.lg", "--", "--not-a-flag"])
        self.assertEqual(args.script_args, ["--not-a-flag"])

    def test_main_passes_script_args(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            script = Path(td, "args.lg")
            script.write_text("proclaim argv;", encoding="utf-8")
            buf = io.StringIO()
            with mock.patch.object(sys, "argv", ["logos", str(script), "x", "y"]), redirect_stdout(
                buf
            ):
                cli.main()
            self.assertIn('["x", "y"]', buf.getvalue())

    def test_legacy_reexports_are_gone(self) -> None:
        for name in ("Lark", "os", "sys", "ctypes"):
            self.assertNotIn(name, cli.__all__)


class ScrollModeTests(unittest.TestCase):
    def test_scroll_mode_must_be_holy_int(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            std = logos_lang.StdLib(td)
            for mode in (True, False, 1.9, "1"):
                with self.subTest(mode=mode):
                    with self.assertRaisesRegex(logos_lang.LogosError, "Invalid scroll mode"):
                        std._open("x.txt", mode)  # type: ignore[arg-type]
            fd = std._open("x.txt", 1)
            self.assertGreater(fd, 0)
            std.close_all()


if __name__ == "__main__":
    unittest.main()
