"""What scripts/build_playground.py publishes: the packed interpreter runs the examples."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

from scripts import build_playground


class PlaygroundTests(unittest.TestCase):
    def test_the_site_holds_all_that_the_page_needs(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            site = Path(folder) / "site"
            with mock.patch.object(build_playground, "SITE", site), mock.patch("builtins.print"):
                build_playground.main()
            content = json.loads((site / "content.json").read_text(encoding="utf-8"))
            self.assertIn("mystery", content["words"])
            self.assertIn("measure", content["words"])

            runtime = Path(folder) / "runtime"
            with zipfile.ZipFile(site / "runtime.zip") as archive:
                archive.extractall(runtime)
            start = (
                f"import sys; sys.path.insert(0, {str(runtime)!r}); import logos_lang; "
                f"assert logos_lang.__file__.startswith({str(runtime)!r}); "
                "from logos_lang.cli import main; sys.argv = ['logos', 'program.lg']; main()"
            )
            for program in content["programs"]:
                with self.subTest(program=program["title"]):
                    (Path(folder) / "program.lg").write_text(program["source"], encoding="utf-8")
                    result = subprocess.run(
                        # -I -S: nothing but the packed packages can be imported.
                        [sys.executable, "-I", "-S", "-X", "utf8", "-c", start],
                        cwd=folder,
                        input=program["answers"],
                        capture_output=True,
                        encoding="utf-8",
                        timeout=60,
                        check=False,
                    )
                    self.assertEqual((result.returncode, result.stderr), (0, ""))
                    self.assertIn("☩", result.stdout)


if __name__ == "__main__":
    unittest.main()
