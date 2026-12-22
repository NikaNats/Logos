"""The language server as the VS Code extension starts it, over real JSON-RPC."""

from __future__ import annotations

import json
import queue
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
LSP_PATH = ROOT / "packages" / "logos-vscode" / "server" / "launch.py"


class _LspProcessClient:
    def __init__(self) -> None:
        self._proc = subprocess.Popen(
            [sys.executable, str(LSP_PATH), "lsp"],
            cwd=str(ROOT),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._messages: "queue.Queue[dict[str, Any]]" = queue.Queue()
        self._reader = threading.Thread(target=self._read_loop, daemon=True)
        self._reader.start()

    def _read_loop(self) -> None:
        assert self._proc.stdout is not None
        stdout = self._proc.stdout

        while True:
            line = stdout.readline()
            if not line:
                return

            headers: dict[str, str] = {}
            while line not in {b"\r\n", b"\n", b""}:
                text = line.decode("ascii", errors="ignore")
                if ":" in text:
                    key, value = text.split(":", 1)
                    headers[key.strip().lower()] = value.strip()
                line = stdout.readline()
                if not line:
                    return

            try:
                length = int(headers.get("content-length", "0"))
            except ValueError:
                continue
            if length <= 0:
                continue

            body = stdout.read(length)
            if not body:
                return
            try:
                payload = json.loads(body.decode("utf-8"))
            except Exception:
                continue
            if isinstance(payload, dict):
                self._messages.put(payload)

    def send(self, payload: dict[str, Any]) -> None:
        assert self._proc.stdin is not None
        body = json.dumps(payload).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        self._proc.stdin.write(header)
        self._proc.stdin.write(body)
        self._proc.stdin.flush()

    def wait_for(
        self,
        predicate: Callable[[dict[str, Any]], bool],
        *,
        timeout: float = 8.0,
    ) -> dict[str, Any]:
        deadline = time.time() + timeout
        observed: list[dict[str, Any]] = []

        while time.time() < deadline:
            if self._proc.poll() is not None:
                break
            try:
                msg = self._messages.get(timeout=0.1)
            except queue.Empty:
                continue
            if predicate(msg):
                return msg
            observed.append(msg)

        stderr_text = ""
        if self._proc.poll() is not None and self._proc.stderr is not None:
            try:
                stderr_text = self._proc.stderr.read().decode("utf-8", errors="ignore")
            except Exception:
                stderr_text = ""
        raise AssertionError(
            "Timed out waiting for expected LSP payload. "
            f"Observed={observed[-3:] if observed else []}; stderr={stderr_text!r}"
        )

    def close(self) -> None:
        try:
            self.send({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": None})
        except Exception:
            pass
        try:
            self.send({"jsonrpc": "2.0", "method": "exit", "params": None})
        except Exception:
            pass

        try:
            self._proc.wait(timeout=5)  # it ends by itself once told to exit
        except subprocess.TimeoutExpired:
            self._proc.kill()
            self._proc.wait()
        for stream in (self._proc.stdin, self._proc.stdout, self._proc.stderr):
            if stream is not None:
                stream.close()


class LspJsonRpcIntegrationTests(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.uri = (self.folder / "case.lg").as_uri()
        self.client = _LspProcessClient()
        self.addCleanup(self.client.close)
        self._id = 0
        result = self.request(
            "initialize", {"processId": None, "rootUri": None, "capabilities": {}}
        )
        self.capabilities = result["capabilities"]
        self.notify("initialized", {})

    def notify(self, method: str, params: dict[str, Any]) -> None:
        self.client.send({"jsonrpc": "2.0", "method": method, "params": params})

    def request(self, method: str, params: dict[str, Any]) -> Any:
        self._id += 1
        wanted = self._id
        self.client.send({"jsonrpc": "2.0", "id": wanted, "method": method, "params": params})
        answer = self.client.wait_for(lambda m: m.get("id") == wanted)
        self.assertNotIn("error", answer)
        return answer["result"]

    def open(self, text: str) -> list[dict[str, Any]]:
        document = {"uri": self.uri, "languageId": "logos", "version": 1, "text": text}
        self.notify("textDocument/didOpen", {"textDocument": document})
        return self.problems()

    def change(self, text: str, version: int) -> None:
        self.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": self.uri, "version": version},
                "contentChanges": [{"text": text}],
            },
        )

    def problems(self) -> list[dict[str, Any]]:
        message = self.client.wait_for(
            lambda m: m.get("method") == "textDocument/publishDiagnostics"
            and m["params"]["uri"] == self.uri
        )
        return list(message["params"]["diagnostics"])

    def at(self, line: int, character: int) -> dict[str, Any]:
        return {
            "textDocument": {"uri": self.uri},
            "position": {"line": line, "character": character},
        }

    def test_problems_follow_edits_and_leave_with_the_document(self) -> None:
        (problem,) = self.open('mystery main() { inscribe x: HolyInt = "no"; } amen')
        self.assertIn("Type mismatch", problem["message"])
        self.assertIn("Counsel: ", problem["message"])
        # Only the last of several quick edits is examined.
        self.change("mystery main() { inscribe x: HolyInt = ", 2)
        self.change("mystery main() { inscribe x: HolyInt = 7; } amen", 3)
        self.assertEqual(self.problems(), [])
        self.change("proclaim x;", 4)
        self.assertEqual(len(self.problems()), 1)
        self.notify("textDocument/didClose", {"textDocument": {"uri": self.uri}})
        self.assertEqual(self.problems(), [])

    def test_positions_are_utf16(self) -> None:
        (problem,) = self.open('proclaim "\U0001f54a" + oops;')  # a dove: two UTF-16 units
        self.assertEqual(problem["range"]["start"], {"line": 0, "character": 16})
        found = self.request("textDocument/hover", self.at(0, 9))
        self.assertIsNone(found)

    def test_quick_fix(self) -> None:
        (problem,) = self.open("inscribe prayers = 1;\nproclaim prayrs;")
        (action,) = self.request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": self.uri},
                "range": problem["range"],
                "context": {"diagnostics": [problem]},
            },
        )
        (edit,) = action["edit"]["changes"][self.uri]
        self.assertEqual((edit["newText"], edit["range"]), ("prayers", problem["range"]))

    def test_navigation(self) -> None:
        (self.folder / "choir.lg").write_text(
            "mystery sing(line, times) { proclaim line; } amen\n", encoding="utf-8"
        )
        self.open(
            'tradition "choir.lg" as Choir;\n'
            "inscribe n = 1;\n"
            "Choir.sing(n, n);\n"
            "icon Monk { name: Text; } amen\n"
        )
        place = self.request("textDocument/definition", self.at(2, 7))
        self.assertTrue(place["uri"].endswith("/choir.lg"), place)
        self.assertEqual(place["range"]["start"], {"line": 0, "character": 8})

        uses = self.request(
            "textDocument/references",
            {**self.at(1, 9), "context": {"includeDeclaration": True}},
        )
        self.assertEqual([u["range"]["start"]["line"] for u in uses], [1, 2, 2])

        outline = self.request(
            "textDocument/documentSymbol", {"textDocument": {"uri": self.uri}}
        )
        self.assertEqual([s["name"] for s in outline], ["Choir", "n", "Monk"])
        self.assertEqual(outline[2]["children"][0]["name"], "name")

        help_ = self.request("textDocument/signatureHelp", self.at(2, 14))
        self.assertEqual(help_["signatures"][0]["label"], "sing(line, times)")
        self.assertEqual(help_["activeParameter"], 1)

    def test_completion_survives_a_half_written_line(self) -> None:
        self.open('tradition "std:numeri" as N;\nmystery f(prayers) {\n\n} amen\n')
        self.change('tradition "std:numeri" as N;\nmystery f(prayers) {\n  N.\n} amen\n', 2)
        self.assertEqual(len(self.problems()), 1)
        members = self.request("textDocument/completion", self.at(2, 4))
        self.assertIn("max", [item["label"] for item in members])
        names = self.request("textDocument/completion", self.at(2, 2))
        self.assertIn("prayers", [item["label"] for item in names])

    def test_completing_a_book_replaces_the_whole_path(self) -> None:
        self.open('tradition "std:ps";')
        items = self.request("textDocument/completion", self.at(0, 17))
        psalms = next(item for item in items if item["label"] == "std:psalms")
        self.assertEqual(psalms["textEdit"]["range"]["start"]["character"], 11)

    def test_colours_and_type_hints(self) -> None:
        self.open("inscribe a = 1;")
        data = self.request(
            "textDocument/semanticTokens/full", {"textDocument": {"uri": self.uri}}
        )["data"]
        kinds = self.capabilities["semanticTokensProvider"]["legend"]["tokenTypes"]
        tokens = [data[i : i + 5] for i in range(0, len(data), 5)]
        self.assertEqual(
            [(delta, length, kinds[kind]) for _, delta, length, kind, _ in tokens],
            [(0, 8, "keyword"), (9, 1, "variable"), (4, 1, "number")],
        )
        whole = {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}
        (hint,) = self.request(
            "textDocument/inlayHint", {"textDocument": {"uri": self.uri}, "range": whole}
        )
        self.assertEqual((hint["label"], hint["position"]["character"]), (": HolyInt", 10))


class LauncherTests(unittest.TestCase):
    def _launch(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-X", "utf8", str(LSP_PATH), *args],
            capture_output=True, text=True, encoding="utf-8", timeout=60,
        )

    def test_run_executes_a_program(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "prog.lg"
            script.write_text("proclaim argv;", encoding="utf-8")
            done = self._launch("run", str(script), "a")
        self.assertEqual(done.stdout.strip(), '☩ ["a"]', done.stderr)

    def test_other_commands_are_refused(self) -> None:
        self.assertIn("usage:", self._launch("sing").stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
