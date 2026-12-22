// Plain-Node unit tests; run with `npm run test:unit` (no VS Code needed).
import * as assert from "assert";

import { findPython, isSupported, pythonCandidates, PythonCommand } from "../../python";

suite("pythonCandidates", () => {
  test("a configured path is the only candidate", () => {
    assert.deepStrictEqual(pythonCandidates(" /opt/python ", ["/work"], "linux"), [["/opt/python"]]);
  });

  test("workspace environments come before installed Pythons", () => {
    assert.deepStrictEqual(pythonCandidates("", ["/work"], "linux"), [
      ["/work/.venv/bin/python"],
      ["python3"],
      ["python"],
    ]);
    assert.deepStrictEqual(pythonCandidates("", ["C:\\work"], "win32"), [
      ["C:\\work\\.venv\\Scripts\\python.exe"],
      ["py", "-3"],
      ["python"],
      ["python3"],
    ]);
  });
});

suite("findPython", () => {
  test("versions are compared as numbers", () => {
    assert.ok(isSupported("3.12\n"));
    assert.ok(isSupported("3.14"));
    assert.ok(isSupported("4.0"));
    assert.ok(!isSupported("3.9"));
    assert.ok(!isSupported("Python was not found"));
  });

  test("skips commands that are missing or too old", async () => {
    const versions: Record<string, string | undefined> = { python3: "3.9", python: "3.13" };
    const candidates: PythonCommand[] = [["absent"], ["python3"], ["python"]];
    const found = await findPython(candidates, async ([command]) => versions[command]);
    assert.deepStrictEqual(found, ["python"]);
    assert.strictEqual(await findPython([["absent"]], async () => undefined), undefined);
  });
});
