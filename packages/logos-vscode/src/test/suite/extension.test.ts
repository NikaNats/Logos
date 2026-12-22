import * as assert from "assert";
import { suite, test } from "mocha";
import * as vscode from "vscode";

const EXTENSION_ID = "Theophilus.logos-lang";

async function until<T>(read: () => T | undefined, what: string): Promise<T> {
  const deadline = Date.now() + 20_000;
  while (Date.now() < deadline) {
    const value = read();
    if (value !== undefined) {
      return value;
    }
    await new Promise((resolve) => setTimeout(resolve, 100));
  }
  throw new Error(`Timed out waiting for ${what}`);
}

suite("Logos Extension Host", () => {
  test("Logos language and commands are registered", async () => {
    assert.ok((await vscode.languages.getLanguages()).includes("logos"));
    await vscode.extensions.getExtension(EXTENSION_ID)?.activate();
    const commands = await vscode.commands.getCommands(true);
    for (const command of ["logos.run", "logos.repl", "logos.restartServer"]) {
      assert.ok(commands.includes(command), command);
    }
  }).timeout(30_000);

  // Needs Python 3.12+ and the bundled server (`npm run bundle:server`).
  test("the language server reports problems", async () => {
    const document = await vscode.workspace.openTextDocument({
      language: "logos",
      content: "inscribe prayers = 1;\nproclaim prayrs;\n",
    });
    await vscode.window.showTextDocument(document);
    const [problem] = await until(() => {
      const found = vscode.languages.getDiagnostics(document.uri);
      return found.length > 0 ? found : undefined;
    }, "diagnostics");
    assert.match(problem?.message ?? "", /Unknown spirit 'prayrs'[^]*did you mean 'prayers'/);
  }).timeout(30_000);
});
