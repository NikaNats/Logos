import * as path from "path";
import {
  commands,
  ExtensionContext,
  ProcessExecution,
  Task,
  TaskPanelKind,
  TaskRevealKind,
  tasks,
  TaskScope,
  Uri,
  window,
  workspace,
} from "vscode";
import { LanguageClient } from "vscode-languageclient/node";

import { findPython, pythonCandidates, PythonCommand } from "./python";

let client: LanguageClient | undefined;
let python: PythonCommand | undefined;

export async function activate(context: ExtensionContext): Promise<void> {
  context.subscriptions.push(
    commands.registerCommand("logos.run", (uri?: Uri) => runFile(context, uri)),
    commands.registerCommand("logos.repl", () => startLogos(context, "Confessional", [])),
    commands.registerCommand("logos.restartServer", () => restart(context)),
    workspace.onDidGrantWorkspaceTrust(() => restart(context)),
    workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration("logos.pythonPath")) {
        void restart(context);
      }
    })
  );
  await restart(context);
}

export async function deactivate(): Promise<void> {
  await client?.stop();
}

function launcher(context: ExtensionContext): string {
  return context.asAbsolutePath(path.join("server", "launch.py"));
}

async function locatePython(): Promise<PythonCommand | undefined> {
  // A .venv from an untrusted folder is a program its author chose; do not start it.
  const folders = workspace.isTrusted ? workspace.workspaceFolders ?? [] : [];
  const roots = folders.map((folder) => folder.uri.fsPath);
  const configured = workspace.getConfiguration("logos").get<string>("pythonPath", "");
  python = await findPython(pythonCandidates(configured, roots, process.platform));
  if (!python) {
    void offerPython(configured);
  }
  return python;
}

async function offerPython(configured: string): Promise<void> {
  const message = configured
    ? `Logos: "${configured}" (logos.pythonPath) is not Python 3.12 or newer.`
    : "Logos needs Python 3.12 or newer to check and run programs, and none was found.";
  const settings = "Choose Python…";
  const download = "Get Python";
  const choice = await window.showErrorMessage(message, settings, download);
  if (choice === settings) {
    await commands.executeCommand("workbench.action.openSettings", "logos.pythonPath");
  } else if (choice === download) {
    await commands.executeCommand("vscode.open", Uri.parse("https://www.python.org/downloads/"));
  }
}

async function restart(context: ExtensionContext): Promise<void> {
  const previous = client;
  client = undefined;
  await previous?.stop().catch(() => undefined);

  const found = await locatePython();
  if (!found) {
    return; // syntax highlighting still works
  }
  const [command, ...args] = found;
  client = new LanguageClient(
    "logos",
    "Logos",
    { command, args: [...args, "-X", "utf8", launcher(context), "lsp"] },
    {
      documentSelector: [
        { scheme: "file", language: "logos" },
        { scheme: "untitled", language: "logos" },
      ],
    }
  );
  try {
    await client.start();
  } catch {
    const show = "Show Output";
    const failed = client;
    void window
      .showErrorMessage("Logos: the language server did not start.", show)
      .then((choice) => choice === show && failed.outputChannel.show());
  }
}

async function runFile(context: ExtensionContext, uri?: Uri): Promise<void> {
  let document = uri
    ? await workspace.openTextDocument(uri)
    : window.activeTextEditor?.document;
  if (!document || document.languageId !== "logos") {
    void window.showInformationMessage("Logos: open a .lg file to run it.");
    return;
  }
  if (document.isUntitled || document.isDirty) {
    const wasUntitled = document.isUntitled;
    if (!(await document.save())) {
      return;
    }
    if (wasUntitled) {
      // Saving gave it a file, which is a new document in the same editor.
      document = window.activeTextEditor?.document ?? document;
    }
  }
  const file = document.uri.fsPath;
  const flags = workspace.getConfiguration("logos", document.uri).get<string[]>("runArguments", []);
  await startLogos(context, path.basename(file), [...flags, file], path.dirname(file));
}

/** Runs the interpreter in the terminal panel, where `supplicate` can be answered. */
async function startLogos(
  context: ExtensionContext,
  name: string,
  args: string[],
  cwd?: string
): Promise<void> {
  const found = python ?? (await locatePython());
  if (!found) {
    return;
  }
  const [command, ...prefix] = found;
  const execution = new ProcessExecution(
    command,
    [...prefix, "-X", "utf8", launcher(context), "run", ...args],
    { cwd: cwd ?? workspace.workspaceFolders?.[0]?.uri.fsPath }
  );
  const task = new Task({ type: "logos", name }, TaskScope.Workspace, name, "Logos", execution);
  task.presentationOptions = {
    reveal: TaskRevealKind.Always,
    panel: TaskPanelKind.Dedicated,
    clear: true,
    focus: true,
  };
  await tasks.executeTask(task);
}
