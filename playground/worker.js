// Runs the unmodified `logos` command on Pyodide. A worker, so that a program that never ends
// can be stopped by discarding it.
import { loadPyodide } from "https://cdn.jsdelivr.net/npm/pyodide@314.0.8/pyodide.mjs";

const say = (kind, text) => postMessage({ kind, text });

async function prepare() {
  const [pyodide, runtime] = await Promise.all([
    loadPyodide(),
    fetch("runtime.zip").then((reply) => {
      if (!reply.ok) throw new Error(`runtime.zip: ${reply.status}`);
      return reply.arrayBuffer();
    }),
  ]);
  pyodide.unpackArchive(runtime, "zip", { extractDir: "/runtime" });
  pyodide.setStdout({ batched: (line) => say("out", line) });
  pyodide.setStderr({ batched: (line) => say("err", line) });
  pyodide.runPython(`
import os, sys
sys.path.insert(0, "/runtime")
os.makedirs("/work", exist_ok=True)
os.chdir("/work")
# The browser's stack is shallower than a terminal's.
os.environ["LOGOS_MAX_RECURSION"] = "200"
from logos_lang.cli import main

def run(source):
    with open("program.lg", "w", encoding="utf-8") as script:
        script.write(source)
    sys.argv = ["logos", "program.lg"]
    try:
        main()
    except SystemExit as end:
        return end.code or 0
    finally:
        sys.stdout.flush()
        sys.stderr.flush()
    return 0
`);
  return pyodide;
}

const ready = prepare();
ready.then(
  () => say("ready"),
  (error) => say("broken", String(error.message ?? error)),
);

onmessage = async ({ data }) => {
  const pyodide = await ready;
  const answers = data.answers ? data.answers.split("\n") : [];
  pyodide.setStdin({ stdin: () => answers.shift() ?? null });
  try {
    postMessage({ kind: "done", code: pyodide.globals.get("run")(data.source) });
  } catch (error) {
    say("broken", String(error.message ?? error).split("\n").at(-2) ?? String(error));
  }
};
