const $ = (id) => document.getElementById(id);
const code = $("code"), ink = $("ink"), output = $("output"), run = $("run");
const status = $("status"), gloss = $("gloss"), examples = $("examples");

// Words the language gives its own meaning: { word: { usage, meaning, origin } }.
const { words, programs } = await (await fetch("content.json")).json();

// --- The interpreter ---

const MOST_LINES = 5000;
let worker, ready = false, running = false, waiting = false, lines = 0, began = 0;

function tell(text, failed = false) {
  status.textContent = text;
  status.classList.toggle("failed", failed);
}

function summon() {
  ready = false;
  worker = new Worker("worker.js", { type: "module" });
  worker.onmessage = ({ data }) => hear[data.kind](data);
  worker.onerror = () => hear.broken({ text: "the interpreter could not be loaded" });
}

const hear = {
  ready() {
    ready = true;
    if (waiting) start();
    else tell("Ready. Ctrl+Enter runs the program.");
  },
  out: ({ text }) => show(text, false),
  err: ({ text }) => show(text, true),
  done({ code }) {
    finish();
    const took = ((performance.now() - began) / 1000).toFixed(2);
    tell(code ? "The program ended with an error." : `Finished in ${took} s.`, Boolean(code));
  },
  broken({ text }) {
    finish();
    worker.terminate();
    tell(`The interpreter stopped: ${text}. Run the program to start it again.`, true);
    worker = null;
  },
};

function show(text, isError) {
  if (!running) return;
  lines += 1;
  if (lines > MOST_LINES) {
    stop(`Stopped after ${MOST_LINES.toLocaleString("en")} lines of output.`);
    return;
  }
  const atEnd = output.scrollTop + output.clientHeight >= output.scrollHeight - 4;
  const last = output.lastElementChild;
  if (isError && last?.tagName === "PRE") {
    last.textContent += `\n${text}`;
  } else {
    const line = document.createElement(isError ? "pre" : "p");
    if (!isError && text.startsWith("☩ ")) {
      const cross = document.createElement("span");
      cross.className = "cross";
      cross.textContent = "☩";
      line.append(cross, text.slice(2));
    } else {
      line.textContent = text || "\u00a0";
    }
    output.append(line);
  }
  if (atEnd) output.scrollTop = output.scrollHeight;
}

function start() {
  if (!worker) summon();
  run.disabled = false;
  run.textContent = "Stop";
  if (!ready) {
    waiting = true;
    tell("Preparing the interpreter. The program runs as soon as it is ready.");
    return;
  }
  waiting = false;
  running = true;
  lines = 0;
  began = performance.now();
  output.replaceChildren();
  tell("Running.");
  worker.postMessage({ source: code.value, answers: $("answers").value });
}

function finish() {
  running = waiting = false;
  run.disabled = false;
  run.textContent = "Run";
}

function stop(reason) {
  const loading = !ready;
  finish();
  tell(reason);
  if (loading) return;
  // Python cannot be interrupted from outside, so its worker is replaced.
  worker.terminate();
  summon();
  ready = false;
  hearQuietly(reason);
}

function hearQuietly(reason) {
  const replaced = worker;
  replaced.addEventListener("message", ({ data }) => {
    if (data.kind === "ready" && !running && worker === replaced) tell(`${reason} Ready to run again.`);
  });
}

const toggle = () => (running || waiting ? stop("Stopped.") : start());
run.addEventListener("click", toggle);

// --- The page: rubrics in red, the rest in ink ---

const TOKEN = /(\/\/.*|#.*)|("(?:[^"\\\n]|\\.)*"?)|([\p{L}_][\p{L}\p{M}\p{N}_]*)/gu;

function colour() {
  const text = code.value;
  const parts = [];
  let at = 0;
  for (const match of text.matchAll(TOKEN)) {
    const kind = match[1] ? "note" : match[3] && Object.hasOwn(words, match[3]) ? "rubric" : null;
    if (!kind) continue;
    const span = document.createElement("span");
    span.className = kind;
    span.textContent = match[0];
    parts.push(text.slice(at, match.index), span);
    at = match.index + match[0].length;
  }
  ink.replaceChildren(...parts, `${text.slice(at)}\n`);
  follow();
}

function follow() {
  ink.scrollTop = code.scrollTop;
  ink.scrollLeft = code.scrollLeft;
}

let glossed = "";
function explain() {
  const at = code.selectionStart;
  let word = "";
  for (const match of code.value.matchAll(TOKEN)) {
    if (match.index > at) break;
    if (match[3] && at <= match.index + match[0].length) word = match[3];
  }
  if (word === glossed || !Object.hasOwn(words, word)) return;
  glossed = word;
  const { usage, meaning, origin } = words[word];
  const line = (text, name) => {
    const p = document.createElement("p");
    if (name) p.className = name;
    p.append(text);
    return p;
  };
  const written = document.createElement("code");
  written.textContent = usage;
  gloss.replaceChildren(line(written), line(meaning), ...(origin ? [line(origin, "origin")] : []));
}

code.addEventListener("input", () => {
  colour();
  if (location.hash) history.replaceState(null, "", location.pathname);
});
code.addEventListener("scroll", follow);
document.addEventListener("selectionchange", () => document.activeElement === code && explain());
document.addEventListener("keydown", (event) => {
  if (event.key === "Enter" && (event.ctrlKey || event.metaKey)) {
    event.preventDefault();
    if (!running && !waiting) start();
  } else if (event.key === "Enter" && event.target === code && !event.isComposing) {
    // Keep the indentation, one step deeper after an opening brace.
    const line = code.value.slice(0, code.selectionStart).split("\n").at(-1);
    const deeper = line.trimEnd().endsWith("{") ? "    " : "";
    event.preventDefault();
    // Unlike setRangeText, this leaves undo working.
    document.execCommand("insertText", false, `\n${line.match(/^\s*/)[0]}${deeper}`);
  }
});

function open(source) {
  code.value = source;
  code.scrollTop = code.scrollLeft = 0;
  colour();
}

// --- Examples and links ---

for (const [index, { title }] of programs.entries()) examples.add(new Option(title, index));
examples.addEventListener("change", () => {
  const { source, answers } = programs[examples.value];
  history.replaceState(null, "", location.pathname);
  open(source);
  $("answers").value = answers ?? "";
  $("asking").open = Boolean(answers);
  if (running) stop("Stopped.");
  start();
});

const encode = (text) =>
  btoa(String.fromCharCode(...new TextEncoder().encode(text)))
    .replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
const decode = (text) =>
  new TextDecoder("utf-8", { fatal: true }).decode(
    Uint8Array.from(atob(text.replaceAll("-", "+").replaceAll("_", "/")), (c) => c.charCodeAt(0)),
  );

$("share").addEventListener("click", async () => {
  history.replaceState(null, "", `#code=${encode(code.value)}`);
  try {
    await navigator.clipboard.writeText(location.href);
    tell("Link copied. It holds the whole program.");
  } catch {
    tell("The link is in the address bar. It holds the whole program.");
  }
});

let shared = null;
try {
  shared = location.hash.startsWith("#code=") ? decode(location.hash.slice(6)) : null;
} catch {
  tell("This link is damaged, so the first example is shown instead.", true);
}

summon();
run.disabled = false;
if (shared === null) {
  open(programs[0].source);
  start();
} else {
  // Someone else's program waits to be read before it runs.
  examples.add(new Option("From a link", ""), 0);
  examples.selectedIndex = 0;
  open(shared);
}
