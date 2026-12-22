// Copies Logos and its (pure-Python) dependencies into server/libs, so that a packaged
// extension needs nothing installed but Python itself.
import { execFileSync } from "node:child_process";
import { readdirSync, rmSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const extension = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const target = join(extension, "server", "libs");
const project = resolve(extension, "..", "..");
const uv = (args, options) => execFileSync("uv", args, { cwd: project, ...options });
const install = ["pip", "install", "--python-version", "3.12", "--no-deps", "--target", target];

rmSync(target, { recursive: true, force: true });
// The versions in uv.lock are the ones the tests ran with.
const locked = uv(
  ["export", "--locked", "--extra", "lsp", "--no-dev", "--no-emit-project", "--no-header"],
  { encoding: "utf8", stdio: ["ignore", "pipe", "inherit"] }
);
uv([...install, "--requirement", "-"], { input: locked, stdio: ["pipe", "inherit", "inherit"] });
uv([...install, project], { stdio: "inherit" });
rmSync(join(target, "bin"), { recursive: true, force: true });

const compiled = readdirSync(target, { recursive: true }).filter((f) => /\.(so|pyd|dylib)$/.test(f));
if (compiled.length > 0) {
  throw new Error(`Bundled libraries must run on every platform, but found: ${compiled.join(", ")}`);
}
