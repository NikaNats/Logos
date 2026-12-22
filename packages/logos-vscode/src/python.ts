// Finding a Python that can run Logos. Free of any `vscode` import, so it is unit-tested
// in plain Node.
import { execFile } from "child_process";
import * as path from "path";

export const MINIMUM_PYTHON: readonly [number, number] = [3, 12];

/** A command that starts Python, e.g. `["py", "-3"]`. */
export type PythonCommand = readonly [string, ...string[]];

/** Commands worth trying, best first. A configured path is the only candidate. */
export function pythonCandidates(
  configured: string,
  workspaceRoots: readonly string[],
  platform: NodeJS.Platform
): PythonCommand[] {
  if (configured.trim()) {
    return [[configured.trim()]];
  }
  const windows = platform === "win32";
  const join = windows ? path.win32.join : path.posix.join;
  const environments = workspaceRoots.map(
    (root): PythonCommand =>
      windows
        ? [join(root, ".venv", "Scripts", "python.exe")]
        : [join(root, ".venv", "bin", "python")]
  );
  const installed: PythonCommand[] = windows
    ? [["py", "-3"], ["python"], ["python3"]]
    : [["python3"], ["python"]];
  return [...environments, ...installed];
}

export function isSupported(version: string): boolean {
  const match = /^(\d+)\.(\d+)/.exec(version.trim());
  if (!match) {
    return false;
  }
  const major = Number(match[1]);
  const minor = Number(match[2]);
  return major > MINIMUM_PYTHON[0] || (major === MINIMUM_PYTHON[0] && minor >= MINIMUM_PYTHON[1]);
}

function versionOf([command, ...args]: PythonCommand): Promise<string | undefined> {
  const script = "import sys; print('%d.%d' % sys.version_info[:2])";
  return new Promise((resolve) => {
    execFile(command, [...args, "-c", script], { timeout: 10_000 }, (error, stdout) =>
      resolve(error ? undefined : stdout)
    );
  });
}

/** The first candidate that starts and is new enough. */
export async function findPython(
  candidates: readonly PythonCommand[],
  probe: (command: PythonCommand) => Promise<string | undefined> = versionOf
): Promise<PythonCommand | undefined> {
  for (const candidate of candidates) {
    const version = await probe(candidate);
    if (version !== undefined && isSupported(version)) {
      return candidate;
    }
  }
  return undefined;
}
