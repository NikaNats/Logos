import * as fs from "fs";
import * as path from "path";
import Mocha from "mocha";

export async function run(): Promise<void> {
  const mocha = new Mocha({
    ui: "tdd",
    color: true,
  });

  const testsRoot = path.resolve(__dirname);
  const files = fs
    .readdirSync(testsRoot, { recursive: true, encoding: "utf8" })
    .filter((file) => file.endsWith(".test.js"));
  files.forEach((file) => mocha.addFile(path.resolve(testsRoot, file)));

  await new Promise<void>((resolve, reject) => {
    mocha.run((failures) => {
      if (failures > 0) {
        reject(new Error(`${failures} extension host tests failed.`));
      } else {
        resolve();
      }
    });
  });
}
