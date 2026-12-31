// Cuts the program that build.sh made in two: what the problems in
// problems.txt call, and the rest, which the page only loads if a problem needs
// it. Needs Node.js 24 or newer, and `wasm-split` of Binaryen
// (https://github.com/WebAssembly/binaryen/releases). Takes some minutes.
//
//     node split.mjs [problems, one in each line]
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { Worker, isMainThread, workerData } from "node:worker_threads";
import "./parts.js";

const program = new URL("./pkg/rsympy_browser_bg.wasm", import.meta.url).pathname;

if (isMainThread) await split();
else await record(workerData);

async function split() {
  const module = new WebAssembly.Module(readFileSync(program));
  if (WebAssembly.Module.imports(module).some((i) => i.module.startsWith("placeholder")))
    throw new Error("it is cut in two already: run build.sh first");
  const file = process.argv[2] ?? new URL("./problems.txt", import.meta.url).pathname;
  const problems = readFileSync(file, "utf8").split("\n").filter((line) => line);
  const dir = mkdtempSync(join(tmpdir(), "rsympy-"));
  const [counting, profile] = [join(dir, "counting.wasm"), join(dir, "profile")];
  // (all that the program uses; without this one, engines refuse the result)
  const run = (...args) =>
    execFileSync("wasm-split", ["--all-features", "--disable-custom-descriptors", ...args]);
  run("--instrument", program, "-o", counting);
  const n = Math.min(availableParallelism(), 8);
  const profiles = await Promise.all(Array.from({ length: n }, (_, i) => {
    const mine = problems.filter((_, k) => k % n === i);
    const out = `${profile}${i}`;
    return new Promise((resolve, reject) => {
      const worker = new Worker(new URL(import.meta.url), {
        workerData: { counting, problems: mine, out },
      });
      worker.on("error", reject);
      worker.on("exit", (code) => (code ? reject(new Error(`exit ${code}`)) : resolve(out)));
    });
  }));
  run("--merge-profiles", ...profiles, "-o", profile);
  const rest = new URL("./pkg/rest.wasm", import.meta.url).pathname;
  const first = join(dir, "first.wasm");
  run(program, `--profile=${profile}`, "-o1", first, "-o2", rest, "--export-prefix=%");
  writeFileSync(program, readFileSync(first));
  rmSync(dir, { recursive: true });
}

// Which functions these problems call.
async function record({ counting, problems, out }) {
  const { default: init, ...rsympy } = await import("./pkg/rsympy_browser.js");
  const wasm = await init({ module_or_path: readFileSync(counting) });
  rsympy.start(3);
  for (const text of problems) {
    for (const [name, ...args] of [["evaluated", text], ["simplified", text], ["same", text, text]]) {
      try {
        rsympy[name](...args);
      } catch (e) {
        // (errors of rsympy's are texts, and part of what is recorded)
        if (typeof e !== "string") throw new Error(`${name} ${text}: ${e}`);
      }
    }
  }
  const size = wasm.__write_profile(0, 0);
  const at = wasm.__wbindgen_malloc(size, 1);
  wasm.__write_profile(at, size);
  writeFileSync(out, new Uint8Array(wasm.memory.buffer, at, size));
}
