// Runs rsympy away from the page, which stays usable meanwhile.
import { missing, whenNeeded } from "./parts.js";
import init, * as rsympy from "./pkg/rsympy_browser.js";

whenNeeded(() => {
  const request = new XMLHttpRequest();
  request.open("GET", new URL("./pkg/rest.wasm", import.meta.url), false);
  request.responseType = "arraybuffer";
  request.send();
  if (request.status !== 200) throw new Error(`status ${request.status}`);
  return request.response;
});

const program = fetch(new URL("./pkg/rsympy_browser_bg.wasm", import.meta.url));
const started = WebAssembly.compileStreaming(program)
  .then((module) => init({ module_or_path: module }))
  .then(() => rsympy.start(5));

onmessage = async ({ data: { id, name, args } }) => {
  try {
    await started;
    postMessage({ id, answer: rsympy[name](...args) });
  } catch (e) {
    // A text is an error of rsympy's. Anything else, such as a full stack
    // ("Maximum call stack size exceeded"), has stopped the program in the
    // middle: this worker must not be used again.
    const broken = typeof e !== "string";
    postMessage({ id, error: String(missing ?? e), broken });
  }
};
