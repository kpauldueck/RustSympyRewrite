// Runs rsympy away from the page, which stays usable meanwhile.
import init, * as rsympy from "./pkg/rsympy_browser.js";

const started = init().then(() => rsympy.start(5));

onmessage = async ({ data: { id, name, args } }) => {
  await started;
  try {
    postMessage({ id, answer: rsympy[name](...args) });
  } catch (e) {
    // A text is an error of rsympy's. Anything else, such as a full stack
    // ("Maximum call stack size exceeded"), has stopped the program in the
    // middle: this worker must not be used again.
    const broken = typeof e !== "string";
    postMessage({ id, error: String(e), broken });
  }
};
