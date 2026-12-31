// calc("evaluated", "integrate(x**2, x)") is a promise of the answer.
let worker, next = 0;
const waiting = new Map();

function start() {
  worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  worker.onmessage = ({ data: { id, answer, error, broken } }) => {
    const { resolve, reject } = waiting.get(id);
    waiting.delete(id);
    if (error === undefined) resolve(answer);
    else reject(new Error(error));
    if (broken) restart();
  };
}

// The compiled code is kept by the browser, so this takes little time.
function restart() {
  worker.terminate();
  for (const { reject } of waiting.values()) reject(new Error("rsympy was started again"));
  waiting.clear();
  start();
}

export function calc(name, ...args) {
  if (!worker) start();
  return new Promise((resolve, reject) => {
    waiting.set(++next, { resolve, reject });
    worker.postMessage({ id: next, name, args });
  });
}
