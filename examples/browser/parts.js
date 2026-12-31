// What a program that `split.mjs` has cut in two needs, and any other does not
// mind: the first part calls a function of the second through a placeholder.
// The first such call fetches the second part and puts its functions in the
// place of the placeholders.

let waited = 0;

// Why the second part could not be loaded, if so. (The program ends in the
// middle then, and what `catch` gets may be a later error.)
export let missing;

// The clock of rsympy's time limit stands still during the download.
globalThis.rsympy_now = () => performance.now() - waited;

// `fetchRest()` gives the bytes of the second part. It cannot be asynchronous,
// because a calculation is waiting for it: that is allowed in a worker only.
export function whenNeeded(fetchRest) {
  const instantiate = WebAssembly.instantiate;
  WebAssembly.instantiate = async (module, imports) => {
    let first, there;
    const load = () => {
      if (missing) throw missing;
      const start = performance.now();
      try {
        const rest = new WebAssembly.Module(fetchRest());
        new WebAssembly.Instance(rest, { ...imports, primary: first.exports });
        there = Object.entries(first.exports)
          .find(([name, e]) => name.startsWith("%") && e instanceof WebAssembly.Table)[1];
      } catch (e) {
        missing = new Error("the second part of rsympy could not be loaded: " + e.message);
        throw missing;
      } finally {
        waited += performance.now() - start;
      }
    };
    const all = { ...imports };
    for (const { module: from, name } of WebAssembly.Module.imports(module)) {
      if (!from.startsWith("placeholder")) continue;
      (all[from] ??= {})[name] = (...args) => {
        if (!there) load();
        return there.get(Number(name))(...args);
      };
    }
    first = await instantiate(module, all);
    return first;
  };
}
