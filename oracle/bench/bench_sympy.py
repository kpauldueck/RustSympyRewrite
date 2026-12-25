"""Run one benchmark workload on SymPy (see README.md).

    python oracle/bench/bench_sympy.py WORKLOAD {cold|warm} [seconds]

Prints one JSON object. The Rust twin is crates/rsympy/examples/bench.rs:
the two must do the same operations in the same order.
"""

import json
import pathlib
import resource
import statistics
import sys
import time

import sympy as sp
from sympy.core.cache import clear_cache
from sympy.parsing.sympy_parser import (
    convert_xor, implicit_multiplication_application, parse_expr, standard_transformations,
)

TYPED = standard_transformations + (implicit_multiplication_application, convert_xor)
HERE = pathlib.Path(__file__).parent


def prepare(w):
    """Build the inputs. Returns (run, show, items): run() is the timed
    operation, show(result) lists what it computed as strings."""
    op = w["op"]
    symbols = {n: sp.Symbol(n, **facts) for n, facts in w.get("symbols", {}).items()}

    def read(text):
        return sp.sympify(text, locals=dict(symbols))

    if op == "python":
        names = {}
        exec("from sympy import *\n" + "\n".join(w["setup"]), names)
        code = compile(w["code"], w["name"], "eval")
        return (lambda: eval(code, names)), (lambda r: [str(r)]), 1
    x, y = sp.Symbol("x"), sp.Symbol("y")
    texts = w.get("args", [])
    n = w.get("n")
    strs = lambda r: [sp.sstr(e) for e in r]  # noqa: E731
    if op == "parse":
        evaluate = w.get("evaluate", True)
        return (lambda: [sp.sympify(t, evaluate=evaluate) for t in texts]), strs, len(texts)
    if op == "parse_typed":
        return (lambda: [parse_expr(t, transformations=TYPED) for t in texts]), strs, len(texts)
    if op == "sum_loop":
        def run():
            s = sp.S.Zero
            for i in range(1, n + 1):
                s = s + i*x**i
            return [s]
        return run, strs, n
    if op == "sum_flat":
        return (lambda: [sp.Add(*[i*x**i for i in range(1, n + 1)])]), strs, n
    if op == "product_loop":
        def run():
            p = sp.S.One
            for i in range(1, n + 1):
                p = p*(x + i)
            return [p]
        return run, strs, n
    if op == "product_flat":
        return (lambda: [sp.Mul(*[(x + i)*y**i for i in range(1, n + 1)])]), strs, n
    if op == "keep":
        return (lambda: [x**i + i*y for i in range(1, n + 1)]), (lambda r: [str(len(r)), sp.sstr(r[-1])]), n

    args = [read(t) for t in texts]
    if w.get("setup") == "expand":
        args = [sp.expand(e) for e in args]
    if op == "expand":
        return (lambda: [sp.expand(e) for e in args]), strs, len(args)
    if op == "power":
        exponents = [read(t) for t in w["exponents"]]
        return (lambda: [b**e for b in args for e in exponents]), strs, len(args)*len(exponents)
    if op == "subs":
        old, new = read(w["old"]), read(w["new"])
        return (lambda: [e.subs(old, new) for e in args]), strs, len(args)
    if op == "match":
        exclude = [read(t) for t in w["exclude"]]
        wilds = [sp.Wild(name, exclude=exclude) for name in w["wilds"]]
        pattern = sp.sympify(w["pattern"], locals=dict(zip(w["wilds"], wilds)))

        def show(results):
            return ["None" if m is None else ", ".join(f"{v}: {sp.sstr(m[v])}" for v in wilds if v in m)
                    for m in results]
        return (lambda: [e.match(pattern) for e in args]), show, len(args)
    if op in ("str", "latex", "srepr"):
        f = {"str": sp.sstr, "latex": sp.latex, "srepr": sp.srepr}[op]
        return (lambda: [f(e) for e in args]), list, len(args)
    if op == "assume":
        facts = ["is_" + f for f in w["facts"]]
        return (lambda: [getattr(e, f) for e in args for f in facts]), (lambda r: [str(v) for v in r]), len(args)*len(facts)
    if op == "evalf":
        digits = w["digits"]
        return (lambda: [e.evalf(digits) for e in args]), strs, len(args)
    if op == "call":
        functions = [getattr(sp, f) for f in w["functions"]]
        return (lambda: [f(e) for f in functions for e in args]), strs, len(functions)*len(args)
    raise ValueError(f"unknown op {op!r}")


def peak_kb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def main():
    name, mode = sys.argv[1:3]
    seconds = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    [w] = [w for w in json.loads((HERE / "workloads.json").read_text())["workloads"] if w["name"] == name]
    # What importing SymPy and a first small call cost is not the workload's.
    sp.sstr(sp.sympify("x + 1"))
    base_kb = peak_kb()

    clock = time.perf_counter_ns
    run, show, items = prepare(w)
    output = show(run())
    samples = []
    deadline = time.monotonic() + seconds
    if mode == "cold":
        # Every run: new input objects and an empty cache (untimed).
        while len(samples) < 5 or time.monotonic() < deadline:
            clear_cache()
            run, show, items = prepare(w)
            clear_cache()
            t = clock()
            r = run()
            samples.append(clock() - t)
            del r
    elif mode == "warm":
        # The same input objects and a filled cache, in batches of at least
        # a millisecond.
        batch = 1
        while True:
            t = clock()
            for _ in range(batch):
                run()
            t = clock() - t
            if t >= 1_000_000:
                break
            batch *= 2
        while len(samples) < 5 or time.monotonic() < deadline:
            t = clock()
            for _ in range(batch):
                run()
            samples.append((clock() - t) / batch)
    else:
        sys.exit("mode must be cold or warm")
    print(json.dumps({
        "name": name, "mode": mode, "items": items, "samples": len(samples),
        "median_ns": statistics.median(samples), "min_ns": min(samples),
        "base_kb": base_kb, "peak_kb": peak_kb(), "output": output,
    }))


if __name__ == "__main__":
    main()
