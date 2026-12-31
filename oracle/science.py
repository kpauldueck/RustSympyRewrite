"""Compares rsympy with SymPy on whole programs of scientists.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/science.py [NAME ...]

`oracle/science/*.py` are programs as physicists, engineers, statisticians and
others write them: a derivation from the first symbol to the numbers. `# %%
name` begins a new one. NAME is a file or a part of a program's name. Each
runs in a process of its own on both sides, with NumPy and SciPy there (needs
the versions of docs/PORTING.md; the programs that draw need Matplotlib), and
each statement is compared: its answer in four texts, what it assigns, what it
prints, or its error. A text that differs only in numbers, by less than 1e-9 of
their size, counts as `digits`: the last bits of doubles depend on the C library.

Settings: LIM (seconds for a statement of SymPy, 120), JOBS, TIMES=1 (prints
the statements that take rsympy over a second, or over 2 ms and more than a
fifth of SymPy's time).
"""

import ast
import contextlib
import io
import json
import multiprocessing.pool
import os
import pathlib
import re
import signal
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fuzz  # noqa: E402

LIM = float(os.environ.get("LIM", "120"))
SLOW = float(os.environ.get("TIMES", "1"))
JOBS = int(os.environ.get("JOBS", max(1, (os.cpu_count() or 2) - 1)))
NUMBER = re.compile(r"[-+]?\d+\.\d*(?:e[-+]?\d+)?|[-+]?\d+e[-+]?\d+")


def programs(wanted):
    out = []
    for path in sorted((HERE / "science").glob("*.py")):
        for part in re.split(r"(?m)^# %% ", path.read_text())[1:]:
            name, _, code = part.partition("\n")
            name = f"{path.stem}: {name.strip()}"
            if not wanted or any(w in name for w in wanted):
                out.append((name, statements(code)))
    return out


def statements(code):
    """The statements, and behind an assignment the names it gives values."""
    out = []
    for node in ast.parse(code).body:
        out.append(ast.get_source_segment(code, node))
        if isinstance(node, ast.FunctionDef | ast.ClassDef) and node.decorator_list:
            out[-1] = "\n".join(code.split("\n")[node.decorator_list[0].lineno - 1:node.end_lineno])
        if isinstance(node, ast.Assign) and not isinstance(node.value, ast.Lambda):
            out += [n.id for t in node.targets for n in (t.elts if isinstance(t, ast.Tuple) else [t]) if isinstance(n, ast.Name)]
    return out


def sympy_side(code):
    """(a process of its own) a line for each statement"""
    names = {"__name__": "__main__"}
    signal.signal(signal.SIGALRM, fuzz.stop)
    signal.setitimer(signal.ITIMER_REAL, LIM)
    out = []
    try:
        for step in code:
            printed, value, made, start = io.StringIO(), None, {}, time.time()
            signal.setitimer(signal.ITIMER_REAL, LIM)
            with contextlib.redirect_stdout(printed):
                try:
                    tree = ast.parse(step)
                    if len(tree.body) == 1 and isinstance(tree.body[0], ast.Expr):
                        value = eval(compile(ast.Expression(tree.body[0].value), "<doc>/doctest.py", "eval"), names)
                        took = time.time() - start
                        made = {} if value is None or opaque(value) else fuzz.texts_of(value)
                    else:
                        exec(compile(tree, "<doc>/doctest.py", "exec"), names)
                        took = time.time() - start
                except Exception as x:
                    out.append([{"error": type(x).__name__, "message": str(x)[:300]}, time.time() - start])
                    continue
            if printed.getvalue():
                made["printed"] = printed.getvalue()
            out.append([made or None, took])
    except fuzz.TooLong:
        out.append(["timeout", LIM])
    signal.setitimer(signal.ITIMER_REAL, 0)
    return out


def opaque(value):
    """Things whose text says where they are in memory."""
    return callable(value) and not hasattr(value, "free_symbols") or re.search(r" at 0x[0-9a-f]+>", object.__repr__(value) if type(value).__repr__ is object.__repr__ else "")


def ours(code):
    steps = [["packages", p] for p in ("numpy", "scipy", "matplotlib")] + [["run", s] for s in code]
    env = dict(os.environ, RSYMPY_ASK_TIMES="steps", RSYMPY_ASK_LIMIT=str(int(LIM)), RSYMPY_ASK_MESSAGES="1")
    r = subprocess.run([str(fuzz.ASK)], input=json.dumps(steps) + "\n", capture_output=True, text=True, env=env)
    lines = [line for line in r.stdout.splitlines() if line.startswith(('"', "["))]
    answer = json.loads(lines[-1]) if lines else "crash: " + r.stderr[-300:]
    times = [int(t) / 1e9 for t in r.stderr.split() if t.isdigit()]
    if isinstance(answer, str) and 0 < len(times) < len(code):  # (the answers before the end)
        return ours(code[:len(times)])[0] + [answer], times
    return answer, times


def close(want, got):
    """Alike but for the last digits of numbers."""
    if not (isinstance(want, str) and isinstance(got, str)):
        return False
    a, b = NUMBER.findall(want), NUMBER.findall(got)
    blank = lambda t: re.sub(r"[\s⋅─]+", "", NUMBER.sub("#", t))
    if len(a) != len(b) or blank(want) != blank(got):
        return False
    size = max((abs(float(v)) for v in a), default=0)
    return all(abs(float(v) - float(w)) <= 1e-9 * abs(float(v)) + 1e-14 * max(size, 1) for v, w in zip(a, b))


def numbered(text):
    """Dummy symbols numbered in the order they appear."""
    seen = {}
    return re.sub(r"(?<=_Dummy_)\d+", lambda m: str(seen.setdefault(m[0], len(seen))), fuzz.dummies(text))


def differs(want, got):
    if isinstance(got, str):
        return "died", want, got
    w, g = want or {}, got or {}
    if "panic" in g:
        return "PANIC", w, g["panic"]
    if "unported" in g:
        return "not ported", w.get("str", w), g["unported"]
    if "error" in w or "error" in g:
        # (theirs has the class alone unless it was asked for the message)
        return None if w.get("error") == str(g.get("error")).split(":")[0] else ("error", w.get("message", "") and w or w, g)
    digits = None
    for k in ("printed", *fuzz.TEXTS):
        a, b = w.get(k), g.get(k)
        if k in w or k == "printed":
            if isinstance(a, dict) and isinstance(b, dict) and "unported" not in b:
                continue
            if isinstance(a, str) and isinstance(b, str):
                a, b = numbered(a), numbered(b)
            if a != b and close(a, b):
                digits = digits or ("digits", a, b)
            elif a != b:
                return k, a, b
    return digits


def run(program):
    name, code = program
    r = subprocess.run([sys.executable, "-W", "ignore", __file__, "--sympy"], input=json.dumps(code), capture_output=True, text=True)
    want = json.loads(r.stdout.splitlines()[-1]) if r.stdout else [[{"error": r.stderr[-300:]}, 0]]
    return name, code, want, ours(code)


def main():
    made = programs(sys.argv[1:])
    count, bad, last, slow, sums = 0, 0, 0, [], [0.0, 0.0]
    with multiprocessing.pool.ThreadPool(JOBS) as pool:
        for name, code, want, (got, times) in pool.imap(run, made):
            print(f"== {name}", flush=True)
            for i, (step, (w, took)) in enumerate(zip(code, want)):
                if w == "timeout":
                    print(f"   SymPy: over {LIM:.0f} s: {step}")
                    break
                count += 1
                g = got if isinstance(got, str) else got[i] if i < len(got) else "no answer"
                if i < len(times):
                    sums[0] += took
                    sums[1] += times[i]
                    if times[i] > SLOW or times[i] > .002 and times[i] * 5 > took:
                        slow.append((name, step, took, times[i]))
                d = differs(w, g)
                if d and d[0] == "digits":
                    last += 1
                    if "DIGITS" not in os.environ:
                        continue
                elif d:
                    bad += 1
                if d:
                    show = lambda t: t if len(str(t)) < 1500 else str(t)[:1500] + " ..."
                    print(f"--- {d[0]}: {step}\n  SymPy: {show(d[1])}\n  ours:  {show(d[2])}", flush=True)
                if isinstance(g, str):
                    break
    print(f"{len(made)} programs, {count} statements: {bad} differ, {last} only in last digits; SymPy {sums[0]:.0f} s, ours {sums[1]:.1f} s")
    if "TIMES" in os.environ:
        for name, step, a, b in sorted(slow, key=lambda s: -s[3]):
            print(f"{a:8.2f} s, ours {b:8.2f} s: {name}: {step[:150]!r}")
    sys.exit(bad > 0)


if __name__ == "__main__":
    if sys.argv[1:] == ["--sympy"]:
        print("\n" + json.dumps(sympy_side(json.load(sys.stdin))))
    else:
        main()
