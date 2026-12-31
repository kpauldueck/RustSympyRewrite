"""How long a user waits: the time of each step of homework sessions.

    python oracle/bench/sessions.py SEED COUNT [--limit SECONDS] [--list SECONDS] [--ours]

Runs the sessions SEED to SEED+COUNT-1 of `oracle/homework.py` on both sides
and prints the time that half of the steps stay below, and 99 and 99.9 % of
them, and the longest; then each step over `--list` seconds of ours. A step is
the statement and its four texts. `--ours` leaves SymPy out. Build rsympy's
side first, on an idle machine: `cargo build --release -p rsympy --example ask`.
"""

import argparse
import ast
import contextlib
import io
import json
import multiprocessing
import os
import pathlib
import queue
import signal
import subprocess
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import fuzz  # noqa: E402
import homework  # noqa: E402

ASK = os.environ.get("RSYMPY_ASK", str(HERE.parents[1] / "target/release/examples/ask"))


def sympy_times(job):
    """The seconds of each step; the limit if SymPy takes longer."""
    from exprenc import fresh_state

    seed, limit = job
    fresh_state()
    signal.signal(signal.SIGALRM, fuzz.stop)
    names, out = {"__name__": "__main__"}, []
    exec("from sympy import *", names)
    for kind, code in homework.problem(seed, homework.KINDS)[1]:
        if kind != "run":
            continue
        start = time.perf_counter()
        with contextlib.redirect_stdout(io.StringIO()):
            try:
                signal.setitimer(signal.ITIMER_REAL, limit)
                tree = ast.parse(code)
                if len(tree.body) == 1 and isinstance(tree.body[0], ast.Expr):
                    value = eval(compile(ast.Expression(tree.body[0].value), "<doc>", "eval"), names)
                    if value is not None:
                        fuzz.texts_of(value)
                else:
                    exec(compile(tree, "<doc>", "exec"), names)
            except BaseException:
                pass
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
        out.append(time.perf_counter() - start)
    return out


class Ours:
    """The example `ask`, started again when it had to be stopped."""

    def __init__(self, limit):
        self.limit, self.process = limit, None

    def times(self, steps):
        if self.process is None:
            env = dict(os.environ, RSYMPY_ASK_TIMES="steps", RSYMPY_ASK_LIMIT="100000", RUST_MIN_STACK="67108864")
            self.process = subprocess.Popen([ASK], text=True, env=env, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            self.lines = queue.Queue()
            threading.Thread(target=lambda out, lines: [lines.put(line) for line in out], args=(self.process.stderr, self.lines), daemon=True).start()
            self.times([["import", "*"], ["run", "sin(x)"]])
        self.process.stdin.write(json.dumps(steps) + "\n")
        self.process.stdin.flush()
        done = []
        with contextlib.suppress(queue.Empty):
            while (line := self.lines.get(timeout=self.limit)) != "end\n":
                if line.strip().isdigit():
                    done.append(int(line) / 1e9)
            return done
        # one step takes too long: the others again without it
        self.process.kill()
        self.process = None
        runs = [s for s in steps if s[0] == "run"]
        rest = self.times([s for s in steps if s is not runs[len(done)]])
        return rest[: len(done)] + [self.limit] + rest[len(done) :]


def line(name, times):
    times = sorted(times)
    at = lambda part: times[min(len(times) - 1, int(part * len(times)))] * 1e3
    return f"{name:8}{at(.5):11.2f}{at(.99):11.1f}{at(.999):11.1f}{times[-1] * 1e3:11.0f}{sum(times):11.1f}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("seed", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("--limit", type=float, default=20)
    parser.add_argument("--list", type=float, default=1)
    parser.add_argument("--ours", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    seeds = range(args.seed, args.seed + args.count)
    ours, rows = Ours(args.limit), []
    for seed in seeds:
        steps = [list(s) for s in homework.problem(seed, homework.KINDS)[1]]
        rows.append((seed, [code for kind, code in steps if kind == "run"], ours.times(steps)))
    theirs = [None] * len(rows)
    if not args.ours:
        with multiprocessing.Pool(args.jobs, maxtasksperchild=50) as pool:
            theirs = pool.map(sympy_times, [(s, args.limit) for s in seeds], chunksize=5)
    print(f"{sum(len(r[2]) for r in rows)} steps of {len(rows)} sessions, milliseconds (at most {args.limit:g} s each)")
    print(f"{'':8}{'half':>11}{'99 %':>11}{'99.9 %':>11}{'longest':>11}{'all, s':>11}")
    if not args.ours:
        print(line("SymPy", [t for r in theirs for t in r]))
    print(line("rsympy", [t for r in rows for t in r[2]]))
    slow = []
    for (seed, codes, times), other in zip(rows, theirs):
        slow += [(t, other and other[i], seed, codes[i]) for i, t in enumerate(times) if t >= args.list]
    for t, other, seed, code in sorted(slow, reverse=True, key=lambda s: s[0]):
        print(f"{t:7.2f} s  SymPy {'?' if other is None else f'{other:.2f}'} s  seed {seed}  {code[:150]}")


if __name__ == "__main__":
    main()
