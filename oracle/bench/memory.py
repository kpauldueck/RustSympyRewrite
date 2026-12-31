"""The memory of the problems of `heavy.py`, on both sides.

    python oracle/bench/memory.py [--only REGEX]

Each problem runs in a process of its own that has already answered an easy
one. What counts is the memory that only this process has (`RssAnon` of
Linux), at its highest while the answer is found and printed: it is read again
and again meanwhile, so a peak of less than about 0.1 ms can be missed. Pages
of the program file and of libraries don't count, as the system shares them
and can drop them. Build rsympy's side first:
`cargo build --release -p rsympy --example ask`.
"""

import argparse
import json
import math
import os
import re
import select
import subprocess
import sys

import heavy

fuzz = heavy.fuzz
EASY = "x + 1"


def on_sympy():
    """Answers the lines of stdin, as `ask` does."""
    import sympy

    for line in sys.stdin:
        *imports, code = json.loads(line).split("\n")
        names = dict(map(fuzz.imported, imports)) or None
        print(json.dumps(fuzz.texts_of(sympy.sympify(code, locals=names))), flush=True)


def peaks(command, name):
    """The MB after the easy problem, and the most until the answer to `name`."""
    env = dict(os.environ, PYTHONHASHSEED="0", RSYMPY_ASK_LIMIT="60")
    out = []
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as p:
        for code in (EASY, heavy.PROBLEMS[name]):
            p.stdin.write(json.dumps(code).encode() + b"\n")
            p.stdin.flush()
            most, done = 0, False
            while not done:
                done = bool(select.select([p.stdout], [], [], 0)[0])
                with open(f"/proc/{p.pid}/status") as status:
                    most = max(most, int(re.search(r"RssAnon:\s+(\d+)", status.read())[1]))
            if not p.stdout.readline():
                sys.exit(f"no answer: {name}")
            out.append(most / 1024)
        p.kill()
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--sympy", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.sympy:
        return on_sympy()
    ratios = []
    print(f"{'':34}{'SymPy MB':>10}{'rsympy MB':>11}{'less':>8}")
    for name in heavy.PROBLEMS:
        if re.search(args.only, name):
            start, sympy = peaks([sys.executable, "-W", "ignore", __file__, "--sympy"], name)
            own, rsympy = peaks([str(fuzz.ASK)], name)
            ratios.append(sympy / rsympy)
            print(f"{name:34}{sympy:10.1f}{rsympy:11.2f}{ratios[-1]:7.0f}x", flush=True)
    mean = math.exp(sum(map(math.log, ratios)) / len(ratios))
    print(f"before the problem {start:.1f} and {own:.2f} MB; {mean:.0f}x less (geometric mean)")


if __name__ == "__main__":
    sys.exit(main())
