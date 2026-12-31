"""What the first problem of a process costs, against the last good build.

    python oracle/bench/first_call.py [--update]

An app starts often, and a table that is built at its first use is paid for
by each start: one of 8,800 rows once made every first call 4 times slower,
and no test noticed. Each problem here is the only one of its process. What
counts does not depend on how busy the machine is: the instructions, if
`valgrind` is installed, and the pages of memory that the process touches.
Exit code 1 if either rose by more than the limits below; `--update` writes
the new numbers to `first_call.json`. Build first:
`cargo build --release -p rsympy --example ask`.
"""

import argparse
import concurrent.futures
import json
import math
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ASK = HERE.parents[1] / "target/release/examples/ask"
BASELINE = HERE / "first_call.json"
PROBLEMS = [
    "x + 1",
    "sqrt(12)",
    "sin(pi/3)",
    "expand((x + 2)**3)",
    "factor(x**2 - 1)",
    "x.subs({x: 1, y: 2})",
    "diff(sin(x)**2, x)",
    "integrate(x**3, x)",
    "limit(sin(x)/x, x, 0)",
    "solve(x**2 - 2, x)",
    "simplify(sin(x)**2 + cos(x)**2)",
    "Matrix([[1, 2], [3, 4]]).inv()",
    "latex(sin(x)/x + 1)",
    "pi.evalf(30)",
    "factorint(66)",
    "Circle(Point(4, 1/2), 1).area",
    # (statements, as a session)
    [["run", "from sympy import *"], ["run", "[i**2 for i in range(3)]"]],
    [["run", "from sympy.abc import x"], ["run", "x + 1"]],
]
# One problem may rise by the first factor, all of them (geometric mean) by the
# second. How many pages the system maps at one fault changes from machine to
# machine, by a quarter for the same program.
LIMITS = {"instructions": (1.25, 1.08), "pages": (1.5, 1.25)}


def run(command, problem):
    line = json.dumps(problem) + "\n"
    out = subprocess.run(command, input=line, capture_output=True, text=True, check=True)
    if '"latex"' not in out.stdout:
        sys.exit(f"{problem}: {out.stdout}")
    return out.stderr


def instructions(problem):
    tool = ["valgrind", "--tool=callgrind", "--callgrind-out-file=/dev/null"]
    return int(re.search(r"refs:\s*([\d,]+)", run([*tool, ASK], problem))[1].replace(",", ""))


def pages(problem, program):
    """The page faults that need no disk, the median of 5 runs."""
    counts = []
    for _ in range(5):
        read, write = os.pipe()
        # (a process of its own: `wait4` tells what this one child used)
        with subprocess.Popen([program], stdin=subprocess.PIPE, stdout=write, stderr=write) as p:
            os.close(write)
            p.stdin.write(json.dumps(problem).encode() + b"\n")
            p.stdin.close()
            while os.read(read, 1 << 16):
                pass
            os.close(read)
            _, status, used = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
        counts.append(used.ru_minflt + used.ru_majflt)
    return int(statistics.median(counts))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--update", action="store_true")
    args = ap.parse_args()
    # (another optimization is another program, and says nothing about this one)
    changed = [v for v in os.environ if v.startswith("CARGO_PROFILE_RELEASE_") or v == "RUSTFLAGS"]
    if changed:
        sys.exit(f"{', '.join(changed)} changes the release build, which the baseline is not from:\n"
                 "unset it, build again (cargo build --release -p rsympy --example ask), then compare")
    if not ASK.exists():
        sys.exit("build first: cargo build --release -p rsympy --example ask")
    with tempfile.TemporaryDirectory() as fresh:
        # How many pages one fault brings in depends on how the linker's writes
        # left the file in the system's cache: up to 1.26 times, for equal bytes.
        program = shutil.copy(ASK, fresh)
        now = {"pages": {str(q): pages(q, program) for q in PROBLEMS}}
    if shutil.which("valgrind"):
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            now["instructions"] = dict(zip(map(str, PROBLEMS), pool.map(instructions, PROBLEMS)))
    elif args.update:
        sys.exit("--update needs valgrind")
    else:
        print("no valgrind: only the pages of memory are compared")
    if args.update:
        BASELINE.write_text(json.dumps(now, indent=1, sort_keys=True) + "\n")
        return print(f"wrote {BASELINE}")
    before, failed = json.loads(BASELINE.read_text()), False
    for what, counts in now.items():
        one, every = LIMITS[what]
        ratios = {q: n / before[what][q] for q, n in counts.items()}
        mean = math.exp(statistics.mean(map(math.log, ratios.values())))
        print(f"{what}: {mean:.2f} times the baseline (geometric mean; at most {every})")
        failed |= mean > every
        for q, r in ratios.items():
            if r > one:
                failed = True
                print(f"  {r:.2f} times: {q}  ({before[what][q]:,} -> {counts[q]:,})")
    if failed:
        print("The first call of a process costs more than before. Often a table is built at its\n"
              "first use: `places!` (places.rs) has the compiler do that. See what is new with\n"
              "`valgrind --tool=callgrind`. If the cost is right, run this with --update.")
    return sys.exit(failed)


if __name__ == "__main__":
    main()
