"""What a server that marks homework for hours needs, through rsympy's API.

    python oracle/bench/server.py [--submits N] [--threads N]

Runs `crates/rsympy/examples/server.rs`: N different submits (200,000) in one
process, first all from one thread, then each hundred from a new thread, as
servers do that start one for each student. SymPy has no part in this. Shown
are the time for each submit and the memory that only this process has
(`RssAnon` of Linux). Exit code 1 if the second half needs more memory than
the first by more than a tenth and 3 MB, or if the last quarter is a third
slower than the second: then a cache grows or something leaks.

Before that, the first call of a process: with the program in memory, and
after the system has dropped it, as after a restart of the machine; and the
first submit in that case, without and with `rsympy::warm_up()` 0.2 s before.
Build first, and leave the machine alone meanwhile:
`cargo build --release -p rsympy --example server`.
"""

import argparse
import os
import pathlib
import re
import statistics
import subprocess
import sys

PROGRAM = pathlib.Path(__file__).resolve().parents[2] / "target/release/examples/server"


def run(*args):
    return subprocess.run([PROGRAM, *map(str, args)], stdout=subprocess.PIPE, text=True, check=True).stdout


def forget_program():
    """Makes the system read the program from the disk again."""
    file = os.open(PROGRAM, os.O_RDONLY)
    os.fsync(file)
    os.posix_fadvise(file, 0, 0, os.POSIX_FADV_DONTNEED)
    os.close(file)


def first_call(which, cold):
    """The median of the milliseconds that this way to begin takes."""
    times = []
    for _ in range(9):
        if cold:
            forget_program()
        times.append(float(re.search(r"(\S+) us", run("first", which))[1]) / 1000)
    return statistics.median(times)


def steady(submits, threads):
    """Whether time and memory stay as they are."""
    parts = re.findall(r"submits: (\S+) us each, (\d+) KB", run(submits, threads))
    times, memory = [float(t) for t, _ in parts], [int(m) / 1024 for _, m in parts]
    half, quarter = len(parts) // 2, len(parts) // 4
    before, after = max(memory[:half]), max(memory[half:])
    early, late = (statistics.median(times[i:i + quarter]) for i in (quarter, 3 * quarter))
    who = f"{threads} threads, a new one for each 100" if threads else "one thread"
    print(f"{submits:,} submits, {who}: {early:.0f} us each, {late:.0f} us at the end; "
          f"at most {before:.1f} MB in the first half, {after:.1f} MB in the second")
    return after <= before * 1.1 + 3 and late <= early * 4 / 3


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--submits", type=int, default=200_000)
    ap.add_argument("--threads", type=int, default=os.cpu_count())
    args = ap.parse_args()
    print(f"first call of a process: {first_call('parse', False):.2f} ms; "
          f"with the program on disk only {first_call('parse', True):.1f} ms")
    print(f"first submit of a process: {first_call('submit', False):.2f} ms; "
          f"with the program on disk only {first_call('submit', True):.1f} ms, "
          f"warmed up {first_call('warm', True):.2f} ms")
    sys.exit(0 if all([steady(args.submits, 0), steady(args.submits, args.threads)]) else 1)


if __name__ == "__main__":
    main()
