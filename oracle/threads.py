"""Whether several threads that mark answers at once give the answers of one.

    cargo build --release -p rsympy --example api_lines
    python oracle/threads.py marking|sessions SEED N [THREADS ...]

Makes N submitted answers as `submit_time.py` does, half of them heavy, or N
whole sessions as `homework_api.py` does. Lets one thread do all of them and
then 8 (or THREADS) at once, and compares every answer. Prints time and memory.
The numbers of dummies count all that the program made before, so they are
replaced by their order in the answer. What reached the time limit in either run is counted, not compared.
"""

import json
import re
import subprocess
import sys

import homework_api as api
import submit_time


def answers(text, threads):
    r = subprocess.run([api.API, str(api.LIMIT), str(threads)], input=text, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    print(r.stderr.strip(), flush=True)
    assert r.returncode == 0, "the program ended"
    return [[a for a, _ in json.loads(line)] for line in r.stdout.splitlines()]


def alike(answer):
    """An answer whose dummies are numbered from 0."""
    seen = {}
    return re.sub(r"dummy_index=(\d+)", lambda m: f"dummy_index={seen.setdefault(m[1], len(seen))}", json.dumps(answer))


def main():
    kind, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if kind == "marking":
        made = [(submit_time.heavy if s % 2 else submit_time.ordinary)(api.Questions(s)) for s in range(seed, seed + count)]
    else:
        made = [api.question(s, api.KINDS)[1] for s in range(seed, seed + count)]
    text = "".join(json.dumps(s) + "\n" for s in made)
    print(count, kind + ",", sum(map(len, made)), "calls")
    one, bad = answers(text, 1), 0
    for threads in map(int, sys.argv[4:] or ["8"]):
        late = differ = 0
        for steps, a, b in zip(made, one, answers(text, threads), strict=True):
            for i, (x, y) in enumerate(zip(a, b, strict=True)):
                if "time" in (x or ()) or "time" in (y or ()):
                    late += 1
                    break
                if x != y and alike(x) != alike(y):
                    differ += 1
                    print(f"## {json.dumps(steps[i])} of {json.dumps(steps)[:400]}\n  one     {str(x)[:300]}\n  several {str(y)[:300]}")
                    break
        print(f"{threads} threads: {differ} of {count} differ, {late} reached the time limit")
        bad += differ
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
