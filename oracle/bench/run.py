"""Run every benchmark workload on SymPy and rsympy and compare (see README.md).

    python oracle/bench/run.py [--seconds S] [--only REGEX] [--out FILE]

Exit code 1 if any output differs or a side fails.
"""

import argparse
import json
import os
import pathlib
import platform
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TARGET = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
RUST = TARGET / "release" / "examples" / "bench"


def run(command, name, mode, seconds):
    env = dict(os.environ, PYTHONHASHSEED="0")
    p = subprocess.run([*command, name, mode, str(seconds)], capture_output=True, text=True, env=env)
    if p.returncode or not p.stdout.strip():
        return {"name": name, "mode": mode, "error": (p.stderr.strip().splitlines() or ["no output"])[-1]}
    return json.loads(p.stdout)


def failure(r):
    return next((f"{k}: {r[k]}" for k in ("not_ported", "error") if k in r), None)


def per_item(r):
    return r["median_ns"] / r["items"] / 1000


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=1.0, help="measuring time of each process")
    ap.add_argument("--only", default="", help="workloads whose name matches this regex")
    ap.add_argument("--out", help="write all measurements to this JSON file")
    a = ap.parse_args()
    subprocess.run(["cargo", "build", "--release", "-q", "-p", "rsympy", "--example", "bench"], cwd=ROOT, check=True)

    names = [w["name"] for w in json.loads((HERE / "workloads.json").read_text())["workloads"]]
    names = [n for n in names if re.search(a.only, n)]
    python = [sys.executable, str(HERE / "bench_sympy.py")]
    results, bad = [], 0
    print("time per item in microseconds (median); speed-up = SymPy / rsympy; peak memory in MB")
    print(f"{'':24}{'SymPy':>10}{'SymPy':>10}{'rsympy':>10}{'rsympy':>10}{'speed-up':>10}{'speed-up':>10}{'SymPy':>8}{'rsympy':>8}")
    print(f"{'workload':24}{'cold':>10}{'warm':>10}{'cold':>10}{'warm':>10}{'cold':>10}{'warm':>10}{'MB':>8}{'MB':>8}")
    for name in names:
        rows = [run(c, name, m, a.seconds) for c in (python, [str(RUST)]) for m in ("cold", "warm")]
        for r, engine in zip(rows, ("sympy", "sympy", "rsympy", "rsympy")):
            r["engine"] = engine
        problem = next((f"{r['engine']} {failure(r)}" for r in rows if failure(r)), None)
        if problem is None and any(r["output"] != rows[0]["output"] for r in rows):
            other = next(r for r in rows if r["output"] != rows[0]["output"])
            pairs = zip(rows[0]["output"], other["output"])
            first = next((p for p in pairs if p[0] != p[1]), ("a different number of results", ""))
            problem = f"OUTPUT DIFFERS ({other['engine']} {other['mode']}): {first[0][:200]!r} != {first[1][:200]!r}"
        results += rows
        if problem:
            bad += 1
            print(f"{name:24}  {problem}", flush=True)
            continue
        t = [per_item(r) for r in rows]
        mb = [max(r["peak_kb"] for r in pair) / 1024 for pair in (rows[:2], rows[2:])]
        print(f"{name:24}" + "".join(f"{v:10.2f}" for v in t) + f"{t[0]/t[2]:9.1f}x{t[1]/t[3]:9.1f}x"
              + "".join(f"{v:8.1f}" for v in mb), flush=True)
    print(f"{len(names) - bad} of {len(names)} workloads gave the same output")
    if a.out:
        for r in results:
            r.pop("output", None)
        info = {"python": platform.python_version(), "machine": platform.machine(), "cpus": os.cpu_count(),
                "load": os.getloadavg(), "seconds": a.seconds}
        pathlib.Path(a.out).write_text(json.dumps({"info": info, "results": results}, indent=1) + "\n")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
