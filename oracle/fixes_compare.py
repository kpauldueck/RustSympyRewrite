"""What the fixes of SymPy's mistakes change: random problems asked of rsympy with them off and on.

    python oracle/fixes_compare.py SEED N [KIND ..]

The problems are those of `fuzz.py`. Each answer that differs is printed, to be looked at: it must
be one that was wrong (docs/SYMPY_MISTAKES.md). SymPy is not asked.
"""

import os
import sys

import fuzz


def ask(codes, fixes):
    if fixes:
        os.environ["RSYMPY_ASK_FIXES"] = "1"
    else:
        os.environ.pop("RSYMPY_ASK_FIXES", None)
    return fuzz.ask_rsympy(codes)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    kinds = sys.argv[3:] or [k for k in fuzz.KINDS if k != "awkward"]
    made = {}
    for s in range(seed, seed + count):
        kind, code = fuzz.problem(s, kinds)
        made[code if isinstance(code, str) else "\n".join(map(str, code))] = kind, code
    codes = [code for _, code in made.values()]
    changed = 0
    for (kind, code), a, b in zip(made.values(), ask(codes, False), ask(codes, True), strict=True):
        if a != b:
            changed += 1
            last = code if isinstance(code, str) else str(code[-1])
            a, b = (o.get("str", o) if isinstance(o, dict) else o for o in (a, b))
            print(f"## [{kind}] {last[-400:]}\n  SymPy's  {str(a)[:400]}\n  fixed    {str(b)[:400]}")
    print(f"{len(codes)} asked, {changed} changed")


if __name__ == "__main__":
    main()
