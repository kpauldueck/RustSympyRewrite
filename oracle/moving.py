"""Checks the Python lines of `docs/MOVING.md` in SymPy.

In a Rust example of that file, a comment is the Python line that the next
`assert` replaces. This runs it and compares its `str` with the value there;
`cargo test -p rsympy --doc` runs the Rust side.
"""

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / ".antlr4"))

NAMES = {}
exec("from sympy import *\nfrom sympy.abc import x, y, t\nfrom sympy.logic.boolalg import BooleanAtom\nfrom sympy.core.relational import Relational\nfrom sympy.parsing.latex import parse_latex\nfrom sympy.parsing.sympy_parser import *\nfrom sympy.printing.latex import LatexPrinter", NAMES)


def expected(rust):
    """The value that an `assert` names; `None` if it is not a plain one."""
    if m := re.match(r"assert!\((!?)", rust):
        return str(not m[1])
    if rust.startswith("assert_eq!("):
        if m := re.search(r', r?"([^"]*)"\);$', rust):
            return m[1]
        if m := re.search(r", (-?[\d.]+)(\.into\(\))?\);$", rust):
            return m[1]
    return None


def main():
    lines = (HERE.parent / "docs/MOVING.md").read_text().split("\n")
    inside, checked, bad = False, 0, 0
    for i, line in enumerate(lines):
        if line.startswith("```"):
            inside = line == "```rust"
        if not inside or not line.startswith("// "):
            continue
        code = line[3:]
        if re.match(r"[\w, ]+ = ", code):
            exec(code, NAMES)
            continue
        got = str(eval(code, NAMES))
        # (the assert that follows, perhaps after a `let`)
        after = next((a for a in lines[i + 1:] if a.startswith(("assert", "// ", "```"))), "")
        want = expected(after)
        if want is None and got == "True" and " == " in code:
            # (`a == b` there, `assert_eq!(a, b)` here)
            want = got
        if want is None:
            bad += 1
            print(f"line {i + 1}: look at this: {code}\n    SymPy: {got}\n    Rust:  {after}")
            continue
        checked += 1
        # (a list in brackets or not, and `!=` asserted where Python says False)
        if re.sub(r"[][{}']", '', got) != re.sub(r"[][{}']", '', want) and not (" != " in after and got == "False"):
            bad += 1
            print(f"line {i + 1}: {code}\n    SymPy: {got}\n    Rust:  {want}")
    print(f"{checked} lines, {bad} differ")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
