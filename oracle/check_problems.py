"""Random problems of homework for the example `check`, which answers them and checks the answers.

    python oracle/check_problems.py SEED N | target/release/examples/check > out.tsv
    grep ^contradicted out.tsv

What it contradicts are SymPy's own mistakes, if the suite passes: compare with SymPy before
looking for one of ours.
"""

import random
import sys

r = random.Random(int(sys.argv[1]))


def c():
    return r.choice([1, 2, 3, 4, 5, -1, -2, -3])


def lin():
    return f"({c()}*x + {c()})"


def poly(d=3):
    kept = [k for k in range(d, -1, -1) if k == d or r.random() < 0.7]
    return "(" + " + ".join(f"{c()}*x**{k}" for k in kept) + ")"


def base():
    return r.choice([
        poly(), poly(2), f"sin({lin()})", f"cos({lin()})", f"exp({lin()})", f"1/{lin()}",
        f"1/{poly(2)}", f"sqrt({lin()})", f"log({lin()})", "tan(x)", "atan(x)", "1/(x**2 + 1)",
        "1/sqrt(4 - x**2)", "sin(x)**2", "cos(x)**3", "1/cos(x)**2", "sinh(x)", "x", "1/x",
        "sqrt(x**2 + 1)", "1/(2 + cos(x))", "1/(1 + sin(x))", "sqrt(1 + cos(x))", "Abs(x - 1)",
        "a*x", "exp(-a*x)", "x**a",
    ])  # fmt: skip


def f():
    k = r.random()
    if k < 0.35:
        return base()
    if k < 0.75:
        return f"{base()}*{base()}"
    return f"{base()} + {base()}" if k < 0.9 else f"{base()}/{base()}"


ENDS = [("0", "1"), ("1", "2"), ("-1", "1"), ("0", "pi"), ("0", "2*pi"), ("0", "a"), ("0", "oo"),
        ("1", "oo"), ("-oo", "oo")]  # fmt: skip


def problem(kind):
    if kind == "definite":
        return "integrate", f(), *r.choice(ENDS)
    if kind == "factor":
        return kind, "expand(" + "*".join(poly(r.choice([1, 2])) for _ in range(r.choice([2, 3]))) + ")"
    if kind == "simplify":
        return kind, f"{f()} + {f()}"
    if kind == "diff":
        return kind, f"{f()}*{base()}"
    if kind == "limit":
        to = r.choice(["0", "1", "2", "-1", "oo", "-oo", "pi/2"])
        over = r.choice(["x", "x**2", "(x - 1)", "(x + 1)", "(x - 2)"])
        return kind, f"({f()})/{over}" if r.random() < 0.6 else f, to
    if kind == "sum":
        term = r.choice([poly(), poly(2), f"{poly(1)}*2**x", "1/x**2", "1/(x*(x + 1))", "1/x**4",
                         f"{poly(1)}/3**x", "(-1)**x/x", "x*a**x", "1/factorial(x)",
                         "a**x/factorial(x)", "binomial(5, x)", "cos(x)", "1/(2*x + 1)**2"])  # fmt: skip
        return kind, term, r.choice(["1", "2"]), r.choice(["n", "10", "2*n", "oo", "n - 1"])
    if kind == "solve":
        return kind, r.choice([
            poly(2), poly(3), f"sqrt({lin()}) - {lin()}", f"exp({lin()}) - {abs(c())}",
            f"log({lin()}) - {c()}", f"{poly(2)}/{lin()}", f"2*sin(x)**2 + {c()}*sin(x) - 1",
            f"Abs({lin()}) - {abs(c())}", f"a*x**2 + {c()}*x + b", f"sqrt(x + a) - {abs(c())}",
            f"Eq({lin()}, 0.{abs(c())}*x + a)", f"x**3 - {abs(c())}.5*x + 1", f"Eq(tan(x), {c()})",
            f"x*exp(x) - {abs(c())}", f"Eq({abs(c())}**x, a)",
        ])  # fmt: skip
    return kind, f()


KINDS = ["integrate", "definite", "factor", "simplify", "diff", "limit", "solve", "sum"]
for i in range(int(sys.argv[2])):
    parts = problem(KINDS[i % len(KINDS)])
    print("\t".join(p() if callable(p) else p for p in parts))
