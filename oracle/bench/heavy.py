"""Problems that take SymPy from milliseconds to seconds, on both sides.

    python oracle/bench/heavy.py [--only REGEX] [--out FILE]

Each problem runs in a process of its own that has already answered an easy
one, and the answers are compared as `oracle/fuzz.py` compares them. The time
is that of finding the answer, without printing it. Exit code 1 if an answer
differs. Build rsympy's side first, on an idle machine:
`cargo build --release -p rsympy --example ask`.
"""

import argparse
import json
import math
import os
import pathlib
import re
import resource
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import fuzz  # noqa: E402


def matrix(rows, cols, entry):
    lines = (", ".join(str(entry(i, j)) for j in range(cols)) for i in range(rows))
    return f"Matrix([{', '.join(f'[{line}]' for line in lines)}])"


NAMED = "class sympy.combinatorics.named_groups.SymmetricGroup as SymmetricGroup\n"
DIOPHANTINE = "function sympy.solvers.diophantine.diophantine.diophantine as diophantine\n"
CLAUSES = ", ".join(f"Or(p{i}, ~p{i * 7 % 40}, p{(i * 3 + 1) % 40})" for i in range(40))

PROBLEMS = {
    "expand a power": "expand((x + y + z + 1)**20)",
    "expand a product": "expand((x + y)**15*(x - y)**15)",
    "expand_trig": "expand_trig(sin(8*x + 3*y))",
    "eighth derivative": "diff(exp(sin(x**2))*log(x)*cos(x), x, 8)",
    "derivative of 136 terms": "diff(expand((x + y + z)**15), x, y, z)",
    "subs a sum": "expand((x + y + z)**12).subs(x, y + 1)",
    "subs numbers": "expand((x + y + z)**15).subs({x: 1, y: 2, z: 3})",
    "simplify": "simplify(((x + 1)**8 - (x - 1)**8)/(x**2 - 1) + 1/(x + 1)**3)",
    "trigsimp": "trigsimp(sin(x)**6 + cos(x)**6 + 3*sin(x)**2*cos(x)**2)",
    "series of tan": "series(tan(x), x, 0, 24)",
    "series, composed": "series(exp(sin(x))/cos(x), x, 0, 12)",
    "det of polynomials": matrix(6, 6, lambda i, j: f"x**{i + j} + {i * j + 1}") + ".det()",
    "inverse of a Hilbert matrix": matrix(12, 12, lambda i, j: f"Rational(1, {i + j + 1})") + ".inv()",
    "charpoly": matrix(7, 7, lambda i, j: f"{i * j} + x" if i <= j else i - j) + ".charpoly(y)",
    "power of a matrix": matrix(30, 30, lambda i, j: i * j + 1) + "**6",
    "eigenvalues": matrix(4, 4, lambda i, j: min(i, j) + 1) + ".eigenvals()",
    "eigenvectors with a root and a letter": "Matrix([[sqrt(2), -5, 1], [-5, 0, x], [sqrt(2), -2, 2]]).eigenvects()",
    "rref": matrix(12, 13, lambda i, j: (i + 1)**j % 17 + (i == j)) + ".rref()",
    "factorint": "factorint(2**101 - 1)",
    "factor x**60 - 1": "factor(x**60 - 1)",
    "factor over I": "factor(expand((x**4 + 2*I*x*y + 3)*(x*y**2 - I)*(x**2 + (1 + I)*y**2 + z**2)), gaussian=True)",
    "peak of a cosecant": "solve(diff(csc(2*x), x), x)",
    "equals of roots": "(expand((sqrt(2) + 5**(S(1)/3) + 1)**5) - (sqrt(2) + 5**(S(1)/3) + 1)**5).equals(0)",
    "factor in three symbols": "factor(expand((x + y + z)**5*(x*y - z + 1)**4))",
    "groebner": "groebner([x**3 - 2*x*y, x**2*y - 2*y**2 + x, x*z - y**2], x, y, z)",
    "groebner, cyclic 4": "groebner([a + b + c + d, a*b + b*c + c*d + d*a,"
                          " a*b*c + b*c*d + c*d*a + d*a*b, a*b*c*d - 1], a, b, c, d)",
    "gcd": "gcd(expand((x + y + 1)**8*(x - y)**5), expand((x + y + 1)**6*(x + 2*y)**5))",
    "resultant": "resultant(expand((x + y)**6 + 1), expand((x - 2*y)**5 + x + 3), x)",
    "solve a quartic": "solve(x**4 + x**3 - 3*x**2 + 7*x - 5, x)",
    "solve a system": "solve([x**2 + y**2 - 5, x*y - 2], [x, y])",
    "nonlinsolve": "nonlinsolve([x**2 + y**2 - 1, x - y**2], [x, y])",
    "integrate 1/(x**6 + 1)": "integrate(1/(x**6 + 1), x)",
    "integrate x**8*exp(x)*sin(x)": "integrate(x**8*exp(x)*sin(x), x)",
    "integrate powers of sin and cos": "integrate(sin(x)**6*cos(x)**4, x)",
    "integrate to infinity": "integrate(exp(-x**2)*x**4, (x, -oo, oo))",
    "limit": "limit((exp(x + exp(-x)) - exp(x))*x**2/(x**2 + 1), x, oo)",
    "summation": "summation(k**6*2**k, (k, 0, n))",
    "dsolve": "dsolve(Function('f')(x).diff(x, 2) + 3*Function('f')(x).diff(x)"
              " + 2*Function('f')(x) - x*exp(x), Function('f')(x))",
    "nroots": "Poly(x**20 - 3*x**7 + x - 1, x).nroots()",
    "20,000 digits of pi": "N(pi, 20000)",
    "300 digits": "N(zeta(3)*exp(1) + gamma(Rational(1, 3)), 300)",
    "a sum to 50 digits": "Sum(1/k**3, (k, 1, oo)).evalf(50)",
    "an integral to 30 digits": "Integral(exp(-x**2)*sin(x), (x, 0, 3)).evalf(30)",
    "fibonacci": "fibonacci(200000) % 1000007",
    "factorial": "factorial(5000) % (10**9 + 7)",
    "prime": "prime(20000)",
    "primepi": "primepi(10**7)",
    "partition": "partition(5000)",
    "binomial": "binomial(20000, 10000) % 1000003",
    "latex": "latex(expand((x + y + z)**12))",
    "cse": "cse([expand((x + y)**8), expand((x + y)**9), sin(x + y)*(x + y)**3])",
    "simplify_logic": "simplify_logic((a & b & ~c) | (a & ~b & c) | (a & b & c) | (~a & b & c) | (d & a))",
    "satisfiable": f"bool(satisfiable(And({CLAUSES})))",
    "center of a group": NAMED + "SymmetricGroup(7).center().order()",
    "apart": "apart(1/((x + 1)**3*(x + 2)**3*(x**2 + 1)), x)",
    "cancel": "cancel(expand((x + y)**6*(x - 1))/expand((x + y)**4*(x**2 - 1)))",
    "collect": "collect(expand((x + y + z)**12), x)",
    "together": "together(" + " + ".join(f"1/(x + {k})" for k in range(12)) + ")",
    "minimal_polynomial": "minimal_polynomial(sqrt(2) + sqrt(3) + sqrt(5) + sqrt(7), x)",
    "hyperexpand": "hyperexpand(hyper([1, 1], [2], x))",
    "laplace_transform": "laplace_transform(t**3*exp(-2*t)*cos(3*t), t, s)",
    "fourier_series": "fourier_series(x**2, (x, -pi, pi)).truncate(8)",
    "diophantine": DIOPHANTINE + "diophantine(x**2 - 13*y**2 - 1)",
}


def on_sympy(name):
    """The seconds and the texts of the answer, and the memory in KB."""
    import sympy

    *imports, code = PROBLEMS[name].split("\n")
    names = dict(map(fuzz.imported, imports)) or None
    sympy.sympify("x + 1")
    start = time.perf_counter()
    a = sympy.sympify(code, locals=names)
    seconds = time.perf_counter() - start
    kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps([seconds, kb, fuzz.texts_of(a)]))


def on_rsympy(name):
    *imports, code = PROBLEMS[name].split("\n")
    prefix = "".join(line + "\n" for line in imports)

    def ask(code):
        lines = "".join(json.dumps(line) + "\n" for line in ("x + 1", code))
        env = dict(os.environ, RSYMPY_ASK_TIMES="1", RSYMPY_ASK_LIMIT="60")
        p = subprocess.Popen([str(fuzz.ASK)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, env=env)
        out, err = p.communicate(lines)
        times = [int(t) for t in err.split() if t.isdigit()]
        answers = [json.loads(line) for line in out.splitlines() if line.startswith(('{"', '"'))]
        return times[-1] / 1e9 if len(times) == 2 else math.nan, (answers + ["crash"] * 2)[1]

    _, texts = ask(prefix + code)
    # (the text of a number costs nothing)
    seconds = min(ask(f"{prefix}len([{code}])")[0] for _ in range(3))
    return seconds, texts


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--out")
    ap.add_argument("--one", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.one:
        return on_sympy(args.one)
    rows, wrong = [], 0
    print(f"{'':34}{'SymPy ms':>10}{'rsympy ms':>11}{'faster':>9}")
    for name in PROBLEMS:
        if not re.search(args.only, name):
            continue
        env = dict(os.environ, PYTHONHASHSEED="0")
        p = subprocess.run([sys.executable, "-W", "ignore", __file__, "--one", name],
                           stdout=subprocess.PIPE, text=True, env=env, check=True)
        sympy, _, want = json.loads(p.stdout)
        rsympy, got = on_rsympy(name)
        differs = fuzz.compare(want, got)
        wrong += bool(differs)
        note = f"  DIFFERENT {differs[0]}: {str(differs[1])[:80]} {str(differs[2])[:80]}" if differs else ""
        print(f"{name:34}{sympy * 1e3:10.2f}{rsympy * 1e3:11.3f}{sympy / rsympy:8.1f}x{note}", flush=True)
        rows.append({"name": name, "sympy": sympy, "rsympy": rsympy, "same": not differs})
    mean = math.exp(sum(math.log(r["sympy"] / r["rsympy"]) for r in rows) / len(rows))
    total = sum(r["sympy"] for r in rows) / sum(r["rsympy"] for r in rows)
    print(f"{len(rows)} problems, {wrong} different; {mean:.1f}x faster (geometric mean), {total:.1f}x in all")
    if args.out:
        pathlib.Path(args.out).write_text(json.dumps(rows, indent=1) + "\n")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
