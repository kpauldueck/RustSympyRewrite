"""Equations and formulas as a homework app has them: how long one more takes.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/bench/solvers.py [--only REGEX] [--old ASK]

Each problem is asked eight times with another letter in place of `x`, so
that no answer is known already, and the fastest of them counts, but not the
first two: SymPy's and rsympy's time for one more problem of a kind. The first
one takes about 0.5 ms longer, for program code that is not in memory yet.
`--old` compares with another build of `crates/rsympy/examples/ask.rs` instead
of with SymPy, and also prints the time of the first.

`heavy.py` compares the answers; here only the time is looked at.
"""

import argparse
import json
import math
import os
import re
import subprocess
import time

import heavy

F = "Function('f')(x)"
DIOPHANTINE = heavy.DIOPHANTINE
LINEAR = ", ".join(f"{' + '.join(f'{(i * j + i + j * j) % 11 - 5}*a{j}' for j in range(10))} - {i}" for i in range(10))
LETTERS = "[%s]" % ", ".join(
    " + ".join(f"p{i}{j}*{v}" for j, v in enumerate("xyzt")) + f" - q{i}" for i in range(4)
)
SYMBOLIC = "[a*x + b*y + z - 1, x - b*y + c*z - 2, x + y + a*z - c]"

PROBLEMS = {
    "solve linear": "solve(3*x + 5 - 2*(x - 7), x)",
    "solve for a letter": "solve(a*x + b*y - c, y)",
    "solve quadratic": "solve(2*x**2 - 7*x + 3, x)",
    "solve general quadratic": "solve(a*x**2 + b*x + c, x)",
    "solve complex quadratic": "solve(x**2 + 2*x + 5, x)",
    "solve cubic": "solve(x**3 - 6*x**2 + 11*x - 6, x)",
    "solve cubic, roots with radicals": "solve(x**3 + 2*x + 5, x)",
    "solve general cubic": "solve(x**3 + a*x + b, x)",
    "solve quartic": "solve(x**4 - 5*x**2 + 4, x)",
    "solve quintic": "solve(x**5 - x + 1, x)",
    "solve degree 12": "solve(expand((x**4 - 2)*(x**3 - x + 1)*(x - 3)**2*(x**3 + 5)), x)",
    "solve rational": "solve(1/(x - 1) + 2/(x + 3) - 1, x)",
    "solve root": "solve(sqrt(x + 3) - x + 3, x)",
    "solve two roots": "solve(sqrt(2*x + 9) - sqrt(x + 1) - sqrt(x + 4), x)",
    "solve absolute value": "solve(Abs(x - 2) - 3, Symbol('x', real=True))",
    "solve exponential": "solve(2**x - 3**(x - 1), x)",
    "solve exponential quadratic": "solve(exp(2*x) - 3*exp(x) + 2, x)",
    "solve logarithm": "solve(log(x) + log(x - 3) - log(10), x)",
    "solve with Lambert W": "solve(x*exp(x) - 3, x)",
    "solve sine": "solve(2*sin(x) - 1, x)",
    "solve trigonometric quadratic": "solve(2*sin(x)**2 - 3*sin(x) + 1, x)",
    "solve sin + cos": "solve(sin(x) + cos(x) - 1, x)",
    "solve for the exponent": "solve(p*(1 + r)**t - q, t)",
    "solve system, 2 linear": "solve([2*x + 3*y - 7, x - y - 1], [x, y])",
    "solve system, 3 linear": "solve([x + y + z - 6, 2*x - y + z - 3, x + 2*y - z - 2], [x, y, z])",
    "solve system, 10 linear": f"solve([{LINEAR}], [{', '.join(f'a{j}' for j in range(10))}])",
    "solve system, letters": f"solve({SYMBOLIC}, [x, y, z])",
    "solve system, 4 of letters only": f"solve({LETTERS}, [x, y, z, t])",
    "solve system, circle and line": "solve([x**2 + y**2 - 25, x + y - 7], [x, y])",
    "solve system, two quadrics": "solve([x**2 + x*y - 3, y**2 - x - 1], [x, y])",
    "solve system, three quadrics": "solve([x**2 + y - z, y**2 + z - x, x*y - z], [x, y, z])",
    "linsolve letters": f"linsolve({SYMBOLIC}, [x, y, z])",
    "nonlinsolve exp": "nonlinsolve([exp(x) - y, y**2 - 4], [x, y])",
    "solveset polynomial": "solveset(x**3 - 4*x, x, S.Reals)",
    "solveset sine": "solveset(sin(x) - Rational(1, 2), x, S.Reals)",
    "solveset trigonometric": "solveset(sin(2*x) + cos(x), x)",
    "solveset exponential": "solveset(exp(x) - 5, x)",
    "solveset inequality": "solveset(x**2 - 4 > 0, x, S.Reals)",
    "inequality": "solve(x**2 - 5*x + 6 < 0, x)",
    "inequality, rational": "solve_univariate_inequality((x - 1)/(x + 2) >= 0, x)",
    "inequality, cubic": "solve_univariate_inequality(x**3 - 4*x > 0, x)",
    "inequalities": "reduce_inequalities([x**2 < 9, x > 0], x)",
    "dsolve separable": f"dsolve({F}.diff(x) - x*{F}, {F})",
    "dsolve linear": f"dsolve({F}.diff(x) + 2*{F} - exp(x), {F})",
    "dsolve Bernoulli": f"dsolve(x*{F}.diff(x) + {F} - log(x)*{F}**2, {F})",
    "dsolve exact": f"dsolve(2*x*{F} + (x**2 + 1)*{F}.diff(x), {F})",
    "dsolve homogeneous": f"dsolve({F}.diff(x) - {F}/x - 1, {F})",
    "dsolve second order": f"dsolve({F}.diff(x, 2) + 4*{F}, {F})",
    "dsolve undetermined coefficients": f"dsolve({F}.diff(x, 2) - 3*{F}.diff(x) + 2*{F} - x**2*sin(x), {F})",
    "dsolve Euler": f"dsolve(x**2*{F}.diff(x, 2) + x*{F}.diff(x) - {F}, {F})",
    "dsolve Bessel": f"dsolve(x**2*{F}.diff(x, 2) + x*{F}.diff(x) + (x**2 - 4)*{F}, {F})",
    "dsolve with values": f"dsolve({F}.diff(x, 2) + {F}, {F}, ics={{Function('f')(0): 1, {F}.diff(x).subs(x, 0): 2}})",
    "dsolve fourth order": f"dsolve({F}.diff(x, 4) - 2*{F}.diff(x, 2) + {F}, {F})",
    "dsolve system": "dsolve([Function('f')(t).diff(t) - Function('g')(t), Function('g')(t).diff(t) + 2*Function('f')(t) + 3*Function('g')(t)])",
    "rsolve": "function sympy.solvers.recurr.rsolve as rsolve\nrsolve(Function('y')(n + 2) - Function('y')(n + 1) - Function('y')(n), Function('y')(n))",
    "diophantine linear": DIOPHANTINE + "diophantine(12*x + 18*y - 30)",
    "diophantine Pythagoras": DIOPHANTINE + "diophantine(x**2 + y**2 - z**2)",
    "diophantine sum of squares": DIOPHANTINE + "diophantine(x**2 + y**2 - 9945)",
    "diophantine quadratic": DIOPHANTINE + "diophantine(x**2 - 4*x*y + 8*y**2 - 3*x + 7*y - 5)",
    "nsolve": "nsolve(cos(x) - x, x, 1)",
    "roots": "roots(x**6 - 6*x**5 + 15*x**4 - 20*x**3 + 15*x**2 - 6*x + 1, x)",
    "real_roots": "real_roots(x**7 - 3*x**5 + x**2 - 1)",
    "read a formula": "Dummy('x').name, " + ", ".join(f"3*x**{k} + 2*sin(x*y)/(x + {k})" for k in range(2, 12)),
    "read a formula with 2x": "function sympy.parsing.sympy_parser.parse_expr as parse_expr\nparse_expr('2*x**2 + 3*x*(y - 1)/7 - sqrt(5)')",
    "read LaTeX": "function sympy.parsing.latex.parse_latex as parse_latex\nparse_latex(r'\\frac{x^2 + 3x}{\\sqrt{y}} + \\sin{x}')",
}

LETTERS = "xuvwkhpq"


def with_letters(name):
    """The imports, and the code with each letter."""
    *imports, code = PROBLEMS[name].split("\n")
    return imports, [re.sub(r"\bx\b", k, code) for k in LETTERS]


def on_sympy(name):
    import sympy

    imports, codes = with_letters(name)
    names = dict(map(heavy.fuzz.imported, imports))
    seconds = []
    for code in codes:
        start = time.perf_counter()
        sympy.sympify(code, locals=dict(names))
        seconds.append(time.perf_counter() - start)
    return seconds[0], min(seconds[2:])


def on_rsympy(ask, name):
    imports, codes = with_letters(name)
    prefix = "".join(line + "\n" for line in imports)
    # (the text of a number costs nothing)
    lines = ["x + 1"] + [f"{prefix}len([{code}])" for code in codes]
    env = dict(os.environ, RSYMPY_ASK_TIMES="1", RUST_MIN_STACK=str(1 << 26))
    p = subprocess.run([str(ask)], input="".join(json.dumps(line) + "\n" for line in lines),
                       capture_output=True, text=True, env=env, check=True)
    seconds = [int(t) / 1e9 for t in p.stderr.split() if t.isdigit()][1:]
    return seconds[0], min(seconds[2:])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--old")
    args = ap.parse_args()
    ratios = []
    print(f"{'microseconds':34}{'old' if args.old else 'SymPy':>10}{'rsympy':>10}{'faster':>9}")
    for name in PROBLEMS:
        if not re.search(args.only, name):
            continue
        # in turns, as other programs disturb the measurement
        runs = [(on_rsympy(args.old, name) if args.old else (0, math.inf),
                 on_rsympy(heavy.fuzz.ASK, name)) for _ in range(5)]
        (old_first, old), (new_first, new) = ([min(t) for t in zip(*side)] for side in zip(*runs))
        if not args.old:
            _, old = on_sympy(name)
        first = f"   first {old_first * 1e6:.0f} -> {new_first * 1e6:.0f}" if args.old else ""
        print(f"{name:34}{old * 1e6:10.0f}{new * 1e6:10.0f}{old / new:8.1f}x{first}", flush=True)
        ratios.append(math.log(old / new))
    print(f"geometric mean {math.exp(sum(ratios) / len(ratios)):.2f}x")


if __name__ == "__main__":
    main()
