"""Differential vectors for `sympy.solvers.solvers`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_solve.py

Writes oracle/diff/solvers_solve.json, replayed by
crates/rsympy-solvers/tests/diff_solve.rs. A vector is a piece of Python code
with what it evaluates to (`srepr` of the SymPy objects in it), or the class
of the exception. `op` says how the code is run: "eval" as it stands, the
others as the call of a function that rsympy only has for Rust code.

Some of these functions walk Python sets, so SymPy itself answers differently
from run to run. Every vector is computed in two processes with different
hash seeds, and kept if they agree. Outcomes with a Dummy are left out.
"""

import json
import os
import pathlib
import random
import subprocess
import sys
import warnings

import sympy
from sympy import Basic, Matrix, srepr
from sympy.parsing.sympy_parser import parse_expr
from sympy.solvers import solvers

OUT = pathlib.Path(__file__).parent / "diff" / "solvers_solve.json"
SEEDS = (0, 1)

# must be the same as in the Rust test
SYMBOLS = {
    "p": "Symbol('p', positive=True)",
    "r": "Symbol('r', real=True)",
    "k": "Symbol('k', integer=True)",
    "m": "Symbol('m', negative=True)",
    "i": "Symbol('i', imaginary=True)",
    "nz": "Symbol('nz', nonzero=True)",
    "f": "Function('f')",
    "g": "Function('g')",
}
PRIVATE = ["_invert", "denoms", "_simple_dens", "_ispow", "unrad", "_vsolve",
           "_solve", "_tsolve"]

ATOMS = ["x", "y", "z", "p", "r", "1", "2", "-1", "3", "S(1)/2", "-S(2)/3",
         "pi", "I", "a"]
EXPRS = [
    "x", "2*x - 3", "x + y", "x*y", "x*y - 1", "1/x", "1/x - y**2", "x/y - 2",
    "x**2/y**2 - 3", "1/(1/x - 2)", "(x + y)/(x - y)", "x**2*(1/x - z**2/x)",
    "sqrt(x) - 2", "sqrt(x) + sqrt(y)", "x**2 - 4", "x**3 + y", "(x + 1)**3 - 8",
    "exp(x) - 2", "exp(x)/3 - y", "log(x) - 2", "log(x + 1) - log(y)",
    "exp(2*x) - exp(x)", "3*exp(x) + 2*exp(y)", "3**x - 5", "2**x - 3**x",
    "2**(3*x) - 4**x", "x**y - 2", "x**x - 2", "sin(x) - 1", "sin(x) - cos(x)",
    "asin(x) - 1", "acos(x) - y", "atan(x) - 1", "tan(x) - 1", "sinh(x) - 1",
    "tanh(x) - y", "f(x) - 2", "f(x) - f(y)", "f(x, y) - f(y, x)",
    "f(x) - f(x, y)", "f(x) - g(x)", "f(x) + f(y)", "2*f(x) - 2*f(y)",
    "Abs(x) - 1", "Abs(r) - 1", "LambertW(x) - 1", "atan2(x, y) - 1",
    "sqrt(x + y) - 2", "(x + y)**(S(1)/3) - z", "x + x*y + y + 1",
    "a*x + b", "a*x + b*x - c", "a*x**2 + b*x + c", "(a + b)*x + c*x - 1",
    "x*(y + 1) + y", "x*exp(y) - 1", "exp(x + y) - exp(z)", "cos(x)**2 + sin(x)**2",
    "y*cos(x)**2 + y*sin(x)**2 - y", "x + I*y", "r + I*x", "1/(x + 1) + 1/(y + 1)",
    "x/(x + 1)", "x/(x + 1) - 1", "(x - 1)*(x + 2)", "x*(x - 1)/(x + 1)",
    "x**-2 - 3", "x**-2 + y**-3", "Derivative(f(x), x) - 2",
    "Integral(x*y, (x, 0, 1)) - y", "x*f(x) - 1", "k - 3", "p + 1", "p - 1",
    "m + 1", "i - I", "i - 1", "(p - 1)*(p + 1)", "nz*(nz - 1)", "2*x + 0.5",
    "x - 1.5*y", "x*log(3) - 1", "sqrt(2)*x - sqrt(6)", "x*(1 + I) - 2",
    "erf(x) - S(1)/2", "gamma(x) - 2", "x**(S(3)/2) - 8", "x**(-S(1)/2) - y",
    "exp(-x) - y", "exp(x*y)", "zoo*x", "oo", "nan", "0", "1", "sqrt(2) - 1",
]
# for `solve`
SLOW = ["2**(3*x) - 4**x", "atan2(x, y) - 1", "tanh(x) - y", "2**x - 3**x",
        "x**x - 2", "x**-2 + y**-3", "x**y - 2"]
CONDITIONALS = [
    "Piecewise((x - 2, x > 1), (x + 3, True))",
    "Piecewise((x - 2, x < 1), (x + 3, True))",
    "Piecewise((2*x + 1, x > 0), (x - 5, x < -3), (x, True))",
    "Piecewise((x - 2, y > 1), (x + 3, True))",
    "Piecewise((x - y, y > 0), (x, True))",
    "Piecewise((r - 1, r > 1), (r, True))",
    "Piecewise((x - 1, x > 3), (0, x > 5), (x + 1, True))",
    "x + Piecewise((1, y > 0), (2, True))",
]


def random_expr(rng, depth):
    if depth == 0 or rng.random() < 0.15:
        return rng.choice(ATOMS)
    a, b = (random_expr(rng, depth - 1) for _ in range(2))
    return rng.choice([
        f"({a} + {b})", f"({a} - {b})", f"({a})*({b})", f"({a})/({b})",
        f"({a})**2", f"({a})**(-1)", f"({a})**({rng.choice(ATOMS[5:])})",
        f"exp({a})", f"log({a})", f"sqrt({a})", f"f({a})", f"sin({a})"])


def codes():
    rng = random.Random(20)
    out = []
    add = lambda c: out.append(("eval", c))
    random_exprs = [random_expr(rng, d) for d in (2, 2, 3) for _ in range(20)]
    for e in EXPRS + random_exprs:
        add(f"denoms({e})")
        add(f"_simple_dens({e}, [x, y])")
        for a in ("", ", symbols=[y, x]", ", exclude=[x]"):
            add(f"solve_linear({e}{a})")
        for a in ("", ", x", ", x, y", ", x, integer_power=True"):
            add(f"_invert({e}{a})")
        add(f"nfloat({e})")
        add(f"checksol([{e}, x - 2], {{x: 2}}, minimal=True)")
    for e in EXPRS:
        add(f"checksol({e}, x, 2)")
        out.append(("is_constant", f"({e}, (x,))"))
        add(f"denoms({e}, x)")
        add(f"_ispow({e})")
        add(f"unrad({e})")
        add(f"nfloat({e}, 5, exponent=True)")
        add(f"solve_linear({e}, y)")
        add(f"checksol({e}, {{x: 2, y: 3}}, simplify=False, force=False)")
        add(f"checksol({e}, x, 1/y, numerical=False)")
        for v in ("0", "y"):
            add(f"checksol({e}, x, {v})")
        out.append(("equals", f"({e}, expand({e}))"))
        out.append(("equals", f"({e}, 0)"))
        if e not in SLOW:
            add(f"solve({e}, x)")
            add(f"solve([{e}], x, manual=True, simplify=False)")
    for e in CONDITIONALS:
        for a in ("x", "x, dict=True", "x, check=False", "y", "r"):
            add(f"solve({e}, {a})")
        add(f"_invert({e}, x)")
    for e in EXPRS:
        if "f(" not in e:
            add(f"checksol(Eq({e}, 1), x, 1)")
            add(f"checksol(Ne({e}, 1), x, 1)")
            add(f"solve_linear(Eq({e}, y))")
    out += [("eval", c) for c in SPECIAL]
    out += [("eval", f"nsolve({c})") for c in NSOLVE]
    out += [("eval", c) for c in polynomial_codes()]
    names = ["a", "b", "c", "d", "x", "y", "0", "0", "1", "2", "x + y", "-3", "x*y",
             "S(1)/2"]
    for n in (1, 2, 2, 2, 3, 3, 3, 3, 4, 4):
        for pool in (names, names[:6], names[6:]):
            rows = [[rng.choice(pool) for _ in range(n)] for _ in range(n)]
            code = "[" + ", ".join("[" + ", ".join(r) + "]" for r in rows) + "]"
            for op in ("det_perm", "det_minor", "det_quick", "inv_quick"):
                out.append((op, code))
    return list(dict.fromkeys(out))


SPECIAL = [
    "solve(Eq(x, True), x)", "solve(Eq(True, x), x)", "solve(Ne(x, False), x)",
    "solve(Eq(Not(x), True), x)", "solve([x, True], x)", "solve([x, False], x)",
    "solve([], x)", "solve(0, x)", "solve(1, x)", "solve([0], x)", "solve([1], x)",
    "solve(0, x, set=True)", "solve([0, 0], x, dict=True)", "solve(x, x, x)",
    "solve([x, y], [x, x])", "solve(x - 1, x, quick=True)",
    "solve(x - 1, x, particular=True)", "solve(x + y, exclude=[x])",
    "solve(x + y, x, exclude=[x])", "solve(x - y, {x, y})", "solve(x + y, {x})",
    "solve(x + y, [x])", "solve(x + y, (x, y))", "solve(x + y, Tuple(x, y))",
    "solve(f(x) - x, f(x))", "solve(f(x) - x, x)", "solve(f(x) - 2)",
    "solve(f(x) - 2, set=True)", "solve(f(x) - g(x), f(x), g(x))",
    "solve(x + 2 - Integral(y, (y, 0, z)), x)", "solve(2*x + f(x), f(x))",
    "solve(Derivative(f(x), x) - x, Derivative(f(x), x))",
    "solve(x + Derivative(f(x), x), x)", "solve(sqrt(x)*2 - y, sqrt(x))",
    "solve(x**2*3 - y, x**2)", "solve((x - 1)/(x - 1)**2, x)",
    "solve(x*(x - 1)/(x - 1), x, check=False)", "solve(p + 2, p)",
    "solve(p + 2, p, check=False)", "solve(2*k - 1, k)", "solve(m - y, m)",
    "solve(x + y, x, y, dict=True)", "solve(x + y, y, x)", "solve(x*2 - 1.5, x)",
    "solve(x*2 - 1.5, x, rational=False)", "solve(x*0.5 - y, x, rational=False)",
    "solve(x + I*r, r)", "solve(r + I*(r - 1), r)", "solve(re(x) - 1, x)",
    "solve(re(r) - 1, r)", "solve(im(x) - x, x)", "solve(sinh(x) - y, y)",
    "solve(sinh(y)*x - 1, x)", "solve(arg(x) - 1, x)", "solve(arg(y)*x - 1, x)",
    "solve(Abs(y)*x - 1, x)", "solve(Abs(x) - 1, x)", "solve(Abs(r - 1) - 2, r)",
    "solve([x - 1, y - 2], x, y, manual=True)", "solve([x + y, x - y], manual=True)",
    "solve([x + y - 2, x*y - 1], x, y, manual=True, check=False)",
    "solve([x - 1, x - 2], x, manual=True)", "solve([x - 1, x - 1], x, manual=True)",
    "solve([x - 1, y - x, z - y], x, y, z, manual=True)",
    "solve([x - y, y - 3], x, manual=True)", "solve([x*y - 1], x, manual=True)",
    "solve([x - 1, y - 1], x, y, manual=True, set=True)",
    "solve([x - 1, y - 1], x, y, manual=True, dict=True)",
    "solve([exp(x) - y, x - 1], x, y, manual=True)",
    "solve([x + y, z - 1, z - 1], [x, y, z], manual=True)",
    "solve((x - 1)*(x - 2), x)", "solve(x*(x - 1)*(2*x - 1), x)",
    "solve((x - y)*(x - 2)*(3*x - 6), x)", "solve(x*(x - y), x, y)",
    "solve((x - 1)*(x - 2), x, dict=True)", "solve((x - 1)*(x - 2), x, set=True)",
    "solve(x*y, x, y)", "solve(x*y*(x - 1), {x, y})", "solve(x < 1, x, y)",
    "solve(binomial(y, 2)*x - 1, x)", "solve(factorial(y)*x - 1, x)",
    "solve_linear(x, 2)", "solve_linear(Eq(x, 2), 1)", "solve_linear(x, symbols=[f(x)])",
    "solve_linear(x + f(x), symbols=[f(x), y])", "solve_linear(Derivative(x**2, x) - y)",
    "solve_linear(1/(1/x - 2))", "solve_linear(Pow(1/x, -1, evaluate=False))",
    "checksol([], x, 1)", "checksol(x)", "checksol(x, x)", "checksol(True, x, 1)",
    "checksol(x**2, {})", "checksol(x**4 - 1, x, 1)", "checksol(x**4 - 1, x, 0)",
    "checksol(x**2 + y**2 - 5**2, {x: 3, y: 4})", "checksol(2*x*exp(x) - 1, x, LambertW(S(1)/2)/1)",
    "checksol(x*exp(x) - 1, x, LambertW(1))", "checksol(x**2 - 2, x, sqrt(2), numerical=False)",
    "checksol(log(x) - 1, x, E)", "checksol(x - y, x, y)",
    "checksol(sqrt(x**2) - x, x, y)", "checksol(sqrt(x**2) - x, x, p)",
    "checksol(sin(x)**2 + cos(x)**2 - 1, x, y)", "checksol(1/x, x, oo)",
    "checksol(x**3 - x - 1, x, CRootOf(x**3 - x - 1, 0))",
    "nfloat([x/3, {x: S(1)/3}, (S(1)/7, {S(2)/3})])", "nfloat({S(1)/2: S(1)/3}, dkeys=True)",
    "nfloat({S(1)/2: S(1)/3})", "nfloat(x**4 + x/2 + cos(pi/3) + 1 + sqrt(y))",
    "nfloat(Eq((3 - I)**2/2 + I, 0))", "nfloat(f(x + S(1)/2))", "nfloat(cos(2*x))",
    "nfloat(x**(S(1)/3) + 2**x, exponent=True)", "nfloat(-S(1)/3*x < y)",
]

FUNCTIONS = [
    ("sin(x)", ["2", "3.1", "Float(3)", "S(22)/7"]), ("x**2 - 2", ["1", "-1", "1.5", "I"]),
    ("cos(x) - x", ["1", "0.5"]), ("exp(x) - 2", ["1", "0"]), ("log(x) - 1", ["2", "3"]),
    ("x**3 - x - 1", ["1", "1 + I", "2*I"]), ("x**2 + 2", ["I", "1", "1 + I"]),
    ("2*x - 3", ["0", "10"]), ("exp(-x) - x/3", ["1"]), ("tan(x) - x/2 - 1", ["0.5"]),
    ("sqrt(x) + x - 3", ["1", "2"]), ("x**(S(1)/3) - S(3)/2", ["3"]),
    ("1/x - 3", ["0.2", "1"]), ("1/sqrt(x) - x*pi/4", ["1"]), ("x*sinh(x) - 2", ["1"]),
    ("3*x**2*sin(x)/(5*(x + 1)) - 1", ["2"]), ("atan(x) - S(1)/3", ["0.3"]),
    ("x**5 - 7*x**2/3 + 1.25*x - E", ["2", "0.1"]), ("Abs(x - 1) - x/3", ["2", "0"]),
    ("Piecewise((x**2 - 2, x > 1), (x, True))", ["2", "0.5", "-3"]),
    ("x**2 - pi*x + GoldenRatio", ["1"]), ("cot(x) - 1", ["0.5"]), ("gamma(x) - 3", ["3"]),
    ("sec(x) - 2*x", ["0.5"]), ("x**-3 + x**-2 - 3", ["1"]), ("x**2/(1 - x)/(1 - 2*x)**2 - 100",
     ["0.46", "0"]), ("x", ["0", "5"]), ("x**2", ["1"]), ("x**2 + 1", ["1"]),
    ("asinh(x) - acosh(x + 2) + x", ["1"]), ("exp(I*x) - I", ["1.5"]), ("x - 2**80", ["1"]),
]
NSOLVE = [f"{f}, {v}" for f, vs in FUNCTIONS for v in vs] + [
    f"{f}, x, {v}, prec=40" for f, vs in FUNCTIONS for v in vs[:1]] + [
    f"{f}, ({a}, {b}), solver='{s}', tol=1e-20, verify=False"
    for f, a, b in [("sin(x)", 3, 4), ("x**2 - 2", 1, 2), ("exp(x) - 3", 0, 3),
                    ("cos(x) - x", "0.1", 1), ("x**3 - 2*x - 5", 1, 3)]
    for s in ("secant", "bisect", "illinois", "pegasus", "anderson", "ridder", "muller")] + [
    "x**2 - 2, x, 1, dict=True", "Eq(x**2, 2), x, 1", "Eq(x**2, 2), 1", "x < 1, x, 1",
    "x**2 - y, x, 1", "x**2 - 2, y, 1", "x**2 - 2", "x, x, 1, 2", "[x - 1, y - 2], 3",
    "x, (-1, 1), method='bisect'", "x**2 - 2, x, 1, solver='nothing'", "x**2 - 2, x, 1, maxsteps=2",
    "x**2 - 2, x, 1, maxsteps=2, verify=False", "x**2 - 2, x, pi", "x**2 - 2, x, x",
    "x**2 - 2, x, (1, 2, 3)", "sin(x), (3, 4), solver='bisect'",
    "[x + y - 3, x - y - 1], [x, y], [1, 1], dict=True",
    "[x**2 + y**2 - 4, x*y - 1], [x, y], [2, 0.3], dict=True",
    "[x**2 + y**2 - 4, x*y - 1], (x, y), (-2, -S(1)/3), dict=True, prec=30",
    "[Eq(x, y), Eq(exp(x) + y, 2)], [x, y], [0, 0], dict=True",
    "[x*y*z - 6, x + y + z - 6, x**2 + y**2 + z**2 - 14], [x, y, z], [0.8, 2.1, 3.3], dict=True",
    "[sin(x) + y, cos(y) - x], [x, y], [1, -1], dict=True",
    "[x**2 + 2, y**2 + 2], [x, y], [I, I], dict=True",
    "[x + y, x - y], [x, y], [1], dict=True", "[x + y], [x, y], [1, 2], dict=True",
    "[x + y, 2*x + 2*y - 1], [x, y], [1, 2], dict=True",
] + [
    f"{f}, {v}, solver='{s}'"
    for f, v in [("sin(x)", 3), ("x**2 - 2", 1), ("exp(x) - 3", "0.5"), ("x**3 - 2*x - 5", 2),
                 ("(x - 1)**2", 3), ("(x - 1)**3*(x + 2)", "1.5"), ("x**2 + 2", "1 + I"),
                 ("x**2 + 1", 1), ("1/x", 1), ("cos(x) - x", 1), ("x", 0), ("x**2", 1)]
    for s in ("newton", "mnewton", "halley", "anewton")] + [
    "x**2 - 2, x, (1, 2), solver='newton'", "x**2 - 2, x, 1, solver='halley', prec=40",
    "x**2 - 2, x, 1, solver='mnewton', maxsteps=2", "x**2 - 2, x, 0, solver='newton'",
    "x**2 - 2, x, 0, solver='anewton'",
]


PIECEWISE = [
    "Piecewise((1, y > 0), (2, True))", "Piecewise((x, x > 1), (x, True))",
    "Piecewise((x**2 - (x - 1)*(x + 1), x < 1), (2, x < 3), (x, True))",
    "Piecewise((1, x < 1), (2, x < 0), (3, x > 2), (4, True))",
    "Piecewise((x, Eq(x, 1)), (1, True))", "Piecewise((x, Eq(x, 2)), (x**2 - x, True))",
    "Piecewise((sin(x)**2 + cos(x)**2, x > y), (y/y, True))",
    "Piecewise((x + y, And(Eq(x, 0), Eq(x + y, 0))), (1, True))",
    "Piecewise((r, r > 0), (-r, r < 0), (0, True))", "Piecewise((1, x > 0), (0, x < -1))",
    "Piecewise((x, (x > 0) & (x < 5)), (y, x >= 5), (z, True))",
]
SIMPLIFIED = [
    "sin(x)**2 + cos(x)**2 - x", "(x**2 - 1)/(x - 1)", "exp(x)*exp(-x)", "log(x) + log(p)",
    "log(p) + log(p + 1)", "sqrt(8) - sqrt(2)", "x**y*x**2", "(x + 1)**2 - x**2 - 2*x - 1",
    "tan(x)*cos(x)", "gamma(x + 1)/gamma(x)", "factorial(k)/factorial(k - 1)", "Abs(x)*Abs(y)",
    "exp(I*x) + exp(-I*x)", "(exp(x) + exp(-x))/2", "sinh(x)/cosh(x)", "1/(1 + 1/x)",
    "x/y + y/x", "(x*sin(y) + x)/x", "2*sin(x)*cos(x)", "sqrt(x**2)", "sqrt(p**2*x)",
    "Eq(2*x, 2)", "Eq(x + y, y)", "(x + 1)*(x - 1) < 0", "x**2 + 2*x*y + y**2", "a/b - c/b",
    "1/(sqrt(2) + 1)", "f(x*(x + 1) - x**2)", "sin(x)/x - sin(x)/x*(1 + y)", "Tuple(x + x*y/y, 1)",
    "log(4)/log(2)", "exp(2*log(x))", "besselj(1, x)", "cos(x)**4 - sin(x)**4", "erf(x)/2 + erf(x)/2",
]
COEFFS = ["0", "0", "1", "1", "-1", "2", "-2", "3", "5", "-7", "S(1)/2", "-S(4)/3"]
WIDE = COEFFS + ["a", "b", "-y", "sqrt(2)", "I", "a + 1"]


def polynomial_codes():
    """`solve`, `roots`, `nroots` and `simplify`, which need polynomials."""
    rng = random.Random(21)

    def poly(n, pool):
        return " + ".join(f"({rng.choice(pool[2:])})*x**{i}" if i == n else
                          f"({rng.choice(pool)})*x**{i}" for i in range(n, -1, -1))

    out = []
    for n, pool, count in ((2, COEFFS, 15), (2, WIDE, 25), (3, COEFFS, 20), (3, WIDE, 6),
                           (4, COEFFS, 12)):
        for _ in range(count):
            out.append(f"solve({poly(n, pool)}, x)")
    for n in range(2, 8):
        for _ in range(4):
            e = poly(n, COEFFS)
            out += [f"nroots({e})", f"Poly({e}, x).nroots(n=25)"]
        out.append(f"Poly({poly(n, COEFFS + ['I', '1.5'])}, x).nroots()")
        out.append(f"Poly({poly(n, COEFFS)}, x).nroots(n=5, cleanup=False)")
    out += ["nroots(3)", "nroots(sin(x) + 1)", "nroots(x*y - 1)", "nroots(Poly(x**2 - 2))",
            "Poly(x**3 - x, x).nroots(maxsteps=2)", "Poly(a*x**2 + 1, x).nroots()"]
    for e in ("x**5 + 15*x + 12", "2*(x + 1)**5 - 10*(x + 1) + 24", "x**5 - x - 1",
              "x**5 - 10*x**3 + 5*x**2 + 10*x + 1", "x**5 - 2*x**4 + x**3 + 2*x - 1"):
        out.append(f"roots({e}, x, quintics=True)")
    linear = ["a*x + b*y - c", "x + y - 1", "x - y", "2*x + 3*y - z", "x + 2*z - 1", "a*x - y",
              "y - z - 1", "x*b + z", "0.5*x - y", "x + I*y - 2", "sqrt(2)*x - y - 1", "x + y - 2",
              "x + y + z - a", "3*x - 3*z", "exp(a)*x - z"]
    for n in (2, 2, 2, 3, 3, 3):
        for _ in range(12):
            eqs = ", ".join(rng.sample(linear, n))
            out.append(f"solve([{eqs}], [x, y, z][:{n}])")
    nonlinear = ["x**2 + y**2 - 1", "x*y - 1", "x - y**2", "x**2 - y", "x + y - 3", "x**2 - 4",
                 "x**2 - x*y", "(x - 1)*(y - 2)", "sqrt(x) - y"]
    for _ in range(25):
        out.append(f"solve([{', '.join(rng.sample(nonlinear, 2))}], [x, y])")
    out += [f"simplify({e})" for e in PIECEWISE + SIMPLIFIED + EXPRS if e not in SLOW]
    out += [f"trigsimp({e})" for e in SIMPLIFIED]
    out += [f"separatevars({e})" for e in EXPRS[:40] + SIMPLIFIED if "Eq" not in e and "<" not in e]
    out += [f"solve({e}, x)" for e in (
        "x**4 - 10*x**2 + 1", "x**6 - 1", "exp(2*x) - 3*exp(x) + 2", "cos(x)**2 - 1", "sqrt(x) + x - 6",
        "sqrt(x + 1) - sqrt(x) - S(1)/2", "log(x)**2 - log(x) - 2", "x*exp(x) - 2", "x + exp(x)",
        "sin(x) + cos(x)", "x**(S(2)/3) - 4", "x**4 + a*x**2 + b", "Eq(x**2, Matrix([y])[0])",
        "Poly(x**2 - 2, x)", "[Poly(x**2 - y, x, y), Poly(x - 1, x)]", "Abs(x - 1) - 2",
        "2**x - 8", "x**3 - 3*x + 1", "x**2 + 0.1*x - 3", "tan(x)**2 - 3", "Matrix([x - 1, x**2 - 1])")]
    return out


def text(v):
    """What the Rust test makes of the same object."""
    if isinstance(v, Basic):
        return srepr(v)
    if v is None or isinstance(v, (bool, int)):
        return repr(v)
    if isinstance(v, Matrix):
        v = v.tolist()
    if isinstance(v, dict):
        return "{" + ", ".join(f"{text(k)}: {text(x)}" for k, x in v.items()) + "}"
    if isinstance(v, (set, frozenset)):
        return "{" + ", ".join(sorted(map(text, v))) + "}"
    if isinstance(v, (list, tuple)):
        body = ", ".join(map(text, v))
        return f"[{body}]" if isinstance(v, list) else f"({body})"
    raise TypeError(type(v))


def compute():
    ns = {n: parse_expr(code) for n, code in SYMBOLS.items()}
    for n in "xyzabcd":
        ns[n] = sympy.Symbol(n)
    for n in PRIVATE:
        ns[n] = getattr(solvers, n)
    out = []
    for op, code in codes():
        try:
            v = parse_expr(code, local_dict=dict(ns))
            if op == "is_constant":
                v = v[0].is_constant(*v[1])
            elif op == "equals":
                v = v[0].equals(v[1])
            elif op != "eval":
                v = getattr(solvers, op)(Matrix(v))
            v = text(v)
        except RecursionError:
            continue
        except Exception as e:
            v = type(e).__name__
        if "Dummy(" not in v:
            out.append([op, code, v])
    return out


def main():
    if len(sys.argv) > 1:
        warnings.simplefilter("ignore")
        json.dump(compute(), sys.stdout)
        return
    procs = [
        subprocess.Popen([sys.executable, __file__, "run"], stdout=subprocess.PIPE,
                         env={**os.environ, "PYTHONHASHSEED": str(s),
                              "SYMPY_GROUND_TYPES": "python"})
        for s in SEEDS]
    runs = [json.loads(p.communicate()[0]) for p in procs]
    others = [set(map(tuple, r)) for r in runs[1:]]
    kept = [v for v in runs[0] if all(tuple(v) in o for o in others)]
    lines = ",\n".join(json.dumps(v) for v in kept)
    OUT.write_text(f"[\n{lines}\n]\n")
    print(f"{OUT}: {len(kept)} vectors of {len(runs[0])}")


if __name__ == "__main__":
    main()
