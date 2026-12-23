"""Differential vectors for rsympy-core's `cse`, `nsimplify`, `nc_simplify`
and `random`, and for rsympy-mpf's `identification` and `calculus`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_cse.py

Writes oracle/diff/core_cse.json, replayed by
crates/rsympy-core/tests/diff_cse.rs. Covers `cse` with its options
(optimizations None, 'basic', [] and explicit lists; both orders; ignore;
symbols), `reps_toposort`, `cse_separate` and `cse_release_variables`;
`nsimplify` with constants, tolerance, full, rational and
rational_conversion; `nc_simplify`; mpmath's `identify`, `pslq` and
`findpoly`; `Derivative.doit_numerically`, `verify_numerically` and
`test_derivative_numerically`. Beside a few forms picked for a branch, the
input is random (from a fixed seed).
"""

import random

import mpmath
from sympy import (Add, E, Eq, Float, Function, GoldenRatio, I, Integer, Mul, Pow,
                   Rational, S, Symbol, Tuple, asin, atan, cbrt, cos, cosh,
                   exp, gamma, log, pi, sin, sqrt, symbols, tan)
from sympy.core.function import Derivative
from sympy.core.random import (test_derivative_numerically as
                               derivative_numerically, verify_numerically)
from sympy.simplify.cse_main import (cse, cse_release_variables, cse_separate,
                                     reps_toposort)
from sympy.simplify.cse_opts import sub_post, sub_pre
from sympy.simplify.simplify import nc_simplify, nsimplify

from exprenc import vector, write

w, x, y, z = symbols("w x y z")
x0, x1, x2 = symbols("x0 x1 x2")
A, B, C = symbols("A B C", commutative=False)
f = Function("f")

rng = random.Random(20)
out = []


# ----------------------------------------------------------------- cse

LEAVES = [w, x, y, z, x, y, z, Integer(2), Integer(-1), Rational(1, 2)]


def tree(depth, leaves):
    """A random expression."""
    if depth == 0 or rng.random() < 0.15:
        return rng.choice(leaves)
    kind = rng.choice(["add", "add", "mul", "mul", "pow", "fun"])
    if kind in ("add", "mul"):
        args = [tree(depth - 1, leaves) for _ in range(rng.randint(2, 4))]
        return (Add if kind == "add" else Mul)(*args)
    arg = tree(depth - 1, leaves)
    if kind == "pow":
        e = rng.choice([Integer(2), Integer(3), Integer(-1), Integer(-2),
                        Rational(1, 2), Rational(-1, 2), y, -y])
        return Pow(arg, e)
    return rng.choice([sin, cos, exp, f])(arg)


OPTIMIZATIONS = {
    "none": None,
    "basic": "basic",
    "empty": [],
    "subs": [(sub_pre, sub_post)],
    "pre": [(sub_pre, None)],
    "post": [(None, sub_post)],
}


def call_cse(exprs, ignored, optimizations, order, named):
    return cse(list(exprs), optimizations=OPTIMIZATIONS[optimizations],
               order=order, ignore=tuple(ignored),
               symbols=iter(symbols("t:50")) if named else None)


def add_cse(exprs, ignored=(), optimizations="none", order="canonical",
            named=False):
    out.append(vector(
        "cse", [Tuple(*exprs), Tuple(*ignored)],
        lambda e, i: call_cse(e, i, optimizations, order, named),
        optimizations=optimizations, order=order, named=named))


for exprs in [
        [], [x], [S(1), S(1)], [x + y, x + y], [-x - y, x + y],
        [x*y*z, x*y, x*y*z*w], [x + y + z, x + y, x + y + w, x + w],
        [x**2, x**-2, x**4, 1/x], [exp(x), exp(-x), exp(2*x)],
        [x0 + sin(x*y), x1*sin(x*y)], [(x - y)*(z - y), sqrt((x - y)*(z - y))],
        [sqrt(x + y)/(x + y), 1/sqrt(x + y)], [f(x), f(f(x)), f(f(f(x)))],
        [Derivative(f(x), x), Derivative(f(x), x) + f(x)],
        [A*B*C + A*B, A*B, B*A, A*B*A*B], [x*y*A*B, x*y*B, x*y*z*A],
        [-x*(y - z), x*(z - y), (y - z)**2], [2*(x + y), 3*(x + y), -(x + y)],
        [Tuple(x + y, z), Tuple(x + y, w)], [x + I*y, sin(x + I*y)]]:
    for optimizations in OPTIMIZATIONS:
        for order in ("canonical", "none"):
            add_cse(exprs, (), optimizations, order)
for i in range(170):
    count = rng.randint(1, 4)
    leaves = LEAVES + [A, B, A] if i % 5 == 0 else LEAVES
    exprs = [tree(rng.randint(1, 4), leaves) for _ in range(count)]
    ignored = [rng.choice([w, x, y, z])] if rng.random() < 0.25 else []
    add_cse(exprs, ignored, rng.choice(list(OPTIMIZATIONS)),
            rng.choice(["canonical", "canonical", "none"]),
            rng.random() < 0.2)

def separate(r, e):
    r, e = cse_separate(r, e)
    return [[tuple(p) for p in r], e]


for _ in range(12):
    exprs = [tree(4, LEAVES) for _ in range(3)]
    r, e = cse(exprs)
    pairs = Tuple(*[Tuple(*p) for p in r])
    mixed = list(pairs)
    rng.shuffle(mixed)
    plain = lambda ps: [tuple(p) for p in ps]
    out.append(vector("reps_toposort", [Tuple(*mixed)],
                      lambda p: [tuple(q) for q in reps_toposort(plain(p))]))
    out.append(vector("cse_release_variables", [pairs, Tuple(*e)],
                      lambda p, e: cse_release_variables(plain(p), list(e))))
    named = Tuple(*e, Eq(x, z + 1), Eq(y, y + 1), Eq(x + 1, z))
    out.append(vector("cse_separate", [pairs, named],
                      lambda p, e: separate(plain(p), list(e))))


# ----------------------------------------------------------- nsimplify

def add_nsimplify(e, constants=(), tolerance=None, full=False, rational=None,
                  conversion="base10"):
    out.append(vector(
        "nsimplify", [e, Tuple(*constants)],
        lambda e, c: nsimplify(e, tuple(c), tolerance, full, rational,
                               conversion),
        tolerance=tolerance, full=full, rational=rational,
        conversion=conversion))


EXACT = [
    Rational(1, 3), Rational(-22, 7), Rational(355, 113), sqrt(2), -sqrt(5)/3,
    (1 + sqrt(5))/2, cbrt(2), 2*pi, pi/4, pi**2/6, E, exp(-2), exp(pi),
    log(2), log(3)/2, sqrt(2)*pi, 2**Rational(1, 5), sin(1), cos(pi/5),
    atan(2), gamma(Rational(1, 3)), cosh(1), 3 + sqrt(7)*4, 1/pi, pi**E,
    sqrt(2) + sqrt(3), Integer(0), Integer(5), Rational(123456, 789),
    5**Rational(2, 3)/7, exp(Rational(1, 3)), Rational(1, 10**9),
    12345678 + sqrt(2), I*sqrt(3), 2 + 3*I, sqrt(2) + I/3, exp(I*pi/7)]
for e in EXACT:
    add_nsimplify(e)
    add_nsimplify(e.evalf(15))
    add_nsimplify(e.evalf(25), rational=False)
    add_nsimplify(e.evalf(15), rational=True)
    add_nsimplify(e, rational=False)
    add_nsimplify(e, constants=[pi], tolerance=1e-9)
    add_nsimplify(e.evalf(12), constants=[E, log(2)], full=True)
    add_nsimplify(e.evalf(15), tolerance=0.01)
for _ in range(90):
    v = Float(rng.choice([rng.uniform(-5, 5), rng.uniform(0, 1e-6),
                          rng.uniform(-1e8, 1e8), round(rng.uniform(0, 9), 3)]))
    add_nsimplify(v, rational=rng.choice([True, False, None]))
    add_nsimplify(v, rational=True, conversion="exact")
    add_nsimplify(v, tolerance=rng.choice([0.5, 0.1, 1e-3, 1e-6]),
                  rational=rng.choice([True, None]))
for e in [0.5*x, x**0.3333333333333333 + 1.2345, 2.5*x + sqrt(2.0),
          sin(0.1*x)*1e-20, x**2.0 - 1e30, Float("0.1", 30)*x, S.Infinity,
          -S.Infinity, S.NaN, S.ComplexInfinity, x + y, Float("1e-400"),
          Float("1.5e500")]:
    add_nsimplify(e)
    add_nsimplify(e, rational=True)
    add_nsimplify(e, tolerance=0.01)
    add_nsimplify(e, rational=True, tolerance=3)
    add_nsimplify(e, rational=True, conversion="exact")
add_nsimplify(sqrt(2), constants=[I])
add_nsimplify(sqrt(2), constants=[x])
add_nsimplify(Float(4.0)/(1 + sqrt(5.0)), constants=[GoldenRatio])


# --------------------------------------------------------- nc_simplify

def word(letters, n):
    parts = []
    for _ in range(n):
        s = rng.choice(letters)
        parts.append(s**rng.choice([1, 1, 1, 2, 3, -1, -2]))
    return Mul(*parts)


def add_nc(e, deep=True):
    out.append(vector("nc_simplify", [e], lambda e: nc_simplify(e, deep),
                      deep=deep))


for e in [A*B*A*B, A*B*A*B*C*A*B, (A*B)**-1*C, A**-1*B**-1, x*A*B*A*B,
          A*B*A**-1*B*A**-1, (A*B*A*B*C)**2*(A*B*A*B*C), A**2*B*A**2*B*A**2,
          A*B*B*A*B*B, (B*A*B*A)**-2, x + y, S.One, A, A*B + B*A,
          2*A*B*A*B - 3*A*B, (A*B*A*B)**x, A**-1*(B*A)**-1*(B*A)**-2]:
    add_nc(e)
    add_nc(e, False)
for i in range(110):
    e = word([A, B] if i % 2 else [A, B, C], rng.randint(2, 9))
    if i % 7 == 0:
        e = Pow(e, rng.choice([2, -1, -2]))*word([A, B], 2)
    if i % 11 == 0:
        e = x*e
    add_nc(e)


# ------------------------------------------------------------- mpmath

def add_identify(value, dps, constants=(), **options):
    def run(value):
        with mpmath.workdps(dps):
            return mpmath.identify(value._to_mpmath(mpmath.mp.prec),
                                   list(constants), **options)
    out.append(vector("identify", [value], run, dps=dps,
                      constants=list(constants),
                      tol=options.get("tol"), full=options.get("full", False),
                      maxcoeff=options.get("maxcoeff", 1000)))


for e in EXACT[:31]:
    if e.is_real:
        add_identify(e.evalf(30), 15)
        add_identify(e.evalf(30), 15, ["pi", "e"])
        add_identify(e.evalf(30), 20, ["log(2)"], full=True)
        add_identify(e.evalf(30), 10, tol=1e-6, maxcoeff=50)


def add_pslq(values, dps, tol=None, maxcoeff=1000, maxsteps=100):
    def run(values):
        with mpmath.workdps(dps):
            xs = [v._to_mpmath(mpmath.mp.prec) for v in values]
            return mpmath.pslq(xs, tol=None if tol is None else mpmath.mpf(tol),
                               maxcoeff=maxcoeff, maxsteps=maxsteps)
    out.append(vector("pslq", [Tuple(*values)], run, dps=dps, tol=tol,
                      maxcoeff=maxcoeff, maxsteps=maxsteps))


NUMBERS = [e.evalf(60) for e in EXACT if e.is_real and e.is_irrational]
for i in range(45):
    values = rng.sample(NUMBERS, rng.randint(1, 4))
    if i % 3:
        ks = [rng.randint(-20, 20) for _ in values]
        total = Add(*[k*v for k, v in zip(ks, values)])
        if total:
            values.append(total.evalf(50))
    add_pslq(values, rng.choice([15, 30]), rng.choice([None, 1e-10]),
             rng.choice([10, 1000, 10000]), rng.choice([20, 100, 1000]))
add_pslq([Float(1), Float(0)], 15)
add_pslq([Float(1), Float(1e-30)], 15)

for e in [sqrt(2), GoldenRatio, cbrt(2) + 1, sqrt(2) + sqrt(3), pi,
          Rational(3, 7), Integer(0), cos(pi/5)]:
    for n in (0, 1, 2, 4):
        def run(v, n=n):
            with mpmath.workdps(15):
                return mpmath.findpoly(v._to_mpmath(mpmath.mp.prec), n)
        out.append(vector("findpoly", [e.evalf(30)], run, n=n))


# ------------------------------------------------------------- random

out.append(vector("doit_numerically", [y**2, Float(1.5)],
                  lambda e, z0: Derivative(e, x).doit_numerically(z0)))
UNARY = [sin(x), exp(x**2), log(x), sqrt(x)*cos(x), x**x, 1/(x - 1), x**3,
         atan(x), asin(x/5), tan(x), x**(I + 1), exp(I*x)/x, sin(cos(x)),
         log(x + sqrt(x)), Integer(3), 2.5*x]
for e in UNARY:
    for z0 in (Float(0.75), Float(2.5) + I*Float(-0.375)):
        out.append(vector("doit_numerically", [e, z0],
                          lambda e, z0: Derivative(e, x).doit_numerically(z0)))
    out.append(vector("test_derivative_numerically", [e],
                      lambda e: derivative_numerically(e, x)))
out.append(vector("test_derivative_numerically", [x*y],
                  lambda e: derivative_numerically(e, x)))
for g, h in [(sin(x)**2 + cos(x)**2, S.One), (sin(2*x), 2*sin(x)*cos(x)),
             (sin(x), cos(x)), (x - x, S.Zero), (S.Zero, x), (x, S.Zero),
             (sqrt(x**2), x), (sqrt(x**2), -x), (exp(x + y), exp(x)*exp(y)),
             ((x + y)**2, x**2 + 2*x*y + y**2), (x*y, x + y),
             (x + 1e-7, x), (x + 1e-5, x), (S.One, S.One), (pi, Float(3.1415926536)),
             (log(x*y), log(x) + log(y)), (x/1000, x/1000 + 1e-6)]:
    out.append(vector("verify_numerically", [g, h], verify_numerically))
for g in [x, sin(x) + 1, log(x)/x, x*0 + 3, sqrt(2), pi - 3, S.One/3,
          sin(1)**2 + cos(1)**2 - 1, 1/x - 1/x**2, (x + 1)**2 - x**2 - 2*x - 1,
          f(x), f(1), x**y*0 + 5, gamma(x), S.Infinity, S.NaN, 2.5*I, E**x]:
    for digits in (None, 2, 20):
        out.append(vector("_random", [g], lambda g, n=digits: g._random(n),
                          n=digits))
    out.append(vector("_random_region", [g],
                      lambda g: g._random(None, 0, -2, 4, 0.5)))


write("cse", out, "cse, nsimplify, nc_simplify, identify, pslq, findpoly and "
      "core.random's comparisons")
