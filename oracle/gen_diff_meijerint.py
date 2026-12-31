"""Differential vectors for `sympy.integrals.meijerint`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_meijerint.py

Writes oracle/diff/core_meijerint.json, replayed by
crates/rsympy-core/tests/diff_meijerint.rs. The helper functions on many
integrands; the drivers `meijerint_indefinite`, `meijerint_definite` and
`meijerint_inversion`; and the functions between them on what the drivers
hand them, recorded while they ran.
"""

import random

from sympy import (Abs, Add, And, Ci, Ei, Eq, Heaviside, I, Max, Mul, Ne, Not, Or, Piecewise, Pow,
                   Rational, S, Si, Symbol, arg, besselj, besselk, cos, cosh, default_sort_key, Dummy,
                   elliptic_k, erf, erfc, exp, exp_polar, expint, fresnels, gamma, log, lowergamma,
                   meijerg, oo, periodic_argument, pi, polar_lift, principal_branch, re, sin, sinh,
                   sqrt, symbols, tan, unbranched_argument, uppergamma)
from sympy.core.cache import clear_cache
from sympy.functions.special.hyper import TupleArg
from sympy.integrals import meijerint as M
from sympy.integrals.transforms import InverseLaplaceTransform

import exprenc
from exprenc import vector, write

for cls in (TupleArg, InverseLaplaceTransform):
    exprenc._NS[cls.__name__] = cls
    exprenc._RAW_NS[cls.__name__] = exprenc._raw(cls)

x, t, y, z, a, b, c, d = symbols("x t y z a b c d")
p, q, mu = symbols("p q mu", positive=True)
r = Symbol("r", real=True)
R = Rational

INTEGRANDS = [
    S.One, x, x**2, x**R(-1, 2), sqrt(x), x**a, 1/(x + 1), 1/(x + p)**2, 1/(x**2 + 1), (x + 1)**a,
    sqrt(x + 1), 1/sqrt(1 - x**2), sqrt(1 - x), exp(-x), exp(-p*x), exp(-x**2), exp(-p*x**2 + q*x),
    exp(x), exp(-1/x), x*exp(-x), x**(a - 1)*exp(-x), sin(x), cos(x), sin(p*x)/x, sin(x)**2,
    cos(x**2), sin(x)*exp(-x), sin(x)*cos(x), log(x), log(x)**2, log(x + 1), log(x)/(x + 1),
    log(x)*exp(-x), sinh(x), cosh(x)*exp(-2*x), x*sinh(x), exp(-Abs(x)), Heaviside(1 - x),
    Heaviside(x - 1)/x**2, Heaviside(1 - x)*x, Heaviside(p - x)*x**2, erf(x), erfc(x), erf(x)*exp(-x),
    besselj(0, x), besselj(a, x), x*besselj(1, x)*exp(-x), besselj(0, x)*besselj(1, x),
    besselk(0, x), Ei(-x), Si(x), Ci(x), expint(1, x), fresnels(x), elliptic_k(x), lowergamma(a, x),
    uppergamma(2, x), exp(-x)*(x + 1), x + sin(x), exp(-(x - mu)**2), exp(-(x - 1)**2/2)*x,
    (x + 1)*exp(-x)*sin(x), tan(x), x**x, sin(x + 1), sin(x)/(x + 1), exp(-x)/(x + 1), x*(x + y),
    3*y*x**2*sin(x), (x**2 + 1)**R(-3, 2), 1/(x*(x + 1)), 5*x**3*exp(-3*x)/y, exp(-x - 1/x),
    x**p/(1 + x**q), Abs(x - 1)*x, Abs(1 - x**2)**a, sin(x)**3, cos(2*x)*cos(3*x), exp(I*x), S.Zero,
    meijerg([a], [b], [c], [d], x), meijerg([a], [b], [c], [d], 2*x**2)*x,
    meijerg([R(1, 2)], [], [1, 0], [], x**2 + y*x**2), meijerg([a], [b], [c], [d], x**2 + x),
    meijerg([a], [b], [c], [d], x**y), x*exp(-x)*besselj(0, x)*sin(x), sqrt(1 + x)*exp(-x)*x**2*y,
]

DEFINITE = [
    (exp(-x), 0, oo), (exp(-p*x), 0, oo), (exp(-x**2), -oo, oo), (exp(-x**2), 0, oo), (x, 0, 1),
    (x**2, -1, 2), (sin(x), 0, pi), (1/(1 + x**2), 0, oo), (1/(1 + x**2), -oo, oo),
    (exp(-(x - mu)**2), -oo, oo), (x*exp(-(x - mu)**2/2), -oo, oo), (sin(x)/x, 0, oo),
    (x**(p - 1)*exp(-x), 0, oo), (x**(p - 1)*(1 - x)**(q - 1), 0, 1), (exp(-a*x), 0, oo),
    (exp(-p*x)*sin(q*x), 0, oo), (log(x), 0, 1), (log(x)*exp(-x), 0, oo), (exp(-x)*x**2, 1, oo),
    (exp(-x), oo, 0), (exp(-x), -oo, 1), (exp(x), -oo, 0), (x, 0, 0), (x**2, a, b),
    (exp(-Abs(x)), -oo, oo), (besselj(0, x)*exp(-p*x), 0, oo), (sinh(x)*exp(-2*x), 0, oo),
    (exp(-x)*cosh(p*x), 0, oo), (1/x, 1, oo), (x**-2, 1, oo), (x**-2, 2, 3), (sqrt(x), 0, 4),
    (sqrt(1 - x**2), 0, 1), (1/sqrt(1 - x**2), 0, 1), (besselj(1, x), 0, oo), (cos(x**2), 0, oo),
    (exp(-x - 1/x), 0, oo), (tan(x), 0, 1), (x**x, 0, 1), (S.One, 0, 1),
    (meijerg([], [], [0], [], x)*exp(-x), 0, oo), (exp(-x)*(x + 1), 0, oo), (sin(x)**2/x**2, 0, oo),
    (exp(-x)*Heaviside(x - 1), 0, oo), (erfc(x), 0, oo), (x*exp(-x**2)*erf(x), 0, oo),
    (log(x)/(x + 1)**2, 0, oo), (exp(-x**2)*sin(x), -oo, oo), (1/(x - 1), 2, oo),
    (exp(-p*Abs(x - 1)), -oo, oo), (x, oo, oo), (exp(-x), 1, 2), (r*x**2, 0, y), (x**y, 0, 1),
]

# (x**-a is missing: its answer holds an InverseLaplaceTransform, with a Dummy
# made at import)
INVERSION = [
    1/x, 1/x**2, 1/(x + 1), 1/(x**2 + 1), exp(-x)/x, exp(-p*x)/x**2, x**-R(1, 2), exp(-x), S.One,
    y, exp(-sqrt(x))/x, log(x)/x, exp(-x)*exp(-2*x)/(x + 1), 2**(-x)/x, Heaviside(x),
    1/(x**2 + 1)**R(1, 2), exp(-I*x), (x + 1)**-2, x, exp(-(x + 1)**2), exp(-(x + 1)), x/(x**2 + p**2),
]

CONDITIONS = [
    S.true, S.false, x > 0, And(x < 1, y > 2), Or(x < y, Eq(x, y)), Or(x > y, Eq(x, y)),
    Or(Abs(arg(a)) < pi, Eq(Abs(arg(a)), pi)), And(Abs(arg(a)) <= pi, Ne(Abs(arg(a)), pi)),
    Or(p < q, Eq(p, q), x > 1), And(Eq(x, 1), Eq(x, 1)), Not(x > 1), Eq(p*x, 0), Ne(2*x, 4),
    And(2*x > 4, -3*y < 6), Eq(Abs(periodic_argument(polar_lift(a), oo)), 0),
    And(Abs(unbranched_argument(a)) < pi/2, Ne(Abs(unbranched_argument(a)), 0)),
    Or(And(Eq(Abs(arg(x)), 0), y < 1), And(Abs(arg(x)) < 2, y < 1)), Eq(principal_branch(a, pi), 0),
    And(Abs(arg(a**2)) < pi, Abs(arg(a)) < pi/2), Or(And(x > 1, y > 1), And(x > 1, y < 1)),
    Eq(Abs(periodic_argument(exp_polar(I*pi)*a, oo)), pi), Eq(x*y, 0), (x < y) | (y < z) | Eq(x, y),
    Or(Abs(arg(z)) <= pi, Abs(arg(z)) < pi), And(Eq(re(a), 0), re(a) < 1), 3*p < 6*q, Max(x, 1) > 2,
]

CAPTURED = ["_condsimp", "_check_antecedents_1", "_check_antecedents", "_check_antecedents_inversion",
            "_rewrite_saxena_1", "_rewrite_saxena", "_int0oo_1", "_int0oo", "_rewrite_inversion",
            "_int_inversion", "_rewrite_single"]


def sorted_set(f):
    return lambda *args: sorted(map(S, f(*args)), key=default_sort_key)


def names(f):
    return lambda *args: [k.__name__ for k in f(*args)]



def with_symbols(e):
    """Symbols for the Dummies, whose indices differ from run to run."""
    if not hasattr(e, "atoms"):
        return e
    return e.xreplace({s: Symbol(f"{s.name}_", **s._assumptions_orig) for s in e.atoms(Dummy)})


def main():
    calls = []

    def capture(name, f):
        def wrapped(*args, **kwargs):
            calls.append((name, args + tuple(kwargs.values())))
            return f(*args, **kwargs)
        return wrapped

    originals = {n: getattr(M, n) for n in CAPTURED}
    for n in CAPTURED:
        setattr(M, n, capture(n, originals[n]))
    clear_cache()
    M._rewrite_single(S.One, x)   # makes the lookup table

    drivers = []
    for f in INTEGRANDS:
        drivers.append(vector("indefinite", [f, x], M.meijerint_indefinite))
    for f, lo, hi in DEFINITE:
        drivers.append(vector("definite", [f, x, S(lo), S(hi)], M.meijerint_definite))
    for f in INVERSION:
        drivers.append(vector("inversion", [f, x, t], M.meijerint_inversion))
    for n in CAPTURED:
        setattr(M, n, originals[n])

    vectors = []
    helpers = [
        ("_mytype", names(M._mytype)), ("_exponents", sorted_set(M._exponents)),
        ("_functions", lambda *v: sorted(k.__name__ for k in M._functions(*v))),
        ("_find_splitting_points", sorted_set(M._find_splitting_points)),
        ("_split_mul", M._split_mul), ("_is_analytic", M._is_analytic),
        ("_get_coeff_exp", M._get_coeff_exp), ("_rewrite1", M._rewrite1), ("_rewrite2", M._rewrite2),
    ]
    for f in INTEGRANDS:
        for op, fn in helpers:
            vectors.append(vector(op, [f, x], fn))
        vectors.append(vector("_mul_args", [f], M._mul_args))
    for f in [2*x, 3*x**2, x**-1, y*x**(a + 1), x + 1, 1/(y*x), x**x, (2*x)**a, (p*x)**2, x*(y + 1)]:
        vectors.append(vector("_get_coeff_exp", [f, x], M._get_coeff_exp))
    for f in CONDITIONS:
        vectors.append(vector("_condsimp", [f], M._condsimp))
        vectors.append(vector("_eval_cond", [f], M._eval_cond))
    G = [meijerg([a], [b], [c], [d], x), meijerg([R(1, 3), a], [b], [c, 0], [d, R(1, 2)], p*x),
         meijerg([], [], [0], [], x), meijerg([R(1, 2)], [], [0], [R(1, 3)], x**2)]
    for g in G:
        vectors.append(vector("_flip_g", [g], M._flip_g))
        for n in (1, 2, 3):
            vectors.append(vector("_inflate_g", [g, n], M._inflate_g))
        for n in (S(1), S(2), R(1, 2), R(2, 3), R(-3, 2), S(0)):
            vectors.append(vector("_inflate_fox_h", [g, n], M._inflate_fox_h))
    for e in (x*exp_polar(3*pi*I), x*exp_polar(I*pi/2), polar_lift(-3), polar_lift(x)*y, p):
        for full in (False, True):
            for per in (2*pi, 4*pi, oo):
                vectors.append(vector("_my_principal_branch", [e, S(per), full], M._my_principal_branch))
    rng = random.Random(1)
    for name in CAPTURED:
        seen, args = set(), []
        for n, v in calls:
            v = tuple(map(with_symbols, v))
            if n == name and v not in seen:
                seen.add(v)
                args.append(v)
        for v in rng.sample(args, min(len(args), 45)):
            if name == "_condsimp":
                v = v[:1]
            if any(e is None for e in v) or any(isinstance(e, int) and not isinstance(e, bool) for e in v):
                continue
            if name == "_condsimp" and isinstance(v[0], bool):
                continue
            vectors.append(vector(name, list(v), originals[name]))
    write("meijerint", vectors + drivers, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
