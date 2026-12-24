"""Differential vectors for `sympy.solvers.solveset` and
`sympy.solvers.decompogen`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_solveset.py

Writes oracle/diff/core_solveset.json, replayed by
crates/rsympy-solvers/tests/diff_solveset.rs. `op` is the name of the SymPy
function. An answer is text (see `text`), because most sets hold Dummies that
the call made: those are numbered in the order they appear.
"""

import importlib
import itertools
import re

import sympy as sp
from sympy import (Abs, And, Eq, Function, FiniteSet, I, Integer,
                   Interval, Max, Min, Mod, Ne, Piecewise, Rational,
                   S, Symbol, Tuple, acos, acosh, acot, arg, asin, asinh, atan,
                   conjugate, cos, cosh, cot, coth, csc, csch, exp, log, oo, pi,
                   sec, sech, sin, sinh, sqrt, symbols, tan, tanh, zoo)
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import TrigonometricFunction

from exprenc import enc, vector, write

# (the package's names of these modules are functions)
dg = importlib.import_module("sympy.solvers.decompogen")
ss = importlib.import_module("sympy.solvers.solveset")

x, y, z, a, b = symbols("x y z a b")
xr, r = symbols("x r", real=True)
p = Symbol("p", positive=True)
m = Symbol("m", negative=True)
k = Symbol("k", integer=True)
c = Symbol("c", complex=True)
f = Function("f")


def text(v):
    """The answer as text, with its Dummies numbered as they appear."""
    if isinstance(v, (tuple, list)):
        return "(" + ", ".join(map(text, v)) + ")"
    if isinstance(v, dict):
        return text(list(v.items()))
    return enc(v) if isinstance(v, sp.Basic) else repr(v)


def numbered(t):
    seen = {}
    return re.sub(r"dummy_index=(\d+)",
                  lambda i: f"dummy_index={seen.setdefault(i[1], len(seen))}", t)


VECTORS = []


def add(name, *args, call=None):
    fn = call or getattr(ss, name, None) or getattr(dg, name)
    VECTORS.append(vector(name, args, lambda *v: numbered(text(fn(*v)))))


# ---------------------------------------------------------------------------
# inversion

TRIG = (sin, cos, tan, cot, sec, csc)
HYP = (sinh, cosh, tanh, coth, sech, csch)


def shapes(v):
    yield from (v + 3, 3*v, a*v + b, v/a - 2, exp(v), exp(2*v + 1), 2**v, 2**exp(v),
                log(v), log(3*v) + 1, Abs(v), Abs(v + 1), Abs(Abs(v) - 1), exp(Abs(v)),
                v**2, v**3, v**4 - 1, (v - 1)**3, v**Rational(1, 2), v**Rational(3, 2),
                v**Rational(2, 3), v**Rational(1, 3), v**-2, 1/v, v**pi, v**Integer(1).n(),
                v**a, v**k, (-2)**v, (-3)**(v + 1), S.Zero**v, a**v, p**v, m**v,
                v**v, v + v**31, f(v), f(v) + 1, conjugate(v), asin(v), acosh(v), atan(2*v),
                exp(exp(v)), exp(exp(exp(v))), log(log(v)), sqrt(v + 1) - 2, zoo*v, v + oo,
                exp(I*v), exp(1/v), asinh(v)**2, acos(v) - acot(1))
    for g in TRIG + HYP:
        yield from (g(v), g(2*v + 1), g(exp(v)), 3*g(v) - 1, exp(g(v)), g(a*v))
    yield from (tan(tan(v)), sin(cos(v)), sinh(sinh(v)), cosh(sinh(v)), tanh(sin(v)),
                sin(v**2), sin(v)**2, Abs(sin(v)), sin(sinh(v)))


RHS = (y, p, m, r, p + 1, S.Zero, S.One, Integer(-1), Integer(2), Rational(1, 2), -S.Exp1,
       I, 1 + I, Integer(-8), sqrt(2), pi/4, oo, S(0.5))

for i, e in enumerate(shapes(x)):
    for j, v in enumerate(RHS):
        if (i + j) % 7 == 0:
            add("invert_real", e, v, x)
        if (i + j) % 7 == 1:
            add("_invert", e, v, x)
for i, e in enumerate(shapes(xr)):
    add("invert_real", e, RHS[i % len(RHS)], xr)
    if i % 4 == 0:
        add("_invert", e, RHS[(i // 4) % len(RHS)], xr, Interval(0, 5))
for args in ((x, x, x), (S.One, y, x), (x, y, S.One), (x + y, y, y), (exp(x), exp(x), x),
             (sp.LambertW(x), y, x), (sp.atan2(x, y), z, x), (Max(x, 1), y, x)):
    add("invert_real", *args)
    add("_invert", *args)
for g in TRIG + HYP:
    for s in (FiniteSet(Rational(1, 2), 3), FiniteSet(y), S.Reals, Interval(-3, 2),
              Interval.open(0, 1), sp.Range(-2, 3)):
        add("_invert_trig_hyp_real", g(x), s, x)
        add("_invert_trig_hyp_complex", g(x), s, x)
for s in (FiniteSet(1, 2), FiniteSet(-1), FiniteSet(0), FiniteSet(y, 1), FiniteSet(y, z),
          Interval(-1, 2), S.Reals, S.Naturals):
    add("_invert_abs", x, s, x)
    add("_invert_abs", x + 1, s, x)

# ---------------------------------------------------------------------------
# predicates

EQS = (x, x + 1, x*y, exp(x), exp(x) + x, exp(x) + exp(2*x), 2**x - 3**(x + 1), x**x, x**2,
       log(x), log(x) + log(x + 1), log(x)**2, x*log(x), log(x)*log(x - 1), log(x)*y + 1,
       log(log(x)), log(y) + 1, exp(log(x)), y*exp(x)*2**x, 3**(2*x)*y - 5, exp(y) + 1,
       (exp(x) + 1)*(exp(x) - 1), x*exp(x) - 1, exp(x) + x + 1, x**2 - 2**x, log(x) + x,
       x*sin(x), sin(x) + cos(x), sin(x) + x, sinh(x) + x + exp(x), sin(y) + x + x**2,
       2**x + x**2 + sin(x), (x + 1)*exp(x) + y, sqrt(x) + 2**(x + 1), x + 2*exp(2*x) - 1,
       Mod(x, 3), Mod(x, 3) - 1, Mod(x**2, 5)*2 + 1, Mod(x, y), Mod(x, 3) + x, Mod(y, 3) + x,
       Mod(x, 3) + Mod(x, 5), exp(Mod(x, 3)), Mod(x + k, 7) - 2, Mod(x, k) - 1)
for e in EQS:
    for name in ("_is_exponential", "_is_logarithmic", "_is_lambert", "_is_modular"):
        add(name, e, x)

ARGS = (x, 2*x + 1, a*x + b, x/a, x**2, x**2 + x, (x + 1)**2 - x**2, x*(1/x + 1), sqrt(x), 1/x,
        sin(x), sin(y)*x, exp(x), y**2, x*pi + I, x**y, a*(x + 1)**3, x*(x + a), Abs(x) + x,
        x*(y - 1) + x*(1 - y), x*S(2.5))
for g, h, cls in ((sin, tan, TrigonometricFunction), (tanh, sinh, HyperbolicFunction)):
    for u in ARGS:
        for e in (g(u), g(u) + h(x) - a, y*g(u)*h(u)**2, x*g(u), g(u)**x, g(u) + x, 1/g(u)):
            add("_is_function_class_equation", e, x, cls.__name__,
                call=lambda e, v, _, cls=cls:  # (it can be `true`)
                bool(ss._is_function_class_equation(cls, e, v)))

EXPRS = (x, x**2, 1/x, 1/(x - 1), 1/(1 + 1/(x + 1)**2), log(x), exp(1/x), x/sin(x), tan(x),
         sqrt(x)/(x - 1), Piecewise((0, Eq(x, 0)), (1/x, True)), Piecewise((1/x, x > 1), (x, True)),
         Piecewise((x, x > 0)), Piecewise((1/x, y > 1), (x, True)), x*y, Integer(0), y/(x + y),
         x < 1/y, Tuple(x, 1/x), f(x), f(1/x), Abs(1/x), sp.gamma(x), sp.zeta(x))
for e in EXPRS:
    for v in (0, 1, -1, oo, zoo, y, Rational(1, 2), I, -oo):
        add("domain_check", e, x, S(v))
for e in (x, y + x, x*r, 1/x, 1/p, exp(x), exp(xr), log(x), log(p), log(r), sin(x), sin(xr), tan(x),
          x**2, sqrt(x), sqrt(r), x**y, 2**r, p**r, Abs(x), arg(x), conjugate(c), f(x), x + oo,
          Integer(3), sinh(r), atan(x), asin(r)):
    for d in (S.Complexes, S.Reals, Interval(0, 1)):
        add("_is_finite_with_finite_vars", e, d)
for e in (Abs(x), Abs(Abs(x) + 1), Abs(x) + Abs(y)*Abs(Abs(x) - Abs(y)), x + 1,
          exp(Abs(x))/Abs(x + 1), Abs(x)**2 - Abs(x*y), Abs(sin(Abs(x))) + sin(Abs(x))):
    add("_masked", e, call=lambda e: ss._masked(e, Abs))

# ---------------------------------------------------------------------------
# linear systems

LINEAR = (x, S.Zero, y, 2*x + y, x*y, x + y + 3, (x + 1)*z, z*(x + 2*y) + 3*x, x**2, sin(x), sin(z),
          x*(y + 1), x*(y - y), Eq(x, y), Eq(x + 1, 2*y + z), Eq(x, x + 1, evaluate=False),
          Eq(x**2, x), x*(x + 1) - x**2, 1/x, x/z, exp(z)*(x - z) + 5, z*(z*(x + 1) + y) - x)
for e in LINEAR:
    for syms in ((x,), (x, y), (y, x), (x, y, z), (x, x), (x, S.One)):
        add("linear_coeffs", e, *syms)
        add("linear_coeffs:dict", e, *syms, call=lambda e, *s: ss.linear_coeffs(e, *s, dict=True))
for eqs in itertools.combinations(LINEAR, 2):
    if len(str(eqs)) % 4 == 0:
        def rows(e1, e2, *syms):
            A, b = ss.linear_eq_to_matrix([e1, e2], *syms)
            return A.tolist(), list(b)
        add("linear_eq_to_rows", *eqs, x, y, call=rows)

# ---------------------------------------------------------------------------
# solveset

SOLVE = (x - 1, x + y, 3*x - y, exp(x) - 3, exp(x) + 1, exp(2*x) - y, 2**x - 10, 3**(x + 2), log(x) - 3,
         log(2*x + 1), y - b*exp(a/x), sin(x), sin(x) - S.Half, 2*cos(x) - 1, tan(2*x + 1) - 1, sin(a*x),
         tan(a*x + b) - y, sinh(x) - 1, cosh(x) - 1, tanh(3*x), sech(x) - 2, coth(x) - y, csc(x), cot(x) - y,
         (x - 1)*(x + 2), (exp(x) - 3)*(a*x + b), (x - 1)*exp(x), x/(x - 1), 1/x, x**3, x**5*y, sqrt(x),
         S.Zero, S.One, S.Zero**x - 1, S.Zero**x - 100, (-3)**x - 9, (-3)**x + 9, x**a, a**x - b,
         sin(x)*(x - 1), exp(x)*sin(x), Eq(x, 1), Eq(exp(x), y), x - y**2*I, x*I, Mod(x, 3), Mod(x, 7) - 2,
         Mod(5*x, 7) - 3, Mod(x + 2, 7) - 1, Mod(x, 5) - 7, Mod(x, 3) - S.Half, 2*Mod(x, 9) - 4,
         -Mod(x, 9) + 4, Mod(x, 3) - I, Mod(x, y) - 1, Mod(x**2 + 1, 3) - 1,
         Piecewise((x - 1, x > 0), (x + 1, True)), Piecewise((x - 1, x < 0), (x, True)), Abs(x), atan(x) - 1,
         asin(x) - 5, S.true, S.false, And(x > 1, x < 3), Ne(x, 1), f(x), f(x) - 1, x**2*exp(x),
         (x - p)*(x - m), exp(exp(x)) - 2, x*(y - 1), 1/(x - y), log(x)*x, x - oo, x*oo, sqrt(2)*x - pi,
         arg(x), x - 0.5, exp(x) - 0.5, sin(x) - 0.5)
for e in SOLVE:
    for d in (S.Complexes, S.Reals, Interval(0, 10), S.Integers):
        add("solveset", e, x, d)
for e in SOLVE[:40]:
    add("solveset", e)
    add("solveset", e.xreplace({x: xr}), xr, S.Reals)
for args in ((x, S.Reals), (x, x, Integer(2)), (S.Reals, x), (Tuple(x, y), x), (x + y,)):
    add("solveset", *args)
for e in (x - 1, exp(x), sin(x) - S.Half, (x - 1)*(x + 2), S.Zero):
    add("solvify", e, x, S.Reals)
for e in (exp(x) + x, exp(2*x) - exp(x) + 1, log(x) + x, 3*x - 2, exp(x) - 4, x**2 + sin(x)):
    for d in (S.Complexes, S.Reals):
        add("_transolve", e, x, d)

# ---------------------------------------------------------------------------
# decompogen

for e in (sin(cos(x)), sqrt(6*x**2 - 5), exp(sin(x)), 2**x, x**y, sin(x), f(sin(x)), x, y, Integer(1),
          Abs(cos(x)), Max(3, x), Max(sqrt(2*x), x + y), Max(sin(x), cos(x), y), Min(sin(cos(x)), cos(cos(x))),
          Max(exp(x)**2, 1), x < 5, sp.S.Reals, log(sqrt(sin(x))), Max(sin(x), sqrt(sin(x)))):
    add("decompogen", e, x)
for g in ((sin(x), cos(x)), (x**2 + x + 1, sin(x)), (sqrt(x), 6*x**2 - 5), (x,), (sin(x), sqrt(x), cos(x), x**2 + 1),
          (x**2, y, x), (x*y, exp(x), log(x))):
    add("compogen", *g, x, call=lambda *v: dg.compogen(list(v[:-1]), v[-1]))

# ---------------------------------------------------------------------------
# matrices, polys and the parts of the sets that need a solver

ROWS = (((1, 2, 3), (4, 5, 6)), ((1, 2, 3), (2, 4, 6)), ((1, 2, 3), (2, 4, 7)), ((a, 1, b), (1, a, 1)),
        ((0, 0, 0), (0, 1, 2)), ((1.5, 2, 1), (3, -1, 0.5)), ((I, 1, 0), (1, I, 2)),
        ((sqrt(2), 1, 1), (2, sqrt(2), 3)), ((a, b, 0), (2*a, 2*b, 0)))


def system(rows):
    return sp.Matrix(rows)


for rows in ROWS:
    rows = Tuple(*(Tuple(*q) for q in rows))
    add("linsolve:augmented", rows, x, y,
        call=lambda q, *s: ss.linsolve(system(q), *s))
    add("linsolve:pair", rows, x, y,
        call=lambda q, *s: ss.linsolve((system(q)[:, :-1], system(q)[:, -1]), *s))
    add("linear_eq_to_matrix:matrix", rows, x, y,
        call=lambda q, *s: [list(v) for v in ss.linear_eq_to_matrix(
            system(q)[:, :-1]*sp.Matrix(s) - system(q)[:, -1], *s)])

POLYS = (x**2 - 2, x**3 - x - 1, x**4 + 1, x**5 - x + 1, 3*x**3 - 7*x + S(1)/3, x**2 + 1, x*(x**2 + 4),
         1.5*x**2 - x + 0.25, x**3 + I*x - 1.0, (x**2 + 9)*(x - 4), x**6 + x**2 + 1, 2*x**5 - S(3)/7,
         x**3 + 0.5*x**2 + 0.5 + I, x**2 + 2.0*x + 5, 7*x**7 - 3*x**2 + x - 11, x - 3, Integer(5))
for e in POLYS:
    for n in (15, 30):
        add("nroots", sp.Poly(e, x).as_expr(), x, Integer(n),
            call=lambda e, v, n: sp.Poly(e, v).nroots(n=int(n)))
for e in (((x**2 - 1)*(x - 2)).subs(x, x*(1 + sqrt(2))), (x**2 - 3).subs(x, x + sqrt(2)),
          (x**3 - 2).subs(x, x + sqrt(5)), x**2 - sqrt(2)*x + 1, x**3 + sqrt(3)*x + 1,
          (x**3 - x - 1).subs(x, x*sqrt(3)), 1.5*x**2 - x - 3, x**3 - 1.0*x + 2, x**4 + 0.5):
    add("roots", e, x, call=lambda e, v: sp.roots(e, v))

n = Symbol("n")
IMAGES = [(n, e, S.Integers) for e in (2*n + 1, 3*n, n**2, n*pi, pi*n/2 + 1, I*n, n + I*n, n**2 + I*(n**2 - 4),
                                       exp(n), 1/n, (n - 1)*I + n, n/(n - 2), n*a)]
IMAGES += [(n, e, S.Naturals) for e in (2*n - 7, 1/n, n**2 + 1, sqrt(n))]
IMAGES = [sp.ImageSet(sp.Lambda(v, e), t) for v, e, t in IMAGES]
OTHERS = (S.Reals, S.Integers, Interval(-5, 9), Interval.open(0, 4), Interval(1, oo), Interval(0, 1),
          sp.ImageSet(sp.Lambda(n, 4*n + 3), S.Integers), sp.ImageSet(sp.Lambda(n, n**2 - 1), S.Integers))
for e in IMAGES:
    for o in OTHERS:
        if e.has(I) and isinstance(o, sp.ImageSet):
            continue  # (diophantine of complex numbers: by the hash order)
        add("intersect", e, o, call=lambda e, o: e.intersect(o))
    for o in (S.Zero, S.One, S(3), S(7)/2, pi, I, -5 + I, y):
        add("contains", e, o, call=lambda e, o: e.contains(o))
for e in (x**2, x**3 - 3*x, 1/x, x + 1/x, exp(x), log(x), Abs(x), x**4 - 2*x**2, sqrt(x), 1/(x**2 - 1), 2*x + 1,
          x**2 - 3*x + 2, 1/(x - 3)):
    for d in (Interval(-2, 2), Interval(1, 2), Interval.open(1, 4), Interval.Lopen(0, 1)):
        add("imageset", sp.Lambda(x, e), d, call=sp.imageset)
for e in (x**3 > x, x**4 < 1, 1/x > 2, Abs(x) < 3, exp(x) > 1, sin(x) > 2, sin(x) < 2, sin(x) > 0, x**3 - 2 >= 0,
          (x - 1)*(x - 2)*(x - 3) <= 0, Ne(x**3, 8), And(x**3 > 1, x < 5), x/(x + 1) < 2, log(x) < 1,
          And(sin(x) < 2, x > 1), sqrt(x) > 2, Eq(x**3, x)):
    add("as_set", e, call=lambda e: e.as_set())
for e in (sin(x), sin(2*x) + cos(3*x), tan(x)**2, x**3 + 1, exp(x), Abs(sin(x)), sin(x)*cos(x), sin(pi*x), Mod(x, 4),
          log(x), x + sin(x), Integer(3), sin(x) > 0, sec(x/3), exp(I*x), sin(x)**2 + x**2):
    add("periodicity", e, x, call=sp.periodicity)

# Float coefficients in _solve_trig2 (Rational(c))
for e in (sin(0.5*x) - cos(0.5*x), sin(1.5*x) + sin(x), cos(0.25*x) - S.Half, 2*sin(0.5*x)**2 - 1,
          cos(1.5*x) + cos(0.5*x), sin(0.75*x) - sin(x/2), tan(0.5*x) + sin(0.5*x), cos(0.1*x)**2 + sin(0.1*x)):
    for d in (S.Reals, S.Complexes):
        add("solveset", e, x, d)

write("solveset", VECTORS, "sympy.solvers.solveset and decompogen: with the parts of matrices, polys, sets and calculus they rest on")
