"""Differential vectors for `sympy.integrals`: `integrate` and
`Integral.doit` on what needs no Risch algorithm, `transform`, `as_sum`,
`trigintegrate`, `deltaintegrate`, `change_mul`, integrals of `Piecewise`,
the inequalities these solve, the evaluation of integrals by quadrature, and
the Chebyshev rules.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_integrals.py

Writes oracle/diff/core_integrals.json, replayed by
crates/rsympy-core/tests/diff_integrals.rs. Vectors whose outcome holds a
Dummy, or that take SymPy longer than a few seconds, are left out.
"""

import random

from sympy import (E, Abs, Add, Basic, DiracDelta, Dummy, Eq, Float, Function,
                   Heaviside, I, Integer, Integral, Max, Min, Mul, Piecewise,
                   Pow, Rational, S, SingularityFunction, Symbol, Tuple, cos, cot, csc, exp, log,
                   oo, pi, sec, sin, sqrt, symbols, tan)
from sympy.core.relational import Relational
from sympy.functions.elementary.piecewise import ExprCondPair
from sympy.integrals.deltafunctions import change_mul, deltaintegrate
from sympy.integrals.integrals import integrate
from sympy.integrals.quadrature import gauss_chebyshev_t, gauss_chebyshev_u
from sympy.integrals.singularityfunctions import singularityintegrate
from sympy.integrals.trigonometry import trigintegrate
from sympy.solvers.inequalities import _solve_inequality

from exprenc import vector, write
from slow import Slow, SlowList, text

rng = random.Random(20)
x, y, z, t, a, b, c = symbols("x y z t a b c")
r, s = symbols("r s", real=True)
p, q = symbols("p q", positive=True)
n = Symbol("n", integer=True)
f, g = Function("f"), Function("g")
half = Rational(1, 2)


slow = SlowList("integrals")


def dummies(v):
    if isinstance(v, (list, tuple)):
        return any(map(dummies, v))
    return isinstance(v, Basic) and v.has(Dummy)


vectors = []

# SymPy's answer depends on the hash seed (heurisch tries sets in order)
UNSTABLE = [[exp(-x)/(exp(x) + 1), Tuple(x)]]


def add(op, args, fn, seconds=3, **params):
    if op == "integrate" and args in UNSTABLE:
        return
    try:
        out = []

        def run(*args):
            out.append(fn(*args))
            return out[0]
        with slow.limit(text([op, args, params]), seconds):
            v = vector(op, args, run, **params)
    except (Slow, AssertionError, NameError):
        return  # (hyper holds a class the encoding does not have)
    if v["out"].get("error") == "NotImplementedError":
        return
    if out and dummies(out[0]):
        return
    vectors.append(v)


def number():
    return rng.choice([Integer(1), Integer(-1), Integer(2), Integer(-3),
                       Integer(4), half, Rational(-2, 3), Rational(7, 5)])


def poly(v, coeffs, degree=3):
    return Add(*[number()*rng.choice(coeffs)*v**k
                 for k in range(degree + 1) if rng.random() < 0.65])


def integrals():
    # polynomials with rational and symbolic coefficients
    limits = [(), (0, 1), (-1, 2), (0, y), (y, z), (a, b), (1, half),
              (-y, y), (y + 1, 2*y), (p, q), (2,), (y,), (0, pi), (0, 1.5)]
    for _ in range(90):
        e = poly(x, rng.choice([[1], [1, a], [1, a, b**2, sqrt(c)],
                                [1, exp(y), sin(z)], [1, p, 1/p]]))
        if rng.random() < 0.3:
            e *= rng.choice([x + 1, y + x, 2*x - 3, x**2 + a])
        lim = Tuple(x, *rng.choice(limits))
        add("integrate", [e, lim], integrate)
    for k in (-1, -2, -3, half, -half, a, n, p, Rational(5, 3), 1.5, -1.0,
              a + 1, 2*a, -p):
        for base in (x, x + 1, 2*x - 3, a*x + b, 3 - x, p*x + 1):
            add("integrate", [Pow(base, k), Tuple(x)], integrate)
    for e in (f(x), f(y), x*f(y), f(x).diff(x), f(x) + x, S.Zero, y, Abs(y),
              Integral(x, y), Integral(x*y, y), Integral(f(x), (x, 0, y)),
              Eq(x, x**2), x**2 + 1.5*x, sqrt(2)*x, pi*x**2, I*x + 1):
        for lim in ((x,), (x, 0, 1), (x, y, y), (x, 0, z), (y,), (y, x, 1)):
            add("integrate", [e, Tuple(*lim)], integrate)
            if isinstance(e, Integral) or not isinstance(e, Relational):
                add("doit", [Integral(e, lim)], lambda i: i.doit())
    # several limits
    for _ in range(30):
        e = poly(x, [1, y, y**2, z])
        l1 = rng.choice([(x,), (x, 0, y), (x, -y, 1), (x, y, z)])
        l2 = rng.choice([(y,), (y, 0, 1), (y, 0, z), (y, -1, z)])
        add("integrate", [e, Tuple(*l1), Tuple(*l2)], integrate)


def pieces():
    def cond(v):
        lhs = rng.choice([v, v, 2*v + 1, 1 - v, v**2 - 1, v - y, -v])
        rhs = rng.choice([0, 1, half, -2, y]) if not lhs.has(y) else 0
        rel = rng.choice([lambda a, b: a < b, lambda a, b: a <= b,
                          lambda a, b: a > b, lambda a, b: a >= b])
        return rel(lhs, rhs)

    for v in (x, r):
        for _ in range(60):
            args = [(poly(v, [1, a], 2), cond(v))
                    for _ in range(rng.randint(1, 2))]
            if rng.random() < 0.8:
                args.append((poly(v, [1, a], 1), True))
            e = Piecewise(*args)
            lim = rng.choice([(), (0, 1), (-3, 3), (0, y), (y, z), (2, -1),
                              (0, p), (-oo, 1), (s, p)])
            add("integrate", [e, Tuple(v, *lim)], integrate)
            if isinstance(e, Piecewise):
                add("piecewise_integrate", [e, v],
                    lambda e, v: e.piecewise_integrate(v))
        for e in (Abs(v), Abs(v - 1), Abs(v**2 - 1), Abs(v)*v, Max(v, 1),
                  Min(v, 0), Max(v, 2 - v), Heaviside(v), Heaviside(v - 1)*v,
                  Abs(2*v - 3), Abs(v - s), Max(v, s), v*Heaviside(2 - v)):
            for lim in ((), (0, 2), (-2, 3), (-1, s), (0, p)):
                add("integrate", [e, Tuple(v, *lim)], integrate)
    for v in (x, r, p):
        for rel in ("<", "<=", ">", ">=", "==", "!="):
            for lhs, rhs in ((v, 1), (2*v + 1, y), (1 - 3*v, 0), (v**2, 4),
                             (v**2 - v, 6), (y - v, z), (a*v, 1), (p*v, s),
                             (-v**2, 1), ((v - 1)*(v + 2)*v, 0), (v**2, 0)):
                ie = Relational(lhs, rhs, rel)
                if isinstance(ie, Relational):
                    add("solve_inequality", [ie, v], _solve_inequality)


def transforms():
    i1 = Integral(x**2 + 1, (x, -1, 2))
    fs = [i1, Integral(x, (x, a, b)), Integral(sin(1/x), (x, 0, 1)),
          Integral(exp(-x**2), (x, -oo, oo)), Integral(f(x), x),
          Integral(x*f(y), (x, 0, y)), Integral(cos(x), (x, 0, oo)),
          Integral(x*y, (y, 0, x), (x, 0, 1)), Integral(x**2, (x, 3))]
    subs = [(x, 3*y + 1), (3*x + 1, y), (x, 1/y), (1/x, y), (x, -y), (x, 2*z),
            (x, 2*x), (x, x + 1), (x, t), (2*x - 3, t), (x, y - half), (x, y),
            (x, 2), (y, x), (x + y, t), (x, t/3), (-x/2, t), (x, -s), (x, p)]
    for e in fs:
        for old, new in subs:
            add("transform", [e, S(old), S(new)],
                lambda e, old, new: e.transform(old, new))
        for new in (y + z, a*y, 2*t - z):
            v = sorted(new.free_symbols, key=str)[1]
            add("transform_to", [e, x, S(new), v],
                lambda e, old, new, v: e.transform(old, (new, v)))
    for e in fs[:3] + [Integral(x**3 + y, (x, 0, 3)), Integral(x, (x, a, b)),
                       Integral(sin(x), (x, 3, 7)), Integral(x*y, (x, 1, 5))]:
        for k in (1, 2, 3, 5):
            for how in ("left", "right", "midpoint", "trapezoid", "wrong"):
                add("as_sum", [e, k, how], lambda e, k, how: e.as_sum(k, how))
        for k in (0, -1, half, n, y):
            add("as_sum", [e, S(k), "midpoint"],
                lambda e, k, how: e.as_sum(k, how, evaluate=False))


def trigonometric():
    for k in range(-4, 7):
        for m in range(-4, 7):
            u = rng.choice([x, x, 2*x, a*x, x/3])
            e = sin(u)**k*cos(u)**m
            for conds in ("piecewise", "none"):
                add("trigintegrate", [e, x, conds], trigintegrate)
    for e in (sin(x), cos(3*x), S.One, y, tan(x), sin(x)*tan(x), sec(x),
              csc(x)*sin(x), cot(x)**2, 3*sin(x)**2, sin(x + 1), sin(x)*cos(y),
              sin(a*x)*cos(b*x), sin(x)**y, sec(x)**2*tan(x), x*sin(x)):
        add("trigintegrate", [e, x, "piecewise"], trigintegrate)


def deltas():
    es = [DiracDelta(x), DiracDelta(x - 1), DiracDelta(2*x - 1),
          DiracDelta(x)*f(x), DiracDelta(x - y)*f(x), DiracDelta(x, 1),
          DiracDelta(x - 2, 2)*x**2, DiracDelta(x**2 - 1), x*DiracDelta(x),
          DiracDelta(x)*DiracDelta(y), DiracDelta(x**2 - 1)*x, f(x), sin(x),
          DiracDelta(x - 1)*x**2*y, DiracDelta(y)*x, DiracDelta(x**2 + x - 6),
          DiracDelta(x)**2, DiracDelta(3*x)*cos(x), DiracDelta(x - 1, 1)*x,
          DiracDelta(x - 1)*DiracDelta(x - y), DiracDelta(-x)*f(x),
          (x + 1)*DiracDelta(x - 1), DiracDelta(x) + x,
          y*DiracDelta(x, 1), DiracDelta(y*x)*x**2]
    for e in es:
        add("change_mul", [e, x], change_mul)
        add("deltaintegrate", [e, x], deltaintegrate)
        for lim in ((x,), (x, -oo, oo), (x, 0, 3), (x, 2, 5), (x, 0, a),
                    (x, -1, 1), (x, a, b)):
            add("integrate", [e, Tuple(*lim)], integrate)


def numeric():
    fs = [sin(x), exp(-x), x**2, 1/x, sqrt(x), log(x), exp(-x**2), 1/(1 + x**2),
          cos(x)*exp(x), x**x, exp(I*x), I*x, S.One, sin(x)/x, Abs(x - 1),
          log(x)*sin(x), 1/sqrt(x), tan(x), x**Rational(1, 3), S.Zero, y,
          exp(sin(x)), cos(x**2), x*exp(-x), Piecewise((x, x < 1), (1, True)),
          (x - half), x**3]
    lims = [(0, 1), (1, 2), (0, oo), (1, oo), (-1, 1), (-oo, oo), (-oo, 0),
            (0, pi), (2, 1), (1, 1), (sqrt(2), 3), (-2, 2), (oo, 0)]
    for e in fs:
        for lim in lims:
            if lim[1] == oo and e.has(sin, cos, tan) or rng.random() < 0.45:
                continue
            digits = rng.choice((15, 15, 15, 5, 30))
            add("evalf", [Integral(e, (x, *lim)), digits],
                lambda e, digits: e.evalf(digits))
    for e in (Integral(x, (x, y, y + 1)), Integral(2, (x, y, y + 1)),
              Integral(x, x), Integral(x*y, (x, 0, 1), (y, 0, 1)),
              Integral(x, (x, 0, I)), Integral(x, (x, 0, y)),
              Integral(x, (x, 2)), 1 + Integral(exp(x), (x, 0, 1)),
              Integral(cos(x), (x, 0, pi)), pi*Integral(x**2, (x, 0, 1)),
              exp(Integral(x**2, (x, 0, 1))),
              Integral(Integral(x*t, (t, 0, x)), (x, 0, 1)),
              Integral(sin(x), (x, -1, 1)), Integral(x, (x, -1, 1)) + 1,
              Integral(Float("0.5")*x, (x, 0, 1)),
              Integral(x, (x, 0, Float("0.3")))):
        for digits in (15, 4, 25):
            add("evalf", [e, digits], lambda e, digits: e.evalf(digits))
    for e in (x, x**2, exp(x), sin(x), 1/(x + 2), S.One, sqrt(x + 3), x*I,
              cos(x)*x, exp(I*x)):
        for lim in ((0, I), (-I, I), (1 + I, 2), (I, pi*I), (I, I),
                    (0, 1 - 2*I)):
            add("evalf", [Integral(e, (x, *lim)), rng.choice((15, 15, 6))],
                lambda e, digits: e.evalf(digits))
    for k in (1, 2, 3, 4, 5, 7):
        for digits in (17, 5, 40):
            add("chebyshev_t", [k, digits], gauss_chebyshev_t)
            add("chebyshev_u", [k, digits], gauss_chebyshev_u)


def general():
    """Integrands of every method: ratint, risch, heurisch, manual, G."""
    u = Symbol("u", integer=True, nonzero=True)
    for v in (y, n, p, u, r):
        for e in (sin(v*x), x*sin(v*x), x*cos(v*x), exp(v*x), x*exp(v*x),
                  x**2*exp(v*x), exp(-v*x**2), 1/(x**2 + v**2), 1/(x + v),
                  x/(x**2 - v**2), x**v*log(x), log(v*x), log(x + v),
                  sin(v*sqrt(x)), sqrt(x + v), x/(v*x + 1), sin(x)*exp(v*x)):
            add("integrate", [e, Tuple(x)], integrate, 1)
    parts = [x, exp(x), log(x), sin(x), cos(x), 1/x, x + 1, 1/(x + 1),
             1/(x**2 + 1), sqrt(x), exp(-x), tan(x), 1/(x**2 - 1), exp(2*x),
             x**2, 1/(exp(x) + 1), exp(x**2), 1/log(x)]
    for i, e in enumerate(parts):
        for e1 in parts[:i + 1]:
            if rng.random() < 0.75:
                add("integrate", [e*e1, Tuple(x)], integrate, 1)
    # RootSum of quadratic factors, and roots counted over ZZ[E]
    q3 = Symbol("q3", real=True, nonzero=True)
    for v in (x, q3):
        for e in (1/(1 + I*v**2), -a/(a**2 + v**2), 1/(v**2 + a*v + b),
                  v/(I + v**2), (v + a)/(v**2 + 2), s/(s**2 + v**2),
                  v/(v + E), (v**2 + exp(5))/v, 1/(v**2 + E), 1/(v**2 - E),
                  v**5/(v + E), 1/(v**3 + E), v/(v**2 + pi),
                  1/(v**4 + 4*pi**2), log(v + exp(5)/v), 1/(v**2 + E*pi)):
            add("integrate", [e, Tuple(v)], integrate)
    for e in (exp(-x), x*exp(-x), 1/(x + 1)**2, 1/x**2, x**2, 1/(1 + x**2)):
        for lim in ((0, 1), (0, oo), (1, 2), (1, oo), (y, z), (0, p)):
            add("integrate", [e, Tuple(x, *lim)], integrate)


def singularity():
    for e in (DiracDelta(x), DiracDelta(2*x - 3, 1), Heaviside(3*x - 1),
              Heaviside(x), Heaviside(x - y), DiracDelta(x - y),
              Heaviside(p + 1), DiracDelta(p + 1, 2), DiracDelta(x - 2, 3),
              x*Heaviside(x - 1) + DiracDelta(x), Heaviside(r - 1, 0)):
        add("rewrite_singularity", [e],
            lambda e: e.rewrite(SingularityFunction))
    for k in range(-4, 4):
        for e in (S.One, S(5), y, x, x - 1, f(x), x**2):
            for at in (0, 1, a):
                add("singularityintegrate",
                    [e*SingularityFunction(x, at, k), x], singularityintegrate)


def main():
    for part in (integrals, pieces, transforms, trigonometric, deltas,
                 numeric, general, singularity):
        before = len(vectors)
        part()
        print(part.__name__, len(vectors) - before)
    write("integrals", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
