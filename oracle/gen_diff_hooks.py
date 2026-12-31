"""Differential vectors for the series hooks of the function classes.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_hooks.py

Writes oracle/diff/core_hooks.json, replayed by
crates/rsympy-core/tests/diff_hooks.rs. Covers, for every elementary
function, `factorial`, `binomial`, the gamma functions, `zeta`, `Mod` and
`Piecewise`: `taylor_term` with and without previous terms,
`as_leading_term` and `_eval_nseries` at ordinary points, zeros, poles,
branch points and on both sides of the branch cuts (every direction, with
and without `logx`), `_eval_aseries` at infinity; and `is_meromorphic`,
`dir` and `together`. Also `frac` as a whole: its values, facts, rewrites
and comparisons, with the `Eq` of `floor` and `ceiling`.
"""

import operator
import random
import sys

from sympy import (Abs, E, Eq, Function, I, LambertW, Max, Min, Mod, Piecewise, Rational,
                   S, Symbol, acos, acosh, acot, acoth, acsc, acsch, arg,
                   asec, asech, asin, asinh, atan, atan2, atanh, binomial,
                   ceiling, conjugate, cos, cosh, cot, coth, csc, csch,
                   diff, digamma, exp, factorial, floor, frac, gamma, im, log, loggamma,
                   lowergamma, oo, pi, polygamma, re, sec, sech, sign, sin,
                   sinc, sinh, sqrt, symbols, sympify, tan, tanh, together, trigamma,
                   uppergamma, zeta, zoo)

from exprenc import vector, write

x, y = symbols("x y")
p = Symbol("p", positive=True)
k = Symbol("k", integer=True)
lx = Symbol("lx")
f = Function("f")
half = Rational(1, 2)

TRIG = [sin, cos, tan, cot, sec, csc]
HYP = [sinh, cosh, tanh, coth, sech, csch]
INVERSE_TRIG = [asin, acos, atan, acot, asec, acsc]
INVERSE_HYP = [asinh, acosh, atanh, acoth, asech, acsch]
TAYLOR = [exp, log] + TRIG + HYP + INVERSE_TRIG + INVERSE_HYP

# where the inverse functions have branch points and cuts
POINTS = [S.Zero, S.One, S.NegativeOne, I, -I, S(2), S(-2), half, -half,
          2*I, -2*I, I/2, -I/2, 1 + I, p]
# how the argument leaves the point
WAYS = [x, -x, I*x, -I*x, x + I*x**2]


def leading_term(e, logx, cdir):
    return e.as_leading_term(x, logx=logx, cdir=cdir)


def nseries(e, n, logx, cdir):
    return e._eval_nseries(x, n, logx, cdir)


def main(share):
    """`share`: the part of the leading terms and series to keep."""
    rng = random.Random(1)
    vectors = []
    seen = set()

    def add(op, args, fn, **params):
        key = (op, str(args), str(params))
        if key in seen:
            return
        seen.add(key)
        if op in ("as_leading_term", "nseries") and rng.random() > share:
            return
        try:
            v = vector(op, args, fn, **params)
        except NameError:
            return  # an answer that exprenc cannot write (a TupleArg)
        if "Dummy(" not in str(v["out"]):  # (numbered by a counter or a hash)
            vectors.append(v)

    def leading(e, logx=None, cdir=S.Zero):
        add("as_leading_term", [e, logx, cdir], leading_term)

    def series(e, n, logx=None, cdir=S.Zero):
        add("nseries", [e, n, logx, cdir], nseries)

    # taylor_term
    for cls in TAYLOR:
        name = cls.__name__
        for n in range(-1, 7):
            for z in (x, 2*x, x*y) if n in (2, 3) else (x,):
                add("taylor_term", [n, z],
                    lambda n, z, c=cls: c.taylor_term(n, z), cls=name)
        for z in (x, x**2):
            previous = [cls.taylor_term(i, z) for i in range(7)]
            for n in range(1, 7):
                add("taylor_term", [n, z] + previous[:n],
                    lambda n, z, *q, c=cls: c.taylor_term(n, z, *q), cls=name)

    # exp, log, LambertW
    args = [x, 2*x, -x, x**2, x + x**2, 1 + x, 1 - x, 2 + x**2, p + x, y + x,
            y*x, 1/x, -1/x, 1/x**2, x + 1/x, sqrt(x), x**Rational(3, 2),
            sin(x), cos(x), log(x), x*log(x), exp(x), I + x, I*pi/3 + x,
            I*pi/4 + x**2, sign(x), 3*x**2 + x**3, x**2/y, x**y]
    for a in args:
        for g in (exp, log, LambertW):
            e = g(a)
            leading(e)
            series(e, 2)
        leading(log(a), lx, S.NegativeOne)
        series(log(a), 3, lx)
        series(exp(a), 3, lx)
    for a in [-1 + I*x, -1 - I*x, -1 + x, -2 + x + I*x**2, -2 - I*x**2,
              I*x - 3, x*(x + I), -x, -x**2, I*x, -I*x, -p + I*x,
              -1 - I*x**3 + x]:
        for c in (S.Zero, S.One, S.NegativeOne, I):
            leading(log(a), None, c)
            series(log(a), 2, None, c)
    for n in range(5):
        series(exp(x), n)
        series(log(1 + x), n)
        series(LambertW(x), n)
        series(LambertW(x**2 + x), n)

    # trigonometric and hyperbolic functions
    args = [x, 2*x, x**2, pi + x, pi - x, 2*pi + x, pi/2 + x, 3*pi/2 - x,
            pi/3 + x, 1 + x, y + x, k*pi + x, pi/2 + k*pi + x, 1/x, -1/x**2,
            x + 1/x, log(x), sqrt(x), sin(x), I*x, I*pi + x, I*pi/2 + x,
            x*log(x), exp(-1/x)]
    for g in TRIG + HYP + [sinc]:
        for a in args:
            leading(g(a))
        for a in args[:16]:
            series(g(a), 3)
        leading(g(1/x), None, S.NegativeOne)
        leading(g(x + log(x)), lx)
        series(g(x), 5)
        series(g(x + x**2), 4)
        series(g(x + log(x)), 2, lx)

    # their inverses
    for g in INVERSE_TRIG + INVERSE_HYP:
        for q in POINTS:
            for w in WAYS:
                leading(g(q + w))
            leading(g(q + x), None, I)
            leading(g(q + x), None, S.NegativeOne)
            leading(g(q + I*x), lx, S.NegativeOne)
            for w in WAYS[:3] if q in (1, -1, 2, half, 2*I) else WAYS[:1]:
                series(g(q + w), 2)
            series(g(q + x), 2, None, I)
        for a in (1/x, -1/x, 1/x**2, x**2, sqrt(x), 1 + sqrt(x), 1 + x**2,
                  1 - x**2, -1 + x**2, y + x, x + 1/x, log(x), sin(x),
                  1 + x*log(x)):
            leading(g(a))
            series(g(a), 2)
        for n in (0, 1, 3):
            series(g(x), n)

    # complexes, integers
    t = [x, -x, 1 + x, -1 + x, I*x, 2 - x, x**2, -x**2, 1/x, p*x, y + x,
         sin(x), half + x, 3 + x**2, 3 - x**2, half - x, 1 + I*x, I + x,
         sin(x)/x, log(x), x*log(x)]
    for a in t:
        for g in (sign, Abs, arg, floor, ceiling, frac, re, im, conjugate):
            for c in (S.Zero, S.One, S.NegativeOne):
                leading(g(a), None, c)
                series(g(a), 2, None, c)
            series(g(a), 0)
    for a in t[:14]:
        for m in (S(2), half, p):
            leading(Mod(a, m), None, S.One)
            series(Mod(a, m), 2, None, S.NegativeOne)

    # factorials, gamma functions, zeta
    for a in [x, x**2, 1 + x, 2 - x, -1 + x, -2 - x, half + x, y + x, 1/x,
              -1/x, 1 + 1/x, 1/x**2, p + x, sin(x)]:
        for g in (factorial, gamma, loggamma, digamma, trigamma, zeta,
                  lambda z: polygamma(2, z), lambda z: polygamma(y, z),
                  lambda z: lowergamma(z, y), lambda z: lowergamma(2, z),
                  lambda z: uppergamma(y, z), lambda z: zeta(z, y),
                  lambda z: zeta(2, z), lambda z: zeta(y, z),
                  lambda z: binomial(z, 2),
                  lambda z: factorial(z)/z):
            e = g(a)
            leading(e)
            series(e, 2)
    for e in (loggamma(1/x), digamma(1/x), trigamma(1/x), polygamma(3, 1/x),
              lowergamma(1/x, y), atan(1/x), acot(1/x), polygamma(1, 1/x**2),
              loggamma(2/x + 1), atan(-1/x), acot(-2/x)):
        for n in range(5):
            series(e, n)

    for a in (x, 2 - x, half + x, 1/x):
        leading(binomial(y, a))
        leading(binomial(a, y))

    # Piecewise, and functions without a hook of their own
    for e in (Piecewise((x, x > 0), (sin(x), True)),
              Piecewise((exp(x), x >= 0), (cos(x), True)),
              Piecewise((1 + x, y > 0), (x**2, True)),
              Piecewise((x, y > 0), (x**2, y < 0)),
              f(x), f(1 + x), f(x, y), f(1/x), atan2(x, y), atan2(y, x),
              conjugate(1 + x)):
        for c in (S.Zero, S.NegativeOne):
            leading(e, None, c)
            series(e, 2, None, c)

    # is_meromorphic
    fns = [x, y, x**2 + 1/x, x**half, x**y, 2**x, y**x, x**x, x*log(x),
           (x + 1)**(1/x), (x**2 - 1)**half, 1/log(x), log(x)**2,
           log(x)**half, exp(1/x), exp(log(x)), sinc(x), f(x), f(y),
           f(x, y), f(y, x), Abs(x), sign(x), re(x), conjugate(x), floor(x),
           gamma(x), loggamma(x), zeta(x), LambertW(x), tanh(x), asinh(x),
           Mod(x, 2), Piecewise((x, x > 1), (1/x, True)),
           Piecewise((x, x > 1), (log(x), x > 0), (S.Zero, True)),
           Piecewise((x, y > 1), (1/x, True)), lowergamma(2, x),
           lowergamma(x, 2), lowergamma(half, x), lowergamma(y, x),
           uppergamma(k, x), uppergamma(x, y), oo*y, zoo + y,
           E**(x/(x - 1)), (x + 1)**2 * sin(1/x), (x - 1)**(x - 1)]
    fns += [g(x) for g in TRIG + INVERSE_TRIG] + [log(x), sin(1/x), exp(x)]
    for e in fns:
        for q in (S.Zero, S.One, S.NegativeOne, half, oo, zoo, I, y,
                  -exp(-1)):
            add("is_meromorphic", [e, q], lambda e, q: e.is_meromorphic(x, q))

    # frac
    r, u = symbols("r u", real=True)
    values = [S(3), Rational(4, 3), Rational(-4, 3), S(2.5), S(-0.25), pi, -E,
              oo, -oo, zoo, S.NaN, I, 3*I/2, I*pi, half + I/3, x, r, k, y + k,
              r + half, r + I*u, u*I, I*k + r, I*x, x + 3*I/2, k/2, 2*k + pi,
              sqrt(2) - 5, r*I + I/2, oo*I, oo + I/2, floor(r), frac(r) + 1,
              im(x)*I]
    for a in values:
        add("frac", [a], frac)
    others = [S.Zero, S.One, half, S(2), S(-1), S(-0.5), S(1.0), pi, r, k, p, x,
              -p, oo, -oo, r - floor(r), r + ceiling(-r),
              Symbol("m", integer=True, positive=True),
              Symbol("z", nonpositive=True), I]
    facts = ("finite", "real", "imaginary", "integer", "zero", "negative",
             "extended_real", "positive", "nonnegative", "rational")
    for e in (frac(r), frac(x), frac(2*u + half), frac(k/2), frac(p),
              frac(r, evaluate=False) + 1, floor(r), ceiling(r), floor(x),
              ceiling(r/2), frac(r + frac(u))):
        for target in ("frac", "floor", "ceiling"):
            add("rewrite", [e], lambda e, t=target: e.rewrite(t), target=target)
        for fact in facts:
            add("is", [e], lambda e, q=fact: getattr(e, "is_" + q), fact=fact)
        for q in others:
            for name, op in (("<", operator.lt), ("<=", operator.le),
                             (">", operator.gt), (">=", operator.ge)):
                add("compare", [e, q],
                    lambda e, q, op=op: sympify(op(e, q)), sign=name)
            add("Eq", [e, q], Eq)
            add("Eq", [q, e], Eq)

    # the derivatives of Min and Max
    for g in (Min, Max):
        for a in ((1, x), (x, y), (x, x**2, 1), (0, -x, 1 - 2*x), (r, sin(r)),
                  (1, x**2, 1 + x), (x*y, y, 2), (x, y, k, r), (y, 1)):
            add("diff", [g(*a), x], diff)
            add("diff", [g(*a)**2 + x*g(*a), y], diff)

    # dir
    for e in [x, x**2, -x**3, 1 + x, sin(x), y*x, S.Zero, y, 1/x, sqrt(x),
              log(x), x*log(x), 1 - cos(x), I*x + x**2, p*x - 3,
              Abs(x), 1/(1 + x), x**Rational(3, 2)]:
        for c in (S.One, S.NegativeOne, I, y):
            add("dir", [e, c], lambda e, c: e.dir(x, c))

    # together
    for e in [1/x + 1/y, 1/x + 1/y + 1/(x*y), 1/(1 + 1/x),
              1/(x*y) + 1/y**2, exp(1/x + 1/y), exp(-x) + exp(-x)/x, x/2 + y/3,
              1/exp(2*x) + 1/(x*exp(3*x)), x, sin(1/x + 1/y)/x + 1/y,
              (1/x + 1/y)**(1/x + 1), f(1/x + 1), 2*(1/x + 1/y),
              1/(1/x + 1)**2 + 1/x, x*(1/x + 1/y), S(3), x + y > 1/x,
              sqrt(1 + 1/x) + 1/x, 1/x + 1/x**2 - 1, x**2/(1 + 1/y)]:
        add("together", [e], together)

    write("hooks", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    # (--all takes a few minutes)
    main(1.0 if "--all" in sys.argv else 0.12)
