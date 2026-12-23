"""Differential vectors for the series methods of Expr and its core classes.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_series.py

Writes oracle/diff/core_series.json, replayed by
crates/rsympy-core/tests/diff_series.rs. Covers `series`, `nseries`,
`_eval_nseries` with Rational n, `lseries`, `aseries`, `as_leading_term`,
`_eval_as_leading_term`, `leadterm`, `removeO`, `getO`, `getn`, `dir`,
`taylor_term` and `extract_leading_order` for sums, products, powers (with
integer, rational, symbolic and x-dependent exponents, on and off branch
cuts), functions, undefined functions, `Derivative` and `Subs`, at finite and
infinite points from both sides; and sums, products and powers of expressions
with Order terms.
"""

import itertools
import os
import zlib

from sympy import (Abs, Derivative, E, Float, Function, I, Integer, O, Piecewise,
                   Pow, Rational, S, Subs, Symbol, atan, cos, exp, expand, log,
                   oo, pi, sin, sinh, sqrt, symbols, tan, zoo)

from exprenc import enc, vector, write

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
k = Symbol("k", integer=True)
logx = Symbol("logx")
f, g = symbols("f g", cls=Function)
A = Symbol("A", commutative=False)
half = Rational(1, 2)
third = Rational(1, 3)

# The pools below make some 6000 vectors. One in SAMPLE is kept, chosen by a
# checksum; `SERIES_SAMPLE=1` keeps them all (for a throwaway comparison with
# RSYMPY_DIFF_DIR).
SAMPLE = int(os.environ.get("SERIES_SAMPLE", "8"))

vectors = []
seen = set()


def add(op, args, fn, **params):
    key = repr((op, [enc(a) if hasattr(a, "args") else a for a in args],
                sorted(params.items())))
    if key in seen or zlib.crc32(key.encode()) % SAMPLE:
        return
    seen.add(key)
    if op in ("series", "lseries") and args[0] in ENDLESS:
        return
    v = vector(op, args, fn, **params)
    # a Dummy's index is random
    if "Dummy(" not in str(v["out"]):
        vectors.append(v)


# SymPy's series of these (at one of the points below) does not end
ENDLESS = [exp(x*log(x)), (x + 1)**(1/x), x**p + 1, x**y*(x + 1)]

SUMS = [x + 1, x**2 - x, 1/x + x, 1 + x + x**2 + x**3, x + y, x*y + x**2,
        1/x**2 + 1/x + 3, sqrt(x) + x, x**third - x**half, 2*x - 3*x**4,
        x**y + x, x**p + 1, 1/(x + 1) + x, 1/x - 1/(x*(x + 1)),
        log(x) + 1, log(x) + 1/x, x*log(x) + x, I*x + 1, -1 - x,
        -1 + I*x, -1 + x**2, 2 - I*x**2, 0.5*x + 1.5]

PRODUCTS = [x*(x + 1), (x + 1)*(x - 1), x*y*(x + y), (x + 1)/x, x/(1 - x),
            sqrt(x)*(x + 1), x**y*(1 + x), log(x)*x, log(x)/(1 + x),
            2*x**3*(1 - x)**2, (x + 1)*(x + 2)*(x + 3), y*(1 + x)**2,
            x**3*(x**2 + 1), 3*x*(y + 1), exp(x)*x, exp(x)/x, exp(x)*(1 + x),
            sin(x)/x, sin(x)*cos(x), sin(x)*exp(x), (1 + x)*sqrt(1 + x),
            x**2*sin(1/x), f(x)*x, x*(y + z)*(x + z)]

POWERS = [1/(1 + x), 1/(1 - x), (1 + x)**2, (1 + x)**10, sqrt(1 + x),
          (1 + x)**third, 1/sqrt(1 + x), 1/(1 + x)**2, (1 + x)**y, (1 + x)**p,
          (x + x**2)**half, (x + x**2)**-1, (x**2 + x**3)**third, 1/(2 + x),
          1/(y + x), (y + x)**2, sqrt(y + x), 1/(x**2 + 1), sqrt(-1 + x),
          sqrt(-1 - x), sqrt(-1 + I*x), sqrt(-1 - I*x), (-1 + I*x)**third,
          (-1 - I*x)**third, sqrt(-1 + x**2), (-2 + I*x**2)**Rational(3, 2),
          x**half, x**-2, x**y, x**x, (1 + x)**x, (1 + x)**(1/x), 2**x, y**x,
          (x**2)**half, (x**2)**y, exp(x), exp(-x), exp(x**2), exp(x + x**2),
          exp(1 + x), exp(1/x), exp(-1/x), exp(x*y), exp(log(x)*y),
          exp(sin(x)), exp(x*log(x)), Pow(E, x, evaluate=False),
          1/(1 + sqrt(x)), 1/(x + sqrt(x)), 1/log(x), log(x)**2,
          (1 + log(x))**-1, 1/(1 + x*log(x)), (x*log(x) + x)**half,
          (0.5 + 1.0*x)**-1, (1 + 0.5*x)**half, 1/(x*(1 + x)),
          1/(x**y + 1), (1 + x)**(half + y), 1/(1 - cos(x)), 1/sin(x),
          sqrt(sin(x)), cos(x)**-2, sqrt(cos(x)), (1 + A*x)**2, sqrt(x)**y]

FUNCTIONS = [sin(x), cos(x), sin(x + 1), sin(x + y), sin(x**2), sin(sqrt(x)),
             sin(cos(x)), cos(sin(x)), sin(1/x), log(1 + x), log(x), log(x + x**2),
             log(2*x), log(sin(x)), log(1 + sin(x)), sinh(x), tan(x), atan(x),
             atan(1/x), sin(log(x)), f(x), f(x + 1), f(x**2), f(x, y), f(y)*x,
             f(1/x), f(sin(x)), Abs(x), Abs(x + 1), sin(p*x), log(y + x),
             Piecewise((x, x > 0), (1, True)), Piecewise((x + 1, y > 0), (x**2, True))]

NODES = [Derivative(f(x), x), Derivative(x**2*f(y), y), Derivative(sin(x), x),
         Derivative(cos(x)*y, x), Derivative(1/x, x), Derivative(exp(x*y), y),
         Subs(f(y), y, x), Subs(sin(y), y, x), Subs(Derivative(f(y), y), y, x),
         Subs(x*f(y), y, z), Subs(sin(x), x, y)]

CONSTANTS = [S.One, S.Zero, y, pi, sin(y), f(y), oo, zoo]

ALL = SUMS + PRODUCTS + POWERS + FUNCTIONS + NODES + CONSTANTS

ORDERS = [O(1, x), O(x), O(x**2), O(x**3), O(1/x), O(sqrt(x)), O(x*log(x)),
          O(log(x)), O(x**2, (x, oo)), O(1/x, (x, oo)), O(y), O(x*y),
          O((x - 1)**2, (x, 1)), O(1)]
SUMMANDS = [S.Zero, S.One, x, x**2, 1/x, x**3 + x, 1 + x, y, x*y, sqrt(x),
            2 + 3*x**2, log(x), x*log(x), 1/x + 1 + x, sin(x), I*x, x**5]


def orders():
    for o in ORDERS:
        for e in SUMMANDS:
            add("add", [e, o], lambda a, b: a + b)
            add("mul", [e, o], lambda a, b: a * b)
        for q in ORDERS:
            add("add", [o, q], lambda a, b: a + b)
            add("mul", [o, q], lambda a, b: a * b)
        for n in [0, 1, 2, 3, half, -1, y]:
            add("pow", [o, S(n)], lambda a, b: a ** b)
    with_o = [e + o for e, o in itertools.product(
        [1 + x, x + x**2, 1/x + 1 + x, 1 + y + x, x*log(x) + 1],
        [O(x), O(x**2), O(x**3), O(x**2*log(x))])]
    for e in with_o + ORDERS:
        for name in ["removeO", "getO", "getn"]:
            add(name, [e], lambda e, m=name: getattr(e, m)())
        # (not half-integers: `O(x).is_commutative` is None, so a sum with it
        # that `dec` rebuilds is not commutative in later products, though
        # the sum SymPy computes is)
        for n in [2, 3, 4]:
            add("expand", [Pow(e, n)], lambda e: expand(e))
        for m in [x, 1/x, 2, 1 + x, y]:
            add("expand", [e * m], lambda e: expand(e))
        add("as_leading_term", [e, x], lambda e, v: e.as_leading_term(v))
        add("nseries", [e, x, 3, None], lambda e, v, n, _: e.nseries(v, n=n))
    for e in ALL:
        for name in ["removeO", "getO", "getn"]:
            add(name, [e], lambda e, m=name: getattr(e, m)())
    for a, b in itertools.product(with_o[:12], with_o[4:12]):
        add("expand", [a * b], lambda e: expand(e))
        add("add", [a, b], lambda a, b: a + b)


def main():
    orders()
    for e in ALL:
        for l in [None, logx]:
            add("as_leading_term", [e, x, l],
                lambda e, v, l: e.as_leading_term(v, logx=l))
            for n in [0, 1, 2, 4]:
                add("nseries", [e, x, n, l],
                    lambda e, v, n, l: e.nseries(v, n=n, logx=l))
        for c in [1, -1, I]:
            add("as_leading_term_cdir", [e, x, S(c)],
                lambda e, v, c: e.as_leading_term(v, cdir=c))
        add("leadterm", [e, x], lambda e, v: e.leadterm(v))
        add("as_leading_term", [e, y, None],
            lambda e, v, l: e.as_leading_term(v, logx=l))
        add("nseries_to", [e, x, Rational(3, 2)],
            lambda e, v, n: e.nseries(v, n=n))
        for n in [0, 1, 3]:
            add("series", [e, x, S.Zero, n], lambda e, v, v0, n:
                e.series(v, v0, n, "+"), dir="+")
        add("series", [e, x, S.Zero, 3], lambda e, v, v0, n:
            e.series(v, v0, n, "-"), dir="-")
    for e in SUMS + PRODUCTS[:17] + POWERS[:40] + FUNCTIONS[:14] + [f(x)]:
        for v0, d in [(1, "+"), (-1, "-"), (oo, "+"), (-oo, "+"), (y, "+")]:
            add("series", [e, x, S(v0), 3], lambda e, v, v0, n, d=d:
                e.series(v, v0, n, d), dir=d)
    for e in SUMS[:12] + PRODUCTS[:8] + POWERS[:6] + FUNCTIONS[:3] + NODES[2:4] \
            + CONSTANTS[:3]:
        add("lseries", [e, x], lambda e, v: list(
            itertools.islice(e.lseries(v), 3)))
    for e in SUMS + PRODUCTS[:12]:
        for v in [x, y]:
            if e.is_Add:
                add("extract_leading_order", [e, v],
                    lambda e, v: e.extract_leading_order(v))
        add("dir", [e, x, S.One], lambda e, v, c: e.dir(v, c))
        add("dir", [e, x, -I], lambda e, v, c: e.dir(v, c))
    for e in [sin(x), exp(x), log(x), f(x), x**2, Pow(E, x, evaluate=False),
              (1 + x)**half, x*y]:
        for n in range(4):
            add("taylor_term", [e, n, x], lambda e, n, v: e.taylor_term(n, v))
    for e in [exp(1/x), sin(1/x), 1/x, x**2 + 1, 1/(1 + x), exp(x),
              exp(-x), log(x), exp(1/x + 1), x/(x + 1), exp(exp(x)),
              exp(x)/(1 - 1/x), sin(1/x + exp(-x)) - sin(1/x), exp(sin(1/x + exp(-exp(x)))),
              log(x + 1) - log(x)]:
        for n in [2, 3]:
            add("aseries", [e, x, n], lambda e, v, n: e.aseries(v, n=n))
        add("aseries_hir", [e, x, 2], lambda e, v, n: e.aseries(v, n=n, hir=True))
        add("aseries_bound", [e, x, 2],
            lambda e, v, n: e.aseries(v, n=n, bound=2))
    write("series", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
