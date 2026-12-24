"""Differential vectors for rsympy-core's limits, `Order` and the small
modules of sympy.series built on them.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_limits.py

Writes oracle/diff/core_limits.json, replayed by
crates/rsympy-core/tests/diff_limits.rs. Covers `limit` over products,
quotients and compositions of elementary functions at finite points and at
both infinities from every direction, `heuristics`, `gruntz` and its parts
(`compare`, `sign`, `limitinf`, `mrv`), `Order` (construction at several
points and in several variables, sums, products, powers, `contains`,
`subs`), `residue`, `difference_delta`, `dominant`, `limit_seq`,
`approximants`, `finite_diff`, `richardson` and `shanks`. The answers of
`hyperexpand`, `gammasimp` and `solveset` are recorded with them (see polyrec.py).
"""

import itertools
import random

from sympy import (Abs, E, I, O, Order, Rational, S, Symbol, acos, asin, atan,
                   binomial, cos, default_sort_key, exp, factorial, limit, log, oo, pi,
                   sign, sin, sinh, sqrt, symbols, tan, tanh)
from sympy.series.acceleration import richardson, shanks
from sympy.series.approximants import approximants
from sympy.series.gruntz import compare, gruntz, limitinf, mrv
from sympy.series.gruntz import sign as gruntz_sign
from sympy.series.kauers import finite_diff
from sympy.series.limits import heuristics
from sympy.series.limitseq import difference_delta, dominant, limit_seq
from sympy.series.residues import residue

from exprenc import vector, write
from gen_diff_calculus import recording_solvers
from polyrec import to_json

x, y, z, a = symbols("x y z a")
p = Symbol("p", positive=True)
n = Symbol("n", integer=True)
half, third = Rational(1, 2), Rational(1, 3)


def main():
    rng = random.Random(1914)
    vectors, seen, answers = [], set(), {}

    def add(op, fn, *args, **params):
        key = (op, str(args), str(params))
        if key in seen:
            return
        seen.add(key)
        with recording_solvers(answers):
            vec = vector(op, list(args), fn, **params)
        if vec["out"] == {"error": "AssertionError"}:
            # (polyrec's: an answer with a new Dummy)
            vec = vector(op, list(args), fn, **params)
        vectors.append(vec)

    def lim(e, v, at, dir="+"):
        add("limit", lambda e, v, at: limit(e, v, at, dir), e, v, at, dir=dir)

    # quotients that vanish or blow up at 0
    small = [sin(x), tan(x), exp(x) - 1, log(1 + x), 1 - cos(x), x,
             x**2, sqrt(1 + x) - 1, sinh(x), atan(x), asin(2*x), x*exp(x),
             x - sin(x), tanh(3*x), sin(x)**2, cos(x) - exp(x)]
    for f, g in rng.sample(list(itertools.product(small, small[:9])), 80):
        if f != g:
            lim(f/g, x, S(0))
    for f in small:
        for dir in ("-", "+-"):
            lim(f/x**2, x, S(0), dir)
            lim(1/f, x, S(0), dir)
    # growth at infinity
    large = [x, x**2, sqrt(x), log(x), exp(x), exp(-x), exp(x**2), x**x,
             log(log(x)), exp(sqrt(x)), exp(x + exp(-x)), x*log(x), 2**x]
    for f, g in rng.sample(list(itertools.product(large, large)), 90):
        if f != g:
            lim(f/g, x, oo)
    for f, g in rng.sample(list(itertools.combinations(large, 2)), 30):
        lim(f - g, x, oo)
    for f in [x, x**2, x**3, exp(x), exp(-x), 1/x, atan(x), tanh(x), x*exp(x),
              x/sqrt(x**2 + 1), sqrt(x**2 + x) + x, Abs(x)/x, sin(x)/x,
              sin(x), (1 + 1/x)**x, x/(x + 1), (x + 1)/(2*x**2 - 3)]:
        lim(f, x, -oo)
        lim(f, x, oo)
    # other points, parameters, discontinuities
    others = [(x**2 - 1)/(x - 1), 1/(x - 1), 1/(x - 1)**2, log(x)/(x - 1),
              (x**p - 1)/(x - 1), sqrt(x), sin(pi*x)/(x - 1), Abs(x - 1),
              Abs(x - 1)/(x - 1), sign(x - 1), a*x + y, exp(1/(x - 1)),
              atan(1/(x - 1)), (sqrt(x) - 1)/(x - 1), acos(x), x**x,
              cos(x)/x, 1/(1 + exp(1/(x - 1)))]
    for f in others:
        for at in (S(1), S(0), S(2), half):
            for dir in ("+", "-", "+-"):
                lim(f, x, at, dir)
    for f in [a*x + 1, x**a, exp(a*x), exp(p*x), exp(-p*x), x**p, x**(-p),
              a/x, sin(a*x)/x, (1 + a/x)**x, (1 + p*x)**(1/x)]:
        lim(f, x, S(0))
        lim(f, x, oo)
    for e in [sin(x)/x, x*sin(x), exp(x)*sin(x), sin(x)*cos(x)/x, x**2 + x,
              sin(x)**x, (x + sin(x))/x, x*exp(-x) + 1]:
        for at in (oo, S(0)):
            add("heuristics", lambda e, x, at: heuristics(e, x, at, "+"),
                e, x, at)

    # gruntz
    for f, g in rng.sample(list(itertools.product(large, large)), 80):
        if f != g:
            add("compare", compare, f.subs(x, p), g.subs(x, p), p)
    for f in large + [-e for e in large] + [f - g for f, g in
                                            zip(large, large[1:])]:
        f = f.subs(x, p)
        add("sign", gruntz_sign, f, p)
        add("limitinf", limitinf, f, p)
        add("mrv", lambda e, x: sorted(mrv(e, x)[0], key=default_sort_key),
            f, p)
    for f in [exp(x)*(sin(1/x + exp(-x)) - sin(1/x)), exp(-x)/cos(x),
              exp(x)*(exp(1/x - exp(-x)) - exp(1/x)), x*log(x),
              x/log(x**(log(x**(log(2)/log(x))))), exp(1/x), 1/x]:
        for at in (oo, S(0), S(1)):
            add("gruntz", lambda e, x, at: gruntz(e, x, at), f, x, at)

    # Order
    inner = [S(1), x, x**2, 2*x + x**2, 1/x, sqrt(x), x**2 + x**3, sin(x),
             cos(x), exp(x), log(x), x*log(x), 1 + 1/x, x**a, exp(1/x),
             x**2*log(x), S(0), S(5), a*x, x + a, I*x, x**-3 + x**5,
             (x + 1)**3, x*(x + 1), sin(x)/x]
    points = [S(0), oo, -oo, S(1), half]
    for e, at in itertools.product(inner, points):
        add("Order", lambda e, x, at: Order(e, (x, at)), e, x, at)
    for e in [x*y, x + y, x**2*y + x, x*y + y**2, x + y**2, S(1), x**2*y**2,
              x/y, sin(x)*y, x*y + x**2*y**2 + x]:
        for at in (S(0), oo):
            add("Order2", lambda e, x, y, at: Order(e, (x, at), (y, at)),
                e, x, y, at)
    orders = [O(1), O(x), O(x**2), O(x**-1), O(x*log(x)), O(sqrt(x)),
              O(x, (x, oo)), O(1/x, (x, oo)), O(x*y), O(x - 1, (x, 1))]
    terms = [S(1), x, x**2, x**3 + x, sin(x), log(x), 1/x, y, x*y, exp(x), a]
    for o, t in rng.sample(list(itertools.product(orders, terms + orders)), 130):
        add("contains", lambda o, t: o.contains(t), o, t)
        add("add", lambda o, t: t + o, o, t)
        add("mul", lambda o, t: t*o, o, t)
    for o in orders:
        for k in (S(2), S(-1), half, S(3)):
            add("pow", lambda o, k: o**k, o, k)
        for new in (y, 1/x, x + 1, x**2, S(0), S(2), sin(x), 2*x, x - y):
            add("subs", lambda o, x, new: o.subs(x, new), o, x, new)
    for f in [x + O(x**2), 1 + x + O(x**3), 1/x + O(x), x*y + O(x**2)]:
        for k in (2, 3, 4):
            add("expand_pow", lambda f, k: (f**k).expand(), f, S(k))

    # residues
    for e in [1/x, 1/x**2, 2/x, 1/sin(x), 1/sin(x)**2, exp(x)/x**3, x,
              cos(x)/x**5, 1/(x*(x + 1)), 1/(x - 1), (1 + x)/x**2,
              1/(exp(x) - 1), a/x + y, 1/(x**2 + x**3), log(1 + x)/x**2,
              sin(x)/x**4, 1/(x**2 - 1), 1/(x*(1 - cos(x)))]:
        for at in (S(0), S(1), S(-1)):
            add("residue", residue, e, x, at)

    # sequences
    seqs = [n, n**2, 2**n, n*2**n, factorial(n), 1/n, n**3 + 2*n, 3**n/2**n,
            (n + 1)/(2*n + 3), (2**n + 3**n)/(4**n + n), n**2/factorial(n),
            binomial(2*n, n), sqrt(n), (5*n**3 + 3*n**2 + 4)/(3*n**3 + 4*n - 5),
            2*n/(3*n + 1), (-1)**n, exp(n)/n]
    for e in seqs:
        add("difference_delta", lambda e, n: difference_delta(e, n), e, n)
        add("difference_delta_step",
            lambda e, n, k: difference_delta(e, n, k), e, n, S(3))
        add("dominant", dominant, e, n)
        add("limit_seq", lambda e, n: limit_seq(e, n), e, n)
        add("finite_diff", lambda e, n: finite_diff(e, n), e, n)
    for e in [x**2 + 2*x, x**3 - x, 1/x, 2**x, a*x + y]:
        for step in (S(1), S(2), a):
            add("finite_diff_step", finite_diff, e, x, step)

    # approximants
    rows = [[rng.randint(-5, 9) for _ in range(k)] for k in range(3, 8)
            for _ in range(5)]
    rows += [[1, 1, 2, 3, 5, 8, 13], [1, 1, 2, 5, 14, 42], [0, 1, 1, 1],
             [1, 2, 4, 8, 16, 32], [0, 0, 1, 2]]
    for row in rows:
        for simplify in (False, True)[:1 if len(row) > 6 else 2]:
            add("approximants",
                lambda *l: [r for r in approximants(l[1:], x, simplify)],
                x, *map(S, row), simplify=simplify)

    for e in [(1 + 1/n)**n, 1/n, (n + 1)/n, 1/n**2, 2 - 3/n]:
        for k, N in ((1, 2), (4, 3), (6, 6)):
            add("richardson", lambda e, n: richardson(e, n, k, N), e, n,
                n=k, N=N)
            add("shanks", lambda e, n: shanks(e, n, k, 1), e, n, n=k, m=1)
    write("limits", vectors,
          "limit, gruntz, Order, residue, limit_seq and approximants",
          polys=to_json(answers))


if __name__ == "__main__":
    main()
