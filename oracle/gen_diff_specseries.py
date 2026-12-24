"""Differential vectors for the series methods of the special functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_specseries.py

Writes oracle/diff/core_specseries.json, replayed by
crates/rsympy-core/tests/diff_specseries.rs. Covers, for the Bessel and Airy
functions, the error functions, the exponential, logarithmic, trigonometric
and Fresnel integrals, the complete elliptic integrals, `hyper`,
`SingularityFunction` and `polylog`: `as_leading_term`, `_eval_nseries` and
`_eval_aseries` at ordinary and singular points, `taylor_term`,
`is_meromorphic`, the `tractable` rewrites, limits, and `besselsimp`.
"""

import random
import signal
import sys
import time

from sympy import (Chi, Ci, E1, Ei, I, Li, Rational, S, Shi, Si,
                   SingularityFunction, Symbol, airyai, airybi, airyaiprime, besseli,
                   besselj, besselk, besselsimp, bessely, cos, elliptic_e,
                   elliptic_k, erf, erfc, erfi, exp, exp_polar, expint,
                   fresnelc, fresnels, hankel1, hankel2, hyper, jn, li, limit,
                   log, oo, pi, polar_lift, polylog, sin, sqrt, symbols, yn,
                   zoo)
from sympy.functions.special.bessel import _besseli, _besselk
from sympy.functions.special.error_functions import _eis, _erfs
from sympy.functions.special.hyper import TupleArg

import exprenc
import sympy
from exprenc import vector, write

# classes that `from sympy import *` does not give
for cls in (_besseli, _besselk, _eis, _erfs, TupleArg):
    exprenc._RAW_NS[cls.__name__] = exprenc._raw(cls)

x, y, nu = symbols("x y nu")
p = Symbol("p", positive=True)
r = Symbol("r", real=True)
k = Symbol("k", integer=True)
m = Symbol("m", integer=True, positive=True)
q = Symbol("q", integer=False, real=True)
lx = Symbol("lx")
half, third = Rational(1, 2), Rational(1, 3)

BESSEL = [besselj, bessely, besseli, besselk]
SCALED = [_besseli, _besselk]
ERF = [erf, erfc, erfi]
INTEGRALS = [Ei, li, Li, E1, Si, Ci, Shi, Chi]
ONE_ARG = ERF + INTEGRALS + [fresnels, fresnelc, _erfs, _eis]

# `--find-slow` gives up on a vector after 3 s and lists the slow ones
FIND_SLOW = "--find-slow" in sys.argv
SLOW = []


def give_up(*_):
    raise KeyboardInterrupt


signal.signal(signal.SIGALRM, give_up)


def main(share):
    """`share`: the part of the vectors to keep."""
    rng = random.Random(5)
    vectors, seen = [], set()

    def add(op, fn, *args, keep=False, **params):
        key = (op, str(args), str(params))
        if key in seen:
            return
        seen.add(key)
        if not keep and rng.random() > share:
            return
        start = time.time()
        if FIND_SLOW:
            signal.alarm(3)
        try:
            v = vector(op, list(args), fn, **params)
        except KeyboardInterrupt:
            v = None
        finally:
            signal.alarm(0)
        if time.time() - start > 0.3:
            SLOW.append((time.time() - start, key))
        if v is None:
            return
        if "Dummy(" not in str(v["out"]):  # (numbered by a counter)
            vectors.append(v)

    def leading(e, logx=None, cdir=S.Zero):
        add("as_leading_term",
            lambda e, logx, cdir: e.as_leading_term(x, logx=logx, cdir=cdir),
            e, logx, cdir)

    def series(e, n, logx=None, cdir=S.Zero, keep=False):
        add("nseries",
            lambda e, n, logx, cdir: e._eval_nseries(x, n, logx, cdir),
            e, n, logx, cdir, keep=keep)

    def lim(e, at, dir="+", keep=False):
        add("limit", lambda e, at: limit(e, x, at, dir), e, at, dir=dir,
            keep=keep)

    # arguments that go to 0, to a point and to infinity
    small = [x, 2*x, -x, x**2, x + x**2, I*x, sqrt(x), y*x, sin(x),
             x**Rational(3, 2), x*log(x)]
    regular = [1 + x, y + x, p - x, -2 + x**2, cos(x), I + x]
    large = [1/x, -1/x, 1/x**2, 2/x + 1, I/x, 1/sqrt(x), log(x), p/x,
             x + 1/x]

    # Bessel functions
    orders = [S.Zero, S.One, S(2), S(3), S(-1), half, -third, Rational(5, 2),
              nu, k, m, q, S(1.5), I, 1 + nu]
    for f in BESSEL + SCALED:
        for o in orders:
            for a in small + regular + large:
                e = f(o, a)
                leading(e)
                leading(e, lx, S.NegativeOne)
            for a in small:
                for n in (2, 4):
                    series(f(o, a), n)
            for a in regular[:3]:
                series(f(o, a), 2)
            for a in (1/x, -1/x, 1/x**2, 2/x + 1):
                for n in (0, 1, 3):
                    series(f(o, a), n)
        for n in range(6):
            series(f(S.One, x), n)
            series(f(S(3), x), n, lx)
        series(f(S(2), x), 3, lx, S.NegativeOne)
        for a in (sqrt(x), x**Rational(3, 2), x**2):
            series(f(S(2), a), 6)
            series(f(half, a), 6)
        for a in (x, 1/x):
            series(f(x, a), 2)
            leading(f(x, a))
    for f in (hankel1, hankel2, jn, yn, airyai, airybi, airyaiprime):
        for a in (x, 1 + x, 1/x):
            e = f(a) if f in (airyai, airybi, airyaiprime) else f(S.One, a)
            leading(e)
            series(e, 3)

    # one-argument functions
    for f in ONE_ARG:
        for a in small + regular + large + [1 + 1/x + sqrt(x), 1 - x]:
            if a == p/x:
                continue  # (the Order depends on the hash seed)
            e = f(a)
            leading(e)
            leading(e, lx, S.NegativeOne)
            leading(e, None, I)
            for n in (0, 1, 2, 4):
                series(e, n)
            series(e, 3, lx)
        for n in range(3, 9):
            series(f(x), n)
            series(f(1/x), n)
            series(f(-1/x), n)
        leading(f(sin(x)/x))
        leading(f(sin(1/x)))
    for o in (S.Zero, S.One, S(2), S(3), S(-2), half, nu, y, k):
        for a in small[:7] + regular[:3] + large:
            leading(expint(o, a))
            series(expint(o, a), 3)
    leading(expint(x, x))
    series(expint(x, y), 2)

    # elliptic integrals, hyper, polylog, SingularityFunction
    for a in small + regular + large[:3]:
        for e in (elliptic_k(a), elliptic_e(a), elliptic_e(a, y),
                  hyper((half, 1), (2,), a), hyper((), (y,), a),
                  hyper((y, 2), (third,), a), polylog(2, a), polylog(nu, a),
                  polylog(half, a), polylog(-1, a), polylog(y, a)):
            leading(e)
            series(e, 2)
        for n in (0, 1, 3, 5):
            series(polylog(nu, a), n)
    for n in range(6):
        series(hyper((half, y), (2, nu), x), n)
        series(hyper((), (), x), n)
        series(elliptic_k(x), n)
        series(elliptic_e(x), n)
    for a in (x, x + 1, 2*x + 3, x - 1, x**2, x + p, x + y, x - p):
        for at in (S.Zero, S.One, S(-2), y):
            for n in (S(-1), S.Zero, S.One, S(3), nu, m):
                for c in (S.Zero, S.NegativeOne):
                    e = SingularityFunction(a, at, n)
                    leading(e, None, c)
                    if n != m:  # (depends on the facts Python has cached)
                        series(e, 2, None, c)

    # taylor_term
    for f in (erf, erfc, erfi, fresnels, fresnelc, airyai, airybi):
        for n in range(-1, 8):
            for z in (x, x**2):
                add("taylor_term", lambda n, z, c=f: c.taylor_term(n, z),
                    n, z, cls=f.__name__)
            previous = [f.taylor_term(i, x) for i in range(8)]
            if n > 0:
                add("taylor_term", lambda n, z, *t, c=f: c.taylor_term(n, z, *t),
                    n, x, *previous[:n], cls=f.__name__)

    # is_meromorphic
    for f in BESSEL + [hankel1, hankel2, jn, yn]:
        for o in (S.Zero, S.One, S(-2), half, nu, k, m, x):
            for z in (x, 1/x, x**2 + 1, sqrt(x), sin(x), y):
                for a in (S.Zero, S.One, oo, zoo, y):
                    add("is_meromorphic", lambda e, a: e.is_meromorphic(x, a),
                        f(o, z), a)

    # the tractable rewrites, and limits
    for f in ERF + [Ei, li, Li]:
        for a in (x, -x, p, -p, y + x, x**2, I*x, 2 - x, log(x)):
            add("tractable", lambda e: e.rewrite("tractable", deep=True), f(a))
            add("tractable_at", lambda e: e.rewrite("tractable", deep=True,
                                                    limitvar=x), f(a))
    for f in BESSEL[2:]:
        for a in (p, r, x, y, -p):
            add("tractable", lambda e: e.rewrite("tractable", deep=True),
                f(nu, a))
    for f in ERF + INTEGRALS + [fresnels, fresnelc]:
        for a in (x, -x, 2*x, 1/x, x**2, x + 1):
            for at in (S.Zero, S.One, oo, -oo):
                lim(f(a), at)
                lim(f(a), at, "-")
                lim(x*f(a), at)
                lim(f(a)/x, at)
    for f in BESSEL:
        for o in (S.Zero, S.One, S(3), half, nu):
            for at in (S.Zero, oo, -oo, S.One):
                lim(f(o, x), at)
                lim(f(o, x), at, "-")
                lim(x*f(o, x), at)
                lim(sqrt(x)*f(o, x), at)
                if f is not besseli:  # (minutes in SymPy)
                    lim(exp(-x)*f(o, x), at)
                lim(f(o, x)/f(o, 2*x), at)
    for e in (exp(x**2)*x*erfc(x), exp(-x)*x*Ei(x), li(x)*log(x)/x,
              x*(erf(x + 1/x) - erf(x))*exp(x**2), Ei(x)/Ei(x + 1),
              besseli(1, x)/besseli(0, x), besselk(1, x)/besselk(0, x),
              x*besseli(2, x)*besselk(2, x), erf(sqrt(x))/sqrt(x),
              (1 - erf(x))*exp(x)):
        lim(e, oo, keep=True)

    # besselsimp
    for f in (besselj, besseli, bessely, besselk):
        for o in (S.Zero, S.One, S(2), S(4), S(-3), half, -half,
                  Rational(3, 2), nu, k, half + nu):
            for z in (x, I*x, -x, x*polar_lift(I), x*polar_lift(-1),
                      x*exp_polar(-I*pi/2), exp_polar(I*pi)*x*y, sqrt(x),
                      2*x + 1):
                add("besselsimp", besselsimp, f(o, z))
    for e in (x*besseli(0, x) + x*besseli(2, x)/2 + besseli(1, x),
              besselj(nu, x) + besselj(nu + 1, x) + besselj(nu + 2, x),
              besselj(0, x) + besselj(1, x)*2 + besselj(2, x),
              bessely(nu, x) - 2*(nu + 1)/x*bessely(nu + 1, x)
              + bessely(nu + 2, x),
              besselj(half, x)*besselj(-half, x), sin(x) + x*(x + 1),
              besselj(2*nu, x)*besselj(nu, y),
              besselj(3, x) - 4*besselj(2, x)/x + besselj(1, x)):
        add("besselsimp", besselsimp, e, keep=True)

    # an `n` that is no int, as Mul and Pow pass it on
    for name in ("exp log sin cos tan cot sec csc asin acos atan acot asec "
                 "acsc sinh cosh tanh coth asinh acosh atanh acoth asech "
                 "acsch LambertW gamma loggamma floor ceiling frac arg erf "
                 "Ei Si besselj0").split():
        f = ((lambda a: besselj(0, a)) if name == "besselj0"
             else getattr(sympy, name))
        for a in (x, 1 + x, sqrt(x), 1/x, I + x**2, 2 + x):
            for n in (Rational(3, 2), Rational(5, 2)):
                series(f(a), n, keep=True)

    write("specseries", vectors, __doc__.split("\n\n")[0])
    for seconds, key in sorted(SLOW, reverse=True)[:200]:
        print(f"{seconds:.1f} s", key, file=sys.stderr)


if __name__ == "__main__":
    # (--all takes some minutes)
    main(1.0 if "--all" in sys.argv else 0.04)
