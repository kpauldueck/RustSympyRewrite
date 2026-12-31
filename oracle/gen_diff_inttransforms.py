"""Differential vectors for the integral transforms that integrate, and for the rational inverse Laplace transforms.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_inttransforms.py

Writes oracle/diff/core_inttransforms.json, replayed by
crates/rsympy-core/tests/diff_inttransforms.rs. Every transform is asked for
with its conditions and with `simplify=False`: what `simplify` does has its
own vectors. Ops:

- `mellin`: `mellin_transform(f, x, s)`;
- `inverse_mellin`: `inverse_mellin_transform(F, s, x, (a, b))`, and
  `inverse_mellin_g` with `as_meijerg=True`;
- `laplace`: `laplace_transform(f, t, s)` where no rule applies;
- `inverse_laplace`: `inverse_laplace_transform(F, s, t)` of functions that
  go through `apart`, `together` or an integral;
- `transform`: `cls(f, x, k, ...).doit()` for the class named first.
"""

import sympy as sp
from sympy import (Abs, Function, Heaviside, I, Piecewise, Rational, S, Symbol, besselj, besselk, cos, cosh, erf,
                   erfc, exp, gamma, log, oo, pi, sin, sinh, sqrt, symbols, tan)
from sympy.functions.special.hyper import TupleArg
from sympy.integrals import laplace as L
from sympy.integrals import transforms as T

import exprenc
from exprenc import fresh_state, vector, write

for cls in (TupleArg, L.InverseLaplaceTransform, T.InverseMellinTransform, T.InverseHankelTransform, T.HankelTransform):
    exprenc._NS[cls.__name__] = cls
    exprenc._RAW_NS[cls.__name__] = exprenc._raw(cls)

x, s, t, k = symbols("x s t k")
xp = Symbol("x", positive=True)
xr = Symbol("x", real=True)
kp = Symbol("k", positive=True)
kr = Symbol("k", real=True)
tp = Symbol("t", positive=True)
a, b, c = symbols("a b c", positive=True)
q, r = symbols("q r")
nu = Symbol("nu")
n = Symbol("n", integer=True, positive=True)
f = Function("f")
R = Rational

MELLIN = [
    S.Zero, exp(-x), exp(-a*x), exp(-x**2), exp(-1/x), exp(-sqrt(x)), sin(x), cos(x), sin(a*x), sin(sqrt(x)), sin(x)/x,
    cos(x)*exp(-x), 1/(x + 1), 1/(x + a), 1/(x + 1)**2, 1/(x + a)**b, 1/(x**2 + 1), 1/(x**3 + 1), sqrt(x + 1),
    1/sqrt(x**2 + 1), 1/(1 - x), log(x + 1), log(x), log(x)**2*Heaviside(1 - x), log(x)*Heaviside(1 - x), Heaviside(1 - x), Heaviside(x - 1),
    Heaviside(1 - x)*x**a, Heaviside(x - 1)*x**a, x**q*Heaviside(1 - x), x**q*Heaviside(x - 1), (1 - x)**(b - 1)*Heaviside(1 - x),
    (x - 1)**(b - 1)*Heaviside(x - 1), erf(x), erfc(x), erf(sqrt(x)), besselj(0, x), besselj(a, x), besselj(a, 2*sqrt(x)),
    besselk(0, x), besselj(0, x)**2, exp(-x)*besselj(0, x), exp(-x)*(x + 1), x*exp(-x) + sin(x), 3*exp(-x), exp(-x)/x, f(x),
    f(x) + exp(-x), x*f(x), Abs(1 - x)**(-a), exp(-x)*sin(x), x, S.One, tan(x), exp(x), q*exp(-x), exp(-x)*log(x),
    (sqrt(x + 1) + 1)**(-2), sinh(x)*exp(-2*x), Piecewise((1, x < 1), (0, True)), 1/(x*(x + 1)), exp(-x - 1/x),
]

INVERSE_MELLIN = [
    (gamma(s), 0, oo), (gamma(-s), -oo, 0), (gamma(s), -1, 0), (2**(-s)*gamma(s), 0, oo), (gamma(s/2), 0, oo), (gamma(2*s), 0, oo),
    (1/s, 0, oo), (1/s, -oo, 0), (1/(s + 1), -1, oo), (1/(s**2 + 1), 0, oo), (1/(s**2 - 1), 1, oo), (1/(s**2 - 1), -1, 1),
    (1/(s - a), a, oo), (s*gamma(s), 0, oo), (gamma(s)*gamma(1 - s), 0, 1), (pi/sin(pi*s), 0, 1), (gamma(s)*cos(pi*s/2), 0, 1),
    (gamma(s)*sin(pi*s/2), -1, 1), (gamma(s)*gamma(a - s)/gamma(a), 0, a), (gamma(s)/gamma(s + 1), 0, oo),
    (gamma(s)/gamma(s + a), 0, oo), (gamma(s + a), 0, oo), (gamma(s)*gamma(s + S.Half), 0, oo), (gamma(s)**2, 0, oo), (gamma(s) + 1/s, 0, oo),
    (1/(s*(s + 1)), 0, oo), (1/(s*(s + 1)), -1, 0), (pi/(s*sin(pi*s)), -1, 0), (gamma(s), None, None), (1/s**2, 0, oo), (1/s**3, 0, oo),
    (s, 0, 1), (S.One, 0, 1), (log(s), 0, 1), (f(s), 0, 1), (gamma(s)*f(s), 0, 1), (gamma(1 - s), -oo, 1), (tan(pi*s/2)/s, -1, 0), (gamma(s)*3, 0, oo),
    (x**s, 0, 1), (1/((s - 1)*(s - 2)), 2, oo), (gamma(s/2 + a/2)/gamma(a/2 - s/2 + 1), -a, R(3, 2)), (gamma(3*s), 0, oo),
]

LAPLACE = [
    besselj(0, t), erf(t), erf(sqrt(t)), exp(-t**2)*t, exp(-t**2)*sin(t), 1/(t + 1)**2, 1/(t**2 + 1), sqrt(t**2 + 1), log(t + 1)*t,
    exp(-1/t)*t, besselj(1, a*t), erfc(sqrt(t)), t**a*besselj(0, t), 1/(t**2 + 1)**2, sin(t**2), exp(t**2), tan(t), t**t, Abs(t - 1),
    besselj(0, sqrt(t)), sin(sqrt(t))*sqrt(t), cos(t)/(t + 1), exp(-t)/(t + 1), erf(t)*exp(-t), t*besselj(0, t),
]

RATIONAL = [
    1/s, 1/s**2, 1/(s + a), 1/(s - 3), s/(s + 1), 1/(s*(s + 1)), 1/(s**2 + 1), s/(s**2 + 1), 1/(s**2 + a**2), s/(s**2 + a**2),
    1/(s**2 - 4), s/(s**2 - 9), 1/((s + a)*(s + b)), 1/((s + 1)*(s + 2)*(s + 3)), 1/(s + 2)**2, (s + 1)/(s + 2)**2, (s + 3)/(s**2 + 4*s + 13),
    1/(s**2 + 2*s + 1), 1/(s*(s**2 + 4)), (2*s + 3)/(s**2 + 3*s + 2), s**2/(s**2 + 1), s**3/(s + 1), s + 1, s**2, q*s + r, 1/(2*s + 1), 3/(4*s**2 + 1),
    1/(s**2 + 6*s + 10), 5/(s + 1)**4, 1/(s**2*(s + 1)), (s**2 + 1)/(s**2 - 1), 1/(q*s + r), a/(s**2 + a*s), 1/(s**2 + q**2), 1/(s**2 - a**2),
    (q*s + r)/(s**2 + a**2), s/(s**2 + 2*a*s + a**2), 1/(s**2 + 4)**2, 1/(s**4 - 1), 1/(s**4 + 1), (s - 1)/(s**3 + s), I/(s + I), (s + I)/(s**2 + 1),
    exp(-s)/s, exp(-a*s)/s**2, exp(-s)/(s + 1), exp(-2*s)/(s**2 + 4), exp(-s)*s/(s**2 + 1), (1 - exp(-s))/s, (1 - exp(-s))**2/s**2, exp(s)/s,
    1/(s*(exp(s) - 1)), (s**2*exp(2*s) + 4*exp(s) - 4)*exp(-2*s)/(s*(s**2 + 1)), (exp(-s) + s)/(s*(s + 1)), exp(-s), exp(-s)*(s + 2)/(s + 1)**2,
    f(s)/(s + 1), (f(s) + 1)/(s + 1), f(s)*exp(-s)/s, 1/(s + 1) + f(s), log(1 + 1/s), log(s)/s, exp(-sqrt(s)), exp(-sqrt(s))/s, exp(1/s)/s, exp(-1/s)/sqrt(s),
    gamma(s), 1/(sqrt(s) + 1)/(s + 2), log((s + 1)/(s + 2)), s**-a*exp(-b*s), 1/(sqrt(s)*(s - 1)), sp.atan(1/s), 1/(s**3 + 1), 1/(s**2 + 0.5*s + 1.5),
    1/(1.0*s + 2), 2.5/(s**2 + 4), 1/(s**2 + s + 1), (s + 2)/(s**2 + s + 1), 1/(s*(a*s + 1)), 1/((s + a)**2 + b**2), (s + a)/((s + a)**2 + b**2),
]

TRANSFORMS = [
    *(("FourierTransform", g, x, k) for g in [
        exp(-x**2), exp(-a*x**2), Heaviside(1 - Abs(2*x)), Heaviside(x)*exp(-a*x), x*exp(-x**2), exp(-a*Abs(x)), S.One, f(x), S.Zero, sin(x)]),
    ("FourierTransform", exp(-xr**2), xr, kr), ("FourierTransform", exp(-Abs(xr)), xr, kr), ("FourierTransform", 1/(xr**2 + 1), xr, kr),
    *(("InverseFourierTransform", g, k, x) for g in [exp(-k**2), Heaviside(k)*exp(-k), f(k), 2*f(k) + exp(-k**2)]),
    *((name, g, x, k) for name in ("SineTransform", "CosineTransform") for g in [
        exp(-a*x), exp(-x**2), x*exp(-a*x**2), 1/sqrt(x), 1/x, x**(-a), log(x)/x, f(x), sin(x), Heaviside(1 - x)]),
    *((name, exp(-a*xp), xp, kp) for name in ("InverseSineTransform", "InverseCosineTransform")),
    ("InverseSineTransform", 1/sqrt(k), k, x), ("InverseCosineTransform", 1/sqrt(k), k, x),
    *((name, g, xp, kp, m) for name, m in (("HankelTransform", S.Zero), ("HankelTransform", nu), ("InverseHankelTransform", S.One))
      for g in [1/xp, 1/xp**2, exp(-a*xp), xp**R(-1, 2), f(xp), Heaviside(1 - xp)]),
]

NONE = Symbol("NONE")


def named(e):
    """`e` with NONE for the sentinels."""
    if isinstance(e, tuple):
        return tuple(map(named, e))
    if isinstance(e, sp.Basic):
        return e.xreplace({L.InverseLaplaceTransform._none_sentinel: NONE, T.InverseMellinTransform._none_sentinel: NONE})
    return e


def flat(v):
    """`(F, (a, b), cond)` as `(F, a, b, cond)`."""
    if not isinstance(v, tuple):
        return named(v)
    return tuple(y for z in v for y in (map(named, z) if isinstance(z, tuple) else [named(z)]))


def inverse_mellin(F, s, x, a, b, **hints):
    ends = tuple(None if e == NONE else e for e in (a, b))
    return flat(T.inverse_mellin_transform(F, s, x, ends, noconds=False, **hints))


def transform(e):
    return flat(e.doit(noconds=False, simplify=False))


def main():
    vectors = []
    for g in MELLIN:
        vectors.append(vector("mellin", [g, x, s], lambda *v: flat(T.mellin_transform(*v, simplify=False))))
    for F, lo, hi in INVERSE_MELLIN:
        args = [F, s, x] + [NONE if e is None else S(e) for e in (lo, hi)]
        vectors.append(vector("inverse_mellin", args, inverse_mellin))
        vectors.append(vector("inverse_mellin_g", args, lambda *v: inverse_mellin(*v, as_meijerg=True)))
    for g in LAPLACE:
        vectors.append(vector("laplace", [g, t, s], lambda *v: flat(L.laplace_transform(*v))))
    for F in RATIONAL:
        for u in [t, tp]:
            vectors.append(vector("inverse_laplace", [F, s, u], lambda *v: flat(L.inverse_laplace_transform(*v, noconds=False))))
    for name, *args in TRANSFORMS:
        vectors.append(vector("transform", [getattr(sp, name)(*args)], transform))
    fresh_state()
    write("inttransforms", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
