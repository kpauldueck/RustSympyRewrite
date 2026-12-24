"""Differential vectors for the integral transforms: the rules of the Laplace transforms, and what the others do without integrating.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_transforms.py

Writes oracle/diff/core_transforms.json, replayed by
crates/rsympy-core/tests/diff_transforms.rs. Ops:

- `laplace`: `laplace_transform(f, t, s)`;
- `inverse_laplace`: `inverse_laplace_transform(F, s, t, plane, noconds=False)`;
- `deep_collect`: `_laplace_deep_collect(f, t)`;
- `correspondence`, `initial_conds`: `laplace_correspondence` and
  `laplace_initial_conds` with y: Y and the given values for y;
- `as_integral`: `e.as_integral` of each class;
- `fast_inverse`: `_fast_inverse_laplace(F, s, t)`;
- `latex`, `sstr`: how each class prints;
- `rewrite_sin`, `rewrite_gamma`: the helpers of the inverse Mellin transform.

A call that needs an integral or `apart` is left out: its answer belongs to
those packages. `InverseLaplaceTransform`'s Dummy that stands for None is
written as the Symbol NONE.
"""

import itertools

import sympy as sp
from sympy import (Abs, Derivative, DiracDelta, Function, Heaviside, I, Piecewise, Rational, S, Symbol, cos,
                   cosh, diff, exp, gamma, log, oo, pi, sin, sinh, sqrt, tan, cot)
from sympy.integrals import laplace as L
from sympy.integrals import transforms as T

from exprenc import fresh_state, vector, write

t, s, x, c, w = sp.symbols("t s x c w")
tp = Symbol("t", positive=True)
tr = Symbol("t", real=True)
a, b = sp.symbols("a b", positive=True)
q, r = sp.symbols("q r")
k = Symbol("k", real=True)
n = Symbol("n", integer=True, positive=True)
m = Symbol("m", negative=True)
f, y, Y, g = map(Function, ("f", "y", "Y", "g"))
NONE = Symbol("NONE")


class Skip(Exception):
    """The call needs a package that has its own vectors."""


def refuse(*args, **kwargs):
    raise Skip


def named(e):
    """`e` with NONE for the sentinels."""
    if isinstance(e, tuple):
        return tuple(map(named, e))
    if isinstance(e, sp.Basic):
        return e.xreplace({L.InverseLaplaceTransform._none_sentinel: NONE})
    return e


def laplace(e, t, s):
    return L.laplace_transform(e, t, s)


def inverse_laplace(e, s, t, plane):
    return named(L.inverse_laplace_transform(e, s, t, None if plane == NONE else plane, noconds=False))


def rewrite_gamma(e, s, a, b):
    (an, ap), (bm, bq), arg, exponent, fac = T._rewrite_gamma(e, s, a, b)
    return (tuple(an), tuple(ap), tuple(bm), tuple(bq), arg, exponent, fac)


def time_functions():
    """Functions of t for each rule of the forward transform."""
    out = [
        # the table
        S.One, S.Zero, q, a, t, t**2, t**5, t**a, t**q, t**n, t**Rational(3, 2), t**Rational(-1, 2),
        t**(-1), t**m, q*t + r, (q*t + r)**2, 1/(t + a), 1/(a*t + b), (t + a)**Rational(-3, 2), (t + a)**q,
        sqrt(t + a), sqrt(t)/(t + a), 1/(sqrt(t)*(t + a)), 1/sqrt(t + a), t**2*(t + a)**(-1),
        exp(q*t), exp(-a*t), exp(-a*t + b), exp(2*t), exp(-t**2), exp(-a*t**2), exp(-a/t), exp(-2*sqrt(a*t)),
        exp(-a*t)/t, (1 - exp(-a*t))/t, exp(-a/t)/sqrt(t), exp(-2*sqrt(a*t))/sqrt(t), t**q*exp(-a*t), t**2*exp(q*t),
        exp(-a*exp(-t)), exp(-a*exp(t)), exp(-2*sqrt(a*t))/t, t**3*exp(-t)*2,
        log(t), log(a*t), log(1 + a*t), log(a*t + b), log(t)/sqrt(t), t**n*log(t), log(t)**2, log(t + a),
        t*log(t), t**a*log(t), exp(-a*t)*log(t), sqrt(t)*log(t),
        sin(q*t), sin(a*t), sin(a*t + b), cos(q*t), cos(a*t + b), Abs(sin(a*t)), sin(a*t)/t, sin(a*t)**2/t,
        sin(a*t)**2/t**2, cos(a*t)/t, sin(2*sqrt(a*t)), sin(2*sqrt(a*t))/t, cos(2*sqrt(a*t)), cos(2*sqrt(a*t))/sqrt(t),
        sin(a*t)*sin(b*t), cos(a*t)*sin(b*t), cos(a*t)*cos(b*t), sin(a*t)**2, cos(a*t)**2, sin(t)**3, cos(t)**4,
        t*sin(a*t), t*cos(a*t), t**2*sin(a*t), exp(b*t)*sin(a*t), exp(b*t)*cos(a*t), exp(-t)*sin(t)*t,
        sinh(a*t), cosh(a*t), sinh(a*t)**2, cosh(a*t)**2, sinh(a*t)*cosh(a*t), sinh(a*t)/t, t**q*sinh(a*t),
        t**q*cosh(a*t), cosh(2*sqrt(a*t)), sinh(2*sqrt(a*t)), sinh(sqrt(a*t))**2/sqrt(t), cosh(a*t)*cos(a*t),
        sinh(a*t)*sin(a*t), sinh(a*t)*sin(b*t), cosh(a*t)*sin(a*t), sin(q*t)*exp(r*t), sin(k*t + 1)*exp(-t),
        sin(t)*sqrt(t), cos(t)*f(t), sin(a*t)*f(t), exp(I*t)*sin(t), exp((1 + I)*t), exp(t)*cosh(t),
        exp(t)*cos(t) + exp(-t)*cos(t), exp(t)*sin(t)*sinh(t), sin(t + 1)*cos(t - 1), sin(t)*sin(2*t)*sin(3*t),
        # Heaviside, DiracDelta
        Heaviside(t), Heaviside(t - a), Heaviside(t + a), Heaviside(a - t), Heaviside(-a - t), Heaviside(t - q),
        Heaviside(t - a)*t, Heaviside(t - a)*exp(-b*t), Heaviside(t)*exp(-t), Heaviside(a - t)*t, Heaviside(-t - 2)*t,
        Heaviside(t - 1)*(t - 1)**2, Heaviside(t - 1) - Heaviside(t - 2), Heaviside(2*t - 1), Heaviside(1 - 2*t),
        Heaviside(3*t), Heaviside(-t), Heaviside(t - pi)*sin(t), Heaviside(t - 1)*f(t - 1), Heaviside(t + 1)*f(t),
        DiracDelta(t), DiracDelta(t - a), DiracDelta(t + a), DiracDelta(a*t - b), DiracDelta(a*t), DiracDelta(t - q),
        DiracDelta(t - k), DiracDelta(t - 2)*t**2, DiracDelta(t - a)*f(t), DiracDelta(t)*exp(-t), DiracDelta(t)*f(t),
        DiracDelta(t - 1)*DiracDelta(t - 2), 3*DiracDelta(t - 1) - exp(-t), DiracDelta(t - 1)/(t - 1),
        DiracDelta(t - I), DiracDelta(t)*Heaviside(t), DiracDelta(t - 1)*Heaviside(t - 2), DiracDelta(-t + 1),
        diff(DiracDelta(t), t), DiracDelta(t - 1, 1), DiracDelta(t - 1)*log(t), DiracDelta(t - 1)*exp(t)/(t + 1),
        # Piecewise
        Piecewise((1, t < 1), (0, True)), Piecewise((t, t < 1), (1, t < 2), (0, True)),
        Piecewise((0, t < 1), (exp(-t), True)), Piecewise((t, (t > 1) & (t < 2)), (0, True)),
        Piecewise((t, (t >= 1) & (t <= 2)), (3, True)), Piecewise((1, (t < 1) | (t > 2)), (0, True)),
        Piecewise((1, t < a), (2, t < a + 1), (0, True)), 2*Piecewise((t**2, t <= 1), (t, True)),
        Piecewise((1, t < 1)), Piecewise((0, t > 2), (t, True)), t*Piecewise((1, t < 1), (2, True)),
        # undefined functions, derivatives, time scaling
        f(t), f(a*t), f(2*t), f(-t), f(q*t), f(t/3), f(t - a), f(t + 1), f(a*t + t), f(t*(a + b)), f(t)*g(t), f(t**2),
        f(t, x), f(a*t)*exp(-t), exp(q*t)*f(t), exp(-t)*f(2*t), t*f(t), t**2*f(t), t**n*f(t), (t**2 + 1)*f(t),
        t**q*f(t), a*f(t) + b*g(t), Derivative(f(t), t), Derivative(f(t), (t, 2)), q*Derivative(f(t), (t, 3)),
        Derivative(f(t), (t, n)), Derivative(f(x), x), Derivative(f(t, x), t), Derivative(f(t, x), x),
        t*Derivative(f(t), t), exp(-t)*Derivative(f(t), t), Derivative(f(t), t)*Heaviside(t - 1),
        Derivative(f(a*t), t), f(t).diff(t, 2) + 3*f(t).diff(t) + 2*f(t), sin(t)*Derivative(f(t), t), f(x), f(x)*t,
        # expansions
        (t + 1)*exp(-t), (t + 1)**2*exp(-t), (exp(-t) + 1)**2, (exp(t) - exp(-t))*t, t*(sin(t) + cos(t)),
        (t + sin(t))**2, exp(-t)*(t + 1)*Heaviside(t - 1), sin(2*t + q), (1 + sqrt(t))**2, 2**t, 2**(-t)*t,
        (a + t)*(b + t), t*(q + exp(-t)), sqrt(4*t), sqrt(a*t)*2, (3*t)**q, exp(-t)*exp(-2*t), exp(3 - t)*q,
    ]
    return out


def frequency_functions():
    """Functions of s for the rules of the inverse transform (rational ones
    are left out by `apart`)."""
    z = sqrt(s)
    out = [
        S.One, S.Zero, q, a*x, s**(-a), s**(-q), 1/z, 1/s**Rational(3, 2), 1/sqrt(s + a), (s + a)**(-q),
        (s + a)**Rational(-5, 2), b*(s + a)**(-c), 1/(s*(s + a)**b), 1/(s*sqrt(s + a)), 1/(a*s + b)**Rational(3, 2),
        z, s**Rational(3, 2), s**q, s*sqrt(s + 1), s**2/sqrt(s + 1), (s + 1)/z, (z + 1)/s, (z + 1)**2/s**2,
        # _inverse_laplace_irrational
        1/(z + a), 2/(a*z + b), 1/(z - a), 1/(z + q), 1/(z + a)**2, 1/(z + a)**3, 1/(z + a)**4, 1/(z + a)**5,
        1/sqrt(s**2 + a**2), 1/sqrt(s**2 - a**2), 3/sqrt(4*s**2 + 1), z/(z + a)**3, sqrt(s + b)/(s + a), z/(s + a),
        1/((s - a)*z), 1/((s + a)*z), 1/(s*(z + a)), 1/(z*(z + a)), 1/(s**Rational(3, 2)*(z + a)), 1/(s*(z + a)**2),
        1/(z*(z + a)**2), 1/(z*(z + a)**3), 1/((s + a)*sqrt(s + b)), z/((s - b)*(z + a)), (z - a)/(s*(z + a)),
        (z - a)**2/(s*(z + a)**2), (z - a)**3/(s*(z + a)**3), 1/(s*(s - a)*z), 1/(z*(s - b)*(z + a)),
        (z + a)/(s*(z + a)), z*(z + a), (z - 2*a)/(s*(z + a)), (z + a)**q,
        # undefined functions and shifts
        Y(s), Y(s - a), Y(s + a), Y(s - q), Y(2*s), Y(s)*exp(-a*s), Y(s)*exp(a*s), Y(s)*g(s), s*Y(s), s**2*Y(s), s**n*Y(s), s**(2*n)*Y(s),
        s*Y(s) - y(0), Y(s)/s, 3*Y(s)/2, a*Y(s) + b*g(s), Derivative(Y(s), s), Derivative(Y(s), (s, 3)),
        q*Derivative(Y(s), s), Derivative(Y(s), (s, n)), s*Derivative(Y(s), s), z*Y(s), (s + 1)*Y(s), Y(s, x),
        Y(x), (s + 1)*(s + 2)*Y(s), Y(s**2),
    ]
    return out


def main():
    vectors = []
    seen = set()

    def add(op, args, fn, **params):
        key = (op, tuple(map(sp.srepr, args)), str(params))
        if key in seen:
            return
        seen.add(key)
        try:
            v = vector(op, args, fn, **params)
        except TypeError:  # an answer that has no encoding
            return
        if v["out"] != {"error": "Skip"}:
            vectors.append(v)

    # what has its own vectors
    kept = (L._laplace_transform_integration, L._inverse_laplace_transform_integration, sp.Expr.apart,
            sp.Expr.together)
    L._laplace_transform_integration = refuse
    L._inverse_laplace_transform_integration = refuse
    sp.Expr.apart = sp.Expr.together = refuse

    for e in time_functions():
        add("laplace", [e, t, s], laplace)
        if e.has(Heaviside, DiracDelta, Piecewise, Derivative) and not e.has(I):
            add("laplace", [e.subs(t, tr), tr, s], laplace)
            add("deep_collect", [e, t], L._laplace_deep_collect)
    for e in [sin(tp), tp*sin(a*tp), Heaviside(tp - 1), Heaviside(tp + 1), sqrt(tp), sqrt(a*tp), log(a*tp),
              f(3*tp), DiracDelta(tp - a), Abs(tp), Piecewise((1, tp < 1), (0, True))]:
        add("laplace", [e, tp, s], laplace)
    for e, u in itertools.product([exp(-2*t), t**2, f(t), t*sin(t), Heaviside(t - 1), f(2*t)], [s + 1, 2*s, a, S(3)]):
        add("laplace", [e, t, u], laplace)
    for e in [(w*t - t - c)*x, f(w*t - t - c), sin(q*t + r*t + 1), exp(t*(q + r) - 2*t), sqrt(t*q - t*r), t < 1,
              f(t*(t + 1)), log(2*t + q*t)*f(q*t - t), Heaviside(t*a - t), f(x), (t + 1)**2*sin(t*x + t)]:
        add("deep_collect", [e, t], L._laplace_deep_collect)

    for e in frequency_functions():
        add("inverse_laplace", [e, s, t, c], inverse_laplace)
        if e.has(sp.core.function.AppliedUndef, exp) or len(e.args) < 2:
            add("inverse_laplace", [e, s, t, NONE], inverse_laplace)
            add("inverse_laplace", [e, s, tr, NONE], inverse_laplace)

    (L._laplace_transform_integration, L._inverse_laplace_transform_integration, sp.Expr.apart,
     sp.Expr.together) = kept

    for e in [1/s, 1/(s + a), 3/(2*s + b)**3, a/(s + q) + 2/(s - 1), 1/(s*(s + 1)), s, 2*s + 1, (s + 1)**2, sin(s), x,
              1/(a*s + b)**q, x/(s + 1), 1/(s + 1)**12]:
        add("fast_inverse", [e, s, t], L._fast_inverse_laplace)

    LT, ILT = L.LaplaceTransform, L.InverseLaplaceTransform
    for e in [LT(y(t), t, s), LT(y(t), t, s + 1), LT(y(2*t), t, s), 2*LT(y(t), t, s) + s, LT(g(t), t, s), ILT(Y(s), s, t, c),
              ILT(Y(s), s, t - a, c), a*ILT(Y(s), s, t, None)*t, ILT(Y(s + 1), s, t, c), s*y(0),
              Derivative(LT(y(t), t, s), s), exp(-LT(y(x), x, w)), y(t), LT(y(t, x), t, s)]:
        e = named(e)
        add("correspondence", [e], lambda e: L.laplace_correspondence(e, {y: Y}))
    y2 = L.laplace_transform(diff(y(t), t, 4) + x*diff(y(t), t) + y(t), t, s, noconds=True)
    for e in [y2, y(0), y(t), s*y(0) + y(1), sp.Subs(Derivative(y(t), t), t, 0), sp.Subs(Derivative(y(t), t), t, 1), g(0)]:
        for values in [(), (q,), (q, 2), (1, 0, a, b)]:
            add("initial_conds", [e, t, tuple(values)], lambda e, t, v: L.laplace_initial_conds(e, t, {y: list(v)}))

    for name in ["LaplaceTransform", "MellinTransform", "FourierTransform", "InverseFourierTransform", "SineTransform",
                 "InverseSineTransform", "CosineTransform", "InverseCosineTransform"]:
        cls = getattr(sp, name)
        for e in [f(x), exp(-x), x*f(x) + 1, S.Zero, q]:
            for u in [s, 2*s, a]:
                add("as_integral", [cls(e, x, u)], lambda e: e.as_integral)

    unevaluated = [getattr(sp, name)(f(x)/2, x, s) for name in [
        "LaplaceTransform", "MellinTransform", "FourierTransform", "InverseFourierTransform", "SineTransform",
        "InverseSineTransform", "CosineTransform", "InverseCosineTransform"]]
    unevaluated += [ILT(f(x), x, t, c), T.InverseMellinTransform(f(x), x, t, a, b), T.HankelTransform(f(x), x, s, k),
                    T.InverseHankelTransform(f(x), x, s, k)]
    for e in unevaluated:
        for u in [e, 2*e + 1, e**2, sqrt(e), 1/e, sin(e)]:
            add("latex", [u], sp.latex)
            add("sstr", [u], sp.sstr)

    strips = [(S.Zero, S.One), (S.One, S.Zero), (-S.One, S.Zero), (S.Half, Rational(3, 2)), (S.Zero, oo)]
    for (u, v), (lo, hi) in itertools.product([(pi, S.Zero), (pi, pi/2), (pi, pi), (2*pi, S.Zero), (pi/2, q), (-pi, S.One)], strips):
        add("rewrite_sin", [u, v, s, lo, hi], lambda u, v, s, a, b: T._rewrite_sin((u, v), s, a, b))
    gammas = [
        gamma(s), gamma(s)*gamma(1 - s), 1/gamma(s + 1), gamma(2*s), gamma(s/2), gamma(3 - 2*s), s, 1/s, 1/(s + 1),
        x**s, 2**(-s)*gamma(s), exp(s)*gamma(s), sin(pi*s), 1/sin(pi*s), cos(pi*s)*gamma(s), tan(pi*s), cot(pi*s),
        gamma(s)*gamma(s + S.Half)/gamma(s + 1), gamma(s + a)/gamma(s + b), s*gamma(s), 3*gamma(s), gamma(s)**2,
        gamma(s)**n, sqrt(s), log(s), gamma(I*s), a**s*gamma(s + 1)/s, (a*s + b)*gamma(s), gamma(s)/(s - 1)**2,
        gamma(s*a), gamma(s**2), 1/(2*s + 1), gamma(Rational(1, 3) + s/3)*5**s, s*(s + 3)*(s - 1),
    ]
    for e, (lo, hi) in itertools.product(gammas, strips[:1] + strips[3:] + [(-oo, oo)]):
        add("rewrite_gamma", [e, s, lo, hi], rewrite_gamma)
    fresh_state()
    write("transforms", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
