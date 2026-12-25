"""Differential vectors for `sympy.integrals.risch`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_risch.py

Writes oracle/diff/core_risch.json, replayed by
crates/rsympy-core/tests/diff_risch.rs: the towers that
`DifferentialExtension` builds, `risch_integrate` on whole integrands (many
of them derivatives, so that there is an answer), and each step of the
algorithm on random polynomials over the towers of gen_diff_rde.py.

An extension argument is `(D, level)`, as in gen_diff_rde.py.
"""

import random

from sympy import (Basic, Function, I, Integral, Lambda, Poly, Rational, RootSum, S, acos, asin, atan, cancel, cos, cot, diff,
                   erf, exp, exp_polar, li, log, sin, sqrt, symbols, tan, tanh, oo)
from sympy.integrals import risch
from sympy.integrals.risch import DifferentialExtension, NonElementaryIntegral, derivation

import exprenc
import gen_diff_rde as rde
from exprenc import vector, write

exprenc._RAW_NS["NonElementaryIntegral"] = exprenc._raw(NonElementaryIntegral)


class RootSumAnswer(Exception):
    """The answer has a `RootSum`, which exprenc cannot rebuild."""


_enc = exprenc.enc


def enc(e):
    if isinstance(e, Basic) and e.has(RootSum):
        raise RootSumAnswer
    # (by its path, as oracle/suite/codec.py writes it: `from sympy import *`
    # does not give it)
    return _enc(e).replace("NonElementaryIntegral(", "sympy.integrals.risch.NonElementaryIntegral(")


exprenc.enc = enc

x, y, z, t = symbols("x y z t")
n = symbols("n")
p = symbols("p", positive=True)
R = Rational
extension = rde.extension

# integrands; what they integrate to does not matter
BUILD = [
    exp(x), exp(x) + exp(2*x), exp(x) + exp(x/2), exp(x)*exp(x**2), exp(x + 1), exp(x**2 + x)*log(x),
    exp(x**2/2) + exp(x**2/3), exp(exp(x)), exp(x)*exp(exp(x)), exp(x + exp(x)), exp(-x),
    exp(2*x)/(exp(x) + 1), exp(3*x) + exp(x*y), exp(x*y), exp(x*y + x), exp(x*log(x)),
    log(x), log(x + 1), log(x)*log(x + 1), log(x**2), log(x*(x + 1)), log(x)*log(x**2 + x), log(log(x)),
    log(x)*log(log(x)), log(2*x), log(x)*log(2*x), log(x*y), log(exp(x)), log(exp(x) + 1), log(exp(x**2)),
    log(x**y), log(x**n), log(x)*log(x**n), log(3), log(x)**2 + exp(x),
    exp(log(x)), exp(2*log(x)), exp(log(x)/2), exp(log(x) + x), exp(x/2 + log(x)), exp(log(x)**2), exp(y*log(x)),
    x**x, x**x*log(x), x**(2*x), x**n, 2**x, 2**x*3**x, 2**(x**2), 2**x*exp(x), p**x, y**x, p**x*log(p),
    (x + 1)**x, (exp(x) + 1)**x, (x**x)**x, (x**x)**y, exp(x)**y, exp(x)**2, exp(x)**R(1, 2), (exp(x))**x,
    exp(sin(y)*x), x, x**2 + 1/x, 1/(x + y), S(1), y, x*exp(y), log(y)*x,
    sqrt(x), sqrt(x + 1)*exp(x), exp(sqrt(x)), log(sqrt(x)), sqrt(exp(x)), exp(x)*sqrt(2), I*exp(x),
    sin(x), tan(x), cos(x)**2, sin(x)*exp(x), sin(x)*tan(x), sin(exp(x)), atan(x), asin(x), acos(x)*x, tanh(x), cot(x),
    erf(x), li(x), Integral(exp(x**2), x),
    exp(x)*log(x)/(x + exp(x)), 1/(x*log(x)), 1/(x*log(x)*log(log(x))), log(log(log(x))), exp(1/x), exp(x)/x,
    exp(1/x + 1/x**2), log(x/(x + 1)), log((x + 1)/(x - 1)), log(1/x), log(x)*log(1/x), log(x**3)*log(x**2),
    exp(x)*log(exp(x) + 1)*log(x), (x + log(x))*exp(x + log(x)), exp(x + log(x)*y), exp_polar(x),
    exp(log(x + 1)*x + x), exp(x)*exp(2*log(x)), log(x)**x, x**exp(x), exp(x**y), log(x**2 + 2*x + 1),
]

# antiderivatives
PRIMITIVES = [
    exp(x)*x**2, exp(x)/(x + 1), exp(x)*log(x), log(x)**2*x, x*log(x) - x, log(log(x)), exp(x**2)*x,
    log(exp(x) + 1), log(exp(x) + x), exp(exp(x)), exp(x)/(exp(x) + 2), x/(exp(x) + 1), log(x)/(x + log(x)),
    1/log(x), 1/(log(x)**2 + 1), exp(1/x)*x, exp(x*log(x)), log(x + log(x)), exp(x**2 + log(x)), exp(x)*exp(x**2),
    log(x)*log(x + 1), exp(-x)*x**3, log(x)**3/x**2, x*exp(x*y), y*log(x)*x, exp(x)/x + log(x), x**x*x,
    log(x**2 + 1)*x, exp(2*x)/(exp(x) - 1), (exp(x) + x)/(exp(x) - x), log(x)**2/(x + 1), 2**x*x,
    log((x + 1)/(x - 1)), exp(x)*log(x)**2,
]

INTEGRANDS = [
    exp(x), exp(-x**2), exp(x**2), exp(x)/x, 1/log(x), log(x)/x, log(x)/(x + 1), 1/(x*log(x)), log(log(x)), exp(exp(x)),
    exp(x)*log(x), x**x, oo**x, x**x*(log(x) + 1), 1/(exp(x) + 1), exp(x)/(exp(x) + 1), x/(exp(x) + 1), exp(x*y), exp(x*y)*x,
    exp(-y*x**2), x**y, y**x, 2**x, log(x)**2, log(x)**2/x, log(x)**y/x, x*log(x)/(x + 1)**2, S(1), S(0), y, x**2, 1/x, 1/(x**2 - 1),
    1/(x**2 + 1), 1/(x**2 - 2), 1/(x**3 - x), exp(x)/(exp(2*x) - 1), exp(x)/(exp(2*x) + 1), log(x)/x**3,
    (x + 1)*exp(x)/(x*exp(x) + 1), exp(x)*(1 + exp(x))**2, exp(x)/(x + 1) - exp(x)/(x + 1)**2, 1/(x + exp(x)),
    (1 + exp(x))/(x + exp(x)), exp(1/x), exp(1/x)/x**2, exp(x)/x + log(x), exp(x**2) + x*exp(x**2),
    log(x + 1)/x + log(x)/(x + 1), 1/(log(x)**2 - log(x)), (log(x) - 1)/log(x)**2, 1/x/(log(x)**2 - 1),
    exp(x + log(x)), sqrt(x), sqrt(x)*exp(x), sin(x), tan(x), atan(x), sin(x)*exp(x), log(exp(x)), log(x*y), log(x**2),
    exp(2*x)*exp(3*x), exp(x) + exp(2*x) + exp(x/2), exp(x)*exp(y), exp(I*x), exp(I*x)/x, exp(x)*(I*x + 1),
    1/(1 - exp(x)) + x, log(exp(x) + 1), (exp(x) - 1)/(exp(x) + 1), x*exp(x)/(x + 1)**2, exp(-x)*log(x) - exp(-x)/x,
    (2*log(x)**2 - log(x) - x**2)/(log(x)**3 - x**2*log(x)), erf(x),
]


def names(v):
    return [f if isinstance(f, Lambda) else f.__name__ for f in v]


def build(f, v, first, complex_):
    de = DifferentialExtension(f, v, handle_first=first, rewrite_complex=complex_)
    fa, fd, D, T, funcs, backsubs, exts, extargs = de._important_attrs
    return (fa, fd, list(D), list(T), names(funcs), list(backsubs), list(exts), list(extargs), list(de.cases), de.newf)


def with_functions(de):
    out = extension(de)
    out.Tfuncs, out.backsubs, out.x = [Lambda(x, Function("f")(x))], [], x
    return out


def main():
    rng = random.Random(5)
    vectors = []

    def add(name, args, fn=None):
        if fn is None:
            f = getattr(risch, name)

            def fn(de, *a):
                return f(*a, extension(de))
        try:
            vectors.append(vector(name, args, fn))
        except RootSumAnswer:
            pass

    for f in BUILD:
        for first in ("log", "exp"):
            add("build", [f, x, first, None], build)
    for f in (sin(x), tan(x), cos(x)*exp(x), exp(I*x)):
        for flag in (True, False):
            if flag and f == sin(x):
                continue  # depends on the hash seed
            add("build", [f, x, "log", flag], build)

    whole = [(f, {}) for f in INTEGRANDS] + [(diff(f, x), {}) for f in PRIMITIVES]
    for f, _ in whole:
        for conds in ("piecewise", "none"):
            if conds == "none" and not f.has(y):
                continue
            add("risch_integrate", [f, x, "log", conds],
                lambda f, v, first, conds: risch.risch_integrate(f, v, handle_first=first, conds=conds))
        add("separate", [f, x],
            lambda f, v: tuple(map(S, risch.risch_integrate(f, v, separate_integral=True))))
    for f in INTEGRANDS[:30]:
        if f == exp(x)*log(x):
            continue  # SymPy does not finish
        add("risch_integrate", [f, x, "exp", "piecewise"],
            lambda f, v, first, conds: risch.risch_integrate(f, v, handle_first=first, conds=conds))

    for terms in ([x, x/2, x**2 + 1, 2*x/3], [x, 2*x], [x*y, x, 3*x*y], [], [x/2, x/3, x/6], [log(x), 2*log(x), x],
                  [sqrt(2)*x, x], [-x, x]):
        add("integer_powers", [terms], lambda v: [(a, list(b)) for a, b in risch.integer_powers(v)])

    for name, (d, _) in rde.TOWERS.items():
        de = (d, -1)
        var = d[-1].gen
        ext = extension(de)

        def poly(k, name=name):
            return rde.random_poly(rng, name, k)

        def nonzero(k, name=name):
            return rde.nonzero(rng, name, k)

        for _ in range(3):
            a, b = poly(3), nonzero(2)
            add("derivation", [de, a])
            add("derivation_coefficients", [de, a], lambda de, p: derivation(p, extension(de), coefficientD=True))
            add("derivation_basic", [de, a.as_expr()/b.as_expr()],
                lambda de, p: derivation(p, extension(de), basic=True))
            add("gcdex_diophantine", [nonzero(2), nonzero(2), poly(2)], risch.gcdex_diophantine)
            q = nonzero(1)*nonzero(1)**2
            add("splitfactor", [de, q])
            add("splitfactor_sqf", [de, q])
            add("splitfactor_sqf_basic", [de, q],
                lambda de, p: risch.splitfactor_sqf(p, extension(de), basic=True))
            a, d1 = rde.fraction(rng, name, 3, 2)
            add("frac_in", [a.as_expr()/d1.as_expr(), x, True], lambda f, v, c: risch.frac_in(f, v, cancel=c))
            add("frac_in", [a.as_expr()/d1.as_expr(), var, False], lambda f, v, c: risch.frac_in(f, v, cancel=c))
            add("canonical_representation", [de, a, d1])
            a, q = a.cancel(d1*nonzero(1)**2, include=True)
            add("hermite_reduce", [de, a, q])
            if name in ("tan", "other"):
                add("polynomial_reduce", [de, poly(4)])
            if name == "tan":
                add("integrate_hypertangent_polynomial", [de, poly(3)])
            if name == "other":
                fa, fd = rde.fraction(rng, name, 3, 2)
                add("integrate_nonlinear_no_specials", [de, fa, fd],
                    lambda de, a, d: risch.integrate_nonlinear_no_specials(a, d, with_functions(de), z))
            if name == "prim":  # (over "expprim" SymPy may not finish)
                for g in (poly(2), derivation(poly(2), ext)):
                    add("integrate_primitive_polynomial", [de, g])
            if name in ("exp", "exp2", "primexp"):
                laurent = cancel(poly(2).as_expr() + poly(2).as_expr().subs(var, 1/var))
                for g in (laurent, cancel(derivation(laurent, ext, basic=True))):
                    add("integrate_hyperexponential_polynomial", [de, g, var],
                        lambda de, p, v: risch.integrate_hyperexponential_polynomial(
                            risch.as_poly_1t(p, v, z), extension(de), z))
            # simple: a derivative, or a logarithmic derivative
            if name == "expprim":
                continue  # slow
            if name != "base":
                s = nonzero(2)
                w = derivation(s, ext, basic=True)/s.as_expr()
            else:
                s = nonzero(1)*nonzero(1)
                w = derivation(s, ext, basic=True)/s.as_expr()
            for f in (w, 2*w + 1/(var + 3), 1/s.as_expr()):
                fa, fd = rde.as_fraction(f, var)
                if fd.degree() == 0:
                    continue
                for invert in (True, False):
                    add("residue_reduce", [de, fa, fd, invert],
                        lambda de, a, d, i: risch.residue_reduce(a, d, extension(de), z=z, invert=i))
            if name == "base":
                f = cancel(derivation(nonzero(1), ext, basic=True)/nonzero(1).as_expr())
                for g in (w, f, diff(1/(x + 2), x), 1/s.as_expr()):
                    fa, fd = rde.as_fraction(g, var)
                    add("recognize_derivative", [de, fa, fd],
                        lambda de, a, d: risch.recognize_derivative(a, d, extension(de), z=z))
                    add("recognize_log_derivative", [de, fa, fd],
                        lambda de, a, d: risch.recognize_log_derivative(a, d, extension(de), z=z))
        add("get_case", [d[-1], var], risch.get_case)

    for e in (1/x, x, 1/x + x**2 + 3, y/x**2 + x, 1/(x + 1), (x + 1)/x**3):
        add("as_poly_1t", [e, x, z], risch.as_poly_1t)
    write("risch", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
