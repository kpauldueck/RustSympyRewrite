"""Differential vectors for `sympy.integrals.rationaltools` and
`sympy.integrals.heurisch`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_rational.py

Writes oracle/diff/core_rational.json, replayed by
crates/rsympy-core/tests/diff_rational.rs. Left out: outcomes that hold a
Dummy or a RootSum, what takes SymPy longer than a few seconds, and
the integrands whose `heurisch` depends on the order of the set of kernels
(rsympy raises NotPortedYet for these).
"""

import inspect
import random
import signal

from sympy import (Basic, Derivative, Dummy, Ei, Function, I, LambertW, Poly,
                   Rational, RootSum, S, acos, asin, asinh, atan, besselj, besselk,
                   bessely, cos, cosh, cot, degree, erf, exp, hankel1, jn, li, log,
                   ordered, pi, sin, sinh, sqrt, symbols, tan, tanh)
from sympy.integrals.rationaltools import (ratint, ratint_logpart,
                                           ratint_ratpart)

import sympy.integrals.heurisch  # noqa: F401

from exprenc import vector, write

H = __import__("sys").modules["sympy.integrals.heurisch"]
rng = random.Random(11)
x, y, z, t, a, b, nu = symbols("x y z t a b nu")
r, s = symbols("r s", real=True)
p, q = symbols("p q", positive=True)
f = Function("f")
half = Rational(1, 2)


class Slow(Exception):
    pass


def alarm(signum, frame):
    raise Slow


signal.signal(signal.SIGVTALRM, alarm)


def limit(seconds):
    """Raise Slow after so much CPU time (0: never mind)."""
    signal.setitimer(signal.ITIMER_VIRTUAL, seconds)


vectors = []


def bad(v):
    if isinstance(v, (list, tuple)):
        return any(map(bad, v))
    return isinstance(v, Basic) and v.has(Dummy)


def add(op, args, fn, **params):
    limit(6)
    try:
        out = []

        def run(*args):
            out.append(fn(*args))
            if isinstance(out[0], Basic) and out[0].has(RootSum):
                raise NotImplementedError
            return out[0]
        v = vector(op, args, run, **params)
    except (Slow, AssertionError, NameError):
        return
    finally:
        limit(0)
    if v["out"].get("error") in ("Slow", "NotImplementedError"):
        return
    if out and bad(out[0]):
        return
    vectors.append(v)


# ---------------------------------------------------------------------------
# rationaltools

def coeff():
    return rng.choice([-3, -2, -1, 1, 1, 2, 3, 5, half, Rational(2, 3)])


def poly(n):
    return sum((rng.choice([0, 1, 1]) * coeff() * x**i for i in range(n)),
               S.Zero) + coeff() * x**n


FACTORS = [x, x + 1, x - 2, 2*x + 3, x**2 + 1, x**2 + x + 1, x**2 - 2,
           x**2 + 3, x**2 - x + 2, x**3 + 1, x**4 + 1, x**4 - 2]
EASY = [e for e in FACTORS if e != x**2 - 2 and degree(e, x) < 4]
SYMBOLIC = [x + r, x - s, x + r*s, x**2 + p**2, p*x + 1, x**2 + p, x**2 - p,
            r*x**2 + 1, x**2 + r**2, x + p + q]
LINEAR = [x + r, x - s, x + r*s, p*x + 1, x + p + q]
COMPLEX = [x + a, x**2 + a, a*x + b, x**2 + a**2, x + I, x**2 + I*x + 1]


def as_pair(v):
    return tuple(v)


def as_pairs(v):
    return [(h.as_expr(), q.as_expr()) for h, q in v]


def rational():
    cases = []
    for _ in range(80):
        den = S.One
        n = rng.choice([1, 1, 2, 2, 3])
        for _ in range(n):
            # quartics and square roots times something else are slow in SymPy
            den *= (rng.choice(FACTORS if n == 1 else EASY)
                    **rng.choice([1, 1, 1, 2]))
        cases.append((poly(rng.randint(0, 4)), den))
    for _ in range(40):
        den = rng.choice(SYMBOLIC)
        if rng.random() < .4:
            den = rng.choice(LINEAR) * rng.choice(FACTORS[:3] + LINEAR)
        cases.append((rng.choice([S.One, x, r, x + p, poly(1)]), den))
    for _ in range(20):
        cases.append((rng.choice([S.One, x, a]), rng.choice(COMPLEX)))
    cases += [(x**2 + 3, S(2)), (S(5), S(1)), (S.Zero, x), (x*sqrt(2), x + 1),
              (S.One, x**2 + sqrt(2)), (x, x**2 - sqrt(3)*x + 1),
              (S.One, x + pi), (S(1.5), x + 1), (S.One, x**2 + 2.5)]
    for num, den in cases:
        add("ratint", [num/den, x], ratint)
        kind = rng.randrange(5)
        if kind == 0:
            add("ratint_pair", [num, den, x],
                lambda n, d, x: ratint((n, d), x))
        elif kind == 1:
            real = rng.choice([True, False])
            add("ratint_real", [num/den, x, real],
                lambda e, x, real: ratint(e, x, real=real))
        elif kind == 2:
            add("ratint_ratpart", [num, den.expand(), x],
                lambda n, d, x: as_pair(ratint_ratpart(n, d, x)))
        elif kind == 3:
            d = Poly(den, x)
            if d.is_sqf and Poly(num, x).degree() < d.degree():
                add("ratint_logpart", [num, den.expand(), x, t],
                    lambda n, d, x, t: as_pairs(ratint_logpart(n, d, x, t)))


# ---------------------------------------------------------------------------
# heurisch

source = inspect.getsource(H).replace(
    "    V = _symbols('x', len(terms))",
    "    terms = ORDER(terms)\n    V = _symbols('x', len(terms))")
other = {"__name__": "heurisch_in_order"}
exec(compile(source, "heurisch_in_order", "exec"), other)


def stable(name, args, kw):
    """Whether two orders of the kernels give one answer."""
    out = []
    for step in (1, -1):
        other["ORDER"] = lambda terms: list(ordered(terms))[::step]
        limit(6)
        try:
            out.append(other[name](*args, **kw))
        except Slow:
            return False
        except Exception as e:
            out.append(type(e).__name__)
        finally:
            limit(0)
    return out[0] == out[1]


INTEGRANDS = [
    S.One, x, x**5, 1/x, 1/(x + 2), 1/x**3, x/(x**2 + 1), 1/(x**2 + 2),
    1/(x**2 + p), 1/(x + sin(y)), log(x), log(3*x), log(x**2), log(x)**2,
    log(x)/x, x*log(x), sqrt(x)*log(x), log(x + 1)/x**2, 1/(x*log(x)),
    exp(x), exp(-x), x*exp(x), x*exp(x**2), exp(-x**2), 2**x, x*2**x, x**z,
    exp(x)/(1 + exp(x)), exp(2*x)/(1 + exp(x)), exp(sqrt(x)), exp(p*x)*x,
    exp(a*x), exp(-7*x**2), exp(x**2), exp(-x**2 + x),
    sin(x), pi*sin(x) + 1, tan(x), sin(x)*sin(y), cos(x)/sin(x), x*sin(7*x),
    x**2*cos(x), sin(x)/(cos(x)**2 + 1), 1/(cos(x) + 2), 1/cosh(x), sinh(x),
    x*cosh(x), x*asinh(x/2), tanh(x), sin(x)*exp(x), sin(x)*cos(x),
    sin(x)*sqrt(cos(x)), sin(p*sqrt(x)), cos(p*x), sin(log(x)), cot(x),
    sin(x)**2, sin(x)**2*cos(x), sin(x + y), 1/sqrt(x), sqrt(x)**3,
    sqrt(1 + 7*x**2), sqrt(1 - 7*x**2), 1/sqrt(1 + 7*x**2),
    1/sqrt(9 - 4*x**2), 1/sqrt(3*x**2 - 4), 1/sqrt(p*x**2 + 1),
    1/sqrt(p*x**2 - q), x/sqrt(1 - x**2), x*sqrt(x + 1), atan(x), x*atan(x),
    asin(x), acos(x/4)*asin(x/4), erf(x), exp(-x**2)*erf(x), x*erf(x),
    li(x), Ei(x), LambertW(x), f(x), f(x)*Derivative(f(x), x),
    besselj(nu + 1, x)/besselj(nu, x), jn(nu + 1, x)/jn(nu, x),
    (nu*besselj(nu, x) - x*besselj(nu + 1, x))/x, x*besselj(0, x),
    hankel1(1, x), abs(x), y*tan(x), exp(I*x), I*x*exp(x),
    1/(x - I), sqrt(1 + 0.25*x**2), 0.5*x*exp(x),
    exp(x)/(x + 1), (1 + x*exp(x))/(x*(log(x) + exp(x))), sin(x)/x,
    x + exp(x)*cos(x), exp(z)*x, log(x + y + z), exp(x)*log(1 + exp(x)),
]
WRAPPED = [
    y, 1/(x + y), x, exp(a*x), cos(a*x), x*exp(a*x), 1/(x**2 + p), sin(p*x),
    1/(a*x + 1), exp(x*(a + b)), exp(a*x + b), a*exp(x), log(x), exp(a*x)/a,
    exp(p*x), exp(r*x), sin(r*x), exp(a*x)*exp(b*x), sqrt(p*x + 1),
    exp(x)/(1 + exp(x)), exp(2*a*x), a**x, log(a*x), sin(a*x)*b,
]
COMPONENTS = [
    x*y, 1/(x + y), sin(x), sin(x)*sqrt(log(x)), x*sin(exp(x)*y),
    x**Rational(17, 54)/sqrt(sin(x)), f(x), Derivative(f(x), x),
    f(x)*Derivative(f(x), x), y, x**y, y**x, (x + 1)**Rational(-2, 3),
    exp(-x)/x**2, besselk(y, x)*bessely(1, x**2),
]


def heuristic():
    for e in COMPONENTS:
        add("components", [e, x], lambda e, x: list(ordered(H.components(e, x))))
    for e in INTEGRANDS:
        for name, kw in [("heurisch", {}), ("heurisch_hints", {"hints": []})]:
            if stable("heurisch", (e, x), kw):
                add(name, [e, x], lambda e, x, kw=kw: H.heurisch(e, x, **kw))
    for e in WRAPPED:
        for name, kw in [("wrapper", {}), ("wrapper_hints", {"hints": []})]:
            if stable("heurisch_wrapper", (e, x), kw):
                add(name, [e, x],
                    lambda e, x, kw=kw: H.heurisch_wrapper(e, x, **kw))
    options = [
        (sin(x)**2, {"rewrite": True}), (sinh(x), {"rewrite": True}),
        (exp(x)*cos(x), {"rewrite": True}), (tan(x), {"rewrite": True}),
        (log(x)**2, {"retries": 0}), (exp(-x**2), {"retries": -1}),
        (x*log(x), {"degree_offset": 1}), (exp(x)*x, {"degree_offset": 2}),
        (sin(x), {"degree_offset": -1}), (x**2*exp(x), {"degree_offset": -2}),
        (exp(-x**2), {"hints": [erf(x)]}), (log(x)/x, {"hints": [log(x)**2]}),
        (sqrt(x**2 + 1), {"hints": [asinh(x)]}),
        (abs(x), {"_try_heurisch": True}), (exp(x), {"_try_heurisch": True}),
    ]
    for e, kw in options:
        if stable("heurisch", (e, x), kw):
            hints = kw.get("hints")
            add("options", [e, x, bool(kw.get("rewrite")), kw.get("retries", 3),
                            kw.get("degree_offset", 0), hints,
                            bool(kw.get("_try_heurisch"))],
                lambda e, x, *_, kw=kw: H.heurisch(e, x, **kw))


rational()
heuristic()
write("rational", vectors, __doc__)
