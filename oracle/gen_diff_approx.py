"""Differential vectors for what evaluates expressions numerically to learn
about them: evalf of Integral, Sum and Product, `nsimplify`,
`_real_to_rational`, `Expr._random`, `is_constant` and `equals`; and for the
rewriting of delta and singularity functions, `polarify` and `collect`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_approx.py

Writes oracle/diff/core_approx.json, replayed by
crates/rsympy-core/tests/diff_approx.rs. APPROX_SEED and APPROX_COUNT in the
environment give another random half, and a larger one (for a stress run into
another directory).
"""

import os
import random
import signal

import sympy as sp
from sympy import (E, Float, I, Integer, Integral, Mul, Pow, Product, Rational,
                   S, Sum, Symbol, cos, exp, factorial, log, oo, pi, sin, sqrt,
                   symbols)
from sympy.simplify.simplify import _real_to_rational, nsimplify

from exprenc import vector, write

x, y, z = symbols("x y z")
k = Symbol("k", integer=True)
n = Symbol("n")
t = Symbol("t", positive=True)
r = Symbol("r", real=True)
f = sp.Function("f")

SEED = int(os.environ.get("APPROX_SEED", "7"))
COUNT = int(os.environ.get("APPROX_COUNT", "60"))

OPS = {
    "n": lambda e, n: e.evalf(n),
    "nsimplify": lambda e, **kw: nsimplify(e, **kw),
    "nsimplify_with": lambda e, *c, **kw: nsimplify(e, list(c), **kw),
    "real_to_rational": lambda e: _real_to_rational(e),
    "random": lambda e: e._random(),
    "is_constant": lambda e, *wrt: e.is_constant(*wrt),
    "is_constant_raw": lambda e, *wrt: e.is_constant(*wrt, simplify=False),
    "equals": lambda a, b: a.equals(b),
    "rewrite": lambda e, target: e.rewrite(target),
    "expand_delta": lambda e, x: e.expand(diracdelta=True, wrt=x),
    "polarify": lambda e, lift: sp.polarify(e, subs=False, lift=lift),
    "collect": lambda e, s: sp.collect(e, s),
}


class Slow(BaseException):
    pass


def vec(op, args, seconds=10, **params):
    """The vector, or None where SymPy takes long (`params` are keyword
    arguments, recorded too)."""
    def alarm(*_):
        raise Slow

    old = signal.signal(signal.SIGVTALRM, alarm)
    signal.setitimer(signal.ITIMER_VIRTUAL, seconds)
    try:
        return vector(op, args, lambda *a: OPS[op](*a, **params), **params)
    except (Slow, AssertionError) as e:
        print("skipped:", type(e).__name__, op, args, params)
        return None
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
        signal.signal(signal.SIGVTALRM, old)


def shells():
    ints = [
        (x**2, 0, 1), (sin(x), 0, 1), (exp(-x), 0, oo), (exp(-x**2), -oo, oo),
        (exp(x), -oo, 0), (1/(1 + x**2), -oo, 2), (1/x, 1, 2), (1/x, 2, 1),
        (sqrt(1 - x**2), -1, 1), (exp(I*x), 0, 1), (1/sqrt(x), 0, 1),
        (x, -1, 1), (sin(x), -1, 1), (I*x**2, 0, 2), (log(x), 0, 1),
        (cos(x)*exp(-x), 0, pi), (x**x, 0, 1), (1/(x + I), 0, 1),
        (S(2), y, y + 3), (S(0), 0, 1), (y*x, 0, 1), (x, x, x), (f(x), 0, 1),
        (sp.Abs(x), -1, 2), (sp.erf(x), 0, 1), (x**20, 0, 1),
        (sin(100*x), 0, 1), (exp(-100*x), 0, 1), (x, 0, 1 + I),
        (sp.gamma(x), 1, 2), (exp(-x**2), oo, -oo), (exp(-x), oo, 0),
    ]
    for g, a, b in ints:
        for digits in (2, 15, 30):
            yield vec("n", [Integral(g, (x, a, b))], n=digits)
    yield vec("n", [Integral(x*y, (x, 0, 1), (y, 0, 1))], n=15)
    yield vec("n", [Integral(x)], n=15)
    yield vec("n", [2*Integral(x**3, (x, 0, 1)) + pi], n=15)
    yield vec("n", [Integral(x**2, (x, 0, 1)) - Rational(1, 3)], n=15)
    sums = [
        (n, 1, 2), (n, 1, 10), (1/n, 1, 20), (n**2 + 1, 3, 2), (n, 5, 2),
        (1/factorial(n), 0, oo), (2**-n, 0, oo), (2**n/factorial(n), 0, oo),
        (1/n**2, 1, oo), (1/n**3, 1, oo), ((-1)**n/(2*n + 1), 0, oo),
        (n*2**n/factorial(n), 0, oo), (1/n, 1, oo), (2**n, 0, oo),
        (factorial(n), 0, oo), (n, 0, oo), ((-1)**n/n, 1, oo),
        (1/(n**2 + 1), 0, oo), (n**2/factorial(n + 3), 2, oo),
        (factorial(n)**2/factorial(2*n), 0, oo), (S(0), 0, oo),
        (Rational(-1, 3)**n, 1, oo), (1/(n*(n + 1)), 1, oo),
        (sin(n), 1, 5), (sqrt(n), 1, 4), (f(n), 1, 3), (y*n, 1, 3),
        (exp(-n**2), 0, 100), (1/(n*2**n), 1, oo), (n, 1, y),
        (1/n**2, y, oo), (3*n**2 - n, 1, 100), ((3*n + 2)/n**4, 1, oo),
    ]
    for g, a, b in sums:
        for digits in (3, 15, 25):
            yield vec("n", [Sum(g, (n, a, b))], n=digits)
    yield vec("n", [Sum(n*x, (n, 1, 3), (x, 1, 2))], n=15)
    for g, a, b in [(n, 1, 5), (1 + 1/n**2, 1, 10), (n, 1, y), (sin(n), 2, 4),
                    (1 - 1/(4*n**2), 1, oo), (n, 4, 3)]:
        yield vec("n", [Product(g, (n, a, b))], n=15)


def nsimplifications():
    values = [
        Float("0.333333333333333"), Float("0.1"), Float("0.25"), Float("-0.75"),
        Float(pi.n()), Float(sqrt(2).n()), Float((1 + sqrt(5)).n()/2),
        Float(log(2).n()), Float(log(3).n()), Float(exp(2).n()),
        Float("1e-20"), Float("1.5e30"), Float("0.123456789"), Float(0),
        Float("1.2345678901234567890123", 23), Float(cos(1).n()),
        Float((2**Rational(1, 3)).n()), Float("0.3333333", 7), Float(1),
        Float("1000000.5"), Float("2.0"), Float("-1.41421356237310"),
        Float((sqrt(6)/5).n()), Float("22.4591577183611"),
        4/(1 + sqrt(5)), 2 + exp(2*sp.atan(Rational(1, 4))*I), 2 + I,
        cos(sp.atan(Rational(1, 3))), sqrt(2) + sqrt(3), Float("0.5")*I,
        Float("0.5") + Float("0.25")*I, sin(1), S(3), Rational(2, 7),
        Float("3.5")*x + Float("0.1")*y, x**Float("0.5"), sin(Float("0.2")*x),
        (1 + sqrt(2))**2 - 3 - 2*sqrt(2), pi*Float("0.5"), E, S.EulerGamma,
        S.Infinity, S.NegativeInfinity, S.NaN, S.ComplexInfinity,
        sqrt(3 + 2*sqrt(2)),
    ]
    for v in values:
        yield vec("nsimplify", [v])
        yield vec("nsimplify", [v], rational=True)
        yield vec("nsimplify", [v], rational=False)
        yield vec("nsimplify", [v], full=True)
        yield vec("nsimplify", [v], tolerance=0.01)
        yield vec("nsimplify", [v], tolerance=0.01, rational=True)
        yield vec("nsimplify", [v], rational=True, rational_conversion="exact")
        yield vec("real_to_rational", [v])
        yield vec("nsimplify_with", [v, pi])
    for v, c in [(Float(((1 + pi)/3).n()), [pi]), (Float((2*E + pi).n()), [pi, E]),
                 (Float(E**pi.n()), [pi]), (Float((pi**2).n()), [pi]),
                 (Float((3*S.EulerGamma/7).n()), [S.EulerGamma]),
                 (sp.gamma(Rational(1, 4))/pi, [pi]), (Float(1), [x])]:
        yield vec("nsimplify_with", [v, *c])


def constancy():
    exprs = [
        x, S(3), pi, 2*x, x**2, 1/x, x**2 - x*(x - 1) - x, sin(x)**2 + cos(x)**2,
        x**0, 2**x, x**y, S(1)**x, (x + 1)**2, sin(1), sqrt(2)*x, x + y, x*y,
        Integral(x, (x, 0, 1)), Integral(x, (y, 0, x)), f(x), f(1),
        (x + 1)/(x + 1)**2, exp(x), log(x), x - Symbol("A", commutative=False),
        Pow(x, 0, evaluate=False), Pow(S(1), x, evaluate=False), sp.Abs(x),
        x + 1, 1/(x**2 + 1), sqrt(x), sp.Max(x, 1), Float(2)*x,
        sp.zoo - 2*x, sp.zoo*x,
    ]
    for e in exprs:
        yield vec("is_constant", [e])
        yield vec("is_constant", [e, x])
        yield vec("is_constant", [e, y])
        yield vec("is_constant_raw", [e])
        yield vec("is_constant_raw", [e, x])
        if len(e.free_symbols) < 2:
            yield vec("random", [e])
    pairs = [
        (x, x), (x, y), (x, 1), ((x + 1)**2, x**2 + 2*x + 1), (sin(x), cos(x)),
        ((x**2 - 1)/(x - 1), x + 1), (sqrt(2)*sqrt(3), sqrt(6)),
        (sqrt(3 + 2*sqrt(2)), 1 + sqrt(2)), ((1 + sqrt(2))**2, 3 + 2*sqrt(2)),
        ((1 + sqrt(2))**2, 3), (pi, 3), (pi**2, pi*pi), (x*(y + 1), x*y + x),
        (1/x, x), (x/y + y/x, (x**2 + y**2)/(x*y)), (2*x, 3*x), (I**2, -1),
        (1/(sqrt(2) + 1), sqrt(2) - 1), (exp(x), 1 + x), (S(0), 0), (S(1), 1),
        (Float(1), 1), (sqrt(2), Float("1.4142135623730951")), (x + I, x - I),
        (sqrt(5)*sqrt(2) + 1, 1 + sqrt(10)), (x, S.NaN), (S.Infinity, x),
        (1/(x + 1) - 1/(x + 2), 1/((x + 1)*(x + 2))), (S.Half, Rational(2, 4)),
        (cos(1), sin(1)), (E**2, exp(2)), (x**3 - y**3, (x - y)*(x**2 + x*y + y**2)),
    ]
    for a, b in pairs:
        yield vec("equals", [a, S(b)])
        yield vec("equals", [S(b), a])


def rewriting():
    D, H, SF = sp.DiracDelta, sp.Heaviside, sp.SingularityFunction
    deltas = [
        D(x), D(2*x), D(x - y), D(x**2 - 1), D(x**2 + x - 2), D(x*y), D(x, 1),
        D(2*x, 1), D(y), D(3*x + 1), D(-x), D(x**2), D(x - 1)*x, D(x**3 - x),
        D(2*x - y), D(x**2 - 2),
    ]
    for d in deltas:
        yield vec("expand_delta", [d, x])
    singular = [
        SF(x, 4, 5), SF(x, 4, 0), SF(x, 4, -1), SF(x, 4, -2), SF(x, -10, 0),
        SF(x, 0, 2), SF(x, y, 1), SF(x, y, n), SF(x - 6, 4, -1), SF(2*x, 3, 1),
        SF(x, S.Half, 3),
    ]
    for s in singular + deltas + [H(x), H(x - 4), 5*H(x - 4), H(y - x), H(2*x)]:
        for target in ("Piecewise", "Heaviside", "DiracDelta", "HeavisideDiracDelta",
                       "SingularityFunction"):
            yield vec("rewrite", [s, target])
    for e in (x, 1 + x, S(3), S(-3), I, x**y, (-1)**x, exp(I*pi), sqrt(-x), t, -t, 2*x,
              Integral(1/x, (y, 1, 2*x)), sin(x), r, pi):
        yield vec("polarify", [e, False])
        yield vec("polarify", [e, True])
    fx = f(x)
    d, d2 = fx.diff(x), fx.diff(x, 2)
    a, b = symbols("a b")
    for e in (a*x**2 + b*x**2 + a*x, a*d2 + b*d2, a*d**2 + b*d, d, d*x + d, a*fx + b*fx + d,
              a*sin(x) + b*sin(x), a*x**y + b*x**y, a*x**(2*y) + x**y, a*exp(2*x) + b*exp(2*x)):
        for s in (x, x**2, fx, d, d2, x**y, sin(x), exp(x)):
            yield vec("collect", [e, s])


def number(rng):
    return rng.choice([Integer(rng.randint(-5, 5)), Rational(rng.randint(-9, 9), rng.randint(1, 9)),
                       Integer(rng.randint(1, 3))])


def polynomial(rng, var, degree):
    return sum((number(rng)*var**i for i in range(degree + 1)), S(0))


def tree(rng, depth):
    if depth == 0:
        return rng.choice([x, x, y, number(rng), number(rng)])
    a, b = tree(rng, depth - 1), tree(rng, depth - 1)
    return rng.choice([lambda: a + b, lambda: a*b, lambda: a - b, lambda: a + b, lambda: a*b,
                       lambda: a**rng.choice([2, 2, 3, -1])])()


def randoms():
    rng = random.Random(SEED)
    surds = [sqrt(2), sqrt(3), sqrt(5), 2**Rational(1, 3), pi, E, log(2), sqrt(7), S.EulerGamma]
    for _ in range(COUNT):
        # a value that nsimplify may recognize, in 15 digits or less
        e = rng.choice(surds)*number(rng) + number(rng)*rng.choice([S(1), rng.choice(surds)])
        digits = rng.choice([15, 15, 15, 10, 6, 20])
        v = e.n(digits)
        yield vec("nsimplify", [v])
        yield vec("nsimplify", [v], rational=True)
        yield vec("nsimplify_with", [v, rng.choice([pi, E, sqrt(2), sqrt(3)])])
        yield vec("real_to_rational", [Float(rng.uniform(-10, 10))*x + Float(rng.random()*1e-6)])
        # an integral or a sum with such an integrand
        g = rng.choice([
            polynomial(rng, x, 3), sin(polynomial(rng, x, 1)), exp(-polynomial(rng, x, 1)),
            1/(polynomial(rng, x, 2)**2 + 1), cos(x)*polynomial(rng, x, 2),
            sqrt(x)*polynomial(rng, x, 1), exp(I*polynomial(rng, x, 1))])
        ends = rng.choice([(0, 1), (number(rng), number(rng)), (-1, 1), (1, pi), (0, 2)])
        yield vec("n", [Integral(g, (x, *ends))], n=rng.choice([5, 15, 15, 20]))
        num, den = polynomial(rng, n, 2), polynomial(rng, n, rng.choice([2, 3, 4]))
        g = rng.choice([
            num/den, num/factorial(n), num*Rational(1, rng.randint(2, 5))**n, num*(-1)**n/den,
            num/(den*factorial(n)), polynomial(rng, n, 3), num*2**n/factorial(2*n)])
        yield vec("n", [Sum(g, (n, rng.randint(0, 3), rng.choice([oo, oo, 4, 12])))],
                  n=rng.choice([5, 15, 15, 20]))
        # identities, and expressions that are not quite
        a = tree(rng, rng.choice([1, 2, 2, 3]))
        b = rng.choice([sp.expand, sp.factor, sp.together, lambda e: e + number(rng), sp.cancel])(a)
        yield vec("equals", [a, b])
        yield vec("is_constant", [a - rng.choice([b, 0, x])])
        if len(a.free_symbols) == 1:
            yield vec("random", [a])
        q = Mul(*[rng.choice(surds[:3]) + number(rng) for _ in range(2)])
        yield vec("equals", [q, rng.choice([sp.expand(q), q + number(rng)])])


def main():
    vectors = []
    for part in (shells, nsimplifications, constancy, rewriting, randoms):
        vectors += [v for v in part() if v is not None]
    write("approx", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
