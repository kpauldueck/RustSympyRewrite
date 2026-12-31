"""Differential vectors for `sympy.functions.elementary.hyperbolic`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_hyper.py

Writes oracle/diff/core_hyper.json, replayed by
crates/rsympy-core/tests/diff_hyper.rs. The operations and the machinery are
those of oracle/gen_diff_elementary.py (see its docs). Sources:

- SymPy's own test_hyperbolic.py (all but the series tests), traced;
- each of the twelve classes on special values (among them every key of the
  tables of `acosh`, `asech` and `acsch`, and its negative), multiples of
  `I*pi`, symbols with assumptions, sums, compositions with each other and
  with the inverses, infinities, evaluated and not;
- every rewrite, expand hint, `as_real_imag`, `fdiff`, `inverse`,
  `_eval_conjugate`, `evalf`, `subs` and `taylor_term` of applied
  expressions;
- the assumption facts of applied expressions.

Left out: outcomes longer than MAX_OUT characters (expansions of nested
functions), and answers about functions of infinities that depend on the
order SymPy visits facts in.
"""

import itertools
import random
import sys
import warnings

import sympy as sp
from sympy import (E, Float, Function, I, Integer, Rational, S, Symbol, acosh,
                   acoth, acsch, asech, asinh, atanh, cos, cosh, coth, csch, exp,
                   log, oo, pi, sech, sin, sinh, sqrt, symbols, tanh, zoo)
from sympy.functions.elementary import hyperbolic

import gen_diff_arith_facts as facts_gen
import gen_diff_elementary as base
from exprenc import enc, vector, write

DIRECT = (sinh, cosh, tanh, coth, csch, sech)
INVERSE = (asinh, acosh, atanh, acoth, asech, acsch)
CLASSES = DIRECT + INVERSE

base.HEADS = {c.__name__: c for c in CLASSES}
base.TEST_FILES = ["elementary.tests.test_hyperbolic"]
base.EXPANDERS["expand_trig"] = sp.expand_trig
base.OPS["evalf"] = lambda e, n: e.evalf(n)
base.OPS["taylor_term"] = lambda x, *previous, cls, n: base.HEADS[cls].taylor_term(n, x, *previous)

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
q = Symbol("q", negative=True)
r = Symbol("r", real=True)
t = Symbol("t", imaginary=True)
n = Symbol("n", integer=True)
m = Symbol("m", even=True)
o = Symbol("o", odd=True)
e0 = Symbol("e0", extended_real=True)
c = Symbol("c", complex=True)
nn = Symbol("nn", nonnegative=True)
nz = Symbol("nz", nonzero=True)
inf = Symbol("inf", infinite=True)
fin = Symbol("fin", finite=True)
zero = Symbol("zero", zero=True)
f = Function("f")
g = Function("g", real=True)
half = Rational(1, 2)
raw = base.raw


MAX_OUT = 3000


class Vectors(base.Vectors):
    """`base.Vectors` without the outcomes the module docs leave out."""

    def add(self, op, *args, **params):
        count = len(self.out)
        super().add(op, *args, **params)
        if len(self.out) == count:
            return
        out = self.out[-1]["out"]
        if len(str(out)) > MAX_OUT or not self.settled(out, op, args, params):
            self.out.pop()

    @staticmethod
    def settled(out, op, args, params):
        """Whether `out` is the outcome in other visiting orders too."""
        if not args or not args[0].has(oo, -oo, zoo, inf):
            return True
        try:
            for i in range(facts_gen.ORDERS):
                facts_gen._rng = random.Random(i)
                again = vector(op, list(args), lambda *a: base.OPS[op](*a, **params), **params)
                if again["out"] != out:
                    return False
        finally:
            facts_gen._rng = None
        return True


def unique(exprs):
    seen = set()
    return [e for e in exprs if not (enc(e) in seen or seen.add(enc(e)))]


def table_keys():
    keys = []
    for table in (hyperbolic._acosh_table(), hyperbolic._asech_table(), hyperbolic._acsch_table()):
        keys += list(table)
    return unique(keys + [-k for k in keys] + [1/k for k in keys])


NUMBERS = [
    S.Zero, S.One, S.NegativeOne, Integer(2), Integer(-3), half, -half, Rational(7, 3),
    Rational(-1, 5), Float("1.5"), Float("-0.25"), Float("0.5"), Float("0.0"), Float("-2.0"),
    Float("1.0"), oo, -oo, zoo, S.NaN, I, -I, 2*I, -3*I/2, I/2, I*Float("0.5"),
    1 + I*Float("0.5"), Float("2.5") - 3*I, I*oo, -I*oo, oo + I*pi/2, oo*(1 + I), pi, -pi, E, -E,
    sqrt(2), -sqrt(3), 1 - sqrt(2), sqrt(2) + sqrt(3), 1 + I, -1 + I, 2 - 3*I, -2 - 3*I,
    3 + I*pi, -3 + I*pi, 1 - I*pi/2, 2 + 2*I*pi/3, -1 + 5*I*pi/2, 2*I*pi + sqrt(2), 1 + I + I*pi,
    2 + 7*I, -2 + 7*I, 1 - 4*I, -5*I + sqrt(2), log(2), -log(3)/2, log(2) + I*pi, exp(2), exp(-1),
    exp(I), 2**Rational(1, 3), sqrt(1 + I), pi*I + E, sin(1), cos(2), sp.EulerGamma, 1/pi, pi**2,
    I*sqrt(3), I*(1 - sqrt(2)), I*(2 - sqrt(3)), 1/sqrt(3), 2 - sqrt(3), S(4)/3, I*pi*sqrt(2),
    I*pi/sqrt(2), I*pi*E, I*log(2), Integer(10)**20, Rational(1, 10**20), I*Integer(10)**20,
]
IPI = [k*I*pi for k in (1, -1, 2, 5, half, -half, 3*half, Rational(1, 3), Rational(2, 3),
                        Rational(-7, 4), Rational(1, 6), Rational(5, 12), Rational(1, 5),
                        Rational(1, 7), Rational(105, 1), Rational(17, 8), Rational(3, 10))]
SYMBOLS = [x, p, q, r, t, n, m, o, e0, c, nn, nz, inf, fin, zero]
SUMS = [
    x + I*pi, x - I*pi, x + I*pi/2, x - 3*I*pi/2, x + 2*I*pi, x + I*pi/3, x + 5*I*pi/4, r + I*pi,
    r + I*pi/2, I*pi + I*x, x + y + I*pi/2, I*pi*n + x, I*pi*x + I*pi, 1 + x + I*pi, x + I*pi*n + I*pi/2,
    zero + I*pi, zero + I*pi/2, x + 1, x - 1, 1 - x, x - y, y - x, x + y, -x - y, x + y + z, 2*x + y,
    r + I, r + I*p, r - I*n*pi, x + I*y, p + 1, p - 1, 1 - p, 1 + r**2, 1 - r**2, p + q, r + I*n*pi,
    r + 2*I*n*pi, r + I*pi*(n + half), e0 + 1, t + 1, t + r, t + I, t + I*pi/2, x + oo, r + oo, x*oo, p*oo,
]
PRODUCTS = [
    -x, 2*x, 3*x, -2*x, x/2, 5*x, 7*x, -x*y, x*y, I*x, -I*x, I*r, I*p, -I*p, 2*I*x, I*t, 2*t, x*pi,
    I*pi*x, I*pi*n, 2*I*pi*n, I*pi*m, I*pi*o, I*pi*n/2, I*pi*o/2, I*pi*r, I*x*y, 2*p, -3*q, p*q, r**2,
    -r**2, x**2, 1/x, 1/p, -1/x, x**y, sqrt(x), sqrt(p), sqrt(-p), Float("1.5")*x, Float("2.0")*x,
    2*x*(x + 1), 2*(x + y), 3*I*x, 2*sqrt(2), 3*sqrt(2), 2*I*sqrt(2), 2*zero, I*zero, zero*x,
]
FUNCTIONS = [
    f(x), g(x), -f(x), I*g(x), f(x) + 1, exp(x), exp(r), log(x), log(p), -log(x), log(x)/2, 2*log(x),
    sin(x), cos(r), sp.tan(x), sp.asin(x), sp.atan(x), sp.Abs(x), sp.re(x), I*sp.im(x),
    sp.conjugate(x), sp.sign(x), sp.floor(x), exp(I*x),
]
NESTED = [h(a) for h in CLASSES for a in (x, -x, p, x + 1, Integer(3)/4)]
# what the inverses undo: f(z) for numbers z with a real and imaginary part
INNER = [S.One, Integer(-2), 1 + I, 1 - I, 2 + 2*I, 2 - 2*I, 1 + 5*I, -1 + 5*I, -3 + 8*I, -3 - 8*I,
         1 + 100*I, 7*I + half, 3 + 2*I*pi/3, -3 + 2*I*pi/3, 3 - 5*I*pi/3, 1 + I*sqrt(2), I*E + 1, 1 + 4*I,
         5*I, -5*I, 2*I, I*pi/7, -9*I*pi/7, 4 + 3*I, log(2) + 4*I, -log(2) + I, 1 + 2*I*pi/5, Float("1.5") + 2*I,
         Float("0.5") - 4*I, sqrt(2) - 3*I/2, x, p]
UNDONE = [raw(h, a) for h in DIRECT for a in INNER]
UNEVALUATED = [
    raw(sinh, S.Zero), raw(cosh, S.Zero), raw(tanh, I*pi/2), raw(coth, S.Zero), raw(csch, -x),
    raw(sech, -x), raw(sp.Mul, 2, x + 1), raw(sp.Mul, -1, x - y), raw(sp.Add, x, x), raw(sp.Add, 1, 2),
    raw(sp.Mul, I, pi), raw(sp.Add, x, raw(sp.Mul, I, pi)), raw(asinh, S.Zero), raw(acosh, -S.One),
    raw(asech, S(2)), raw(acsch, -x), raw(asech, x), raw(acoth, S.Zero), raw(sin, pi), raw(exp, S.Zero),
]


def arguments():
    return unique(NUMBERS + IPI + SYMBOLS + SUMS + PRODUCTS + FUNCTIONS + NESTED
                  + UNEVALUATED)


# the arguments of the unevaluated nodes the methods are tried on
NODES = [x, -x, p, r, t, q, e0, inf, 2*x, 4*x, 3*x, x + y, x + y + z, x + 1, 2*x + y, x - y, I*x, r + I*p,
         x + I*pi, x + I*pi/2, r + I*pi/3, I*pi, I*pi/2, S.Zero, S.One, half, Integer(-2), 2*I, 1 + I, 2 - 3*I,
         oo, zoo, S.NaN, Float("1.5") + I*Float("0.5"), sqrt(2), 2*x*y, f(x), log(x), asinh(x), acosh(2*x),
         tanh(x), acsch(x), 2*(x + y), n*I*pi, raw(sp.Add, x, 2*x), raw(sp.Mul, 2, x + y),
         Rational(3, 2)*x, Float("2.0")*x]


def method_vectors(vs):
    for i, a in enumerate(NODES):
        for cls in CLASSES:
            e = raw(cls, a)
            for name in sorted(dir(cls)):
                # (_eval_rewrite_as_tractable repeats exp's or log's)
                if name.startswith("_eval_rewrite_as_") and (i < 8 or name[17:] != "tractable"):
                    vs.add("rewrite", e, target=name[len("_eval_rewrite_as_"):])
            vs.add("conjugate", e)
            vs.add("as_real_imag", e)
            vs.add("expand", e, how="expand_trig")
            vs.add("expand", e, how="expand_complex")
            vs.add("fdiff", e, 1)
            if i % 3 == 1:
                vs.add("transpose", e)
                vs.add("adjoint", e)
                vs.add("as_real_imag", e, deep=False)
                vs.add("expand", e, how="expand")
                vs.add("expand", e, how="expand", trig=True)
                vs.add("expand", e, how="expand", complex=True)
                vs.add("expand", e, how="expand_trig", deep=False)
                vs.add("expand", e, how="expand", trig=True, complex=True)
            if i < 4:
                vs.add("fdiff", e, 2)
                if hasattr(e, "inverse"):
                    vs.add("inverse", e)
                for k in (S(2), S.NegativeOne, half, n):
                    vs.add("pow", e, k)


def evalf_vectors(vs):
    points = [half, -half, S.One, -S.One, Integer(2), Integer(-3), Rational(1, 3), sqrt(2), I, 2*I, I/3, 1 + I,
              half - 2*I, -2 + I*pi, pi, E, I*pi/7, 1/pi, log(2), Rational(1, 10**10), Integer(40), I*pi/2,
              x, S.Zero, oo, Float("0.3", 30), sqrt(3) - 1 - I/5]
    for cls, a in itertools.product(CLASSES, points):
        for digits in (15, 40):
            vs.add("evalf", raw(cls, a), n=digits)
        vs.add("evalf", raw(cls, a) + sqrt(2)*x, n=20)
    for cls, v in itertools.product(CLASSES, ("0.3", "-0.3", "2.5", "-7.25", "1e-30", "60.0")):
        vs.add("call", Float(v), cls=cls.__name__)
        vs.add("call", Float(v, 40), cls=cls.__name__)
        vs.add("call", Float(v) + 2*I, cls=cls.__name__)
        vs.add("call", Float(v)*I, cls=cls.__name__)


def subs_vectors(vs):
    values = [S.Zero, S.One, -S.One, I*pi, I*pi/2, -y, y + I*pi, I*y, oo, zoo, asinh(y), acoth(y), p,
              Float("0.5"), S(2), 2/sqrt(3)]
    for cls in CLASSES:
        for e in (cls(x), cls(2*x) + x, cls(x + y)*cls(x), 1/cls(x), cls(cls(x)), cls(x)**2):
            for v in values:
                vs.add("subs", e, x, v)
        vs.add("subs", cls(x), cls(x), y)
        vs.add("subs", cls(x)**2 + 1, cls(x), y)
        vs.add("subs", cls(x)**2 + 1, cls(x)**2, y)
        vs.add("subs", x*cls(y), y, x)


def taylor_vectors(vs):
    for cls in CLASSES:
        for a in (x, 2*x, Integer(3), I*p, x + y):
            for k in range(-1, 9):
                vs.add("taylor_term", a, cls=cls.__name__, n=k)
        previous = []
        for k in range(9):
            vs.add("taylor_term", x, *previous, cls=cls.__name__, n=k)
            previous.append(cls.taylor_term(k, x, *previous))


def call_vectors(vs):
    args = arguments()
    for cls, a in itertools.product(CLASSES, args):
        vs.add("call", a, cls=cls.__name__)
    for cls, a in itertools.product(CLASSES, args[::9]):
        vs.add("call", a, cls=cls.__name__, evaluate=False)
    for cls, a in itertools.product((acosh, asech, acsch), table_keys()):
        vs.add("call", a, cls=cls.__name__)
    for cls, a in itertools.product(INVERSE, UNDONE[::2]):
        vs.add("call", a, cls=cls.__name__)
    # inverse(f(z)) with z's imaginary part in every quarter of the circle
    for f_, inv in zip(DIRECT, (asinh, acosh, atanh, acoth, acsch, asech)):
        for re_, im_ in itertools.product((S.Zero, S(2), -half, -sqrt(2)), range(-6, 7)):
            vs.add("call", raw(f_, re_ + im_*I), cls=inv.__name__)
            vs.add("call", raw(f_, re_ + im_*I*pi/4), cls=inv.__name__)


# those with handlers, and some that follow from them
FACTS = ["zero", "real", "extended_real", "finite", "positive", "negative", "nonnegative", "imaginary", "complex",
         "extended_positive", "infinite", "nonzero", "commutative"]


def fact_exprs():
    args = [x, p, q, r, t, e0, nz, inf, zero, S.Zero, S.One, -S.One, half, Integer(2), -oo, zoo, I, -I/2,
            I*pi, I*pi/2, 3*I*pi/2, 2*I*pi, I*pi/3, n*I*pi, 2*n*I*pi, r + I*pi, r + I*pi/2, r + 2*I*pi, r + I*p,
            1 + I, p + 1, 1 - p, r + I*n*pi, x + I*pi, r**2 + 1, 1/sqrt(2)]
    return unique(raw(cls, a) for cls in CLASSES for a in args)


def main():
    warnings.simplefilter("ignore")
    vs = Vectors()
    # (`sympy.core.assumptions` is a function: the module is shadowed)
    sys.modules["sympy.core.assumptions"].shuffle = facts_gen._visit_order
    base.test_vectors(vs, base.traced_calls(base.HEADS, base.TEST_FILES, base.SLOW))
    print(f"{len(vs.out)} vectors from SymPy's tests")
    for part in (call_vectors, method_vectors, evalf_vectors, subs_vectors, taylor_vectors):
        part(vs)
        print(f"{len(vs.out)} after {part.__name__}")

    base._assume_defined = FACTS
    base.fact_vectors(vs, fact_exprs())
    print(f"left out {vs.skipped} vectors rsympy or exprenc cannot encode")
    write("hyper", vs.out, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
