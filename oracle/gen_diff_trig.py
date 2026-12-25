"""Differential vectors for `sympy.functions.elementary.trigonometric`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_trig.py

Writes oracle/diff/core_trig.json, replayed by
crates/rsympy-core/tests/diff_trig.rs. It is built with the machinery of
oracle/gen_diff_elementary.py (see its docstring), over all of
trigonometric.py's classes. Sources:

- SymPy's own test_trigonometric.py, traced;
- every class at special angles, multiples of pi (known, symbolic, Float),
  shifts by them, imaginary and symbolic arguments with assumptions,
  infinities, the keys of the inverse functions' tables, and compositions of
  the functions with the inverse ones, both ways round;
- `_eval_conjugate`, `as_real_imag`, `fdiff`, `inverse`, `period`, `subs`,
  `evalf`, every `expand` hint and every `_eval_rewrite_as_*` method on
  unevaluated and evaluated applied expressions, and `Basic.rewrite`;
- the assumption facts of applied expressions.

Results that hold a Bessel function or a Dummy are left out; those that
hold an AccumBounds or a Piecewise are kept for the areas that port them.
"""

import itertools
import random
import sys
import time
import warnings

import sympy as sp
from sympy import (E, Float, I, Integer, Mul, Rational, S, Symbol, acos, acot,
                   acsc, asec, asin, atan, atan2, cos, cosh, cot, csc, exp, log,
                   oo, pi, sec, sin, sinc, sinh, sqrt, symbols, tan, zoo)
from sympy.functions.elementary.trigonometric import InverseTrigonometricFunction

import gen_diff_arith_facts as facts_gen
import gen_diff_elementary as base
from exprenc import write

TRIG = [sin, cos, tan, cot, sec, csc]
DIRECT = TRIG + [sinc]
INVERSE = [asin, acos, atan, acot, asec, acsc]
ONE_ARG = DIRECT + INVERSE

base.HEADS.clear()
base.HEADS.update({c.__name__: c for c in ONE_ARG + [atan2]})
base.TEST_FILES[:] = ["elementary.tests.test_trigonometric"]
base.SLOW = ("series", "leading_term", "aseries", "integrals", "limits",
             "real_shifted_sinc", "issue_8653", "taylor", "sqrt_257",
             "tancot_rewrite_sqrt", "rewrite_slow", "atan2_expansion")
base.UNKNOWN -= {sp.AccumBounds, sp.Piecewise, sp.Heaviside}
base.EXPANDERS["expand_trig"] = sp.expand_trig

RULES = {"sin": sin, "cos": cos, "tan": tan, "cot": cot, "sec": sec, "csc": csc,
         "exp": exp, "sqrt": sqrt, "Pow": sp.Pow, "pow": pow, "log": log,
         "asin": asin, "acos": acos, "atan": atan, "acot": acot, "asec": asec,
         "acsc": acsc, "sincos": "sincos", "arg": sp.arg}


def basic_rewrite(e, rule, pattern=None, deep=True):
    """`e.rewrite([pattern,] rule, deep=deep)`."""
    args = (RULES[rule],) if pattern is None else (RULES[pattern], RULES[rule])
    return e.rewrite(*args, deep=deep)


base.OPS.update({
    "basic_rewrite": basic_rewrite,
    "period": lambda e, *symbol: e.period(*symbol),
    "evalf": lambda e, n: e.evalf(n),
})


class Vectors(base.Vectors):
    """Leaves out AttributeErrors that depend on the order `_ask` visits facts
    in: `sec(pi/2, evaluate=False)._eval_is_extended_real()` raises one, but
    is not always called."""

    def add(self, op, *args, **params):
        before = len(self.out)
        super().add(op, *args, **params)
        if len(self.out) > before and self.out[-1]["out"] == {"error": "AttributeError"}:
            vec = self.out[-1]
            for seed in range(4):
                again = base.Vectors()
                facts_gen._rng = random.Random(seed)
                again.add(op, *args, **params)
                facts_gen._rng = None
                if again.out != [vec]:
                    self.out.pop()
                    self.skipped += 1
                    return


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
zr = Symbol("zr", zero=True)
inf = Symbol("inf", infinite=True)
rat = Symbol("rat", rational=True)
alg = Symbol("alg", algebraic=True, nonzero=True)
A = Symbol("A", commutative=False)
half = Rational(1, 2)
raw = base.raw


def unique(exprs):
    seen = set()
    return [e for e in exprs if not (base.enc(e) in seen or seen.add(base.enc(e)))]


def angles():
    """Rational multiples of pi."""
    out = [pi * k for k in range(-3, 4)]
    for den in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12):
        out += [Rational(k, den) * pi for k in range(-den - 1, 2 * den + 2)]
    for den in (11, 13, 14, 15, 16, 20, 24, 30, 40, 60, 120, 240):
        out += [Rational(k, den) * pi for k in
                (1, 7, den // 2 - 1, den // 2 + 1, 2 * den - 7)]
    return unique(out)


NUMBERS = [
    S.Zero, S.One, S.NegativeOne, Integer(2), Integer(-3), half, -half, Rational(5, 3),
    Rational(-7, 3), Float("0.5"), Float("-1.25"), Float("3.0"), Float("0.0"), Float("0.1", 30),
    oo, -oo, zoo, S.NaN, I, -I, 2 * I, -3 * I / 2, I / 3, I * pi, I * pi / 2, -I * pi / 4, E, -E,
    1 + I, 1 - I, -2 + 3 * I, Float("0.5") * I, 1 + Float("0.5") * I, sqrt(2), -sqrt(3),
    sqrt(2) * I, sqrt(2) * pi, pi**2, 1 / pi, pi + 1, 1 - pi, pi / 2 + I, 2 * pi - 1,
    3 * pi / 4 + 2, log(2), exp(2), I * oo, -I * oo, sp.EulerGamma,
    Float("0.25") * pi, Float("1.5") * pi, Float("2.0") * pi, Float("0.3") * pi, Float("5.5") * pi,
    Float("-1.0") * pi, Float("0.125") * pi, Float("7.0") * pi,
]
SYMBOLS = [x, p, q, r, t, n, m, o, e0, c, nn, nz, zr, inf, rat, alg, A]
COMPOSITES = [
    -x, 2 * x, -3 * p, x * y, x - y, y - x, x + 1, 1 - x, -x - y, r + 1, x / 2, x**2, -x**2, 1 / x,
    -1 / x, sqrt(x), sqrt(1 - x**2), I * x, -I * x, I * r, I * t, 2 * I * p, x + I * y, r + I * p,
    r + 2 * I, (1 + I) * x, I * (x + y), log(x), I * log(x), exp(x), exp(I * x),
    n * pi, 2 * n * pi, 3 * n * pi, m * pi, o * pi, m * pi / 2, o * pi / 2, n * pi / 2, n * pi / 3,
    3 * n * pi / 2, x * pi, r * pi, 2 * x * pi, x * y * pi, -n * pi, (n + half) * pi,
    pi * n + pi / 2, pi * (2 * n + 1), pi * (2 * n + 1) / 2, pi * n * Rational(7, 3),
    Float("2.0") * n * pi, Float("0.5") * x * pi, Float("1.5") * n * pi, 5 * m * pi / 2,
    n**2 * pi, I * n * pi, x + pi, x - pi, x + 2 * pi, x + pi / 2, x - pi / 2, x + 3 * pi / 2,
    pi / 2 - x, pi - x, x + pi / 3, x - 5 * pi / 4, x + 7 * pi / 6, x + n * pi, x + 2 * n * pi,
    x + o * pi, x + m * pi, x + n * pi / 2, x + o * pi / 2, x + pi * y, x + pi * y + pi / 2,
    x + y + pi, r + pi / 2, I * x + pi, I * x + pi / 2, x + Float("0.5") * pi, 2 * x + 5 * pi / 2,
    x + pi * r, zr + pi, x * oo, p * oo, x + zoo, e0 + pi, A + pi, A * pi, sp.Function("f")(x),
    sp.Function("g", real=True)(x), sp.Abs(x), sp.re(x), sp.conjugate(x), sp.AccumBounds(0, 1),
]


def table_keys():
    """The keys of the inverse functions' tables, negated and disguised."""
    cls = InverseTrigonometricFunction
    keys = [*cls._asin_table(), *cls._atan_table(), *cls._acsc_table()]
    out = []
    for k in keys:
        out += [k, -k, 1 / k, I * k]
    return unique(out + [Float("2.0"), Float("0.5"), sqrt(2) + 2, sqrt(5) / 5, sqrt(6) - 1])


def compositions():
    inner = [x, 2 * x, -x, 1 / x, r, p, sqrt(x), x + y, half, Rational(1, 3), Integer(3), 2 * I + 1,
             Float("0.3")]
    for f, g in itertools.product(DIRECT + [sinh, cosh], INVERSE):
        for a in inner if f in DIRECT else ():
            yield f, raw(g, a)
    for f, (a, b) in itertools.product(DIRECT, [(y, x), (r, p), (Integer(2), x), (x, S.One)]):
        yield f, raw(atan2, a, b)
        yield f, -raw(atan2, a, b)
    values = [S.One, Integer(2), Integer(3), Integer(4), Integer(5), Integer(6), Integer(7),
              Integer(11), Integer(100), Integer(-2), Rational(1, 3), Rational(-9, 4), sqrt(2),
              E, 3 * pi / 7, 9 * pi / 7, pi / 5, pi / 2, 5 * pi / 11, 12 * pi / 11, 20 * pi / 11, pi + 1,
              Float("1.5"), Float("4.0"), x, r, 1 + I, 2 * x, p]
    for g, f in itertools.product(INVERSE, TRIG):
        for a in values:
            yield g, raw(f, a)
            yield g, -raw(f, a)
        yield g, 2 * raw(f, S.One)


def call_vectors(vs):
    for f, a in itertools.product(DIRECT, angles() + NUMBERS + SYMBOLS + COMPOSITES):
        vs.add("call", a, cls=f.__name__)
    for f, a in itertools.product(INVERSE, NUMBERS + SYMBOLS + COMPOSITES[::2] + table_keys()):
        vs.add("call", a, cls=f.__name__)
    for f, a in itertools.product(INVERSE, angles()[::9]):
        vs.add("call", a, cls=f.__name__)
    for f, a in compositions():
        vs.add("call", a, cls=f.__name__)
    for f, a in itertools.product(ONE_ARG, (NUMBERS + SYMBOLS + COMPOSITES)[::17]):
        vs.add("call", a, cls=f.__name__, evaluate=False)
    parts = [S.Zero, S.One, S.NegativeOne, sqrt(3), -sqrt(3), I, -2 * I, oo, -oo, x, r, p, q, nn, -nn, t,
             1 + I, sqrt(2) - 1, pi, Float("1.5"), nz, zr, S.NaN, zoo, e0, x + y, -p]
    for a, b in itertools.product(parts, parts):
        vs.add("call", a, b, cls="atan2")


def applied():
    """Applied expressions to run the methods on."""
    args = [x, p, r, t, n, -x, 2 * x, 3 * x, x + y, x - y, 2 * I, half, Integer(2), sqrt(2), I * pi,
            r + I * p, x + I * y, 1 + 2 * I, pi, pi / 2, pi / 3, pi / 7, n * pi, x + pi / 2, I * x, x**2, S.Zero,
            log(x), log(2), exp(x), Float("0.5"), A, 4 * x + 3 * y, x * y, sin(x), acos(x)]
    out = [raw(f, a) for f in ONE_ARG for a in args]
    out += [raw(atan2, a, b) for a, b in [(y, x), (r, p), (x, r), (S.One, Integer(2)), (I, S.One),
                                          (x + I, y), (Integer(-1), -p), (t, x), (S.Zero, x)]]
    return out


def expand_vectors(vs):
    trig_args = [2 * x, 3 * x, 4 * x, 5 * x, 7 * x, 10 * x, 65 * x, -2 * x, -3 * x, -x, x / 2, 2 * x / 3, x + y,
                 x - y, x + y + z, 2 * x + y, 3 * x - 2 * y, x + 1, 2 * (x + y), x + pi / 7, 2 * x + pi / 3,
                 x * y, 2 * x * y, 2 * I * x, x + 2 * y + 3 * z + 1, Integer(2), 3 * r, 2 * log(x),
                 Float("2.0") * x, pi / 9, n * pi, 4 * r + 1, x + I * y, 2 * sin(x), 2 * asin(x), 3 * acos(x),
                 2 * atan(x), 2 * acot(x), asin(x) + acos(y), atan(x) + atan(y)]
    for f, a in itertools.product(TRIG, trig_args):
        if a == 65 * x and f not in (sin, cos):
            continue
        for e in (f(a), raw(f, a)):
            vs.add("expand", e, how="expand_trig")
    for e in [sin(2 * x) * cos(x + y), sin(2 * x) / cos(2 * x), exp(sin(x + y)), tan(2 * x) + cot(x + y),
              sec(2 * x)**2, sin(sin(2 * x) + y), log(cos(2 * x)), sin(2 * x + 2 * y)**2]:
        for how in ("expand_trig", "expand"):
            vs.add("expand", e, how=how)
        vs.add("expand", e, how="expand", trig=True)
        vs.add("expand", e, how="expand_trig", deep=False)
        vs.add("expand", e, how="expand", complex=True)


def method_vectors(vs):
    exprs = applied()
    evaluated = [e for e in unique(e.func(*e.args) for e in exprs) if not e.is_Atom]
    pool = unique(exprs + evaluated)
    for i, e in enumerate(pool):
        vs.add("conjugate", e)
        vs.add("as_real_imag", e)
        for j, op in enumerate(("transpose", "adjoint", "as_base_exp", "as_numer_denom", "count_ops")):
            if (i + j) % 5 == 0:
                vs.add(op, e)
        if i % 3 == 0:
            vs.add("as_real_imag", e, deep=False)
        for how in ("expand_complex", "expand_trig"):
            vs.add("expand", e, how=how)
        vs.add("evalf", e, 15)
        if i % 4 == 0:
            vs.add("evalf", e, 30)
            vs.add("evalf", e, 2)
    for i, e in enumerate(exprs):
        for k in (1, 2, 3) if i % 6 == 0 else (1,):
            vs.add("fdiff", e, k)
        if hasattr(e, "inverse"):
            vs.add("inverse", e)
        if i % 3 == 0:
            for k in (S.NegativeOne, Integer(2), half):
                vs.add("pow", e, k)
    for f in TRIG:
        for a in [x, 2 * x, -3 * x, x / 2, x * y, x + y, 2 * x + 1, 2 * x + 2 * y + 1, x**2, x**2 + x, Integer(2), pi * x,
                  I * x, n * x + r, 2 * (x + y), asin(x)]:
            for e in (f(a), raw(f, a)):
                for symbol in (x, y, None):
                    if not isinstance(e, tuple(TRIG)):
                        continue
                    if symbol is not None:
                        vs.add("period", e, symbol)
                    elif len(e.free_symbols) < 2:
                        vs.add("period", e)
    subs_pairs = [(x, y), (x, S.Zero), (x, pi), (x, pi / 2), (x, 2 * pi / 3), (x, n * pi), (x, I), (x, oo),
                  (x, S.One), (x, -y), (x, y + pi), (y, x), (y, -x), (x**2, y), (2 * x, y), (x, asin(y)), (x, atan(y)),
                  (sin(x), y), (tan(x), y), (cot(x), y), (x, zoo), (r, pi), (x, Float("0.5"))]
    for f in ONE_ARG:
        for a in (x, 2 * x, x + y, x**2, r, x / 2 + y, pi * x):
            for old, new in subs_pairs:
                vs.add("subs", f(a), old, new)
    for old, new in subs_pairs:
        for e in (atan2(y, x), sin(x) * cot(x) + y, cot(cot(x)), 1 / tan(x)):
            vs.add("subs", e, old, new)


def rewrite_vectors(vs):
    args = [x, p, r, -x, x + y, 2 * I, half, Integer(2), log(x), pi / 7, sin(x), sinh(x), acos(x), x + pi / 2, I * x,
            r + I * p, 1 / x, sqrt(x)]
    exprs = [raw(f, a) for f in ONE_ARG for a in args]
    exprs += [raw(atan2, a, b) for a, b in [(y, x), (r, p), (x + I, y), (I, S.One)]]
    for e in exprs:
        for name in sorted(dir(type(e))):
            if name.startswith("_eval_rewrite_as_"):
                vs.add("rewrite", e, target=name[len("_eval_rewrite_as_"):])
    dens = (3, 5, 7, 9, 10, 11, 12, 15, 17, 21, 24, 34, 35, 45, 51)
    for den in dens:
        for num in (1, 2, den - 1, den + 1, 2 * den - 1) if den < 30 else (1,):
            a = pi * Rational(num, den)
            vs.add("rewrite", raw(cos, a), target="sqrt")
            for f in TRIG if num == 1 and den < 30 else (sin,):
                vs.add("basic_rewrite", raw(f, a), rule="sqrt")
                vs.add("basic_rewrite", f(a), rule="pow")
    for e in [sin(x), cos(x) * tan(x), sec(x)**2 + 1, csc(x + sin(y)), cot(cos(x)), asin(x) + acos(x), atan(sin(x)),
              sin(x)**2 + cos(x)**2, exp(I * x), acot(x) / 2, asec(x) * acsc(y), sinc(x) * x, sin(2 * x) / cos(y),
              exp(sin(x)), sin(log(x)), tan(pi / 5) * x, cot(x) * cot(y), x, S.One, atan2(y, x), sec(csc(x))]:
        for rule in RULES:
            vs.add("basic_rewrite", e, rule=rule)
        for pattern, rule in [("sin", "cos"), ("cos", "sin"), ("tan", "sincos"), ("sin", "exp"), ("asin", "log")]:
            vs.add("basic_rewrite", e, rule=rule, pattern=pattern)
        vs.add("basic_rewrite", e, rule="exp", deep=False)
        vs.add("basic_rewrite", e, rule="tan", deep=False)


def fact_exprs():
    args = [x, p, q, r, t, e0, c, nz, rat, alg, half, S.Zero, I, r + I * p]
    out = [raw(f, a) for i, f in enumerate(ONE_ARG) for a in args[i % 2::2] + [r, half]]
    out += [raw(f, a) for f in DIRECT
            for a in (pi, pi / 2, pi / 7, n * pi, o * pi / 2, r * pi, x + pi, rat * pi, inf, zr + pi / 2)]
    out += [raw(f, a) for f in INVERSE for a in (S.One, zr, p + 1, 1 - p, -p - 1, sin(r))]
    out += [raw(atan2, a, b) for a in (p, r, x, e0) for b in (q, r, S.One)]
    return unique(out)


def main():
    warnings.simplefilter("ignore")
    sys.modules["sympy.core.assumptions"].shuffle = facts_gen._visit_order
    vs = Vectors()
    # (oracle/gen_diff_elementary.py traces these classes' calls)
    for cls in (sin, cos, atan, atan2):
        del base.HEADS[cls.__name__]
    base.test_vectors(vs, base.traced_calls(base.HEADS, base.TEST_FILES, base.SLOW))
    base.HEADS.update({c.__name__: c for c in (sin, cos, atan, atan2)})
    print(f"{len(vs.out)} vectors from SymPy's tests")
    for part in (call_vectors, expand_vectors, method_vectors, rewrite_vectors):
        before, start = len(vs.out), time.process_time()
        part(vs)
        print(f"{len(vs.out) - before} from {part.__name__} "
              f"({time.process_time() - start:.0f} s)")

    base.fact_vectors(vs, fact_exprs())
    print(f"left out {vs.skipped} vectors rsympy or exprenc cannot encode")
    write("trig", vs.out, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
