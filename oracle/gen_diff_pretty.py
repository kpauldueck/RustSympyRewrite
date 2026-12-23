"""Differential vectors for rsympy-core's pretty printer.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_pretty.py

Writes oracle/diff/core_pretty.json, replayed by
crates/rsympy-core/tests/diff_pretty.rs through the same route the evaluator
takes (`parsing::dispatch::call`). Covers `sympy.pretty`:

- every call SymPy's own test_pretty.py makes on what rsympy models;
- the nesting matrix of gen_diff_printing.py, thinned out, in ASCII and in
  Unicode;
- every setting over a list of expressions the settings matter for;
- Python containers, numbers, classes, and names with modifiers.

`python oracle/gen_diff_pretty.py all DIR` writes the whole matrix to
DIR/core_pretty.json, for a throwaway run with RSYMPY_DIFF_DIR.
"""

import importlib
import pathlib
import sys

import sympy as sp
from sympy import (Derivative, Eq, Float, Function, Integral, Lambda, Limit,
                   Mul, O, Piecewise, Product, Rational, S, Subs, Sum, Symbol,
                   Tuple, exp, oo, pi, sin, sqrt, symbols)
from sympy.core.function import FunctionClass, UndefinedFunction
from sympy.core.sorting import default_sort_key
from sympy.printing.pretty import pretty
from sympy.printing.pretty.pretty_symbology import pretty_use_unicode

import exprenc
import gen_diff_printing as gdp
from exprenc import enc, vector, write
from gen_diff_printing import modelled, pin_dummies, raw

VECTORS = []
SEEN = set()


def push(vec):
    key = repr(vec)
    if key not in SEEN:
        SEEN.add(key)
        VECTORS.append(vec)


def prints(o, settings=None):
    settings = settings or {}

    def call(o, settings):
        return pretty(o, **settings)

    if isinstance(o, (set, frozenset)):
        push(vector("pretty", [tuple(sorted(o, key=default_sort_key)), settings],
                    lambda o, s: pretty(set(o), **s), kind="set"))
    elif isinstance(o, FunctionClass):
        kind = "undef" if isinstance(o, UndefinedFunction) else "class"
        name = o.__name__ if kind == "undef" else f"{o.__module__}.{o.__name__}"
        push(vector("pretty", [name, settings],
                    lambda _, s: pretty(o, **s), kind=kind))
    else:
        push(vector("pretty", [o, settings], call))


def report(e):
    """ASCII and Unicode in one vector; `!TypeError` is an exception."""
    def run(e):
        out = []
        for unicode in (False, True):
            try:
                out.append(pretty(e, use_unicode=unicode))
            except Exception as exc:  # noqa: BLE001
                out.append(f"!{type(exc).__name__}")
        return tuple(out)

    push(vector("report", [e], run))


def harvest():
    mod = importlib.import_module("sympy.printing.pretty.tests.test_pretty")
    calls = []

    def recorder(*args, **kwargs):
        calls.append((args, kwargs))
        return pretty(*args, **kwargs)

    mod.xpretty = recorder
    for name in sorted(dir(mod)):
        if name.startswith("test_"):
            try:
                getattr(mod, name)()
            except Exception:  # noqa: BLE001, S110: expected failures
                pass
    for args, kwargs in calls:
        try:
            if len(args) == 1 and modelled(args) and modelled(kwargs):
                o = args[0]
                prints(pin_dummies(o) if isinstance(o, sp.Basic) else o, kwargs)
        except (AssertionError, AttributeError, NameError, SyntaxError,
                TypeError):
            print("skipped", sys.exc_info()[1], file=sys.stderr)
    VECTORS.sort(key=repr)


x, y, z = symbols("x y z")
n = Symbol("n", integer=True)
k = Symbol("k", integer=True, positive=True)
f, g = Function("f"), Function("g")
half = Rational(1, 2)

SETTINGS = [
    {"use_unicode": False}, {"use_unicode": True},
    {"use_unicode": True, "use_unicode_sqrt_char": False},
    {"use_unicode": True, "root_notation": False}, {"root_notation": False},
    {"use_unicode": True, "imaginary_unit": "j"}, {"imaginary_unit": "j"},
    {"imaginary_unit": "k"}, {"imaginary_unit": 1},
    {"full_prec": True}, {"full_prec": False},
    {"num_columns": 10}, {"num_columns": 10, "use_unicode": True},
    {"num_columns": 7}, {"num_columns": 0}, {"num_columns": -3},
    {"num_columns": 10, "wrap_line": False}, {"wrap_line": True},
    {"perm_cyclic": False}, {"mat_symbol_style": "bold"}, {"nope": 1},
]
TALL = [
    x/y, x**2/y, 1/(1 + x**2), x**(1/y), x**(1/x**2), (x/y)**(1/n), sqrt(x),
    sqrt(x/y), sqrt(1 + x**2), sqrt(2), sqrt(10), x**Rational(1, 3),
    x**Rational(1, 15), (1 + x/y)**Rational(1, 100), 2**(1/x), pi**(1/k),
    Rational(12, 345), Rational(-12, 345), Rational(-1, 2) + x/y,
    Rational(-12, 13) + x, Rational(1, 2) + x, Rational(12, 13) + x/y - 1,
    -x/y - Rational(3, 4), S(-12), Float("-1.5") + x, Float("1.50"), Float(2)*x,
    f(x)**2, f(x/y)**2, f(x)**(x/y), sin(x)**-2, exp(x/y)**2, exp(-x)*y,
    f(x**2, y/x)*g(1 + x), f(x)**f(x), f(x)**2**x, -f(x) - 1, x - f(x)/y,
    -(x + 1)*y, x*(-y - 1), raw(Mul, -1, x, -1), raw(Mul, -1, 2, x),
    raw(Mul, x, -1), raw(Mul, 2, half), raw(Mul, 1, x), raw(Mul, -1, -1),
    raw(Mul, -1, x/y), raw(Mul, 3, -2, x), Piecewise((x/y, x < 1), (y, True)),
    x + Piecewise((x, x < 1), (y**2/x, x > 2)), Piecewise((x, x < 1))**2,
    2*Piecewise((x, x < 1), (1, True)), Integral(x, x), Integral(x/y, x, (y, 0, 1)),
    Integral(x**2 + 1, (x, x**2)), Integral(f(x), (Symbol("xx"), 0, oo)),
    Integral(x, (x, Rational(10, 23), 12345), (y, 1, 2), z), Integral(1, x),
    Integral(x, x)**2, Integral(x/(1 + x/y), (x, 0, x/y)), x*Integral(x, x)*y,
    Sum(x, (x, 0, 1)), Sum(1/k**2, (k, 1, oo)), Sum(x**k + 1, (k, x, y/2), (n, 0, k)),
    Sum(x/y/(1 + 1/k), (k, 1, n))**2, 2*Sum(f(k), (k, -oo, oo)) - 1,
    Sum((x/y)/(x/y + 1/(1 + y/x)), (k, 1, n)),
    Product(x, (x, 0, 1)), Product(1/k**2, (k, 1, oo)),
    Product(x**k + 1, (k, x, y/2), (n, 0, k)), Product(x/y/(1 + 1/k), (k, 1, n))**2,
    Derivative(f(x), x), Derivative(f(x, y), x, (y, 2)), Derivative(f(x), (x, n)),
    Derivative(f(x), (x, n), (x, n + 1)), Derivative(x/y, x)*2, Derivative(f(x), x)**2,
    Derivative(f(x)**2/x, (x, 3)) + 1, -Derivative(f(x), x), Derivative(Derivative(f(x), x), y),
    Limit(x, x, 0), Limit(x + 1/x, x, oo), Limit(f(x)/x, x, 1/y, "-"), Limit(x, x, 0, "+-"),
    2*Limit(x*y, x, 0), Limit(sin(x), x, 0)**2, O(x), O(x**2/y, (x, oo)), O(x, (x, 0), (y, 0)),
    O(x*y, (x, oo), (y, oo)) + x, O(x)**2,
    Subs(f(x), x, 1), Subs(f(x)/x, x, y/2), Subs(f(x, y), (x, y), (1, 1/z))*2,
    Subs(Derivative(f(x), x), x, 0), Lambda(x, x/y), Lambda((x, y), x), Lambda(x, x)(y) + 1,
    raw(sp.binomial, n, k), raw(sp.binomial, x/y, x + 1)**2, 2*raw(sp.binomial, n, 1/k),
    sp.factorial(n)**2, raw(sp.factorial, -1), raw(sp.factorial, x + 1), raw(sp.factorial2, x/y),
    raw(sp.subfactorial, n), raw(sp.subfactorial, n + 1), raw(sp.conjugate, x + 1), raw(sp.conjugate, x)**2,
    sp.Abs(x/y)**2, raw(sp.floor, x/y), raw(sp.ceiling, x + 1)**2, raw(sp.Mod, x + 1, y),
    2*raw(sp.Mod, x, 7), raw(sp.Mod, x, 7)**2, raw(sp.Mod, x*y, 7) + 1,
    raw(sp.KroneckerDelta, x, y), raw(sp.KroneckerDelta, x/y, y)**2, raw(sp.DiracDelta, x),
    raw(sp.DiracDelta, x, 1), raw(sp.DiracDelta, x/y, n), raw(sp.Heaviside, x, half),
    raw(sp.Heaviside, x, 1), sp.gamma(x)**2, raw(sp.lowergamma, x, y), raw(sp.uppergamma, x, y/x),
    sp.zeta(x), sp.bernoulli(n), sp.bernoulli(n, x), sp.fibonacci(n)**2, sp.fibonacci(n, x)**2,
    sp.lucas(n), sp.tribonacci(n), sp.tribonacci(n, x), sp.euler(n), sp.euler(n, x/y), sp.catalan(n),
    sp.bell(n), sp.bell(n, x), raw(sp.bell, n, k, Tuple(x, y)), raw(sp.primenu, n), raw(sp.primeomega, n + 1),
    raw(sp.LambertW, x), raw(sp.atan2, y, x)**2, sp.exp_polar(x),
    Eq(x, y/x), Eq(x, y) & (x > 1/y), sp.Not(x), sp.Not(sp.And(x, y)), sp.Or(x, y) & z, x ^ y,
    raw(sp.Not, raw(sp.Implies, x, y)), raw(sp.Not, raw(sp.Equivalent, x, y)), raw(sp.Implies, x, y & z),
    raw(sp.Nand, x, y), raw(sp.Nor, y, x), raw(sp.ITE, x > 0, y > 1, z > 2),
    Tuple(x/y, 1), Tuple(x/y), sp.Interval(0, x/y), sp.Interval.open(0, 1), sp.Interval(x, y),
    raw(sp.Interval, x, x, S.false, S.false), sp.FiniteSet(1, x/y), sp.Range(0, 5), sp.Range(0, 4),
    sp.Range(10, 0, -3), sp.Range(0, oo), sp.Range(oo, 0, -1), sp.Range(-oo, 3), sp.Range(-oo, oo),
    sp.Range(oo, -oo, -1), sp.Range(0, n), sp.Range(n, n + 2), raw(sp.Range, 0, k, 1),
    sp.Union(sp.Interval(0, 1), sp.FiniteSet(3)), S.Reals, S.Integers, S.Naturals0, S.Complexes,
    S.UniversalSet, S.EmptySet, S.Rationals, S.Naturals,
    raw(sp.Intersection, sp.Interval(0, x), raw(sp.Union, sp.FiniteSet(y), S.Reals)),
    raw(sp.Complement, S.Reals, raw(sp.Union, sp.FiniteSet(y), S.Naturals)),
    raw(sp.SymmetricDifference, S.Reals, sp.FiniteSet(x)),
    sp.ProductSet(S.Reals, S.Reals), sp.ProductSet(S.Reals, sp.Interval(0, 1/x)),
    sp.ProductSet(S.Reals, S.Reals)*sp.Union(sp.FiniteSet(1), sp.Interval(3, 4)),
    sp.ImageSet(Lambda(x, x**2), S.Naturals), sp.ImageSet(Lambda(x, 1/x**2), S.Naturals),
    sp.ImageSet(Lambda((x, y), x + y), S.Naturals, S.Reals),
    sp.ConditionSet(x, Eq(sin(x), 0), sp.Interval(0, 2*pi)), sp.ConditionSet(x, x > 1/y),
    sp.ConditionSet(x, sp.Contains(x, S.Reals, evaluate=False), S.Complexes),
    raw(sp.Contains, x, S.Integers), sp.AccumBounds(-1, 1), raw(sp.AccumBounds, x/y, 1),
    sp.Dict({x: 1/y, 2: x}), sp.oo, -oo, sp.zoo, S.NaN, sp.I, 2*sp.I, sp.E, sp.E**2, pi, S.EulerGamma,
    S.Catalan, S.GoldenRatio, S.TribonacciConstant, S.true, S.false, x**-oo,
    sp.IndexedBase("A")[sp.Idx("i"), 1], sp.Idx("i", 3), sp.IndexedBase("A"),
    (x + y)**20*(x/y - 1)*exp(x)/(z + 1), sum((x**i*y for i in range(12)), S.Zero),
    sp.Add(*[f(x**i)/i for i in range(1, 20)]), Mul(*[Symbol(f"alphahat_{i}") for i in range(20)]),
]
NAMES = [
    "beta1", "f_beta", "x_1__2", "x__i_n", "x_q", "x__q", "x_12", "x_beta", "x_1_2__3", "x_+", "x_abc",
    "alphahat", "xmathring", "xyzhat", "xyhat", "ab", "ABC", "xprimehat_1", "omicron", "varsigma",
    "lamda", "Lambda", "lambda", "xnorm", "xabsdot", "xavg", "xmag", "hat", "x_hat", "alpha_betahat",
    "alpha_qhat__zdot", "", "_", "^", "a\nb", "a\n", "x\u0302y", "\u03b11",
]


def cases(every):
    count = [0]

    def thinned(e):
        count[0] += 1
        if count[0] % every == 0:
            report(e)

    gdp.report = thinned
    gdp.nesting()
    for e in TALL + gdp.SUMS + gdp.WITH_SETTINGS + gdp.EXTRA:
        try:
            enc(e)
        except AssertionError:
            continue
        report(e)
    for i, s in enumerate(SETTINGS):
        for j, e in enumerate(TALL + gdp.WITH_SETTINGS):
            try:
                changed = pretty(e, **s) != pretty(e)
            except Exception:  # noqa: BLE001
                changed = False
            if (changed or (i + j) % 40 == 0) and i > 1:
                prints(e, s)
    for order in gdp.ORDERS:
        for e in gdp.SUMS:
            prints(e, {"order": order})
    for o in gdp.OBJECTS + [[x/y, 1], (x/y,), {x/y: 1, x: 1/y}, {x/y}]:
        prints(o)
        prints(o, {"use_unicode": True})
    for name in NAMES + gdp.NAMES:
        report(Symbol(name)**2 + 1)
        report(Function(name)(x)**2)


def main():
    # What `pretty_try_use_unicode` finds depends on the terminal.
    pretty_use_unicode(True)
    if sys.argv[1:2] == ["all"]:
        exprenc.DIFF = pathlib.Path(sys.argv[2])
        cases(1)
    else:
        harvest()
        cases(9)
    write("pretty", VECTORS, __doc__.splitlines()[0])


if __name__ == "__main__":
    main()
