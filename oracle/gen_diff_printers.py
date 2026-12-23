"""Vectors for MathML, `python()`, `dotprint`, `tree`, `smtlib_code` and
`torch_code`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_diff_printers.py [all DIR]

Writes oracle/diff/core_printers.json. The op of a vector is the name of the
function; its arguments are the object and the keyword arguments. `mathml2`
is Content and Presentation MathML in one vector.

With `all DIR`, writes every vector for the nested expressions of
gen_diff_printing.py into DIR, for a stress run (RSYMPY_DIFF_DIR).
"""

import importlib
import pathlib
import sys

import sympy as sp
from sympy import Eq, Float, Function, Rational, S, Symbol, pi, symbols

import exprenc
import gen_diff_codeprinters as gdc
import gen_diff_pretty as gdpr
import gen_diff_printing as gdp
from exprenc import vector, write
from gen_diff_printing import raw

FUNCTIONS = {
    "mathml": "sympy.printing.mathml", "python": "sympy.printing.python",
    "dotprint": "sympy.printing.dot", "dotnode": "sympy.printing.dot",
    "dotedges": "sympy.printing.dot", "purestr": "sympy.printing.dot",
    "tree": "sympy.printing.tree", "smtlib_code": "sympy.printing.smtlib",
    "torch_code": "sympy.printing.pytorch",
}
VECTORS = []
SEEN = set()


def function(name):
    return getattr(importlib.import_module(FUNCTIONS[name]), name)


def push(op, args, f):
    try:
        vec = vector(op, args, f)
    except AssertionError:
        return  # not representable
    key = repr(vec)
    if key not in SEEN:
        SEEN.add(key)
        VECTORS.append(vec)


def prints(name, o, **kwargs):
    push(name, [o, kwargs], lambda o, kwargs: function(name)(o, **kwargs))


def both(o):
    """Content and Presentation MathML; `!TypeError` is an exception."""
    def run(o):
        out = []
        for printer in ("content", "presentation"):
            try:
                out.append(function("mathml")(o, printer=printer))
            except Exception as exc:  # noqa: BLE001
                out.append(f"!{type(exc).__name__}")
        return tuple(out)

    push("mathml2", [o], run)


x, y, z = symbols("x y z")
r = Symbol("r", real=True)
n, m = symbols("n m", integer=True)
f = Function("f")
half = Rational(1, 2)

MATHML = [
    x + x*y - z, -x - y, x - y - z, x - y + z, -x, raw(sp.Add, x, x), raw(sp.Add, x, -x, y),
    raw(sp.Mul, -1, raw(sp.Mul, -1, x)), Float("1.0")*x, raw(sp.Mul, S.One, x, y), x**half, x**-half, x**Rational(1, 3),
    x**Rational(-1, 3), x**Rational(2, 3), x**Rational(-2, 3), x**-1, x**-2, x**-n, (x + y)**-2, (x*y)**Rational(3, 2), x**-1.0,
    Rational(1, 2), Rational(-1, 2), 1/x, x/2, x/y/z, -x/y, 2/x, S(5), S(-5), Float("1e-20"), Float("-2.5e30"), Float("0.1", 30),
    sp.Limit(x, x, 0), sp.Sum(x, (x, 1, n)), sp.Sum(x + 1, (x, 1, n), (n, 1, 3)), sp.Product(x, (x, 1, 2)),
    sp.Integral(x, x), sp.Integral(x, x, y), sp.Integral(x, x, y, z), sp.Integral(x + 1, x, y, z, n), sp.Integral(x, (x, y)),
    sp.Integral(x, (x, 0, 1), y), sp.Integral(x*y, (x, 0, 1), (y, 0, x)), sp.Derivative(x**2, x), sp.Derivative(f(x, y), x, (y, 2)),
    sp.Derivative(f(x), (x, n)), sp.Derivative(f(x), (x, 3)), sp.binomial(n, m), sp.factorial(n + 1), sp.factorial2(n), sp.conjugate(x),
    sp.Max(x, y), sp.Min(x, y, z), sp.exp(x), sp.re(x), sp.im(x), sp.Abs(x + y), sp.log(x), sp.sin(x)**2, sp.gamma(x), sp.zeta(x), sp.zeta(x, y),
    sp.LambertW(x), sp.LambertW(x, y), sp.lowergamma(x, y), sp.uppergamma(x, y), sp.Heaviside(x), sp.DiracDelta(x), sp.KroneckerDelta(x, y),
    sp.bernoulli(n), sp.bernoulli(n, x), sp.bell(n), sp.catalan(n), sp.euler(n), sp.euler(n, x), sp.fibonacci(n), sp.fibonacci(n, x), sp.lucas(n),
    sp.tribonacci(n), sp.tribonacci(n, x), sp.chebyshevt(n, x), sp.chebyshevu(n, x), sp.totient(n), sp.reduced_totient(n), sp.primenu(n), sp.primeomega(n),
    sp.floor(x), sp.ceiling(x), sp.Lambda(x, x + 1), sp.Lambda((x, y), x*y), sp.Lambda((), 1), sp.Tuple(x), sp.Tuple(x, y), sp.Tuple(),
    sp.IndexedBase("a"), sp.IndexedBase("a")[n], sp.IndexedBase("a")[n, m], sp.Idx("i", 3), sp.Interval(0, 1), sp.Interval.open(x, y),
    sp.Interval.Lopen(0, 1), sp.AccumBounds(0, 1), sp.FiniteSet(y, 1, x), S.EmptySet, S.UniversalSet, S.Integers, S.Reals, S.Naturals, S.Naturals0,
    S.Complexes, S.Rationals, sp.Union(sp.Interval(0, 1), sp.FiniteSet(3)), raw(sp.Intersection, sp.Interval(0, x), raw(sp.Union, S.Integers, sp.FiniteSet(y))),
    raw(sp.Complement, S.Reals, sp.FiniteSet(x)), raw(sp.SymmetricDifference, S.Reals, sp.FiniteSet(x)), sp.ProductSet(S.Reals, S.Integers),
    raw(sp.Contains, x, S.Integers), sp.Range(3), sp.Range(10), sp.Range(0, sp.oo), sp.Range(-sp.oo, 0), sp.Range(sp.oo, 0, -1), sp.Range(-sp.oo, sp.oo), sp.Range(sp.oo, -sp.oo, -1),
    sp.Range(0), sp.Range(n), x & y, x | y, ~x, x ^ y, (x > 0) & y, ~(x & y), ~x & y, sp.Implies(x, y), sp.Equivalent(x, y), sp.ITE(x > 0, y, z), S.true, S.false,
    x < y, x <= y, x > y, x >= y, Eq(x, y), sp.Ne(x, y), sp.Piecewise((x, x < 1), (y, True)), sp.Piecewise((x, x < 1), (y, x > 2)),
    pi, S.Exp1, S.EulerGamma, S.GoldenRatio, S.TribonacciConstant, S.Catalan, sp.I, sp.oo, -sp.oo, sp.zoo, S.NaN, sp.Dict({x: 1}), Function("sin")(x), Function("log")(x),
    Function("Symbol")(x), Function("FooBar")(x), Function("alpha")(x, y), sp.Dummy("d", dummy_index=77), sp.Subs(f(x), x, 1), sp.O(x), sp.asin(x), sp.acoth(x), sp.sech(x),
]
MATHML_SETTINGS = [
    {"order": "old"}, {"order": "none"}, {"order": "lex"}, {"order": "grevlex"}, {"fold_short_frac": True}, {"fold_frac_powers": True}, {"ln_notation": True},
    {"root_notation": False}, {"mul_symbol": "times"}, {"mul_symbol": "dot"}, {"mul_symbol": "ldot"}, {"mul_symbol": "None"}, {"mul_symbol": "@"}, {"mul_symbol": 3},
    {"mul_symbol_mathml_numbers": "x"}, {"disable_split_super_sub": True}, {"mat_delim": "("}, {"nope": 1},
]
NAMES = ["x_1", "x^2", "alpha_beta", "x__a_b", "x_1_2__3__4", "omega", "Gamma__1", "a<b", "x_{1}", "", "\u03b1", "lambda", "hbar", "xhat", "x_12"]

PYTHON = [
    Symbol("lambda")*5, 5*Symbol("lambda") + 7*Symbol("lambda_"), 5*Symbol("for") + Function("for_")(8), Function("for")(8)*5, Symbol("a_{b}")*Symbol("b"),
    Symbol("{if}") + 1, Function("for")(Symbol("for")), Function("for")(Function("while")(x))*Symbol("x_{1}"), Symbol("a_{1}")**2 + Symbol("a_1"),
    Function("gamma")(x), Function("FooBar")(x), Function("core")(x), sp.Dummy("d", dummy_index=5) + x, Symbol("n", integer=True), Symbol("lambda", real=True) + 1,
    Function("lambda")(1.5) + Rational(1, 2), sp.exp(1), Rational(1, 2)*Float("2.5")*sp.sin(x), sp.Integral(x, (x, half, 10)), sp.Derivative(f(x), x),
    Symbol("a b"), Symbol("{}"), Symbol("{1}") + x,
]
SMT = [
    x + 1, x*y/3, x**2 + x**half, 2*pi, sp.exp(1), sp.exp(x), Eq(x, y), Eq(x, 3), Eq(r, x), Eq(n, x) & (x > 2), Eq(x, True, evaluate=False), Eq(x, y + n), (x > 0) & (y < 1), x & y, ~x, x | (y & z), x ^ y, x >> y,
    sp.ITE(x, y, z), sp.ITE(x > 0, y, z), sp.Piecewise((x, x > 0), (y, True)), sp.Piecewise((x, x > 0), (y, x < 0)), Eq(sp.Piecewise((x + 1, x > 0), (x, True)), 3), sp.Ne(x, y), x <= y, x >= y, x > y,
    sp.Interval(0, 1), sp.Interval(-sp.oo, sp.oo), sp.Interval(0, sp.oo), sp.Interval(0, 1.5), f(x), sp.gamma(x), sp.Max(x, y), sp.Min(x, 2), sp.Abs(x), sp.atan2(x, y), sp.asin(x) + sp.log(y), sp.sinh(x),
    S.true, S.false, Float("1.5"), Float("1e30"), Float("-2e-20"), S.Half, S(3), S(-3), sp.oo, S.NaN, sp.I, S.GoldenRatio, Symbol("x_1"), Symbol("1x"), Symbol("x y"), Symbol("a-b") + 1, n + r, n > r,
    x, r, n, Symbol("p", positive=True), S.EmptySet, sp.Tuple(x, y), sp.Integral(x, x), sp.Sum(x, (x, 1, 3)), sp.cot(x), Eq(x, sp.sin(r)), Eq(2, x), n & y, sp.Mod(x, y),
    [x > 1, y < 2], [x & y, Eq(z, 3)], [x, x > 1], [n, x], [x + 1, 3], [], [1.5, 2], [Eq(x, y), Eq(y, 3)], 1, 2.5, 1e-10, True, "x", None,
]


def main():
    nesting = gdc.nested()
    if sys.argv[1:2] == ["all"]:
        exprenc.DIFF = pathlib.Path(sys.argv[2])
        for e in nesting + gdpr.TALL + MATHML + gdc.CODE:
            both(e)
            for name in ("python", "smtlib_code", "purestr"):
                prints(name, e)
            prints("dotprint", e)
            prints("tree", e, assumptions=False)
    else:
        small = [e for i, e in enumerate(nesting) if i % 12 == 0]
        for e in MATHML + gdpr.TALL + gdc.CODE + gdp.SUMS + gdp.EXTRA + gdp.WITH_SETTINGS + small:
            both(e)
        for name in NAMES:
            both(Symbol(name)**2 + 1)
            both(Function(name)(x))
        for i, st in enumerate(MATHML_SETTINGS):
            for j, e in enumerate(MATHML + gdp.SUMS + [Symbol(s) for s in NAMES]):
                for printer in ("content", "presentation"):
                    try:
                        new = function("mathml")(e, printer=printer, **st)
                        changed = new != function("mathml")(e, printer=printer)
                    except Exception:  # noqa: BLE001
                        changed = False
                    if changed or (i + j) % 60 == 0:
                        prints("mathml", e, printer=printer, **st)
        for o in [1, -3, True, None, 1.5, "x", [x, 1], (x, 1), (), [], {x: 1}, x]:
            for printer in ("content", "presentation", "latex"):
                prints("mathml", o, printer=printer)
        for i, e in enumerate(PYTHON + gdc.CODE + gdpr.TALL + nesting[::60]):
            prints("python", e)
            if i % 8 == 0:
                prints("python", e, order="none")
        for o in [1, [x, 1], (x,), "x", None, 1.5, {x: y}]:
            prints("python", o)
        prints("python", x, nope=1)
        for i, e in enumerate(gdc.CODE + MATHML[::3] + nesting[::150]):
            prints("dotprint", e, **[{}, {"repeat": False}, {"maxdepth": 1}, {"maxdepth": 2, "repeat": False}, {"rankdir": "LR", "depth": 3}][i % 5])
            prints("tree", e, assumptions=False)
            if i % 9 == 0:
                for name in ("dotnode", "dotedges"):
                    prints(name, e)
                    prints(name, e, repeat=False)
                    prints(name, e, pos=(1, 2))
                prints("purestr", e)
                prints("purestr", e, with_args=True)
        for i, e in enumerate(SMT + gdc.CODE + nesting[::50]):
            prints("smtlib_code", e)
            if i % 7 == 0:
                prints("smtlib_code", e, auto_assert=False)
                prints("smtlib_code", e, auto_declare=False)
                prints("smtlib_code", e, precision=30)
        prints("smtlib_code", x > 1, prefix_expressions=["(set-logic QF_NRA)", y + 1], suffix_expressions=["(check-sat)"])
        for i, e in enumerate(gdc.CODE):
            if i % 5 == 0:
                prints("torch_code", e)
        prints("torch_code", sp.Derivative(x**2, x), requires_grad=True)
        prints("torch_code", Float("1.5")*x, dtype="torch.float32")
        prints("torch_code", x, strict=False)
    write("printers", VECTORS, __doc__.splitlines()[0])


if __name__ == "__main__":
    main()
