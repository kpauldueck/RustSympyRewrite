"""Vectors for the code printers (`sympy.ccode`, `pycode`, `fcode`, ...).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_diff_codeprinters.py [all DIR]

Writes oracle/diff/core_codeprinters.json. The op of a vector is a function
of `sympy.printing` or the class of a printer; its arguments are the
expression, the settings and `assign_to`. What a printer returns for
`human=False` has its sets sorted by `str`.

With `all DIR`, writes every vector for the nested expressions of
gen_diff_printing.py into DIR, for a stress run (RSYMPY_DIFF_DIR).
"""

import importlib
import pathlib
import sys

import sympy as sp
from sympy import (Derivative, Eq, Float, Function, Integral, Lambda, Mul,
                   Piecewise, Pow, Rational, S, Sum, Symbol, exp, oo, pi, sin,
                   sqrt, symbols)

import exprenc
import gen_diff_pretty as gdpr
import gen_diff_printing as gdp
from exprenc import enc, vector, write
from gen_diff_printing import raw

VECTORS = []
SEEN = set()

FUNCTIONS = {
    "ccode": "sympy.printing.codeprinter", "cxxcode": "sympy.printing.codeprinter",
    "pycode": "sympy.printing.pycode", "fcode": "sympy.printing.codeprinter",
    "julia_code": "sympy.printing.julia", "octave_code": "sympy.printing.octave",
    "mathematica_code": "sympy.printing.mathematica",
    "maple_code": "sympy.printing.maple", "jscode": "sympy.printing.jscode",
    "rust_code": "sympy.printing.codeprinter", "rcode": "sympy.printing.rcode",
    "glsl_code": "sympy.printing.glsl",
    "lambdarepr": "sympy.printing.lambdarepr",
    "tensorflow_code": "sympy.printing.tensorflow",
}
CLASSES = {
    "CmathPrinter": "pycode", "MpmathPrinter": "pycode", "SymPyPrinter": "pycode",
    "NumPyPrinter": "numpy", "SciPyPrinter": "numpy", "CuPyPrinter": "numpy",
    "JaxPrinter": "numpy", "NumExprPrinter": "lambdarepr",
    "IntervalPrinter": "lambdarepr", "TorchPrinter": "pytorch",
}
# (The array printers turn what they assign into array expressions.)
NO_ASSIGN = {"pycode", "mathematica_code", "lambdarepr", "tensorflow_code",
             "NumExprPrinter", "NumPyPrinter", "SciPyPrinter", "CuPyPrinter",
             "JaxPrinter", "TorchPrinter"}
# The settings each printer is run with, but for the default ones.
COMMON = [{"strict": False}, {"human": False}, {"allow_unknown_functions": True},
          {"order": "none", "strict": False}, {"full_prec": True}, {"nope": 1},
          {"user_functions": {"f": "ff", "sin": "my_sin"}}]
SETTINGS = {
    "ccode": [{"standard": "c89"}, {"standard": "C11"}, {"standard": "c89", "strict": False},
              {"math_macros": {}}, {"inline": True}, {"inline": True, "math_macros": {}},
              {"precision": 5, "math_macros": {}}, {"error_on_reserved": True},
              {"reserved_word_suffix": "_x"}, {"dereference": [Symbol("x")]},
              {"standard": "c42"}, {"user_functions": {"Pow": "mypow"}},
              {"human": False, "math_macros": {}, "allow_unknown_functions": True}],
    "cxxcode": [{"standard": "c++98"}, {"standard": "C++17"}, {"standard": "c++17", "strict": False}],
    "pycode": [{"fully_qualified_modules": False}, {"inline": False}, {"standard": "python2"},
               {"standard": None}, {"error_on_reserved": True}],
    "fcode": [{"source_format": "free"}, {"standard": 95}, {"standard": 95, "source_format": "free"},
              {"standard": 42}, {"name_mangling": False}, {"precision": 5}],
    "julia_code": [{"inline": False}, {"precision": 5, "inline": False}],
    "octave_code": [{"inline": False}, {"precision": 5, "inline": False}],
    "mathematica_code": [{"user_functions": {"f": "FF"}}],
    "maple_code": [{"inline": False}, {"allow_unknown_functions": False}],
    "jscode": [{"precision": 5}],
    "rust_code": [{"inline": True}, {"dereference": [Symbol("x")]}, {"error_on_reserved": True}],
    "rcode": [{"dereference": [Symbol("x")]}, {"user_functions": {"Pow": "mypow"}}],
    "glsl_code": [{"use_operators": False}, {"use_operators": False, "strict": False},
                  {"glsl_types": False}, {"use_operators": False, "zero": 1}],
    "lambdarepr": [{"fully_qualified_modules": False}],
    "tensorflow_code": [{"tensorflow_version": "0.9"}, {"tensorflow_version": "1.13"}],
    "MpmathPrinter": [{"fully_qualified_modules": False}],
    "SciPyPrinter": [{"fully_qualified_modules": False}],
    "NumPyPrinter": [{"fully_qualified_modules": False}],
    "TorchPrinter": [{"fully_qualified_modules": False}],
}


def function(name):
    if name in CLASSES:
        cls = getattr(importlib.import_module("sympy.printing." + CLASSES[name]), name)
        return lambda e, *to, **settings: cls(settings).doprint(e, *to)
    return getattr(importlib.import_module(FUNCTIONS[name]), name)


def prints(name, e, settings=None, assign_to=None):
    settings = settings or {}

    def call(e, settings, to):
        r = function(name)(e, *([to] if to is not None else []),
                           **{k: v.copy() if isinstance(v, dict) else v
                              for k, v in settings.items()})
        if isinstance(r, tuple):
            symbols, unsupported, text = r
            r = (sorted(symbols, key=str), sorted(unsupported, key=str), text)
        return r

    try:
        vec = vector(name, [e, settings, assign_to], call)
    except AssertionError:
        return  # not representable
    key = repr(vec)
    if key not in SEEN:
        SEEN.add(key)
        VECTORS.append(vec)


x, y, z = symbols("x y z")
r, s = symbols("r s", real=True)
n, m = symbols("n m", integer=True)
p, q = symbols("p q", integer=True, positive=True)
f = Function("f")
half = Rational(1, 2)
A = Symbol("A", commutative=False)
a = sp.IndexedBase("a")
b = sp.IndexedBase("b", shape=(3, n))
i, j = sp.Idx("i", 4), sp.Idx("j", n)

CODE = [
    x**3, x**y, 1/x, x**-1.0, x**0.5, sqrt(x), x**-half, x**-0.5, sqrt(n), sqrt(S(8)/3), x**Rational(1, 3),
    x**Rational(2, 7), x**-3, 2**x, 2**n, exp(x), exp(1), exp(-x**2), pi, 2*pi, pi/2, pi/4, 1/pi, 2/pi, pi**2,
    sp.log(2), sp.log(10), 1/sp.log(2), sqrt(2), 1/sqrt(2), 2/sqrt(pi), S.Catalan, S.EulerGamma*x,
    S.GoldenRatio, S.TribonacciConstant, S.Catalan + S.EulerGamma + pi + S.Exp1, oo, -oo, S.NaN, sp.zoo, sp.I,
    3*sp.I, sp.I/2, 1 + 2*sp.I, x + sp.I, x*sp.I, S(3), S(-3), Rational(3, 7), Rational(-18, 7), x*Rational(3, 7),
    x/3, -x/3, 2*x/3, x + Rational(3, 7), Float("2.5"), Float("1e-10"), Float("1.23e20"), Float(3), 2.5*x,
    Float("0.1", 30), Float("2.123456789012345678901", 25),
    x/(y*z), x*y/z, -x*y, -(x + y), -x*(y + z)/z, 1/(x*y), x/(y/z), -1/x, 1/(-x), (x + y)/(x - y), 1/(x + y)**2,
    (x*y)**2, raw(Pow, x*y, -1), raw(Mul, x, raw(Pow, y*z, -1)), raw(Mul, 2, raw(Pow, x*y, -1), z), raw(Mul, -1, -1, x),
    raw(Mul, -2, x), raw(Mul, x, half), raw(Mul, 3, half, x), x*A, A*x**2*A, 2*A/x,
    sp.Abs(x), sp.Abs(n), sp.Abs(r), sp.sign(x), sp.sign(n), sp.sign(r), sp.floor(x), sp.ceiling(x), sp.floor(x)*x,
    sp.frac(x), sp.Mod(x, y), sp.Mod(n, m), sp.Mod(p, q), sp.Mod(p + 1, q), sp.Mod(n, 3) + 1, 2*sp.Mod(x, 3),
    sp.Max(x, y), sp.Max(x, y, z), sp.Min(x, y, z, r), sp.Max(x, 1), sp.Min(n, m), sp.Max(sin(x), y)**2,
    sp.atan2(y, x), sp.sinh(x), sp.asinh(x), sp.cot(x), sp.sec(x), sp.csc(x), sp.acot(x), sp.asec(x), sp.acsc(x),
    sp.coth(x), sp.sech(x), sp.csch(x), sp.acoth(x), sp.asech(x), sp.acsch(x), sp.sinc(x), sp.sinc(x + y),
    sp.gamma(x), sp.loggamma(x), sp.lowergamma(x, y), sp.uppergamma(x, y), sp.digamma(x), sp.polygamma(1, x),
    sp.polygamma(0, x), sp.polygamma(n, x), sp.zeta(x), sp.zeta(x, y), sp.factorial(n), sp.factorial2(n), sp.subfactorial(n),
    sp.binomial(n, m), sp.binomial(x, 3), sp.RisingFactorial(x, n), sp.FallingFactorial(x, n), sp.fibonacci(n), sp.lucas(n),
    sp.catalan(n), sp.harmonic(n), sp.harmonic(n, 2), sp.bernoulli(n), sp.euler(n), sp.bell(n), sp.LambertW(x), sp.LambertW(x, y),
    sp.chebyshevt(n, x), sp.chebyshevu(n, x), sp.re(x), sp.im(x), sp.arg(x), sp.conjugate(x), sp.re(x + y)*2,
    sp.DiracDelta(x), sp.DiracDelta(x, 1), sp.Heaviside(x), sp.Heaviside(x, 1), sp.KroneckerDelta(x, y), sp.LeviCivita(n, m, 1),
    sp.log(x), sp.log(x)/sp.log(2), sp.log(1 + x), exp(x) - 1, sin(pi*x), 1/sin(x), sin(x)**2, sin(sp.cos(x)), sin(x)/x,
    f(x), f(x, y), f(x + y)*2, f(2*f(x)), sin(f(x)), Function("g")(), Function("re")(x), Function("lambda")(x),
    Piecewise((x, x < 1), (x**2, True)), Piecewise((x, x < 1), (x**2, x > 2)), Piecewise((x, x < 1)),
    Piecewise((x, x < 1), (x**2, x < 2), (x**3, True)), Piecewise((x, x < 1), (sin(x), x <= 2), (0, True))*2,
    1/Piecewise((x, x < 1), (x**2, True)), Piecewise((x, (x > 0) & (y > 0)), (y, True)),
    Piecewise((0, x < -1), (x**2, x <= 1), (-x + 2, x > 1), (1, True)), sin(Piecewise((x, x < 1), (1, True))),
    Piecewise((x, sp.ITE(x > 0, y > 1, z > 2)), (1, True)), sp.ITE(x > 0, y > 1, z > 2), sp.ITE(x > 0, y, z),
    Piecewise((Piecewise((x, y > 0), (z, True)), x > 0), (1, True)), Piecewise((r, r > 0), (n, True)),
    x < y, x <= y, x > 1, x >= y + 1, Eq(x, y), sp.Ne(x, y), n < r, r >= n + 1, n < m, Eq(x, 1.5),
    x & y, x | y, ~x, x & ~y, (x | y) & z, ~(x & y), x ^ y, x ^ y ^ z, sp.Implies(x, y), sp.Equivalent(x, y),
    sp.Nand(x, y), sp.Nor(x, y), raw(sp.Not, raw(sp.Xor, x, y)), sp.logic.boolalg.Xnor(x, y), (x > 0) & (y < 1), S.true, S.false,
    Integral(x, x), Integral(x, (x, 0, 1)), Integral(x*y, (x, 0, 1), (y, 2, 3)), Integral(sin(x), (x, -oo, oo)),
    Integral(x, x, y), Sum(n, (n, 1, 5)), Sum(x**n, (n, 0, p), (p, 1, 4)), sp.Product(n, (n, 1, 5)), sp.Limit(x, x, 0),
    Derivative(f(x), x), Derivative(f(x, y), x, y), Derivative(f(x), (x, 2)), Derivative(sin(x), x), Derivative(sp.zeta(x), x),
    Derivative(sp.zeta(x), (x, 2)), Derivative(sp.zeta(x), (x, n)), Derivative(f(2*x), x), Derivative(f(x), (x, n)),
    sp.O(x), sp.Interval(0, 1), sp.FiniteSet(x, 1), S.Reals, sp.Union(sp.Interval(0, 1), sp.FiniteSet(3)), sp.Range(3), S.EmptySet,
    sp.AccumBounds(0, 1), Lambda(x, x + 1), Lambda(x, x**2)(y), Lambda((x, y), x*y), sp.Tuple(x, 1), sp.Tuple(x), sp.Tuple(),
    sp.Tuple(x, sin(y), sp.Tuple(1.5, 2)), sp.Tuple(1, 2, 3, 4, 5), sp.Dict({x: 1}), sp.Subs(f(x), x, 1), sp.Contains(x, S.Reals),
    a[i], a[x], a[i, j], a[1, 2], b[i, j], b[1, x], a[i]*2, a, i, i + 1, b[j, i]**2, a[sp.Idx("k")], a[sp.Idx("k", (2, 5))],
    Symbol("if"), Symbol("lambda")*2, Symbol("double") + Symbol("fn"), Symbol("x_{1}"), Symbol("X") + Symbol("x"),
    Symbol("x_1")*Symbol("X_1"), Symbol("abs") + Symbol("ABS") + Symbol("Abs"),
    sum((x**k*sin(k*y) for k in range(1, 12)), S.Zero), sin(x + y)**2*sp.cos(z)**3/(1 + sp.exp(x*y*z)) + sp.tan(x)*sum(symbols("alpha0:9")),
    x**2 + x + 1, x - y, x - 2*y, -x - 1, 3 - x, n*r, n + r, n*r/m, n + half, n*half, 2*r, r/n, n*Float(1.5) + m, n**r, r**n, n**half,
    (n + 1)*r, n*(r + 1), n*m*r, -n*r, n**2*r, n**-1, n**-2, r + 2, r*n + m*2, sin(n), sin(n + 1), sp.log(n) + r, sp.floor(r) + r,
    sp.floor(r)*2, sp.ceiling(r)/2, exp(n), sp.Max(n, r), sp.Abs(n) + r, x**(n + 1), (x + 1)**n, sqrt(x + 1)*2, (-x)**y, x**(-y), x**y**z, (x**y)**z,
    sp.gamma(x)**2, sp.atan2(1, 2)*x, sp.conjugate(x)*2, 2*sp.I*x, sin(sp.I), (1 + sp.I)*x, 5*sp.I + pi, S(1)/2 + sp.I/3, sp.I**x,
]
ASSIGNED = [
    x**2, pi*x, S.Catalan*x, sin(x), f(x), Piecewise((x, x < 1), (x**2, True)), Piecewise((x, x < 1), (y, x > 2)), x < y, S(1),
    Piecewise((Piecewise((x, y > 0), (z, True)), x > 0), (1, True)), a[i], b[i, j], x*Piecewise((x, x < 1), (1, True)),
    sum((x**k*sin(k*y) for k in range(1, 12)), S.Zero), Float("1.5") + x, Integral(x, x), Rational(1, 3)*n, x & y, sp.Max(x, y, z),
    a[i]*b[i, j], b[i, j]*a[j], a[i] + a[j], a[i]*a[i], b[i, j]*b[j, sp.Idx("k", 5)], a[i] + b[i, j]*a[j], a[i] + 1, sin(a[i]), a[i]**2, b[i, j]*(a[j] + 1),
    b[i, j]*a[j]*x, Piecewise((a[i], x < 1), (0, True)), 2*a[i], a[j]*b[i, j] + a[j], sp.Tuple(x, y), S.EulerGamma + S.Catalan*pi,
]
TARGETS = ["s", x, a[i], a[j], "float s", b[i, j], x + 1, ["s", "t"]]


def names():
    return list(FUNCTIONS) + list(CLASSES)


def nested():
    """The expressions of gen_diff_printing.py's nesting()."""
    out = []
    gdp.report = out.append
    gdp.nesting()
    return out


def main():
    nesting = nested()
    everything = sys.argv[1:2] == ["all"]
    if everything:
        exprenc.DIFF = pathlib.Path(sys.argv[2])
        only = sys.argv[3:]
        for name in only or names():
            for e in nesting + gdpr.TALL:
                prints(name, e, {"strict": False})
    else:
        for c, name in enumerate(names()):
            for k, e in enumerate(CODE):
                prints(name, e)
                if (k + c) % 6 == 0:
                    prints(name, e, {"strict": False})
            for k, e in enumerate(nesting):
                if k % 97 == c:
                    prints(name, e, {"strict": False})
            for k, st in enumerate(COMMON + SETTINGS.get(name, [])):
                for h, e in enumerate(CODE):
                    try:
                        enc(e)
                        old = function(name)(e)
                    except Exception:  # noqa: BLE001
                        old = None
                    try:
                        new = function(name)(e, **{k: v.copy() if isinstance(v, dict) else v
                                                   for k, v in st.items()})
                    except Exception:  # noqa: BLE001
                        new = None
                    if new != old and (h + c) % 11 == 0 or (h + k + c) % 90 == 0:
                        prints(name, e, st)
            if name not in NO_ASSIGN:
                for k, e in enumerate(ASSIGNED):
                    for h, to in enumerate(TARGETS):
                        if h == (2 if a[i] in e.free_symbols else 0) or (h + k + c) % 7 == 0:
                            prints(name, e, {}, to)
                            if (h + k + c) % 3 == 0:
                                prints(name, e, {"contract": False}, to)
                for k, e in enumerate(ASSIGNED[:12]):
                    for st in SETTINGS.get(name, [])[:4]:
                        prints(name, e, st, "s")
                for v, to in ((sp.Tuple(x, S.Catalan), ["s", y]), (sp.Tuple(x), ["s", y]),
                              ([x, sin(y)], ["s", y]), ([1, 2], ["s", "t"]), ([x], y)):
                    prints(name, v, {}, to)
        # what the stress run found
        for e in (raw(Eq, x, raw(Eq, x, 1)), raw(sp.Ne, sp.true, x),
                  raw(sp.Lt, Symbol("n", integer=True), raw(sp.Gt, x, y)),
                  raw(sp.Heaviside, sp.Tuple(), x), raw(sp.Heaviside, sp.Tuple(x), S.Zero)):
            for name in ("rust_code", "ccode"):
                prints(name, e, {"strict": False})
    write("codeprinters", VECTORS, __doc__.splitlines()[0])


if __name__ == "__main__":
    main()
