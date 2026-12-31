"""Differential vectors for sympy.utilities.lambdify.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_lambdify.py

Writes oracle/diff/core_lambdify.json, replayed by
crates/rsympy-core/tests/diff_lambdify.rs. One op, `run`: the value of `f()`
(or the class of what it raises), for the `def f():` that the argument is the
body of, with the names of `from sympy import *`, `x`, `y`, `z` and EXTRA. An
mpmath number is written as `mpf (0, 1, 0, 1)`.
"""

import cmath
import inspect
import math

import mpmath
import sympy as sp
from sympy.codegen import cfunctions
from sympy.core.function import AppliedUndef
from sympy.printing.lambdarepr import LambdaPrinter, NumExprPrinter
from sympy.utilities.lambdify import (
    _EvaluatorPrinter, _TensorflowEvaluatorPrinter, implemented_function, lambdastr)

from exprenc import value, write
from gen_diff_evaluator import run

EXTRA = {
    "x": sp.Symbol("x"), "y": sp.Symbol("y"), "z": sp.Symbol("z"),
    "math": math, "cmath": cmath, "mpmath": mpmath, "inspect_getsource": inspect.getsource,
    "implemented_function": implemented_function, "lambdastr": lambdastr,
    "NumExprPrinter": NumExprPrinter, "LambdaPrinter": LambdaPrinter,
    "_EvaluatorPrinter": _EvaluatorPrinter, "_TensorflowEvaluatorPrinter": _TensorflowEvaluatorPrinter,
}

AT = """def at(f, *args):
    try:
        return f(*args)
    except Exception as e:
        return type(e).__name__
"""

# --- expressions in x (and y) ---------------------------------------------
ELEMENTARY = """
x + 1; 2*x - 3; x**2; x**3 - 2*x + 1; x**-1; 1/x**2; sqrt(x); 1/sqrt(x); x**Rational(1, 3); x**Rational(-2, 3)
x**Rational(5, 2); x**x; 2**x; x**0.5; x**1.5; pi*x; E**x; x/3; Rational(2, 3)*x; x*Rational(1, 7) + Rational(5, 11)
sin(x); cos(x); tan(x); cot(x); sec(x); csc(x); asin(x); acos(x); atan(x); acot(x); asec(x); acsc(x); sinc(x)
sinh(x); cosh(x); tanh(x); coth(x); sech(x); csch(x); asinh(x); acosh(x); atanh(x); acoth(x); asech(x); acsch(x)
exp(x); exp(-x**2); log(x); log(x, 2); log(x, 10); log(x + 1); exp(x) - 1; log(x)**2; exp(x)*sin(x); LambertW(x)
Abs(x); sign(x); floor(x); ceiling(x); frac(x); Max(x, 1); Min(x, 0, 2); Max(x, x**2, 3); Mod(x, 3); Mod(x, 2)
re(x); im(x); arg(x); conjugate(x); Heaviside(x); DiracDelta(x); Heaviside(x, 1)
gamma(x); loggamma(x); factorial(x); erf(x); erfc(x); beta(x, 2); erfi(x); erfinv(x); erf2(x, 1); gamma(x)/x
besselj(0, x); besselj(1, x); bessely(0, x); besseli(1, x); besselk(0, x); fresnels(x); fresnelc(x)
lowergamma(2, x); uppergamma(2, x); zeta(x); zeta(x, 2); dirichlet_eta(x); polygamma(0, x); digamma(x); polygamma(1, x)
Ei(x); Si(x); Ci(x); Shi(x); Chi(x); li(x); expint(2, x); elliptic_k(x); elliptic_e(x); elliptic_f(x, 2)
airyai(x); airybi(x); airyaiprime(x); hankel1(0, x); jn(1, x); yn(1, x)
legendre(3, x); chebyshevt(4, x); chebyshevu(2, x); hermite(3, x); laguerre(2, x); legendre(x, 2); chebyshevt(x, 3)
hyper([1, 2], [3], x); hyper([], [x], 1); meijerg([[1], []], [[1], [0]], x)
RisingFactorial(x, 3); FallingFactorial(x, 3); binomial(x, 2); binomial(5, x); harmonic(x); fibonacci(x); factorial2(x)
Piecewise((x, x < 1), (x**2, True)); Piecewise((1, x < 0), (2, x < 2)); Piecewise((x, Eq(x, 0)), (sin(x)/x, True))
Piecewise((x, (x > 0) & (x < 2)), (-x, True)); Piecewise((x, (x > 3) | (x < 1)), (0, True)); ITE(x < 1, x > 0, x > 3)
x < 1; x >= 2; Eq(x, 2); Ne(x, 2); (x > 0) & (x < 3); (x > 3) | (x < 0); ~(x > 1); Xor(x > 0, x > 2); true; false
pi; E; EulerGamma; Catalan; GoldenRatio; I; oo; -oo; nan; zoo; TribonacciConstant; S(0); S(1); S.Half; Float('0.1'); Float('0.1', 30)
I*x; x + I; (x + I)**2; exp(I*x); sqrt(-x); (-x)**Rational(1, 3); 1/(x + I); log(-x); sqrt(x)*I
Sum(x*z, (z, 1, 3)); Sum(z**2, (z, 0, 10)); Product(z + x, (z, 1, 3)); Integral(z*x, (z, 0, 1)); Integral(sin(z), (z, 0, x))
Sum(x**z*y, (z, 1, 2), (y, 0, 2)); Derivative(f(x), x); f(x); Subs(sin(z), z, x); Subs(Derivative(g(z), z), z, x)
cbrt(x); root(x, 4); Pow(x, 2, evaluate=False); Mul(2, 3, x, evaluate=False); Add(1, 2, x, evaluate=False); expm1(x); log1p(x); log2(x)
log10(x); exp2(x); hypot(x, 3); fma(x, 2, 3); Sqrt(x); Cbrt(x); atan2(x, 2); atan2(1, x)
""".replace("\n", "; ").strip("; ").split("; ")
CFUNCTIONS = "expm1 log1p log2 log10 exp2 hypot fma Sqrt Cbrt".split()

TWO = """
x + y; x*y; x - y; x/y; x**y; x*y + x/y; sqrt(x**2 + y**2); atan2(x, y); Max(x, y); Min(x, y, 1); Mod(x, y)
(x + y)**3; sin(x)*cos(y); exp(x*y); log(x*y); x < y; Eq(x, y); Piecewise((x, x < y), (y, True)); beta(x, y); besselj(x, y)
x**2*y**3 - 3*x*y + Rational(1, 3); (x - y)/(x + y); 1/(x*y); x*(y + 1); -x - y; -(x + y); -x**2; (-x)**2; (-x)**y; x**(y + 1)
x/(2*y); 2*x/(3*y); x/y**2; (x/y)**2; sqrt(x/y); -x/y; x*-y; KroneckerDelta(x, y); x*exp(-y)/sqrt(2*pi); 1.5*x + 2.25*y; hypot(x, y)
""".replace("\n", "; ").strip("; ").split("; ")

MODULES = ["None", "'math'", "'mpmath'", "'sympy'", "'cmath'", "['math', 'cmath']", "['cmath', 'sympy']"]
POINTS = ["0.5", "2", "-1.3"]
MP_POINTS = ["mpmath.mpf(1)/3", "3", "-1.75"]


def expressions():
    yield from (("x", e, m) for m in MODULES for e in ELEMENTARY)
    yield from (("x, y", e, m) for m in MODULES[:4] for e in TWO)


def body(args, e, modules):
    points = MP_POINTS if modules == "'mpmath'" else POINTS
    if args == "x":
        calls = [f"at(fn, {p})" for p in points]
    else:
        calls = [f"at(fn, {p}, {q})" for p, q in zip(points, points[1:] + ["0.75"])]
    return (f"fn = lambdify([{args}], {e}, modules={modules})\n"
            f"return (inspect_getsource(fn), {', '.join(calls)})")


# --- arguments, docstrings, options ----------------------------------------
FORMS = """
lambdify(x, x + 1)
lambdify((x, y), x + y)
lambdify([x, y], [x, y, x*y])
lambdify([x, y], (x, y))
lambdify([x], (x,))
lambdify([], 1)
lambdify([], [])
lambdify([], ())
lambdify([x], [[x], (x, [x + 1])])
lambdify(x, [Eq(x, 1), True, 2, None])
lambdify(x, {'a': x})
lambdify([[x, y], z], x + y*z)
lambdify([x, [y, [z]]], x*y*z)
lambdify([(x, y), (z,)], (x + z, y))
lambdify('x', x + 1)
lambdify('x', 'x + 1')
lambdify(['x', 'y'], 'x**2 + y')
lambdify('xy', x + y)
lambdify(x, 'sin(x)', 'math')
lambdify([x, y], x + y, dummify=True)
lambdify([x, [y, z]], x + y*z, dummify=True)
lambdify([Symbol('lambda')], Symbol('lambda')**2)
lambdify([Symbol('x y')], Symbol('x y') + 1)
lambdify([Symbol('{a}')], sin(Symbol('{a}')))
lambdify([Symbol('x_1'), Symbol("x'")], Symbol('x_1') + Symbol("x'"))
lambdify([Dummy('x')], 3)
lambdify([x, Dummy('q')], x)
lambdify(f(x), f(x)**2)
lambdify([x, f(x), f(x).diff(x)], x + f(x)*f(x).diff(x))
lambdify([f(x), g(y)], [f(x) + 1, f(x)/g(y)])
lambdify([Indexed('A', 1)], Indexed('A', 1) + 2)
lambdify([x], x + z)
lambdify([x], x*z, 'math')
lambdify([x], f(x), {'f': lambda v: v + 7})
lambdify([x], f(x) + sin(x), [{'f': lambda v: v + 7, 'sin': lambda v: 100}, 'math'])
lambdify([x], f(x) + sin(x), ['math', {'f': lambda v: v + 7, 'sin': lambda v: 100}])
lambdify([x], sin(x), [{'sin': 'nothing'}])
lambdify([x], sin(x) + cos(x), {'sin': math.sin})
lambdify([x], exp(x), {})
lambdify([x], sin(x), math)
lambdify([x], sin(x), mpmath)
lambdify([x], sin(x), [math, 'sympy'])
lambdify([x], sin(x), 'numpy')
lambdify([x], sin(x), ['math', 'scipy'])
lambdify([x], sin(x), 'numexpr')
lambdify([x], sin(x), ['numexpr', 'math'])
lambdify([x], sin(x), 'tensorflow')
lambdify([x], sin(x), 'torch')
lambdify([x], sin(x), 'jax')
lambdify([x], sin(x), 'nosuchmodule')
lambdify([x], sin(x), 5)
lambdify([x], implemented_function('f', lambda v: v*2)(x))
lambdify([x], implemented_function('f', lambda v: v*2)(x) + 1, use_imps=False)
lambdify([x], implemented_function(Function('f', real=True), lambda v: v*2)(x), 'sympy')
lambdify([x], implemented_function('f', Lambda(y, y**2 + 1))(x) + 1)
lambdify([x], implemented_function('sin', lambda v: v*2)(x) + sin(x))
lambdify([x], implemented_function('f', sin)(x), 'math')
lambdify([x], sin(x + y*z)**2 + cos(x + y*z), cse=True)
lambdify([x, y], [sqrt(x + y) + 1, sqrt(x + y)*2, sin(x + y)], cse=True)
lambdify([x, [y, z]], (x + y)**2 + sqrt(x + y)*z, cse=True)
lambdify([x, y], sin(x + y) + cos(x + y), cse=True, dummify=True)
lambdify([x, y], x + y, cse=True)
lambdify([x, y], (x + y)**2 + exp(x + y), cse=lambda e: ([(z, x + y)], z**2 + exp(z)))
lambdify([x, y], (x + y)**2, cse=lambda e: ([(z, x + y), (z, None)], x))
lambdify([x], x**10 + expand((x + 1)**8))
lambdify([x], expand((x + y + 1)**12), docstring_limit=20)
lambdify([x], x + 1, docstring_limit=0)
lambdify([x], x + 1, docstring_limit=2)
lambdify([x], x + 1, docstring_limit=3)
lambdify([x], [x, [x + 1]], docstring_limit=5)
lambdify([x], x + 1, docstring_limit=None)
lambdify([Symbol('variable_%d' % i) for i in range(12)], Symbol('variable_3') + Symbol('variable_11'))
lambdify([x], Subs(f(z), z, x).diff(x), {'f': lambda v: v})
lambdify([x], Subs(z**2, z, x + 1) + Subs(z, z, 3))
lambdify([x], sin(x), printer=lambda e: 'q%s' % e)
lambdify([x], Matrix([[x, 1], [2, x]]), 'sympy')
lambdify([x], Matrix([[x, 1], [2, x]]))
lambdify([x], ImmutableMatrix([[x, 1], [2, x]]), 'sympy')
lambdify([MatrixSymbol('A', 2, 2)], MatrixSymbol('A', 2, 2)*2)
lambdify([x], Tuple(x, x + 1))
lambdify([x], Symbol('sin') + x)
lambdify([x], Dict({x: 1}))
lambdify([x], FiniteSet(x, 1))
lambdify([x], Interval(0, x))
lambdify([sin(x)], sin(x) + 1)
lambdify([x + 1], x + 1)
lambdify([x**2, y], x**2 + y, dummify=True)
lambdify({x, }, x + 1)
lambdify(5, x)
lambdify([x], Integral(sin(x*z), (z, 0, 1)), 'mpmath')
lambdify([x], Integral(x*z, z), 'mpmath')
lambdify([x], x + Rational(1, 3), 'mpmath')
lambdify([x], uppergamma(1, x) + lowergamma(1, x), 'mpmath')
lambdify([x], zeta(x).diff(x), 'mpmath')
""".strip().split("\n")
FORM_BODIES = [f"fn = {f}\nreturn (inspect_getsource(fn), fn.__doc__)" for f in FORMS]

OTHER = """
return lambdastr(x, x**2)
return lambdastr((x, y, z), [z, y, x])
return lambdastr((x, (y, z)), x + y)
return lambdastr([[x, y], [z]], x*y*z)
return lambdastr(x, None)
return lambdastr(f(x), f(x)**2)
return lambdastr([x, f(x)], x + f(x))
return lambdastr(x, x + 1, dummify=True)
return lambdastr([x, y], [x, (y,)], dummify=True)
return lambdastr('x', 'x + 1')
return lambdastr([], 1)
return lambdastr(x, x**2 + pi, printer=lambda e: 'printed')
return lambdastr((x, (y, f(z))), x + y*f(z))
return _EvaluatorPrinter().doprint('name', [x, y], x*y + 1)
return _EvaluatorPrinter(dummify=True).doprint('name', [x], x**2)
return _EvaluatorPrinter().doprint('name', x, sqrt(x))
return _TensorflowEvaluatorPrinter().doprint('name', [[x, y], z], x + y + z)
return _TensorflowEvaluatorPrinter().doprint('name', [[x, [y]], z], x + y + z)
return implemented_function('f', lambda v: v + 1)(x).name
return implemented_function('f', lambda v: v + 1)(3).evalf()
return implemented_function('f', lambda v: v + 1)(Rational(1, 3)).evalf(20)
return implemented_function('f', lambda v: 'x')(3).evalf()
return implemented_function('f', lambda v: v + 1)._imp_(5)
f = implemented_function('f', lambda v: v**2 + 1); return NumExprPrinter().doprint(f(x)*sin(y) + f(3))
f = implemented_function('f', Lambda(x, x/3)); return NumExprPrinter().doprint(2*f(x + y))
f = implemented_function('f', lambda v: 7); return NumExprPrinter().doprint(2*f(x + y))
f = implemented_function('f', Lambda(x, x/3)); return LambdaPrinter().doprint(2*f(x + y))
return [rust_code(2*implemented_function('f', Lambda(x, x + 1))(x + y)), ccode(2*implemented_function('f', Lambda(x, x + 1))(x + y))]
return [at(ccode, implemented_function('f', lambda v: v + 1)(x)), at(rust_code, implemented_function('f', lambda v: v + 1)(x))]
return [hasattr(Function('f'), '_imp_'), hasattr(implemented_function('f', lambda v: v), '_imp_'), getattr(Function('f'), '_imp_', 3)]
return [abs(3 + 4j), abs(0.1 - 0.7j), at(abs, 1.7e308 + 1.7e308j), at(lambdify(x, abs(x)), 1 + 1j)]
return implemented_function('f', lambda v: v) == implemented_function('f', lambda v: v)
return implemented_function(5, lambda v: v)
return implemented_function(implemented_function('f', sin), cos)
f1 = implemented_function('f', lambda v: v); f2 = implemented_function('f', lambda v: v + 1); return lambdify(x, f1(x) + f2(x))
fn = lambdify([[x, y], z], x + y*z); return (at(fn, (1, 2), 3), at(fn, 1, 2), at(fn, (1, 2, 3), 4), at(fn, 1))
fn = lambdify([x], x + y); return at(fn, 1)
fn = lambdify([x], [x, (x + 1,), []]); return fn(2)
fn = lambdify([x], sin(x)); return (at(fn, y), at(fn, 'a'), at(fn, 1j), at(fn, None), at(fn, True), at(fn, Rational(1, 2)))
fn = lambdify([x], sin(x), 'mpmath'); return (at(fn, y), at(fn, 'a'), at(fn, 1j), at(fn, None), at(fn, True), at(fn, Rational(1, 2)))
fn = lambdify([x], sin(x), 'sympy'); return (fn(y), fn(1), fn(0.5), fn(pi))
fn = lambdify([x], x**2 + 1, 'sympy'); return (fn(y), fn(2), fn(0.5), fn(1j))
fn = lambdify([x], f(x), [{'f': lambda v: v + 7}, 'math']); return fn(3)
fn = lambdify([x], f(x) + sin(x), ['math', {'f': lambda v: v + 7, 'sin': lambda v: 100}]); return fn(3)
fn = lambdify([x], f(x) + sin(x), [{'f': lambda v: v + 7, 'sin': lambda v: 100}, 'math']); return fn(3)
fn = lambdify([x], implemented_function('f', lambda v: v*2)(x)); return (fn(3), fn(1.5), fn(y))
fn = lambdify([x, y], [sqrt(x + y) + 1, sqrt(x + y)*2, sin(x + y)], cse=True); return fn(1, 2.5)
fn = lambdify([x], sin(x) + cos(x), math); return fn(0.7)
fn = lambdify([x], Subs(z**2, z, x + 1) + Subs(z, z, 3)); return (fn(2), fn(0.1))
fn = lambdify([x], x > 0); return (fn(1), fn(-1), fn(y))
fn = lambdify([], pi, 'mpmath'); return fn() + 0
fn = lambdify([x], x*pi + E, 'mpmath'); return (fn(2), fn(0.1), fn(mpmath.mpf('0.1')))
""".strip().split("\n")

# --- the functions of the modules -------------------------------------------
MATH1 = ("acos acosh asin asinh atan atanh ceil cos cosh degrees erf erfc exp exp2 expm1 fabs factorial floor "
         "frexp gamma isfinite isinf isnan lgamma log log10 log1p log2 modf radians sin sinh sqrt tan tanh trunc").split()
MATH2 = "atan2 copysign fmod gcd hypot lcm log pow comb perm".split()
CMATH1 = "acos acosh asin asinh atan atanh cos cosh exp log log10 phase polar sin sinh sqrt tan tanh isnan isfinite isinf".split()
REALS = ["0.0", "-0.0", "0.1", "0.3", "-0.7", "1", "1.0", "2.5", "-2.0", "5", "-3", "1e-9", "30.25", "1000.5", "1e300",
         "float('inf')", "float('-inf')", "float('nan')", "Rational(1, 3)", "x", "'a'", "2 + 3j", "10**400", "True"]
PAIRS = [("1.5", "2.5"), ("-1.5", "2.5"), ("0.0", "-0.0"), ("6", "4"), ("10", "3"), ("-8.0", "3"), ("2", "-1.5"),
         ("0.0", "-1.0"), ("-2.0", "0.5"), ("1e200", "1e200"), ("float('inf')", "2.0"), ("3.0", "float('inf')"), ("5", "0")]
COMPLEXES = ["0j", "1j", "-1j", "1 + 0j", "-1 + 0j", "1 + 2j", "-3 - 0.5j", "0.1 - 0.2j", "2", "0.5", "-0.5", "1.0 + 1e-3j",
             "1e-320 + 0j", "300.5 + 2j", "1000 + 1j", "-0.0 + 2j", "Rational(1, 3)", "x", "1e10 - 1e10j"]
POWERS = ["(1 + 2j)**2", "(1 + 2j)**-3", "(1 + 2j)**0.5", "(1 + 2j)**(0.5 + 1j)", "2**(1 + 1j)", "0j**0", "0j**2", "0j**-1",
          "0j**1j", "(1 + 1j)**100", "(1 + 1j)**101", "(3 + 4j)**-0.5", "2.5**1j", "(1e200 + 1j)**2", "(-8)**(1/3)",
          "(0.3 - 0.7j)**17", "1j**2", "1j**1j", "(1 + 2j)**True", "(2 - 1j)**(3 + 0j)"]
MP1 = ("acos acosh acot acoth acsc acsch asec asech asin asinh atan atanh ceil chi ci conj cos cosh cot coth csc csch "
       "ei ellipe ellipk erf erfc erfi exp fabs fac floor frac fresnelc fresnels gamma im isinf isnan lambertw ln log log10 "
       "loggamma altzeta re sec sech shi si sign sin sinc sinh sqrt tan tanh zeta digamma harmonic cbrt degrees radians "
       "airyai airybi li mpf mpc arg").split()
MP2 = "atan2 besseli besselj besselk bessely beta binomial chebyt chebyu ellipf ellippi ff hypot power rf polylog zeta gammainc root legendre hermite".split()
MP_REALS = ["mpmath.mpf('0.3')", "2", "-1.5", "mpmath.mpc(1, 2)"]
MP_PAIRS = [("1", "mpmath.mpf('0.4')"), ("2.5", "3"), ("mpmath.mpf(3)", "2")]
OPERATORS = ["{0} + {1}", "{0} - {1}", "{0}*{1}", "{0}/{1}", "{0}**{1}", "{0} < {1}", "{0} == {1}", "{0} % {1}"]
MP_OPERANDS = [("mpmath.mpf('0.1')", "3"), ("7", "mpmath.mpf('0.7')"), ("mpmath.pi", "2"), ("1", "mpmath.pi"),
               ("mpmath.mpf(2)", "0.3"), ("mpmath.mpc(1, 2)", "3"), ("2", "mpmath.mpc(1, 2)"), ("mpmath.pi", "mpmath.e"),
               ("mpmath.mpf(5)", "Rational(1, 3)"), ("mpmath.mpf(-2)", "mpmath.mpf('0.5')")]


def near_cbrt(a):
    """glibc's cube root (before 2.41) is up to 3 units in the last place off, and
    differs from other C libraries'. That is not SymPy's behaviour, and rsympy
    gives the nearest double: so ask whether both are close to the true value."""
    v = eval(a, {"float": float, "Rational": sp.Rational, "x": sp.Symbol("x")})
    try:
        true = float(mpmath.cbrt(abs(float(v)))) * math.copysign(1, v)
    except (TypeError, ValueError, OverflowError):
        return f"at(math.cbrt, {a})"
    if not true or not math.isfinite(true):
        return f"at(math.cbrt, {a})"
    return f"abs(math.cbrt({a}) - {true!r}) <= {ULPS*math.ulp(true)!r}"


ULPS = 2


def functions():
    yield "return [%s]" % ", ".join(near_cbrt(a) for a in REALS)
    for f in MATH1:
        yield "return [%s]" % ", ".join(f"at(math.{f}, {a})" for a in REALS if not (f == "factorial" and "*" in a))
    for f in MATH2:
        yield "return [%s]" % ", ".join(f"at(math.{f}, {a}, {b})" for a, b in PAIRS)
    yield "return [at(math.hypot), at(math.hypot, 3), at(math.hypot, 1, 2, 3.5), at(math.dist, (1, 2), (3, 4.5)), at(math.fsum, [0.1]*10)]"
    yield "return [math.pi, math.e, math.tau, math.inf, math.nan, cmath.pi, cmath.infj, cmath.nanj]"
    for f in CMATH1:
        yield "return [%s]" % ", ".join(f"at(cmath.{f}, {a})" for a in COMPLEXES)
    yield "return [at(cmath.log, 1 + 2j, 2), at(cmath.log, 1 + 2j, 1), at(cmath.rect, 2, 0.5), at(cmath.rect, 2, 0)]"
    yield from (f"return {p}" for p in POWERS)
    for prec in (53, 100):
        for f in MP1:
            yield mp(prec, ", ".join(f"at(mpmath.{f}, {a})" for a in MP_REALS))
        for f in MP2:
            yield mp(prec, ", ".join(f"at(mpmath.{f}, {a}, {b})" for a, b in MP_PAIRS))
        for a, b in MP_OPERANDS:
            yield mp(prec, ", ".join(o.format(a, b) for o in OPERATORS if "mpc" not in a + b or o[4] not in "<%"))
        for f in "sin cos tan exp ln log sqrt fabs re im conj isnan mpf gamma floor".split():
            yield mp(prec, ", ".join(f"at(mpmath.{f}, mpmath.{c})" for c in ("pi", "e", "phi", "catalan")))
        for f in ("log1p", "expm1"):
            yield mp(prec, ", ".join(f"at(mpmath.{f}, {a})" for a in [*MP_REALS, "mpmath.mpf(2)**-60", "mpmath.mpf(2)**-300", "-1", "1e-9"]))
        for x in ("mpmath.mpf('1.25')", "mpmath.mpf(1) + mpmath.mpf(2)**-40", "1", "-1", "mpmath.mpc(1, 2)", "1j", "1e300"):
            yield mp(prec, ", ".join(f"at(mpmath.powm1, {x}, {y})" for y in ("2", "0", "mpmath.mpf('0.3')", "mpmath.mpf(2)**-70", "mpmath.mpf('1e-300')", "4", "-1")))
        yield mp(prec, ", ".join(f"str({x}), repr({x})" for x in ("mpmath.mpf('0.1')", "mpmath.mpf(3)", "mpmath.mpf('1e-30')", "mpmath.mpf('-1.5e40')", "mpmath.mpf(2)**-5", "mpmath.mpc(1, 2)", "mpmath.mpc('0.1', '-1e-20')", "mpmath.inf", "mpmath.nan", "mpmath.mpf(0)", "1/mpmath.mpf(3)")))
        for r in ("(-oo, 0)", "(mpmath.mpf('-inf'), 0)", "(mpmath.mpf('-inf'), 1.5)", "(-oo, oo)", "(-float('inf'), mpmath.inf)", "(-oo, mpmath.inf)", "(0, oo)", "(oo, 0)", "(mpmath.inf, 1)",
                  "(1, mpmath.mpf('-inf'))", "(mpmath.inf, mpmath.mpf('-inf'))", "(0, 1, mpmath.inf)", "(mpmath.mpf('-inf'), mpmath.inf, 3)", "(0, 0)", "(mpmath.mpf('-inf'), 0, mpmath.inf)"):
            if prec == 53 or r[1] == "m":
                yield mp(prec, f"at(mpmath.quad, lambda x: 1/(1 + x**2), {r})")
        yield mp(prec, "mpmath.quad(lambda x: mpmath.exp(-x**2), (mpmath.mpf('-inf'), mpmath.inf)), mpmath.quad(lambda x: mpmath.exp(-x), (0, 3))")
        yield mp(prec, "+mpmath.pi, -mpmath.e, abs(-mpmath.pi), +mpmath.euler, +mpmath.catalan, +mpmath.phi, +mpmath.ln2, mpmath.inf, mpmath.j")
        if prec == 53:
            yield mp(prec, "mpmath.quad(lambda x, y: 1/(1 - x**2*y**2), (0, 1), (0, 1))")
            yield mp(prec, "mpmath.quad(lambda x, y: x*y + 1, (0, 1), (1, 3))")
            yield mp(prec, "mpmath.quad(lambda x, y: x*y + mpmath.sin(x), (0, 1, 2), (1, 0.5))")
        yield mp(prec, "mpmath.mpf((0, 123456789, -5, 27)), mpmath.mpf('1e-5'), mpmath.mpf(10**40 + 1), mpmath.mpf(0.1), mpmath.mpf()")


def mp(prec, items):
    """(`mp.prec` is a parameter of the vector.)"""
    return prec, f"return [{items}]"


def bodies():
    yield from (body(*e) for e in expressions())
    yield from FORM_BODIES
    yield from (o.replace("; ", "\n") for o in OTHER)
    yield from functions()


def plain(v):
    """The answer with what `value` does not know as text."""
    if isinstance(v, mpmath.ctx_mp_python._constant):
        return "constant " + next(n for n in dir(mpmath) if getattr(mpmath, n) is v)
    if isinstance(v, mpmath.mpf):
        return "mpf " + str(tuple(int(i) for i in v._mpf_))
    if isinstance(v, mpmath.mpc):
        return "mpc " + str(tuple(tuple(int(i) for i in p) for p in v._mpc_))
    if isinstance(v, complex):
        return f"complex {v.real!r} {v.imag!r}"
    if isinstance(v, (list, tuple)):
        return type(v)(plain(i) for i in v)
    if isinstance(v, (sp.MatrixBase, type, set)) or str(type(v).__module__).startswith("sympy") and not isinstance(v, sp.Basic):
        return "object " + type(v).__name__
    if isinstance(v, sp.Basic) and any(hasattr(u, "_imp_") for u in v.atoms(AppliedUndef)):
        return "expr " + sp.sstr(v)
    if inspect.isfunction(v):
        return "function"
    return v


def execute(code, prec):
    source = AT + "def f():\n" + "\n".join("    " + line for line in code.split("\n"))
    names = {**vars(sp), **{n: getattr(cfunctions, n) for n in CFUNCTIONS}, **EXTRA, "f": sp.Function("f"), "g": sp.Function("g")}
    names["Function"] = sp.Function
    source = source.replace("def f():", "def test():")
    exec(source, names)
    mpmath.mp.prec = prec
    sp.Dummy._count = 0
    try:
        return plain(names["test"]())
    finally:
        mpmath.mp.prec = 53


def main():
    vectors = []
    for code in bodies():
        prec, code = code if isinstance(code, tuple) else (53, code)
        params = {} if prec == 53 else {"prec": prec}
        v = run("run", [value(code)], params, lambda: execute(code, prec))
        if v is None:
            print("not encodable:", code.replace("\n", "; ")[:150])
        else:
            vectors.append(v)
    write("lambdify", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
