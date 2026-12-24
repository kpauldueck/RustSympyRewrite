"""Differential vectors for rsympy-core's `sympy.simplify.simplify`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_simp.py

Writes oracle/diff/core_simp.json, replayed by
crates/rsympy-core/tests/diff_simp.rs. Covers `simplify` with its keywords and
the `_eval_simplify` methods, the other functions of simplify/simplify.py,
`combsimp`, `ratsimp`, `nfloat`, `Expr.equals` and `Expr.is_constant`, over
written expressions for each branch and random ones.

The calls into sympy.polys, gammasimp and hyperexpand are recorded with their
answers (see polyrec.py).
"""

import random

from sympy import (Abs, Add, And, Basic, Derivative, E, Eq, FiniteSet, Float,
                   Function, Ge, Gt, I, Integer, Integral, Interval, Le, Lt,
                   Mul, Ne, Not, Or, Piecewise, Pow, Product, Rational, S, Sum,
                   Symbol, Tuple, Xor, acos, acosh, asin, asinh, atan,
                   binomial, conjugate, cos, cosh, exp, factorial, gamma, im,
                   log, oo, pi, re, rf, ff, root, sign, sin, sinh, sqrt,
                   symbols, tan, tanh, KroneckerDelta)
from sympy.core.exprtools import factor_nc
from sympy.core.function import nfloat
from sympy.simplify.combsimp import combsimp
from sympy.simplify.ratsimp import ratsimp
from sympy.simplify.simplify import (dotprodsimp, hypersimilar, hypersimp, inversecombine,
                                     kroneckersimp, nthroot, posify,
                                     product_mul, product_simplify,
                                     separatevars, simplify, sum_add,
                                     sum_combine, sum_simplify)

from sympy.solvers.inequalities import _solve_inequality

from exprenc import vector, write
from polyrec import recording, to_json

x, y, z, a, b, c, t = symbols("x y z a b c t")
p, q = symbols("p q", positive=True)
r, s = symbols("r s", real=True)
n, m, k = symbols("n m k", integer=True)
i, j = symbols("i j", integer=True)
N = Symbol("N", integer=True, positive=True)
A, B, C = symbols("A B C", commutative=False)
f, g = symbols("f g", cls=Function)

ANSWERS = {}

RATIONAL = [
    1 / x + 1 / y, (x**2 - 1) / (x - 1), (x**2 + 2 * x + 1) / (x + 1),
    x / (x + y) + y / (x + y), (x + y)**2 - x**2 - 2 * x * y - y**2,
    (4 * x**3 + 4 * x**2) / (x + 1), x * (y + 1) - x * y - x,
    1 / (x - 1) - 1 / (x + 1), (x + 1) * (x - 1) + 1, -(-x + 1) / (y - 2),
    x * y / 2 + x / 3, (a + b) / (2 * a + 2 * b), -x - y, -(x + y) / (z - 1),
    1 / (1 / x + 1 / y), (x**3 - y**3) / (x - y), x**2 + 2 * x + 1,
    (x + 1) / (x * (x + 1)), 0.5 * x + 0.25, (0.5 * x + 1) / (x + 2),
    2.0 * x / (4 * y), x**-1 * y**-2, 3 * x * (1 + y) + 3 * x * (1 - y),
    S(6) / 4, I * (1 + I), (1 + I) * (1 - I), x / (1 + I), (2 + 3 * I)**2,
]

POWERS = [
    sqrt(x**2), sqrt(p**2 * x), sqrt(8), 2**x * 2**y, exp(x) * exp(y),
    exp(x)**2 * exp(-x), x**a * x**b, x**a * y**a, p**x * q**x,
    sqrt(x) * sqrt(y), (x**2)**(S(1) / 2) / x, 4**x / 2**x, 1 / sqrt(2),
    1 / (sqrt(2) + 1), 1 / (sqrt(2) + sqrt(3)), sqrt(5 + 2 * sqrt(6)),
    sqrt(3 + 2 * sqrt(2)), sqrt(2) * sqrt(6), root(2, 3) * root(4, 3),
    (sqrt(x) + 1) * (sqrt(x) - 1), x**(S(3) / 2) / sqrt(x),
    (-1)**(2 * n), (-1)**(n + 1) * (-1)**n, exp(x + y) - exp(x) * exp(y),
    exp(I * pi / 3), E**2 * E**x, sqrt(1 + sqrt(2)) * sqrt(sqrt(2) - 1),
    2**(2 * x + 1) - 2 * 4**x, (x + 1)**2 * (x + 1)**y, 0.5**x * 2**x,
]

FUNCTIONS = [
    sin(x)**2 + cos(x)**2, sin(x) / cos(x), 1 - sin(x)**2, cosh(x)**2 - 1,
    sin(x)**4 - cos(x)**4, sinh(x) + cosh(x), (1 + tan(x)**2) * cos(x)**2,
    exp(x) / 2 + exp(-x) / 2, 2 * sin(x) * cos(x), sin(x + y) - sin(x),
    log(x) + log(y), log(p) + log(q), 2 * log(p), log(p) - log(q),
    log(p**2 * q), log(4) - 2 * log(2), log(6) / log(2), log(x**2) - log(x),
    log(p) * a + log(p) * b, exp(log(p) + log(q)), log(exp(r) * p),
    Abs(x) * Abs(y), Abs(x * y) / Abs(x), Abs(r)**2, Abs(-x), sign(x) * Abs(x),
    sign(2 * x), sign(r)**2, conjugate(x) * x, re(x) + I * im(x),
    factorial(n + 1) / factorial(n), factorial(n) / factorial(n - 2),
    binomial(n, k) * factorial(k), binomial(n + 1, k + 1) / binomial(n, k),
    gamma(x + 1) / gamma(x), gamma(x) * gamma(1 - x), gamma(x + 2) - x,
    rf(x, 2), ff(x, n), rf(x, k + 1) / rf(x, k), f(x)**2 / f(x),
    f(x * (y + 1) - x * y), f(sin(x)**2 + cos(x)**2), exp(f(x)) * exp(-f(x)),
    asin(sin(x)), acos(cos(x)) + 1, log(sin(x)**2 + cos(x)**2 + 1),
    atan(1 / x + 1), exp(sin(x)**2 + cos(x)**2), tanh(x) * cosh(x),
    asinh(x) + acosh(x), sqrt(sin(x)**2), sqrt(1 - cos(p)**2),
]

NONCOMMUTATIVE = [
    A * B - B * A, A * B * A**-1, A * A**-1 * B, A**2 * A**-1, A * B + A * C,
    (A + B) * C, x * A * B + y * A * B, A**-1 * B**-1, A * B * A * B,
    (A * B)**2, A * (x**2 - 1) / (x - 1), exp(A) * exp(-A), (x + A) * (x - A),
    2 * A + 2 * B, A**2 * B * A**2 * B * A, A * B * C * A * B,
]

SUMS = [
    Sum(x, (x, 0, n)) + Sum(y, (y, 0, n)), Sum(x, (x, 1, n)) + n,
    Sum(i, (i, 0, n)) + Sum(i**2, (i, 0, n)), 3 * Sum(i, (i, 0, n)),
    Sum(i, (i, 0, n)) + Sum(i, (i, n + 1, m)),
    Sum(i, (i, 0, n)) - Sum(i, (i, 0, n)), Sum(2 * i, (i, 0, n)),
    Sum(a * i + a, (i, 0, n)), Sum(a * i, (i, 0, n)) + Sum(b * i, (i, 0, n)),
    a * Sum(i, (i, 0, n)) + a * Sum(i, (i, n + 1, 2 * n)),
    Sum(f(i), (i, 1, 5)) + Sum(f(i), (i, 6, 9)),
    Sum(f(i), (i, 1, 5)) + Sum(f(i), (i, 5, 9)),
    Sum(f(j), (j, 1, 5)) + Sum(f(i), (i, 1, 5)),
    Sum(i * j, (i, 1, n), (j, 1, m)), Sum(a, (i, 1, n)),
    Sum(sin(x)**2 + cos(x)**2, (i, 1, n)), Sum(i, (i, 0, n)) * sin(x),
    Sum(i, (i, 0, n)) * Sum(j, (j, 0, m)), Sum(i, (i, 0, n))**2 + 1,
    Sum(1 / i, (i, 1, oo)) - Sum(1 / i, (i, 1, 4)),
    x * Sum(i, (i, 0, n)) + y * Sum(i, (i, 0, n)) + z,
]

PRODUCTS = [
    Product(x, (x, 0, n)) * Product(y, (y, 0, n)),
    Product(i, (i, 1, n)) * Product(i**2, (i, 1, n)),
    Product(i, (i, 1, n)) * Product(i, (i, n + 1, m)),
    Product(f(i), (i, 1, 5)) * Product(f(i), (i, 6, 9)),
    Product(f(i), (i, 1, 5)) / Product(f(i), (i, 1, 5)),
    a * Product(i, (i, 1, n)), Product(a, (i, 1, n)), Product(2 * i, (i, 1, n)),
    Product(f(i), (i, 1, n)) * Product(g(i), (i, 1, n)) * 3,
    Product(f(i), (i, 1, n)) + Product(g(i), (i, 1, n)),
]

RELATIONALS = [
    Eq(x, x), Eq(2 * x, 2), Lt(-x, 3), Gt(2 * x + 4, 0), Le(x + y, y + 1),
    Ge(-3 * x - 6 * y, 9), Eq(x * (y + 1) - x * y, x), Ne(x + 1, x + 2),
    Eq(sin(x)**2 + cos(x)**2, 1), Lt(sqrt(2), 2), Eq(2 * x + 4 * y, 0),
    Gt(r + 1, r), Lt(2 * r - 4, s), Eq(sqrt(2) * sqrt(3), sqrt(6)),
    Le(x / 2 + y / 3, S(1) / 6), Ge(0.5 * x, 1), Lt(3, x), Eq(2, 3 * x + 1),
    And(x < 1, x < 2), Or(x < 1, x < 2), And(x > 1, x < 1), Or(x > 1, x <= 1),
    And(Eq(x, 1), x > 0), And(x >= 1, x <= 1), Or(x < 1, Eq(x, 1)),
    Not(x < 1), Xor(x < 1, x >= 1), And(x > 1, y > 1), And(x < y, y < x),
    And(x < 2 * y, x < 3 * y), Or(And(x > 1, y > 2), x > 3),
    And(Eq(x, y), y > 1, x > 0), Or(Eq(x, 0), x > 0, y > 1),
    Lt(x**2, 1), Gt(2 * x**2, 4 * x), Eq((x + 1)**2, 3), Lt(-2 * x**2, 6),
    Lt(0.5 * x**2 + 1, 0), Eq(1 / x, 2), Gt(sin(x), S.Half), Le(x * (x + 1), x),
    Eq(sqrt(x), 2), Ge(x**2 / 2 + x / 3, 1), Lt(pi * x**2, 4), Eq(x**3, x),
    Lt(sqrt(2) * x, sqrt(2) * y), Le(0.5 * x + y, 1), Eq(exp(x) + x**2, 1),
    Eq(-x**2 + (x + 1) * (x - y), 0), Gt((x + 1)**3 - x**3, 1 + 1 / x),
    And(r > 1, r > 2, r < 5), Or(Ne(x, 1), Eq(x, 1)), And(Ne(x, 1), x > 1),
]

PIECEWISE = [
    Piecewise((x, x > 0), (x, True)), Piecewise((x, x > 0), (-x, True)),
    Piecewise((sin(x)**2 + cos(x)**2, x > 0), (1, True)),
    Piecewise((x, x > 0), (y, x > 1), (z, True)),
    Piecewise((x, Eq(x, 0)), (y, True)), Piecewise((x + y, Eq(x, 1)), (2, True)),
    Piecewise((x, x > 0)) + 1, 2 * Piecewise((x, x > 0), (y, True)),
    Piecewise((Piecewise((x, x > 0), (y, True)), x > 0), (z, True)),
    Piecewise((x * (y + 1) - x * y, x > 1), (0, True)) * a,
    Piecewise((1, x > 0), (2, x <= 0)), Piecewise((x, y < 1), (x, y < 2)),
    Piecewise((x, And(Eq(y, 1), x > 0)), (0, True)),
    Piecewise((1, Eq(x, y)), (x / y, True)),
    Piecewise((0, Eq(x, 0)), (x, True)), Piecewise((r, r > 0), (0, r < 0)),
    exp(Piecewise((x, x > 0), (y, True))), Piecewise((x, x + 1 > 2), (y, True)),
]

OTHERS = [
    x, S.One, S.Zero, pi, oo, S.NaN, S.EmptySet, S.true, Interval(0, x * x / x),
    FiniteSet(x * (y + 1) - x * y, 1), Tuple(x / x, sin(x)**2 + cos(x)**2),
    Integral(x * (y + 1) - x * y, x), Integral(a * x, (x, 0, 1)) / a,
    Integral(sin(x)**2 + cos(x)**2, (x, 0, y)), Derivative(f(x), x) * x / x,
    Derivative(f(x) + f(x), x), Derivative(f(x), x) - f(x).diff(x) + 1,
    KroneckerDelta(i, j) * KroneckerDelta(i, j + 1),
    1 + KroneckerDelta(i, 0) * KroneckerDelta(i, 1),
    KroneckerDelta(1, j) * KroneckerDelta(2, j) + x,
    Pow(x, 2, evaluate=False), Mul(2, 3, evaluate=False),
    Add(x, x, evaluate=False), Float("0.1") + Rational(1, 10),
    3 * x**2 + oo,
]

KEYWORDS = [
    ((x + 1) * (x + 2) - 3 * x, {"ratio": 1}), (1 / (sqrt(2) + 3), {"ratio": 1}),
    (1 / (sqrt(2) + 3), {"ratio": oo}), (0.1 * x + x / 10, {"rational": True}),
    (0.1 * x + x / 10, {"rational": False}), (0.5 * x**0.5, {"rational": True}),
    (0.333 * x**0.5 + 1, {}), (0.333 * x**0.5 + 1, {"rational": None}),
    (0.5 * x + x / 2, {"rational": None}), (1.5 * x, {"rational": None}), (asin(sin(x)), {"inverse": True}),
    (log(exp(x)) + 1, {"inverse": True}), (exp(log(x + 1)), {"inverse": True}),
    (cos(x) + acos(cos(y)), {"inverse": True}),
    (Integral(x, (x, 0, 1)) + 1, {"doit": False}),
    (Sum(i, (i, 0, 3)) + 1, {"doit": False}), (Sum(i, (i, 0, 3)) + 1, {}),
    (Piecewise((x, x > 0), (x, True)), {"doit": False}),
    (Eq(asin(sin(x)), 0), {"inverse": True}), (x + 1.0, {"rational": True}),
    (sin(x)**2 + cos(x)**2 + 0.5, {"rational": True, "ratio": oo}),
]

SEPARABLE = [
    x * y, x * y + x, x * y + y * z, 2 * x + 2 * y, x * (y + 1) + x,
    x**2 * y + x**2 * z, sin(x) * y + sin(x), exp(x + y), exp(x * (y + 1)),
    (x + x * y)**2, sqrt(x * y), sqrt(x**2 + x**2 * y), sqrt(p * x), log(x * y),
    1 / (1 + x) / (1 + y), x**2 * (1 + y) / z, x + y, (x * y + x)**z,
    Abs(x * y), (3 * x + 3)**2, 2**(x + y), (x * y)**a, S(5), x * cos(y) + x,
    x * y + x * y * z + x, (x + 1) * y + (x + 1) * z, -x * y - x, A * x + A * y,
    exp(x) * y + exp(x) * z, f(x) * (1 + y), 2 * x**2 * z * sin(y)
    + 2 * z * x**2,
]

POSIFY = [
    x, x + r, sqrt(x**2), log(x * y), p * x, f(x), n + x, log(1 / x), S(3),
    Symbol("w", negative=True) * x, Symbol("u", real=True) + x, a + b * n,
]

HYPERGEOMETRIC = [
    factorial(n), factorial(n) / factorial(2 * n), 2**n, n, n**2 + 1, n**n,
    gamma(n + a), rf(a, n), rf(a, n) / rf(b, n), binomial(2 * n, n), 1 / n,
    (-1)**n / factorial(n), factorial(n + x), n * 2**n, sin(n), 2**(n**2),
    binomial(n, 3), x**n / factorial(n), ff(a, n), factorial(n)**2,
]

SIMILAR = [
    (factorial(n), factorial(n + 1)), (2**n, 3**n), (n, n**2), (2**n, 2 * 2**n),
    (rf(a, n), rf(a, n + 1)), (factorial(n), 2**n), (gamma(n), factorial(n)),
    (binomial(n, 2), n), (x**n, x**(n + 1)),
]

NTHROOT = [
    (S(8), 3), (1 + sqrt(2), 2), (S(16), 4), (S(-8), 3), (S(10), 2),
    (x**2, 2), (1 + sqrt(x), 2), (90 + 34 * sqrt(7), 3), (7 + 5 * sqrt(2), 3),
    (49 + 20 * sqrt(6), 4), (1 + sqrt(2) + sqrt(3), 3), (3 + 2 * sqrt(2), 2),
    (41 + 29 * sqrt(2), 5), (-7 - 5 * sqrt(2), 3), (2 + sqrt(5), 6), (Rational(9, 4), 2), (S(-4), 2), (S(2)**5, 5),
]

FACTOR_NC = [
    A * B + A * C, B * A + C * A, A**2 + 2 * A * B + B**2, A + x * A,
    (A + B)**2, ((A + B)**2).expand(), ((A + B) * (A - B)).expand(),
    x * A + A * B, x * A + B * A, A**2 * B + A**3, B * A**2 + C * A**3,
    A**-1 * B + A**-2, 2 * A + 4 * A * B, x * y * A + x * A**2, x + x * A * B,
    ((x + A) * (y + B)).expand(), 1 + A, x + x * y, (x**2 + 2 * A * x
    + A**2).expand(), A * B * A + A * C * A, exp(A) + A * exp(A), A * B,
    A * B + B * A, ((x + A) * (x + B)).expand(), S(3), A - x * A, -A - A * B,
    6 * A * B + 4 * A * C * B, x**2 * A + x**3 * A * B, (A * B)**2 + A * B,
    2**x * A + 2**(x + 1) * B, f(A) + x * f(A), x**(y + 1) * A + x * B,
]

DOT_PRODUCTS = [
    x * (y + 1), x / (x - 1) - 1 / (x - 1), x, S(3), sin(x), x + y,
    (x + 1) * (x - 1) - x**2, a * x + b * y + c * z, x / y + y / x + z / x,
    sin(x) * (y + 1) / (y * sin(x) + sin(x)) + x * y, -x - y, -2 * x * y,
    (x + y) / (x * y) - 1 / x - 1 / y + z * a * b, x**2 * y / 3 - z / 4,
    sin(x)**2 / cos(x) + cos(x) * a / b - x / (x + 1) + 3,
    x * f(y) + z / f(y) + a / f(y)**2, 1 / (x + 1) + 1 / (x - 1),
    (1 + sqrt(2)) * (1 - sqrt(2)), sqrt(x) * (sqrt(x) + 1) / x,
    a / (b + 1) - c / (b + 1), I * (1 + I) * x, A * B * (A + B),
]

INEQUALITIES = [
    x < 1, S(1) < x, x + 2 < 3, -2 * x + 3 >= 1, x + y < 2, x * y < 1,
    x * p <= 1, Eq(x * y, 1), Ne(2 * x, 3), x - 2 * y > x / 2, y < 1,
    Eq(x + y, x), 2 * x + 3 * y <= 4 * z, x * r > 2, -p * x < q, Eq(x, x + 1),
    x * (y + 1) < 2, x / 3 + S(1) / 2 >= x, x < x * (2 / x - 1), x < oo,
    Lt(x * (x + 1) - x**2, 5), Ge(3, 2 * x), Gt(x * a * b, 0),
]

COMBINATORIAL = [
    factorial(n) / factorial(n - 3), binomial(n + 1, k + 1) / binomial(n, k),
    factorial(n + 1) - n * factorial(n), rf(n, 2), binomial(n, k), x + y,
    gamma(n) * n, factorial(n) * gamma(n + 3), factorial(x) / x, S(4),
    binomial(2 * n, n) / binomial(2 * n - 2, n - 1),
    factorial(2 * n) / factorial(n) / 2**n, ff(n, k) / factorial(n),
]

RATIONAL_FUNCTIONS = [
    1 / x + 1 / y, 1 / (1 + 1 / x), x / (x + y) + y / (x + y),
    (x**2 - y**2) / (x + y), 1 / (x + y) + 1 / (x - y), x, S(2), x + y,
    (x**2 + 1) / x, (x**3 + x + 1) / (x**2 - 1), x / y / z, exp(-x) + 1 / x,
    (exp(x) - 1) / (exp(2 * x) - 1), log(1 / x + 1 / y), (a * x + b) / x,
    sin(x) / x + 1 / x, x / 2 + 1 / (3 * y),
]

COMBINED = [
    1 / x + 1 / y + 0.5, 3 * x**2 + x / 3 + Rational(4, 7), x**Rational(1, 3),
    sqrt(2), sqrt(2) * x, pi * x + 2 * sin(3 * x), f(2 * x) + 2 * x, S(3), pi,
    oo, S.true, Eq(x, S.Half), Lt(2 * x, 3), exp(2 * x), x**(x / 3) / 3,
    sin(2 * x + 1)**2, (x**2 + 1)**3 / 7, E**2 + I, I * x / 3, (1 + I)**2 / 3,
    Tuple(S.Half, x / 2), Piecewise((x / 2, x > S.Half), (1, True)),
    100000000000000000001 * x, sqrt(x + sqrt(2)), Sum(i / 3, (i, 1, n)),
]

EQUAL = [
    ((x + 1)**2, x**2 + 2 * x + 1), (x, x), (x, y), (x, x + 1), (S(2), S(3)),
    (sqrt(2) * sqrt(3), sqrt(6)), (sin(x)**2 + cos(x)**2, 1), (x, 2 * x),
    (sqrt(5 + 2 * sqrt(6)), sqrt(2) + sqrt(3)), (exp(x + y), exp(x) * exp(y)),
    (sqrt(2) + sqrt(3), sqrt(5)), (x**2 - 1, (x - 1) * (x + 1)),
    (1 / (sqrt(2) + 1), sqrt(2) - 1), (log(6), log(2) + log(3)),
    (pi, Rational(22, 7)), (sin(1)**2 + cos(1)**2, 1), (sqrt(x**2), x),
    (Abs(p), p), ((1 + I)**2, 2 * I), (Eq(x, 1), Eq(x, 1)), (1 / x, x / x**2),
    (cos(pi / 5), (1 + sqrt(5)) / 4), (f(x), f(y)), (root(-8, 3), S(-2)),
    (sqrt(2) + pi, pi + sqrt(2) + Rational(1, 10**30)), (A * B, B * A),
]

CONSTANT = [
    S(2), pi, x, x - x, sin(x)**2 + cos(x)**2, x + y, 2 * x, x**0, sqrt(2) + 1,
    (x + 1)**2 - x**2 - 2 * x - 1, Integral(x, (x, 0, 1)), exp(x) * exp(-x),
    Sum(i, (i, 1, 3)), Sum(x, (i, 1, 3)), log(p) - log(p**2) / 2, 1 / x,
    Integral(x, (x, 0, y)), f(1), f(x), sin(pi / 7), r / Abs(r), sign(p) + 2,
    a**2 - b**2 - (a - b) * (a + b), cos(2)**2 + sin(2)**2, Abs(x), oo * p,
]


def in_order(out):
    """A dict's items sorted by key: their order depends on the hash seed."""
    if isinstance(out, dict):
        return dict(sorted(out.items(), key=lambda item: str(item[0])))
    if isinstance(out, tuple):
        return tuple(map(in_order, out))
    return out


def posify_named(e):
    """`posify(e)` with Symbols named d_x for its Dummies, whose numbers depend
    on what ran before."""
    e, reps = posify(e)
    names = {d: Symbol("d_" + d.name) for d in reps}
    return e.xreplace(names), {names[d]: v for d, v in reps.items()}


def random_exprs(rng, count):
    """Sums and quotients of small products of the atoms and functions."""
    atoms = [x, y, p, S(2), S(3), S.Half, x + 1, x - y, y + 1, sqrt(p), exp(x),
             sin(x), cos(x), log(p), x**2, sqrt(2)]
    out = []
    while len(out) < count:
        def product():
            return Mul(*[rng.choice(atoms)**rng.choice([1, 1, 1, 2, -1])
                         for _ in range(rng.randint(1, 3))])
        e = Add(*[rng.choice([1, 1, -1, 2]) * product()
                  for _ in range(rng.randint(1, 3))])
        if rng.random() < 0.2:
            e = e / (product() + rng.choice([1, x, y]))
        if e.args and e not in out:
            out.append(e)
    return out


def main():
    vectors = []

    def add(op, fn, *args, **opts):
        params = {key: str(v) if isinstance(v, (list, Basic)) else v
                  for key, v in opts.items()}
        vectors.append(vector(op, args, lambda *args: in_order(fn(*args, **opts)),
                              opts=params))

    with recording(ANSWERS):
        rng = random.Random(5)
        generated = random_exprs(rng, 120)
        every = (RATIONAL + POWERS + FUNCTIONS + NONCOMMUTATIVE + SUMS
                 + PRODUCTS + RELATIONALS + PIECEWISE + OTHERS)
        for e in every + generated:
            add("simplify", simplify, e)
        for e in (RATIONAL + POWERS + FUNCTIONS)[::4]:
            add("simplify", simplify, e, ratio=1)
            add("simplify", simplify, e, inverse=True)
        for e in SUMS + PRODUCTS:
            add("simplify", simplify, e, doit=False)
        for e, opts in KEYWORDS:
            add("simplify", simplify, e, **opts)
        for e in (RATIONAL + POWERS + FUNCTIONS)[1::5]:
            add("simplify_by_length", lambda e: simplify(
                e, measure=lambda e: len(str(e))), e)
        for e in SEPARABLE:
            add("separatevars", separatevars, e)
            add("separatevars", separatevars, e, force=True)
            add("separatevars", separatevars, e, dict=True)
            add("separatevars", separatevars, e, symbols=[x, y], dict=True)
            add("separatevars", separatevars, e, symbols=None, dict=True)
        for e in POSIFY:
            add("posify", posify_named, e)
        for e in HYPERGEOMETRIC:
            add("hypersimp", hypersimp, e, n)
        for e, h in SIMILAR:
            add("hypersimilar", hypersimilar, e, h, n)
        for e in FUNCTIONS[-14:] + [log(exp(x)), exp(log(x)), asin(sin(f(x))),
                                    sin(asin(x)), conjugate(conjugate(x))]:
            add("inversecombine", inversecombine, e)
        for e in OTHERS[-10:]:
            add("kroneckersimp", kroneckersimp, e)
        for e, d in NTHROOT:
            add("nthroot", nthroot, e, Integer(d))
        for e in SUMS:
            add("sum_simplify", sum_simplify, e)
        for e in PRODUCTS:
            add("product_simplify", product_simplify, e)
        for e in SUMS:
            if e.is_Add:
                terms = [t for t in e.args if isinstance(t, Sum)]
                if terms:
                    add("sum_combine", lambda *terms: sum_combine(list(terms)),
                        *terms)
        pairs = [(SUMS[0].args[0], SUMS[0].args[1]), *(
            (Sum(f(i), (i, 1, h)), Sum(g(j), (j, l, 9)))
            for h, l in ((5, 6), (9, 1), (4, 6), (n, 1)))]
        for u, v in pairs:
            for method in (0, 1):
                add("sum_add", sum_add, u, v, method=method)
                add("product_mul", product_mul, Product(*u.args),
                    Product(*v.args), method=method)
        for e in FACTOR_NC:
            add("factor_nc", factor_nc, e)
        for e in DOT_PRODUCTS:
            add("dotprodsimp", lambda e: dotprodsimp(e, withsimp=True), e)
        for e in INEQUALITIES:
            if e not in (S.true, S.false):
                add("solve_inequality", _solve_inequality, e, x)
                add("solve_inequality", _solve_inequality, e, x, linear=True)
        for e in COMBINATORIAL:
            add("combsimp", combsimp, e)
        for e in RATIONAL_FUNCTIONS:
            add("ratsimp", ratsimp, e)
        for e in COMBINED:
            add("nfloat", nfloat, e)
            add("nfloat", nfloat, e, exponent=True)
            add("nfloat", nfloat, e, n=5)
        for e, h in EQUAL:
            add("equals", lambda e, h: e.equals(h), e, h)
        for e in CONSTANT:
            add("is_constant", lambda e: e.is_constant(), e)
            add("is_constant", lambda e, *w: e.is_constant(*w), e, x)
    write("simp", vectors, __doc__.split("\n")[0], polys=to_json(ANSWERS))


if __name__ == "__main__":
    main()
