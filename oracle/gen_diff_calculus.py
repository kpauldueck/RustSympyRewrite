"""Differential vectors for rsympy-core's `sympy.calculus`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_calculus.py

Writes oracle/diff/core_calculus.json, replayed by
crates/rsympy-core/tests/diff_calculus.rs: `euler_equations`, `lcim`, the finite
differences, elementary functions of an AccumBounds, and `E**x` where `exp` makes powers
(`_exp_is_pow(True)`). (The arithmetic of AccumBounds is in
gen_diff_sets.py.)
"""

import itertools
import warnings

from sympy import (AccumBounds, Abs, Derivative, E, Eq, Float, Function, I,
                   Integer, Pow, Rational, S, Symbol, acos, asin, atan, cos,
                   cot, csc, exp, log, oo, pi, sec, sin, sinh, sqrt, symbols,
                   tan)
from sympy.calculus.euler import euler_equations
from sympy.calculus.finite_diff import (apply_finite_diff,
                                         differentiate_finite,
                                         finite_diff_weights)
from sympy.calculus.util import lcim
from sympy.core.parameters import _exp_is_pow

from exprenc import vector, write

t, x, y, z = symbols("t x y z")
r, s_ = symbols("r s", real=True)
p = Symbol("p", positive=True)
k = Symbol("k", integer=True)
even = Symbol("e", even=True)
odd = Symbol("o", odd=True)
f, g = Function("f"), Function("g")
half = S.Half

ENDS = [-oo, -2 * pi, Integer(-2), -pi / 2, Integer(-1), -half, S.Zero,
        Rational(1, 3), Integer(1), pi / 2, Integer(2), pi, 3 * pi / 2,
        5 * pi / 2, 4 * pi, oo]
FUNCTIONS = [exp, log, sin, cos, tan, cot, sec, csc, Abs]

LAGRANGIANS = [
    ((f(t).diff(t))**2 / 2 - f(t)**2 / 2, [f(t)], [t]),
    ((f(t, x).diff(t))**2 / 2 - (f(t, x).diff(x))**2 / 2, [f(t, x)], [t, x]),
    (f(x, y).diff(x) * f(x, y).diff(y), [f(x, y)], [x, y]),
    (f(x, y).diff(x, y)**2 + f(x, y)**3, [f(x, y)], [x, y]),
    (f(t).diff(t) * g(t).diff(t) + cos(f(t) - g(t)), [f(t), g(t)], [t]),
    (f(t).diff(t) * g(t).diff(t) + cos(f(t) - g(t)), [g(t), f(t)], []),
    (f(t).diff(t, 2)**2 + t * f(t), [f(t)], [t]),
    (f(t).diff(t, 3) * f(t), [f(t)], []),
    (sqrt(1 + f(x).diff(x)**2), [f(x)], [x]),
    (f(x)**2 * f(x).diff(x), [f(x)], [x]),
    (f(x)**3 * f(x).diff(x)**2, [], []),
    (sin(x), [f(x)], [x]),
    (f(x), [f(x)], [x]),
    (f(x) * f(x).diff(x)**2 + p * f(x), [f(x)], [x]),
    (f(x).diff(x)**2, [f(x)], [y]),
    (f(x).diff(x)**2, [x], [x]),
    (f(x).diff(x)**2, [f(x)], [x**2]),
    (f(x, y).diff(x)**2, [f(x, y)], [y, x]),
    (S.Zero, [f(x)], [x]),
]

NUMBERS = [Integer(1), Integer(2), Integer(6), Integer(-4), half,
           Rational(3, 4), Rational(-5, 6), Rational(4, 9), pi, 2 * pi,
           3 * pi, pi / 2, 5 * pi / 6, -pi, E, 2 * E, E / 3]

EXPONENTS = [
    S.Zero, S.One, Integer(2), -half, oo, -oo, S.NaN, S.ComplexInfinity,
    Float("0.5"), I, pi, I * oo, -I * oo, I * pi, 2 * I * pi, I * pi / 2,
    3 * I * pi / 2, -I * pi / 2, I * pi / 3, 7 * I * pi / 3, -5 * I * pi / 4,
    I * pi * k, I * pi * even, I * pi * odd, I * pi * (odd + half),
    2 * I * pi * k, I * pi * x, log(x), 2 * log(x), x * log(y), p * log(x),
    r * log(x), log(x) * log(y), -log(p), pi * log(2), log(x) + y,
    log(x) + log(y), 1 + x, 1 + log(x), x + I * pi, x + 2 * I * pi,
    2 * log(x) + 3 * log(y) + 1, x + y, 2 * x, x * y, x**2, sin(x),
    2 * (x + 1), x + 5 * I * pi / 2, -x + oo, oo * p, I * log(x),
    sqrt(2) * log(x), log(x) / 2, 1 - log(x),
]

GRIDS = [
    ([S.Zero], S.Zero), ([S.Zero, S.One], S.Zero), ([S.One, S.One], S.Zero),
    ([-S.One, S.Zero, S.One], S.Zero), ([-half, half, 3 * half], S.One),
    ([S.Zero, S.One, -S.One, Integer(2), Integer(-2)], S.Zero),
    ([x - y, x, x + y], x), ([x, y, z], t), ([x, y, z], x),
    ([Float("0.5"), S.One, Integer(2)], half), ([sqrt(2), pi, E], S.One),
]

FINITE = [
    (f(x), [x], {}), (f(x), [x, 2], {}), (f(x) + sin(x), [x, 2], {}),
    (f(x) * g(x), [x], {"points": [x - y, x + y]}),
    (f(x, y), [x, y], {}), (f(x) * g(x).diff(x), [x], {}),
    (f(x) * g(x).diff(x), [x], {"points": g(x)}),
    (f(x), [x, 3], {"points": y}), (f(x), [x], {"points": y, "x0": z}),
    (f(x), [x], {"x0": x + half}), (f(x, y), [x, 2, y], {"points": z}),
    (f(x, y), [x, y], {"wrt": x}), (x**2, [x], {}), (x**2, [x], {"points": y}),
    (S.One, [x], {}), (f(x), [x, 2], {"points": [x, x + 1]}),
    (f(x) * g(x), [x], {"evaluate": True}),
    (f(x) * g(x), [x, 2], {"evaluate": True, "points": y}),
    (f(x).diff(x) * g(x), [x], {"evaluate": True}),
]


def main():
    vectors = []
    # (differentiate_finite(evaluate=True) is deprecated)
    warnings.simplefilter("ignore")

    for lo, hi in itertools.combinations(ENDS, 2):
        for fn in FUNCTIONS:
            try:
                vectors.append(vector(
                    "function", [lo, hi],
                    lambda a, b, fn=fn: fn(AccumBounds(a, b)),
                    name=fn.__name__))
            except AssertionError:
                pass  # (no lossless encoding)

    for lagrangian, funcs, variables in LAGRANGIANS:
        vectors.append(vector(
            "euler_equations", [lagrangian, funcs, variables],
            lambda lag, fs, vs: euler_equations(lag, tuple(fs), tuple(vs))))

    for n in (1, 2):
        for numbers in itertools.product(NUMBERS, repeat=n):
            vectors.append(vector("lcim", [list(numbers)], lcim))
    for numbers in ([half, Rational(3, 4), Rational(5, 6)],
                    [2 * pi, 3 * pi, pi, pi / 2], [pi, 2 * pi, 3 * E],
                    [Integer(-4), Integer(6), Integer(-15)], []):
        vectors.append(vector("lcim", [numbers], lcim))

    for (grid, x0), order in itertools.product(GRIDS, range(4)):
        vectors.append(vector(
            "finite_diff_weights", [grid, x0],
            lambda xs, x0, n=order: [[[S(w) for w in row] for row in m]
                                     for m in finite_diff_weights(n, xs, x0)],
            order=order))
        ys = [f(v) for v in grid]
        vectors.append(vector(
            "apply_finite_diff", [grid, ys, x0],
            lambda xs, ys, x0, n=order: S(apply_finite_diff(n, xs, ys, x0)),
            order=order))
    vectors.append(vector(
        "apply_finite_diff", [[x, y], [x], x],
        lambda xs, ys, x0: apply_finite_diff(1, xs, ys, x0), order=1))

    for e, variables, options in FINITE:
        options = {"points": S.One, "x0": None, "wrt": None,
                   "evaluate": False, **options}
        vectors.append(vector(
            "differentiate_finite",
            [e, [S(v) for v in variables], options["points"], options["x0"],
             options["wrt"], options["evaluate"]],
            lambda e, vs, points, x0, wrt, evaluate: differentiate_finite(
                e, *vs, points=points, x0=x0, wrt=wrt, evaluate=evaluate)))

    def power(arg):
        with _exp_is_pow(True):
            return Pow(E, arg)

    for arg in EXPONENTS:
        vectors.append(vector("exp_is_pow", [arg], power))

    write("calculus", vectors,
          __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    main()
