"""Differential vectors for rsympy-core's `sympy.calculus`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_calculus.py

Writes oracle/diff/core_calculus.json, replayed by
crates/rsympy-core/tests/diff_calculus.rs: `euler_equations`, `lcim`, `periodicity`, `is_convex`, the finite
differences, elementary functions of an AccumBounds, and `E**x` where `exp` makes powers
(`_exp_is_pow(True)`). (The arithmetic of AccumBounds is in
gen_diff_sets.py.)
"""

import contextlib
import importlib
import itertools
import warnings

from sympy import (AccumBounds, Abs, Derivative, E, Eq, FiniteSet, Float,
                   Function, I, Intersection, Union, acosh, atanh,
                   Integer, Interval, Mod, Piecewise, Pow, Rational, S, Symbol, acos, asin, atan, cos,
                   cot, csc, exp, floor, log, oo, pi, sec, sin, sinh, sqrt, symbols,
                   tan)
from sympy.calculus.euler import euler_equations
from sympy.calculus.finite_diff import (apply_finite_diff,
                                         differentiate_finite,
                                         finite_diff_weights)
from sympy.calculus.util import is_convex, lcim, periodicity
from sympy.core.cache import clear_cache
from sympy.core.parameters import _exp_is_pow

from sympy.calculus.util import (continuous_domain, function_range, maximum,
                                 minimum, not_empty_in, stationary_points)

from exprenc import vector, write
from polyrec import nested, record, recording, to_json
# (as attributes of the packages these are functions)
singular = importlib.import_module("sympy.calculus.singularities")
decompogen = importlib.import_module("sympy.solvers.decompogen")
inequalities = importlib.import_module("sympy.solvers.inequalities")
solveset = importlib.import_module("sympy.solvers.solveset")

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

PERIODIC = [
    sin(x), cos(2 * x), tan(x / 3), cot(3 * x), sec(x), csc(x * pi),
    sin(x) + cos(x), sin(2 * x) * cos(4 * x), sin(x)**2, sin(x)**3,
    Abs(sin(x)), Abs(cos(x)), exp(I * x), exp(2 * I * x) + sin(x), exp(x), x,
    x**2, Integer(5), sin(x) + x, sin(y), sin(x * y), sin(x**2), sin(exp(x)),
    Mod(x, 2 * pi), Mod(x, 3), Mod(x + 1, 2), Mod(x**2, 2), sin(x) / x,
    sin(4 * x)**6 + cos(4 * x)**6, tan(sin(2 * x)), sqrt(tan(x)**2),
    sqrt(sin(2 * x)**2), exp(sin(x)), log(tan(x)), sin(x - 1),
    sin(2 * x + y), Piecewise((sin(x), x > 0), (cos(x), True)),
    sin(3 * x) * x, 2**sin(x), sin(x)**x, sinh(x),
    sin(pi * x) + cos(2 * pi * x), sin(x) + sin(pi * x), floor(x),
    tan(3 * x + 1)**2, -tan(x), 3 * sin(x), sin(sqrt(2) * x),
    (sin(x) + 1) / (cos(x) - 2), Eq(sin(x), 1), sin(x) > half,
    sin(x) * tan(x), cos(x) * tan(y),
]

CONVEX = [x**2, x**3, -x**2, exp(x), log(x), x, 1 / x, x**4, sqrt(x), sin(x),
          x**2 + y]


HALF_LINE = Interval(0, oo)
DOMAINS = [S.Reals, HALF_LINE, Interval(1, 5), Interval.open(-2, 2),
           Interval(0, 2 * pi), S.EmptySet,
           Union(Interval(-3, -1), Interval(2, 4))]
CURVES = [
    x**2, x**3 - 3 * x, 1 / x, 1 / (x**2 - 1), exp(x), log(x), sqrt(x), sin(x),
    cos(2 * x), tan(x), x / (x**2 + 1), Abs(x), x, Integer(3), exp(-x**2),
    log(x - 1), sqrt(4 - x**2), 1 / log(x), asin(x), acos(x), atan(x), sec(x),
    sinh(x), exp(1 / x), x**x, floor(x), x**2 + y, (x + 1) / (x - 1),
    Rational(1, 2)**x, log(sin(x)), acosh(x), atanh(x), x**Rational(1, 3),
]
FAMILIES = [
    (Intersection(FiniteSet(x / 2, x), Interval(0, 1)), [x]),
    (Intersection(FiniteSet(x, x**2), Interval(1, 2)), [x]),
    (Intersection(FiniteSet(x**2 / (x + 2)), Interval(1, oo)), [x]),
    (Intersection(FiniteSet(1 / x), Interval.open(0, 3)), [x]),
    (Intersection(FiniteSet(x - 1, x + 1), Interval(-1, 1)), [x]),
    (Intersection(FiniteSet(x), Interval(0, 1)), [x, y]),
    (Intersection(FiniteSet(x), Interval(0, 1)), []),
]


def solver_wrappers(answers):
    """The solvers that `rsympy_core::polyhooks` stands for, recording."""
    real_solveset = solveset.solveset
    real_inequality = inequalities.solve_univariate_inequality

    def call(name, args, extra, f):
        with nested() as outermost:
            try:
                out = f()
            except Exception as exc:
                if outermost:
                    record(answers, name, args, extra,
                           [f"!{type(exc).__name__}"])
                raise
            if outermost:
                record(answers, name, args, extra,
                       out if isinstance(out, list) else [out])
            return out

    def solve(f, symbol=None, domain=S.Complexes):
        args = [S(f), *([] if symbol is None else [symbol]), domain]
        return call("solveset", args, [],
                    lambda: real_solveset(f, symbol, domain))

    def inequality(expr, gen, relational=True, domain=S.Reals,
                   continuous=False):
        if continuous:
            return real_inequality(expr, gen, relational, domain, continuous)
        return call("solve_univariate_inequality", [expr, gen, domain],
                    [str(relational)],
                    lambda: real_inequality(expr, gen, relational, domain))

    return [
        (solveset, "solveset", solve),
        (inequalities, "solve_univariate_inequality", inequality),
        (decompogen, "decompogen", lambda f, v, real=decompogen.decompogen:
            call("decompogen", [f, v], [], lambda: real(f, v))),
        (decompogen, "compogen", lambda gs, v, real=decompogen.compogen:
            call("compogen", [*gs, v], [], lambda: real(gs, v))),
    ]


@contextlib.contextmanager
def recording_solvers(answers):
    """`recording(answers)` with the solvers' answers as well."""
    saved = []
    with recording(answers):
        for mod, name, wrapper in solver_wrappers(answers):
            saved.append((mod, name, getattr(mod, name)))
            setattr(mod, name, wrapper)
        try:
            yield
        finally:
            for mod, name, f in saved:
                setattr(mod, name, f)


def solver_vectors(answers):
    """`calculus.util` and `calculus.singularities`, whose calls into the
    solvers are recorded in `answers` (see polyrec.py)."""
    monotonic = ["is_increasing", "is_strictly_increasing", "is_decreasing",
                 "is_strictly_decreasing", "is_monotonic"]
    cases = []
    for e, check in itertools.product(PERIODIC, (False, True)):
        cases.append(("periodicity", [e, x, check],
                      lambda e, v, check: periodicity(e, v, check=check)))
    for e, domain in itertools.product(CONVEX, DOMAINS[:3]):
        cases.append(("is_convex", [e, x, domain],
                      lambda e, v, d: bool(is_convex(e, v, domain=d))))
    for i, e in enumerate(CURVES):
        cases.append(("singularities", [e, x, None], singular.singularities))
        # (all domains with every curve would take minutes)
        for domain in (S.Reals, DOMAINS[1 + i % 6]):
            cases.append(("singularities", [e, x, domain],
                          singular.singularities))
            # (both ends of the range that function_range finds)
            end = maximum if domain == S.Reals else minimum
            for f in (continuous_domain, function_range, stationary_points,
                      end):
                cases.append((f.__name__, [e, x, domain], f))
        # (sec takes 6 s here)
        for j, name in enumerate(monotonic if e != sec(x) else ()):
            cases.append((name, [e, DOMAINS[(i + j) % 4], x],
                          getattr(singular, name)))
    for family, variables in FAMILIES:
        cases.append(("not_empty_in", [family, variables],
                      lambda s, vs: not_empty_in(s, *vs)))
    vectors = []
    for op, args, f in cases:
        clear_cache()
        found = {}
        try:
            with recording_solvers(found):
                v = vector(op, args, f)
        except (AssertionError, TypeError):
            continue  # (no lossless encoding)
        if v["out"].get("error") in ("AssertionError", "RecursionError"):
            continue  # (from polyrec, for a new Dummy; from solveset)
        for key, answer in found.items():
            if answers.setdefault(key, answer) != answer:
                break  # (depends on what was asked before)
        else:
            vectors.append(v)
    return vectors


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

    answers = {}
    vectors += solver_vectors(answers)

    write("calculus", vectors,
          __doc__.split("\n\n")[0].replace("\n", " "), polys=to_json(answers))


if __name__ == "__main__":
    main()
