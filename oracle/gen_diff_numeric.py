"""Differential vectors for what functions made by `lambdify` compute with
numpy, mpmath and SymPy, for the data series of `sympy.plotting` and the
numbers behind the plots of `sympy.physics.control`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_numeric.py

Writes oracle/diff/core_numeric.json, replayed by
crates/rsympy-core/tests/diff_numeric.rs. Needs numpy, which only
oracle/suite/requirements-extra.txt installs; without it the file stays as it
is. numpy is told to use the C library, as in oracle/suite/codec.py.

A number of numpy's is `("float64", x)`, `("complex128", re, im)`, `("int64",
n)` or `("bool", b)`, a complex number of Python's `("complex", re, im)` and an
array `("array", dtype, [shape], [numbers])`, a complex one with both parts.
"""

import operator
import os
import random
import sys
import warnings

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"
# (where scipy is installed, `lambdify` would take its functions)
sys.modules["scipy"] = None
try:
    import numpy as np
except ImportError:
    sys.exit(0)

import sympy as sp
from sympy import (Abs, Float, I, Integer, Max, Min, Mod, Piecewise, Product, Rational, Sum,
                   arg, atan2, ceiling, conjugate, cos, cosh, cot, exp, floor, frac, gamma, im, log,
                   oo, pi, re, sec, sign, sin, sinh, sqrt, symbols, tan, tanh, zeta)
from sympy.physics import control
from sympy.physics.control import control_plots
from sympy.plotting import series
from sympy.utilities.lambdify import lambdify

textplot = sys.modules["sympy.plotting.textplot"]

from exprenc import vector, write

warnings.simplefilter("ignore")
np.seterr(all="ignore")
random.seed(20)
x, y, z, u, m = symbols("x y z u m")
VECTORS = []


def show(v):
    """A value as the vectors have it."""
    if isinstance(v, np.ndarray):
        flat = np.ascontiguousarray(v).reshape(-1)
        if v.dtype == complex:
            flat = flat.view(float)
        return ("array", v.dtype.name, list(v.shape), flat.tolist())
    if isinstance(v, np.complex128):
        return ("complex128", float(v.real), float(v.imag))
    if isinstance(v, np.bool_):
        return ("bool", bool(v))
    if isinstance(v, np.generic):
        return (type(v).__name__, v.item())
    if isinstance(v, complex):
        return ("complex", v.real, v.imag)
    if isinstance(v, (list, tuple)):
        return type(v)(show(i) for i in v)
    if isinstance(v, dict):
        return {k: show(i) for k, i in v.items()}
    return v


def read(v):
    """The value that `show` wrote so."""
    if isinstance(v, tuple) and v and isinstance(v[0], str):
        tag, *rest = v
        if tag == "array":
            dtype, shape, numbers = rest
            flat = np.array(numbers, dtype=float if dtype == "complex128" else dtype)
            return (flat.view(complex) if dtype == "complex128" else flat).reshape(shape)
        if tag == "complex":
            return complex(*rest)
        if tag == "complex128":
            return np.complex128(complex(*rest))
        if tag in ("float64", "int64"):
            return getattr(np, tag)(rest[0])
        if tag == "lambda":
            return eval(rest[0], {"np": np})  # noqa: S307
    if isinstance(v, (tuple, list)):
        return type(v)(map(read, v))
    if isinstance(v, dict):
        return {k: read(i) for k, i in v.items()}
    return v


def add(op, args, fn):
    VECTORS.append(vector(op, args, fn))


# ---------------------------------------------------------------------------
# functions


def evaluate(expr, modules, values):
    f = lambdify([s for s, _ in values], expr, modules, dummify=modules == "sympy")
    return show(f(*(read(v) for _, v in values)))


def function(expr, *values, modules=None, names=(x, y, z)):
    values = [(s, show(v)) for s, v in zip(names, values)]
    add("function", (sp.sympify(expr), modules, values), evaluate)


REAL = [0.0, -0.0, 1.0, -1.0, 0.5, -2.5, 3.7, 1e-9, -1e5, 710.0, 1e300, float("inf"), float("nan")]
COMPLEX = [0j, 1 + 0j, -1 + 0j, 1j, -1j, 0.5 - 0.25j, -2.5 + 3j, 1e-9 + 1j, 30 + 40j, -720 + 1j,
           complex(-2, -0.0), complex(1e200, 1e200), complex(0, float("inf"))]
ONE = [sin(x), cos(x), tan(x), exp(x), log(x), sqrt(x), sinh(x), cosh(x), tanh(x), Abs(x), re(x),
       im(x), arg(x), conjugate(x), sign(x), floor(x), ceiling(x), frac(x), cot(x), sec(x)]


def some_real():
    return random.choice([random.uniform(-5, 5), random.uniform(-100, 100), random.gauss(0, 1),
                          random.choice(REAL)])


def some_complex():
    if random.random() < 0.3:
        return random.choice(COMPLEX)
    return complex(some_real(), some_real())


for e in ONE:
    for v in (random.sample(REAL, 3) + [some_real(), some_real()] + random.sample(COMPLEX, 3)
              + [some_complex(), some_complex(), random.randint(-9, 9), 10**30]):
        function(e, v)
    function(e, np.float64(some_real()))
    function(e, np.complex128(some_complex()))
    function(e, np.array([some_real() for _ in range(4)]))
    function(e, np.array([some_complex() for _ in range(4)]))

POWERS = [2, -1, 3, -2, 7, Rational(1, 2), Rational(-1, 2), Rational(5, 3), Float(1.0), Float(-1.0),
          Float(2.5), 120, y]
for n in POWERS:
    for v in (some_real(), some_complex(), random.randint(-3, 3), random.choice(REAL),
              random.choice(COMPLEX), np.float64(some_real()), np.complex128(some_complex()),
              np.array([some_real(), some_real()]), np.array([some_complex(), some_complex()])):
        function(x**n, v, random.choice([2, 0.5, -1.5, 1 + 1j, -2, 0, 0.0]))

TWO = [x + y, x - y, x*y, x/y, x**y, atan2(x, y), Mod(x, y), Max(x, y), Min(x, y), x*y + 1/y,
       Piecewise((x, x < 1), (y, x < 2), (0, True)), Piecewise((x, x > y)), (x < y), (x >= y),
       sin(x)/y + I*x, (1 + x*y)**-2]
for e in TWO:
    kinds = [some_real, some_complex, lambda: random.randint(-4, 4), lambda: np.float64(some_real()),
             lambda: np.complex128(some_complex()), lambda: np.int64(random.randint(-4, 4)),
             lambda: np.array([some_real(), some_real(), some_real()]),
             lambda: np.array([some_complex(), some_complex(), some_complex()])]
    for _ in range(22):
        a, b = random.choice(kinds), random.choice(kinds)
        function(e, a(), b())

for e in [Sum(x**m, (m, 1, 9)), Sum(1/(m + x)**2, (m, 0, 20)), Sum(x*m, (m, 1, y)),
          Sum(x**m*z**y, (y, 0, m), (m, 1, 3)), Product(m + x, (m, 1, 4))]:
    for a in (0.3, 1.5 - 2j, 3, np.float64(0.7), np.array([0.1, 0.2])):
        for b in (4, 2.0):
            function(e, a, b, 0.5)

for e in [Integer(3), pi, sp.E, Rational(1, 3), Float(0.1), oo, I, gamma(x), zeta(x), pi*x, exp(I*x),
          sp.EulerGamma + x, sqrt(2)*x, x + 10**30, sp.Function("f")(x), sp.erf(x)]:
    function(e, 0.7)
    function(e, 0.7 + 0.2j)

for e in ONE + [x**2 + 1/x, pi*x/4, atan2(x, y), log(x)/y, x**y, sqrt(x - 5)]:
    function(e, 0.7, 1.5, modules="sympy")

# the names of the arguments
for s in (sp.Symbol("lambda"), sp.Symbol("a b"), sp.Dummy("t", dummy_index=7), sp.Symbol("x_1")):
    add("function", (s**2 + 1, None, [(s, 1.5)]), evaluate)


# ---------------------------------------------------------------------------
# lambdas


def call(source, values):
    return show(eval(source, {"np": np})(*map(read, values)))  # noqa: S307


for source in ("lambda x: x", "lambda x: 2 * x", "lambda x, y: np.cos(x) * y", "lambda x: 1",
               "lambda x: -x ** 2 + np.pi", "lambda x, y: np.hypot(x, y)", "lambda x: np.rad2deg(x)",
               "lambda x, y: x / y", "lambda x: np.arcsin(x) + np.log10(x) + np.log1p(x)"):
    n = 2 if "y" in source.split(":")[0] else 1
    for v in (0.25, 2, 1 - 2j, np.float64(0.5), np.array([0.1, 0.2, 0.3]), np.array([0, 1])):
        add("lambda", (source, [show(v)] * n), call)
    add("lambda", (source, []), call)


# ---------------------------------------------------------------------------
# series


def discretize(start, end, n, scale, only_integers):
    return show(series.BaseSeries._discretize(read(start), read(end), n, scale, only_integers))


for _ in range(60):
    a, b = some_real(), some_real()
    add("discretize", (a, b, random.choice([0, 1, 2, 3, 7, 12]), "linear", False), discretize)
    add("discretize", (a, b, random.choice([1, 2, 5, 9]), "log", False), discretize)
for a, b in ((0.5, 7.9), (-3.0, 3.0), (5.0, 2.0), (float("nan"), 1.0), (0.0, float("inf"))):
    add("discretize", (a, b, 5, "linear", True), discretize)
for _ in range(12):
    a, b = show(some_complex()), show(some_complex())
    add("discretize", (a, b, random.choice([1, 2, 6]), "linear", False), discretize)
add("discretize", (1.0, 1.0, 4, "linear", False), discretize)
add("discretize", (1.0, 2.0, -1, "linear", False), discretize)
add("discretize", (1.0, 2.0, 2.5, "linear", False), discretize)


def run(name, args, kwargs, steps):
    """What each step gives: an attribute, a method (`get_data()`) or an
    assignment (`("n", 5)`)."""
    out = []
    s = None
    for step in (None, *steps):
        try:
            if s is None:
                s = getattr(series, name)(*read(args), **read(kwargs))
                r = None
            elif isinstance(step, tuple):
                r = setattr(s, step[0], read(step[1]))
            elif step == "str":
                r = str(s)
            elif step.endswith("()"):
                r = getattr(s, step[:-2])()
            elif step == "latex":
                r = s.get_label(True)
            else:
                r = getattr(s, step)
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            r = "error " + type(exc).__name__
            if s is None:
                return [r]
        out.append(show(r))
    return out


def plot(name, args, steps, /, **kwargs):
    add("series", (name, args, kwargs, steps), run)


LINE, LINE2, LINE3 = "LineOver1DRangeSeries", "Parametric2DLineSeries", "Parametric3DLineSeries"
SURFACE, SURFACE3, CONTOUR = "SurfaceOver2DRangeSeries", "ParametricSurfaceSeries", "ContourSeries"
IMPLICIT, LIST = "ImplicitSeries", "List2DSeries"
ABOUT = ["str", "label", "latex", "ranges", "n", "scales", "is_3D", "is_line", "is_interactive"]
square = ("lambda", "lambda x: x**2")

for e, r, kw in [
        (cos(x), (x, -2, 3), {}), (cos(x)/x, (x, 0, 1), {}), (log(x), (x, -1, 1), {}),
        (Integer(4), (x, 0, 1), {}), (gamma(x), (x, 1, 3), {}), (floor(x), (x, -2, 2), {}),
        (sqrt(x), (x, -1 + 2*I, 1 + 2*I), {}), (sin(x), (x, 1, 100), {"xscale": "log"}),
        (cos(x), (x, 0, 9), {"steps": True}), (cos(x), (x, 0, 9), {"only_integers": True}),
        (1/x, (x, -1, 1), {"exclude": [0, 0.5]}), (tan(x), (x, -2, 2), {"detect_poles": True}),
        (u*x, (x, 0, u), {"params": {u: 2}}), (u*x, (x, 0, 1), {}), (x, (x, 0, y), {}),
        (x*y, (x, 0, 1), {}), (arg(exp(I*x)), (x, 0, 20), {"unwrap": True}),
        (3*x, (x, 0, 9), {"unwrap": {"period": 5}}), (x, (x, I, 2), {}), (x, (x, 0, x), {}),
        (square, (x, 0, 2), {}), (square, (x, 0, 2), {"params": {u: 1}}),
        (x**2, (x, 0, 3), {"tx": ("lambda", "lambda t: np.rad2deg(t)")}),
        (x**2, (x, 0, 3), {"tx": 1}), (x, (x, 0, 1), {"params": [1]}),
        (Sum(cos(m*x), (m, 1, y)), (y, 1, 8), {"params": {x: 0.5}}),
        (x, (x, oo, 1), {}), (x, (x, 0, 1), {"modules": "mpmath"}),
        (sin(x)/x, (x, 0, 1), {"modules": "sympy"})]:
    steps = [] if e is square else ABOUT[:]
    plot(LINE, (e, r), [*steps, "get_data()", ("n", 4), "get_data()"], **{"n": 6, **kw})
    plot(LINE, (e, r, None if e is not square else "f"), ["label", "latex"], **{"n": 6, **kw})
# (mpmath's and SymPy's numbers come out as numpy's there)
for e in ONE + [x**2 + 1/x, pi*x/4, atan2(x, 2), log(x)/3, sqrt(x - 1), Rational(1, 3)*x, x**x]:
    for modules in ("mpmath", "sympy", "numpy"):
        plot(LINE, (e, (x, Rational(1, 5), 3)), ["get_data()"], n=4, modules=modules)
for ret in ("real", "imag", "abs", "arg", "other"):
    plot(LINE, (sqrt(x) + I, (x, -3, 3)), ["str", "get_data()"], n=5, **{"return": ret})

for kw in ({}, {"use_cm": False}, {"color_func": ("lambda", "lambda x, y: x * y")},
           {"color_func": ("lambda", "lambda t: t")}, {"is_polar": True}, {"steps": True},
           {"exclude": [1.0]}, {"tp": ("lambda", "lambda t: 2 * t")}, {"color_func": x**2},
           {"color_func": ("lambda", "lambda x, y, t: np.sin(x) + t")}):
    for label in ("", None, "a"):
        plot(LINE2, (cos(x), x**2, (x, 0, 2*pi), label), [*ABOUT, "get_data()", "get_points()"],
             n=5, **kw)
        plot(LINE3, (cos(x), x**2, 1/x, (x, 0, 2), label), [*ABOUT, "get_data()", "_xlim"], n=5, **kw)

for kw in ({}, {"n1": 3, "n2": 4}, {"n": [4, 2]}, {"is_polar": True}, {"yscale": "log"},
           {"color_func": ("lambda", "lambda x, y: x * y")}, {"tz": square},
           {"color_func": x*y, "use_cm": True}, {"surface_color": square}):
    for label in ("", None):
        kw = {"n": 3, **kw}
        plot(SURFACE, (cos(x*y), (x, 1, 2), (y, 1, pi), label), [*ABOUT, "get_data()", "_zlim",
             ("nb_of_points_y", 2), "get_data()", ("nb_of_points_x", 2), "get_data()"], **kw)
        plot(CONTOUR, (x/y, (x, 0, 2), (y, 0, 1), label), [*ABOUT, "get_data()", "is_filled"], **kw)
        plot(SURFACE3, (x*cos(y), x*sin(y), log(x), (x, 0, 2), (y, 0, pi), label),
             [*ABOUT, "get_data()", "_ylim", "get_parameter_meshes()"], **kw)

for e in (x**2 + y**2 - 1, sp.Eq(x, y), x > y, x <= sin(y), sp.And(x > y, y > 0), sp.Ne(x, y), x*u):
    plot(IMPLICIT, (e, (x, -1, 2), (y, -1, 1), None), [*ABOUT, "depth", "adaptive"], n=3)
    if not isinstance(e, (sp.And, sp.Ne)):
        plot(IMPLICIT, (e, (x, -1, 2), (y, -1, 1)), ["get_data()"], n=3, depth=9)
plot(IMPLICIT, (x*u, (x, -1, 2), (y, -1, 1)), ["str", "get_data()"], n=3, params={u: 2})
plot(IMPLICIT, (x*u, (x, -1, 2), (y, -1, 1)), ["str"], n=3, params={u: 2}, adaptive=True)

for a, b, kw in [([1, 2, 3], [4, 5, 6.5], {}), ([1, 2], [3], {}), ([u, 2], [3, u**2], {}),
                 ([u, 2], [3, u**2], {"params": {u: 3}}), ([1, pi], [3, sqrt(2)], {}),
                 ([1, 2, 3], [1, 0, 1], {"use_cm": True, "color_func": ("lambda", "lambda x: x")}),
                 ([1, 2, 3], [1, 0, 1], {"use_cm": True, "color_func": x}),
                 ([1, 2, 3], [1, 0, 1], {"steps": True}), (1, 2, {}), ([1j], [1], {})]:
    plot(LIST, (a, b) if a != [1j] else (show(a), b), ["str", "label", "n", "is_parametric", "get_data()"], **kw)
plot("GenericDataSeries", ("markers", 1, "a"), ["type", "args", "rendering_kw", "get_data()", "is_generic"], c=1)


# ---------------------------------------------------------------------------
# textplot


def lines(expr, a, b, w, h):
    return list(textplot.textplot_str(expr, a, b, w, h))


for e in (x, -x, x**2, sin(x), 1/x, log(x), sqrt(x), Integer(0), Integer(7), Rational(1, 3), I, tan(x),
          exp(x), x*y, 1000*x, x/1000, exp(-x**2), floor(x), x**3 - x, 123456*x**2, -x**2 - 5, gamma(x)):
    for a, b, w, h in ((0, 1, 55, 21), (-3.5, 2, 30, 9), (-10, 10, 21, 6), (1e-3, 1e5, 24, 7)):
        add("textplot", (e, a, b, w, h), lines)


# ---------------------------------------------------------------------------
# numpy's numbers next to SymPy's objects


OPERATORS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "/": operator.truediv,
             "**": operator.pow, "%": operator.mod, "<": operator.lt, ">=": operator.ge,
             "==": operator.eq, "!=": operator.ne}


def operate(sign, a, b):
    return show(OPERATORS[sign](read(a), read(b)))


def substitute(e, v):
    return e.subs(x, read(v)), e.subs({x: read(v)})


for v in (np.float64(0.5), np.float64(-3.0), np.float64("nan"), np.float64("inf"), np.int64(3),
          np.complex128(1 + 2j)):
    v = show(v)
    for e in (x, Float(0.5), Integer(3), pi, x + I, Rational(1, 2), oo):
        for sign in OPERATORS:
            add("operator", (sign, v, e), operate)
            add("operator", (sign, e, v), operate)
    for e in (x**2 + y, sin(x), arg(1/(x*I + 2)), log(Abs(x))):
        add("subs", (e, v), substitute)


# ---------------------------------------------------------------------------
# sympy.physics.control.control_plots


def system(spec):
    """`(num, den)` with the variable x, or the name of a connection and its
    systems."""
    if isinstance(spec[0], str):
        return getattr(control, spec[0])(*map(system, spec[1:]))
    return control.TransferFunction(*spec, x)


def control_data(name, spec, kwargs):
    out = getattr(control_plots, name)(system(spec), **kwargs)
    if name.endswith("_expr"):
        return tuple(e.subs(out[-1], Rational(3, 7)) for e in out[:-1])
    return show(out)


SYSTEMS = [(Integer(1), x**2 + 0.5*x + 2), (x, 6*x**2 + 3*x + 1), (x, x**3 - 1), (Integer(10), x**3),
           (Integer(5), x**2 + (2 + I)*x + 10), (Integer(1), Integer(1)), (Integer(0), x + 1),
           (x**3 + 100*x, (x + 1)**5), (Integer(1), (x + 1)**7), (Integer(1), x**2 + 4),
           ("Series", (Integer(1), x - 5), (x, x + 2)), ("Parallel", (Integer(1), x), (x, x + 3)),
           ("Feedback", (Integer(2), x + 1), (x, x + 4)), (exp(-x), x + 1), (y, x + 1)]
BODE = ["bode_magnitude_numerical_data", "bode_phase_numerical_data"]
for spec in SYSTEMS:
    for name in ("nyquist_plot_expr", "nichols_plot_expr"):
        add("control", (name, spec, {}), control_data)
    for kw in ({}, {"freq_unit": "Hz"}, {"initial_exp": 0, "final_exp": 1}):
        for name in BODE:
            add("control", (name, spec, {"n": 12, **kw}), control_data)
    for kw in ({"phase_unit": "deg"}, {"phase_unwrap": False}, {"phase_unit": "deg", "freq_unit": "Hz"}):
        add("control", (BODE[1], spec, {"n": 25, "initial_exp": -1, "final_exp": 2, **kw}), control_data)
for name in BODE:
    add("control", (name, SYSTEMS[0], {"freq_unit": "hz"}), control_data)
    add("control", (name, SYSTEMS[0], {"xscale": "log"}), control_data)
    add("control", (name, ("TransferFunctionMatrix",), {}), control_data)
add("control", (BODE[1], SYSTEMS[0], {"phase_unit": "degree"}), control_data)
for name in ("impulse_response", "step_response", "ramp_response"):
    for spec in SYSTEMS[-2:]:
        add("control", (name + "_numerical_data", spec, {}), control_data)
    add("control", (name + "_numerical_data", SYSTEMS[0], {"lower_limit": -1}), control_data)
add("control", ("ramp_response_numerical_data", SYSTEMS[0], {"slope": -0.1}), control_data)
for spec in SYSTEMS[-2:]:
    add("control", ("pole_zero_numerical_data", spec, {}), control_data)

write("numeric", VECTORS, __doc__.splitlines()[0])
