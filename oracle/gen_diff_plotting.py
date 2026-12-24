"""Differential vectors for sympy.plotting: the interval arithmetic
(`intervalmath`), the arguments of the plot functions (`utils`) and the
translation of expressions to code (`experimental_lambdify`).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_plotting.py

Writes oracle/diff/core_plotting.json, replayed by
crates/rsympy-core/tests/diff_plotting.rs. It needs numpy
(oracle/suite/requirements-extra.txt); without it the file is left alone.

An interval is written `("I", start, end, is_valid)`, an intervalMembership
`("M", a, b)`, a Tuple that holds Python objects `("T", item, ...)`, a class
`("C", path)`, a set `("S", item, ...)`.
"""

import importlib.util
import operator
import os
import random
import sys

# As the suite's recordings (see oracle/suite/codec.py): the C library's
# functions instead of numpy's own, which depend on the CPU.
os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"

import sympy as sp  # noqa: E402
from sympy import Eq, FiniteSet, ImageSet, Lambda, S, Tuple, cos, sin, symbols  # noqa: E402

from exprenc import enc, vector, write  # noqa: E402

VECTORS = []
INF, NAN = float("inf"), float("nan")
FUNCTIONS = ["Abs", "exp", "log", "log10", "atan", "sin", "cos", "tan", "sqrt", "sinh", "cosh",
             "tanh", "asin", "acos", "ceil", "floor", "acosh", "asinh", "atanh"]
x, y, z, u = symbols("x y z u")
f = sp.Function("f")
SIN = ("C", "sympy.functions.elementary.trigonometric.sin")


def read(v):
    from sympy.plotting.intervalmath import interval
    from sympy.plotting.intervalmath.interval_membership import intervalMembership
    if isinstance(v, tuple) and v and v[0] in ("I", "M", "T", "S", "C"):
        tag, *items = v
        if tag == "C":
            return getattr(sp, items[0].rsplit(".", 1)[1])
        if tag == "I":
            return interval(*items[:2], is_valid=items[2])
        if tag == "M":
            return intervalMembership(*items)
        if tag == "S":
            return set(map(read, items))
        return Tuple(*map(read, items), sympify=False)
    if isinstance(v, (tuple, list)):
        return type(v)(map(read, v))
    return v


def show(v):
    name = type(v).__name__
    if name == "interval":
        return ("I", v.start, v.end, v.is_valid)
    if name == "intervalMembership":
        return ("M", *v._wrapped)
    if isinstance(v, Tuple) and v and isinstance(v[0], sp.Dummy):
        return ("dummy", *v[1:])  # (its number is random)
    if isinstance(v, Tuple) and not all(isinstance(a, sp.Basic) for a in v.args):
        return ("T", *map(show, v.args))
    if isinstance(v, type):
        return ("C", f"{v.__module__}.{v.__qualname__}")
    if isinstance(v, (set, frozenset)):
        return ("S", *sorted(v, key=enc))
    if isinstance(v, (tuple, list)):
        return type(v)(map(show, v))
    return v


def push(op, args, fn, **params):
    VECTORS.append(vector(op, args, lambda *a: show(fn(*map(read, a))), **params))


def call(path, *args, **kw):
    """`path(*args, **kw)`"""
    module, name = path.rsplit(".", 1)
    fn = getattr(importlib.import_module(f"sympy.plotting.{module}"), name)
    # (the last argument holds the keywords)
    push("call", [*args, kw], lambda *a: fn(*a[:-1], **a[-1]), path=f"sympy.plotting.{path}")


OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "/": operator.truediv,
       "**": operator.pow, "<": operator.lt, "<=": operator.le, ">": operator.gt,
       ">=": operator.ge, "==": operator.eq, "!=": operator.ne, "&": operator.and_,
       "|": operator.or_, "^": operator.xor}


def op(sign, a, b):
    push("op", [a, b], OPS[sign], sign=sign)


def intervals(rng):
    call("intervalmath.interval_arithmetic.interval", 1)
    for args in ([], [1, 2, 3], [2, 1], [1.5, True], ["1", "2"], ["2", 1], [None], [x], [S(1), S(3)],
                 [0.0, -0.0], [-0.0, 0.0], [NAN, 1.0], [1.0, NAN], [INF, -INF], [10**400], [2**70, 1],
                 [("I", 1.0, 2.0, None)], [("I", 1.0, 2.0, True), 3], [2**53 + 1]):
        call("intervalmath.interval_arithmetic.interval", *args)
    call("intervalmath.interval_arithmetic.interval", 1, 2, is_valid=None)
    call("intervalmath.interval_arithmetic.interval", 1, 2, is_valid=0, other=5)

    some = [("I", 1.0, 2.0, True), ("I", -1.5, 0.25, True), ("I", 0.0, 3.0, None),
            ("I", -4.0, -2.0, False), ("I", 2.0, 2.0, True), ("I", -INF, 5.0, True),
            ("I", -3.0, -0.5, True)]
    others = [0, 2, -1.5, True, 2.0, 0.5, -2, 10**400, INF, "a", None, x, S(2), ("M", True, None)]
    for a in some:
        push("attr", [a], lambda o: o.mid, name="mid")
        push("attr", [a], lambda o: o.width, name="width")
        push("text", [a], str, name="str")
        push("text", [a], repr, name="repr")
        push("neg", [a], operator.neg)
        for b in (0, 1, 1.5, INF, NAN, some[0], some[4]):
            push("in", [b, a], lambda b, a: b in a)
    push("in", [None, some[0]], lambda b, a: b in a)
    push("text", [("I", NAN, 1e300, True)], str, name="str")
    push("text", [("I", -0.0, 2.0000005, True)], str, name="str")
    for sign in list(OPS)[:11]:
        for a in some:
            for b in rng.sample(some, 3 if sign != "**" else 2):
                op(sign, a, b)
        for b in others:
            # (two of the intervals for each: a vector for each branch)
            op(sign, rng.choice(some), b)
            op(sign, b, rng.choice(some[:2]))
            if sign == "**":
                op(sign, some[4], b)
                op(sign, b, some[4])
    for power in (0, 1, 2, 3, -1, -2, 2.0, 3.0, 0.5, -0.5, 1 / 3, 2 / 3, 5 / 3, 0.1, 0.3, 2.5, 7, 400,
                  5000, 2**70, NAN, INF):
        for a in (some[0], some[1], some[3], some[6], ("I", -2.0, 2.0, True)):
            op("**", a, power)
    for base in (0, 0.0, 2, 1.5, -2, -2.5, 10):
        for a in (some[0], some[1], some[4], some[3], ("I", 1 / 3, 1 / 3, True), ("I", 0.5, 0.5, True),
                  ("I", 3000.0, 4000.0, True)):
            op("**", base, a)


def functions(rng):
    cases = [0, 1, -1, 0.5, 2, -3, True, 2**64 - 1, 2**64, -2**63 - 1, 10**400, INF, NAN, "a", None,
             x, S(1)]
    spans = [("I", 0.25, 0.75, True), ("I", -0.5, 0.5, True), ("I", -2.0, 0.5, True),
             ("I", 0.5, 2.0, True), ("I", 1.0, 3.0, True), ("I", -5.0, -3.0, True),
             ("I", 0.25, 0.75, None), ("I", 0.25, 0.75, False), ("I", 1.5, 2.5, None),
             ("I", 0.0, 0.0, True), ("I", -INF, INF, True), ("I", 1.0, 1.0, True),
             ("I", -1.0, 1.0, True), ("I", 0.0, 1.0, True), ("I", -1.0, -1.0, True)]
    for name in FUNCTIONS:
        for a in rng.sample(cases, 9) + spans:
            call(f"intervalmath.lib_interval.{name}", a)
        for _ in range(7):
            a, b = sorted((rng.uniform(-1, 1), rng.uniform(-1, 1)))
            call(f"intervalmath.lib_interval.{name}", ("I", a, b, True))
        for _ in range(7):
            size = 10 ** rng.uniform(-9, 9)
            a, b = sorted((size * rng.uniform(0.5, 1), size * rng.uniform(0.5, 4)))
            call(f"intervalmath.lib_interval.{name}", ("I", a, b, True))
    for name in ("sin", "cos", "tan"):
        for _ in range(15):
            a = rng.uniform(-10, 10)
            call(f"intervalmath.lib_interval.{name}", ("I", a, a + rng.uniform(0, 7), True))
        call(f"intervalmath.lib_interval.{name}")
        call(f"intervalmath.lib_interval.{name}", 1, 2)
    for name in ("imin", "imax"):
        for args in ([], [1], [1, 2.5, -3], [spans[0], 0.5], [spans[7]], [spans[6]],
                     [spans[6], spans[7]], [spans[2], spans[4], spans[7]], [1, "a"], [x, 1],
                     [1, 1.0, True], [spans[7], 3], [NAN, 1], [1, NAN]):
            call(f"intervalmath.lib_interval.{name}", *args)


def memberships():
    truths = [True, False, None]
    pairs = [("M", a, b) for a in truths for b in truths]
    for i, a in enumerate(pairs):
        push("text", [a], str, name="str")
        push("invert", [a], operator.invert)
        push("list", [a], list)
        push("len", [a], len)
        for sign in ("&", "|", "^", "==", "!="):
            for b in pairs[i % 2::2]:
                op(sign, a, b)
        for name in ("And", "Or"):
            for b in pairs[i % 2::2]:
                call(f"intervalmath.lib_interval.{name}", a, b)
            call(f"intervalmath.lib_interval.{name}", tuple(a[1:]))
    for name in ("And", "Or"):
        call(f"intervalmath.lib_interval.{name}")
        call(f"intervalmath.lib_interval.{name}", *pairs[:4])
        call(f"intervalmath.lib_interval.{name}", (1, 0), (True, True))
        call(f"intervalmath.lib_interval.{name}", 1, 2)
    m = pairs[1]
    for sign in ("&", "|", "^", "==", "!=", "<", "+"):
        for b in (1, None, "a", (True, False), (True,), [True, False], x, ("I", 1.0, 2.0, True)):
            op(sign, m, b)
            op(sign, b, m)
    for i in (0, 1, -1, -2, 2, -3, "a", None, True):
        push("getitem", [m, i], operator.getitem)
    call("intervalmath.interval_membership.intervalMembership", 1, x)
    call("intervalmath.interval_membership.intervalMembership", 1)
    push("text", [("M", 1.5, "a")], str, name="str")
    op("&", ("M", 1, 0), ("M", 2.5, "a"))


def utils():
    i = sp.Indexed("a", 1)
    n = symbols("n", integer=True)
    r = lambda s, a=0, b=1: Tuple(s, a, b)  # noqa: E731
    for e in (x, x + y, [x, y * z], (f(x), y), f(x) + i, i * x, [i + y, f(x)], [], S(1), SIN, [SIN, x],
              Eq(x, y), ("S", x, x + z), [x, "a"], None, sin(x)):
        call("utils._get_free_symbols", e)
    twenty = Lambda(n, n * sp.pi)
    for sol in (ImageSet(twenty, S.Integers), FiniteSet(1, 2), S.Reals, S.EmptySet,
                sp.Union(ImageSet(twenty, S.Integers), ImageSet(Lambda(n, n + sp.pi / 3), S.Naturals)),
                ImageSet(Lambda(n, 2 * n), S.Naturals0), x, 1):
        call("utils.extract_solution", sol)
        call("utils.extract_solution", sol, 3)
    call("utils.extract_solution", ImageSet(twenty, S.Integers), 0)
    call("utils.extract_solution", ImageSet(twenty, S.Integers), n=2)
    for a in (x, 1, "x", "xy", (1, 2.5), [x, "a", {x: 1}], (x, (x, 0, 1), "a$"), [("a",), (1, ("b", 2))],
              (None, True), (SIN, x), {x: 1}, [[1, [2, [3]]]], [(x, {1: 2})], (), Eq(x, 1), [Eq(x, 1)],
              Tuple(x, 1), [Tuple(x, 1), r(x)], [("I", 1.0, 2.0, True)], ["x + 1", ()], None):
        call("utils._plot_sympify", a)
    for args in ([x], [], 1), ([x, y], [r(x)], 2), ([x, y], [], 1), ([x], [r(x), r(y)], 1), \
            ([x], [r(x), r(x)], 2), ([x], [r(y)], 1), ([x + y], [r(y, 2, 3), r(x)], 2), \
            ([x + y], [r(y), r(z)], 2), ([S(1)], [], 0), ([x], [(x, 1, 2)], 1), ([f(x)], [], 1), \
            ([f(x), y], [r(f(x))], 1), ([i], [], 1), (x, [], 1), ([SIN], [r(x)], 1), ([x], (), 1), \
            ([x], (r(x),), 1), ([1], [], 1), ([x], [1], 1), ([x, y], [], 1, "", {y: 1}), \
            ([x, y], [], 1, "", {}), ([x], [], 0, "", {x: 2}), ([x], [], 1, "a", None):
        call("utils._create_ranges", *args)
    for a in (r(x), Tuple(x, 1), (x, 0, 1), r(x, y, 1), r(1, 2, 3), ("T", x, "a", 1), ("T", x, S(1), S(2)),
              ("T", "x", S(1), S(2)), ("T", x, S(1), "a"), ("T", x, S(1), 2), x, None, r(x, S.Infinity, sp.pi)):
        call("utils._is_range", a)
    kw = {"color": "red"}
    for a in ([], [x], [x, r(x), "l"], [x, y, r(x), r(y), kw, "a", "b"], [x, None, "a"], [r(x), kw, {}],
              [1, (x, 1, 2)]):
        call("utils._unpack_args", *a)
    for args in ([], 1, 1), ([x], 1, 1), ([x, x**2], 1, 1), ([x, x**2], 2, 1), \
            ([cos(x), sin(x), "test", kw], 2, 1), ([x, r(x), "a"], 1, 1), ([x + y, r(x), r(y)], 1, 2), \
            ([x, x**2, x**3, r(x)], 2, 1), ([x, x**2, r(x)], 3, 1), ([Eq(x, 1)], 1, 1), \
            ([sp.And(x > 1, x < 3)], 1, 1), ([Tuple(x, r(x)), Tuple(x**2, r(x, 1, 5))], 1, 1), \
            ([("T", x, r(x), "a"), ("T", x**2, "b", kw)], 1, 1), ([Tuple(x, x + 1), Tuple(x, 1, r(x))], 2, 1), \
            ([Tuple(x, x + 1), r(x), "l", kw], 2, 1), ([Tuple(x), "l"], 1, 1), ([Tuple(x), ""], 1, 1), \
            ([Tuple(x), "l", {"a": 1, "b": 2}], 1, 1), ([Tuple(x), Tuple(x), "l", {}], 1, 1), \
            ([("T", x, "")], 1, 1), ([("T", x, ""), "l"], 1, 1), ([SIN, r(x)], 1, 1), ([SIN], 1, 1), \
            ([("T", SIN, r(x), "a")], 1, 1), ([Tuple(x + y)], 1, 1), ([x + y], 1, 1), \
            ([Tuple(x)], 2, 1), ([r(x)], 1, 1), (["a"], 1, 1), ([1, x], 1, 1), ((x, r(x)), 1, 1), \
            ([Tuple(x, r(x)), r(x, 5, 6)], 1, 1), ([x, x + 1, r(x)], 3, 1), ([Tuple(x * y, r(x), r(y))], 1, 2), \
            ([Tuple(x * y, r(x)), r(y)], 1, 1), ([(x, r(x)), [x, "k"]], 1, 1):
        call("utils._check_arguments", *args)
    call("utils._check_arguments", [x * u], 1, 1, params={u: 1})
    call("utils._check_arguments", [Tuple(x * u)], 1, 1, params={u: 1}, other=2)


def lambdify(syms, e, flags=(), at=()):
    """The translated code, and what it answers for the arguments `at`."""
    from sympy.plotting.experimental_lambdify import experimental_lambdify

    def fn(syms, e, flags, at):
        function = experimental_lambdify(syms, e, **dict.fromkeys(flags, True))
        return [function.eval_str] + ([function(*at)] if at else [])
    push("lambdify", [syms, e, list(flags), list(at)], fn)


def lambdas():
    modes = [[], ["use_interval"], ["use_np"], ["use_python_math"], ["use_python_cmath"],
             ["use_evalf"], ["use_evalf", "float_wrap_evalf"], ["use_evalf", "complex_wrap_evalf"],
             ["use_python_math", "use_evalf", "float_wrap_evalf"], ["use_np", "complex_wrap_evalf"]]
    exp, pi, E, I, oo = sp.exp, sp.pi, sp.E, sp.I, sp.oo
    piece = sp.Piecewise((x, x < 1), (sin(x), True))
    for e in (x, S(3), x + y * pi, sin(x)**2 + cos(2 * x * y), sp.Max(x, 5, y), sp.Min(x, sin(y)),
              abs(x), exp(x) + E, E**(x * I) + I, oo, Eq(x, y), sp.Ne(x, sin(y)), sp.And(x < y, y > 1),
              sp.Or(x < 1, Eq(sin(x), y)), sp.gamma(x + 1) * sin(sin(x)), sp.log(x) / sp.sqrt(x),
              sp.zeta(x) + sp.LambertW(cos(x)), sp.asin(x) + sp.ceiling(y) - sp.floor(x), f(x), f(sin(x), y),
              piece, sp.Integral(x, (x, 0, y)), symbols("pivot") + x, symbols("I_1") * x, sp.zoo, S(1) / 3 * x,
              S("0.5") * x, sp.besselj(0, x), sp.sec(x), sp.sign(x), sp.erf(x) * sp.re(y), sp.GoldenRatio * x):
        for flags in modes:
            lambdify([x, y], e, flags)
    ranges = [("I", 0.5, 1.5, True), ("I", 1.0, 2.0, True)]
    for e in (x + y, x * y - 2, sin(x) + y, sp.sqrt(x) / y, exp(x) - y, x**2 + y**2 < 2, Eq(x, y),
              sp.And(x < y, y > 1), sp.Or(x < 1, y > 5), sp.Not(x < y), sp.Max(x, y), abs(x) - pi, S(2),
              sp.ceiling(x) + sp.floor(y), sp.tan(x), sp.acosh(x), sp.gamma(x), sp.Ne(x, y)):
        lambdify([x, y], e, ["use_interval"], ranges)
        lambdify([y, x], e, ["use_interval"], ranges)
    for at in ((S(1), S(2)), (1, 2), (2.5, 0.5), (x, y), (S(1),), (1, 2, 3)):
        for e in (x + y, sp.Max(x, y), x < y, Eq(x, y), sin(x) * y, sp.sqrt(x) + y, abs(x), pi * x):
            lambdify([x, y], e, [], at)
            lambdify([x, y], e, ["use_evalf"], at)
    lambdify([x, 1], x)
    lambdify([x], x + y)
    lambdify([x], x + y, [], (1,))
    lambdify([], x)
    lambdify([symbols("x1"), symbols("x0")], symbols("x0") + 2 * symbols("x1"))
    lambdify([symbols("x-3")], symbols("x-3") + 1, [], (1,))


def main():
    if importlib.util.find_spec("numpy") is None:
        print("no numpy here: oracle/diff/core_plotting.json is left as it is", file=sys.stderr)
        return
    # (glibc has two versions of exp, sin, ...: with and without the CPU's
    # FMA instructions, which differ for one input in a thousand. With this
    # seed there is no such input.)
    rng = random.Random(2)
    intervals(rng)
    functions(rng)
    memberships()
    utils()
    lambdas()
    write("plotting", VECTORS, __doc__)


if __name__ == "__main__":
    main()
