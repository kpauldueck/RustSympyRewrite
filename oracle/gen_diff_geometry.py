"""Differential vectors for `sympy.geometry`'s entity.py, point.py, line.py,
plane.py and util.py: every method, property and operator, on entities chosen
at random with a fixed seed.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_geometry.py

Writes oracle/diff/core_geometry.json, replayed by
crates/rsympy-core/tests/diff_geometry.rs. The op `eval` is Python source,
evaluated by both sides with the names of `LOCALS`; `text` is the same with
the answer's (`srepr`, `sstr`, `latex`). Answers that need SymPy's general
`simplify` or `solve` are kept: rsympy says that it has not ported those.
Codes that put entities in Python sets are run with six hash seeds, and
kept if the answers agree.
"""

import json
import os
import random
import signal
import subprocess
import sys
import warnings

import sympy as sp
from sympy import Basic, Dummy, Symbol, latex, srepr, sstr
from sympy.geometry import plane, point, util

from exprenc import _Encoder, fresh_state, vector, write

warnings.simplefilter("ignore")
R = random.Random(int(os.environ.get("GEO_SEED", "20251223")))
COUNT = float(os.environ.get("GEO_COUNT", "0.65"))

LOCALS = {n: getattr(sp, n) for n in dir(sp) if not n.startswith("_")}
LOCALS.update(
    x=Symbol("x"), y=Symbol("y"), z=Symbol("z"), t=Symbol("t"),
    a=Symbol("a"), b=Symbol("b"), r=Symbol("r", real=True),
    u=Symbol("u", real=True), p=Symbol("p", positive=True),
    idiff=util.idiff, are_coplanar=util.are_coplanar, find=util.find)


def text(e):
    return _Encoder({"order": "none"}).doprint(e)


class Drop(Exception):
    pass


def val(o):
    if isinstance(o, Basic):
        if o.atoms(Dummy):
            raise Drop
        return text(o)
    if isinstance(o, dict):
        return {val(k): val(v) for k, v in o.items()}
    if isinstance(o, tuple):
        return tuple(map(val, o))
    if isinstance(o, list):
        return list(map(val, o))
    if isinstance(o, (set, frozenset)):
        return ["set"] + sorted(map(repr, map(val, o)))
    if o is None or type(o) in (bool, int, float, str):
        return o
    raise Drop


# (SymPy takes seconds or minutes for these, in simplify or solve)
SLOW = {
    'Line(Point(S(1)/2, 0), Point(S(-3)/2, 0)).equals(Ray(Point(S(1)/2, -1), angle=r))',
    'Line.are_concurrent(Ray(Point(1, 5), Point(0, 3)), Ray(Point(2, 3), Point(1, S(-3)/2)), Segment(Point(S(1)/2, 1), Point(1, 4)), Line(Point(4, S(-3)/2), Point(0, 0)), Ray(Point(1, 2), angle=2))',
    "Plane(Point(0, 0, 1), (S(1)/2, 2, 4), Point(3, 3, S(1)/2)).parameter_value(Point(3, -2, 'a'), x)",
    'Plane(Point(1.25, 3, x + 1), normal_vector=(x + 1, 2, 2)).parameter_value(Point(4, -1, -2), x)',
    'Plane.are_concurrent(Plane(Point(1, S(1)/2, S(-3)/2), Point(r, a, 1.25), (S(1)/2, 0, -1)), Plane(Point(S(1)/2, 4, S(1)/2), normal_vector=(S(1)/2, S(-3)/2, 3)), Plane(Point(5, 3, 2), normal_vector=(1, -1, 0)), Plane(Point(3, 3, 2), normal_vector=(0, -2, -1)))',
    'Ray(Point(4, 1), angle=r) ^ Point(0, 1)',
    'Ray(Point(4, S(1)/2), angle=r).slope',
    'Ray(Point(x + 1, S(1)/2), Point(5, 0)).is_subset(Segment((0, 1), Point(-2, -2)))',
    'Segment(Point(-2, S(-3)/2), Point(3, 5)).intersection(Line((3, 2*r), Point(-2, 4)))',
    'Segment(Point(x + 1, 4), Point(S(1)/2, 1)).intersection(Line(Point(p, 2), Point(2, 1.25)))',
    'are_coplanar(Ray(Point(3, S(1)/2), Point(3, 5)), Line((S(-3)/2, sqrt(2)), Point(4, 2)), Ray(Point(0, -1), Point(-1, 4)), Ray(Point(4, 5), angle=r))',
    'intersection(Line(Point(2, 1), Point(0, 3)), Ray(Point(-2, 2), Point(S(1)/2, -2)), Ray((2, -2), angle=r), Ray(Point(S(-3)/2, S(-3)/2), Point(0, -2, S(1)/2)), pairwise=True)',
    'intersection(Line(Point(S(-3)/2, S(1)/2), Point(1, 4)), Segment(Point(5, pi), Point(0, r)), Ray(Point(S(-3)/2, 0), angle=pi), pairwise=True)',
    'intersection(Segment(Point(1, 0), Point(0, S(1)/2)), Ray(Point(0, 0), Point(0, S(-3)/2)), Ray(Point(S(-3)/2, 5), Point(0, S(1)/2)), Line(Point(1, -2), slope=S(1)/2), Ray(Point(-2, -2), angle=1), pairwise=True)',
}


class TooLong(BaseException):
    pass


def alarm(*_):
    raise TooLong("add this code to SLOW")


signal.signal(signal.SIGALRM, alarm)
SEEN = set()
VECTORS = []
CODES = []


def answer(out):
    if isinstance(out, Exception):
        raise out
    return out


def add(code, op="eval"):
    if (op, code) in SEEN or code in SLOW:
        return
    SEEN.add((op, code))
    fresh_state()
    signal.setitimer(signal.ITIMER_REAL, 60)
    try:
        out = eval(code, {}, LOCALS)
        if op == "text":
            out = [srepr(out), sstr(out), latex(out)]
        out = val(out)
    except Drop:
        return
    except TooLong:
        print(code, file=sys.stderr)
        raise
    except Exception as e:
        # (a bug of Python's kind: which one is still the answer)
        out = e
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    VECTORS.append(vector(op, [code], lambda _: answer(out)))
    CODES.append(code)


# ---------------------------------------------------------------------------
# the pool, as source

SMALL = ["0", "0", "1", "1", "2", "-1", "-2", "3", "4", "5", "S(1)/2", "S(-3)/2"]
ODD = ["sqrt(2)", "0.5", "pi", "x", "r", "p", "2*r", "x + 1", "1.25", "a", "0.1"]
WILD = ["I", "oo", "zoo", "nan", "'a'", "None", "1 + 2*I"]


def num():
    k = R.random()
    return R.choice(SMALL if k < 0.88 else ODD if k < 0.99 else WILD)


def coords(n):
    if R.random() < 0.6:
        return ", ".join(R.choice(SMALL) for _ in range(n))
    return ", ".join(num() for _ in range(n))


def pt(n):
    k = R.random()
    if k < 0.85:
        return f"Point({coords(n)})"
    if k < 0.97:
        return f"({coords(n)})"
    return f"Point({coords(5 - n)})"


def linear(n):
    kind = R.choice(["Line", "Ray", "Segment"])
    k = R.random()
    if k < 0.8 or kind == "Segment":
        return f"{kind}({pt(n)}, {pt(n)})"
    if n == 3:
        return f"{kind}({pt(3)}, direction_ratio=[{coords(3)}])"
    if kind == "Line":
        s = R.choice(["0", "1", "oo", "-2", "S(1)/2", "sqrt(2)", "r"])
        return f"Line({pt(2)}, slope={s})"
    s = R.choice(["0", "pi/4", "pi/2", "pi", "-pi/2", "pi/3", "1", "2", "5*pi/4", "3*pi/2", "7*pi/4", "r"])
    return f"Ray({pt(2)}, angle={s})"


def plane_():
    if R.random() < 0.6:
        return f"Plane({pt(3)}, normal_vector=({coords(3)}))"
    return f"Plane({pt(3)}, {pt(3)}, {pt(3)})"


def any_(n=None):
    n = n or R.choice([2, 2, 3])
    k = R.random()
    if k < 0.3:
        return pt(n)
    if k < 0.93 or n == 2:
        return linear(n)
    return plane_()


def related(n):
    """Two lines with something in common."""
    p1, p2 = (f"Point({', '.join(R.choice(SMALL) for _ in range(n))})" for _ in "ab")
    ks = ["0", "1", "2", "-1", "S(1)/2", "S(1)/3", "3"]
    on = lambda: f"{p1} + ({p2} - {p1})*({R.choice(ks)})"  # noqa: E731
    kinds = ["Line", "Ray", "Segment"]
    first = f"{R.choice(kinds)}({p1}, {p2})"
    k = R.random()
    if k < 0.45:
        return first, f"{R.choice(kinds)}({on()}, {on()})"
    if k < 0.7:
        return first, f"{R.choice(kinds)}({on()}, {pt(n)})"
    if k < 0.85:
        return first, on()
    d = f"Point({', '.join(R.choice(SMALL) for _ in range(n))})"
    return first, f"{R.choice(kinds)}({p1} + {d}, {p2} + {d})"


OTHER = ["1", "x", "0.5", "S.Reals", "FiniteSet(1, 2)", "FiniteSet(Point(1, 2), 3)", "'a'", "None",
         "[1, 2]", "(1, 2, 3)", "Interval(0, 1)", "S.EmptySet", "S.UniversalSet", "S.true", "Tuple(1, 2)"]

LINEAR1 = [
    "angle_between", "smallest_angle_between", "closing_angle", "contains", "distance", "equals", "encloses",
    "encloses_point", "intersection", "is_parallel", "is_perpendicular", "is_similar", "parallel_line",
    "perpendicular_line", "perpendicular_segment", "perpendicular_bisector", "projection", "reflect",
    "bisectors", "is_subset", "union", "intersect", "is_disjoint", "is_superset"]
LINEAR0 = [
    "bounds", "ambient_dimension", "args", "points", "p1", "p2", "direction", "length", "slope",
    "coefficients", "source", "xdirection", "ydirection", "zdirection", "midpoint", "direction_ratio",
    "direction_cosine", "free_symbols", "is_empty", "is_finite_set", "is_open", "func", "nope",
    "equation()", "equation(x='a', y='b')", "arbitrary_point()", "arbitrary_point('u')", "arbitrary_point(x)",
    "plot_interval()", "plot_interval('s')", "perpendicular_bisector()", "random_point(1)", "random_point(seed=20)",
    "_svg()", "_repr_svg_()", "_svg(2.0, '#ff0000')", "n()", "n(3)", "subs(x, 1)", "subs(r, 2)", "subs({r: 1, x: y})",
    "translate(1, 2)", "translate(x)", "translate()", "scale(2, 3)", "scale(2, 3, (1, 1))", "scale()",
    "rotate(pi/2)", "rotate(pi)", "rotate(pi/2, (1, 1))", "rotate(pi/4)", "boundary", "measure", "inf",
    "is_number", "is_commutative", "has(x)", "atoms(Symbol)", "xreplace({x: y})"]
POINT1 = [
    "distance", "taxicab_distance", "canberra_distance", "dot", "midpoint", "intersection", "equals",
    "encloses", "is_scalar_multiple", "is_collinear", "is_concyclic", "direction_ratio", "direction_cosine",
    "are_collinear", "are_coplanar", "__add__", "__sub__", "is_similar", "reflect"]
POINT0 = [
    "x", "y", "z", "args", "coordinates", "origin", "orthogonal_direction", "unit", "is_zero", "is_nonzero",
    "length", "bounds", "ambient_dimension", "free_symbols", "n()", "n(4)", "subs(x, 2)", "subs(r, S(1)/2)",
    "translate(1, 2)", "translate(1)", "translate(1, y=x)", "scale(2, 2)", "scale(2, 3, (1, 1))",
    "rotate(pi/2)", "rotate(pi)", "rotate(pi/2, (1, 1))", "rotate(pi/6)", "is_number", "nope",
    "arbitrary_point()", "func", "is_real", "has(r)"]
PLANE1 = [
    "angle_between", "contains", "distance", "equals", "encloses", "intersection", "is_coplanar", "is_parallel",
    "is_perpendicular", "is_similar", "parallel_plane", "perpendicular_line", "perpendicular_plane",
    "projection", "projection_line", "reflect"]
PLANE0 = [
    "p1", "normal_vector", "args", "ambient_dimension", "bounds", "equation()", "equation(x, y, z)",
    "arbitrary_point()", "arbitrary_point(x)", "arbitrary_point(x, y)", "perpendicular_plane()", "free_symbols",
    "random_point(3)", "n()", "subs(x, 1)", "translate(1, 2)", "scale(2)", "rotate(pi)", "nope"]


def many(n, f, *args):
    return ", ".join(f(*args) for _ in range(n))


def scaled(n):
    return max(1, int(n*COUNT))


def generate():
    for cls in ("Point", "Point2D", "Point3D"):
        for c in ["", "1", "1, 2", "1, 2, 3", "1, 2, 3, 4", "(1, 2)", "[1, 2, 3]", "Point(1, 2)", "Point(1, 2, 3)",
                  "1, 2, dim=3", "1, 2, 3, dim=2", "(1, 2, 0), dim=2", "1, 2, 3, on_morph='error'",
                  "(1, 2, 3), dim=2, on_morph='error'", "(1, 2), dim=3, on_morph='nope'", "0, 0, dim=4",
                  "0.1, 0.25", "0.1, 0.25, evaluate=False", "I, 1", "2 + I, 3 + 0*I", "x, y", "'a', 1", "x",
                  "Line((0, 0), (1, 1))", "{1, 2}", "FiniteSet(3, 4)", "None", "oo, 1", "sqrt(2), pi",
                  "dim=3", "(), dim=2", "x**2, 1/x", "0.5*x, 1", "1, 2, 3, 0", "Tuple(1, 2)", "nan, 0"]:
            add(f"{cls}({c})", "text" if len(c) < 9 else "eval")
    # nsimplify of Floats: fractions, square roots, products of powers
    for _ in range(scaled(60)):
        k = R.random()
        p, q = R.randint(1, 1200), R.randint(1, 1200)
        fl = [lambda: repr(p/q), lambda: repr((p % 30/q)**.5), lambda: repr(R.uniform(-3, 3)),
              lambda: repr(round(R.uniform(-90, 90), R.randint(1, 9))), lambda: repr(p*10.0**R.randint(-9, 9)),
              lambda: f"Float('{p/q}', {R.randint(2, 20)})", lambda: repr(p/q + R.choice([1e-13, 1e-14, 4e-15])),
              lambda: repr(2**(p % 5/3)*3**(q % 7/2)), lambda: repr(sp.log(sp.Rational(p, q)).n())][int(k*9)]
        add(f"Point({fl()}, {fl()})")
    # `simplify` of the sums and products that coordinates are: what
    # deps::simplify answers by itself, and near misses
    def rat():
        return f"({R.choice([-9, -5, -3, -2, -1, 1, 2, 3, 4, 7])}/S({R.choice([1, 1, 2, 3, 5, 12])}))"

    def surd():
        return R.choice(["sqrt(2)", "sqrt(3)", "sqrt(5)", "sqrt(7)", "sqrt(15)", "pi"])

    def power(v, least=1):
        return f"{v}**{R.choice([n for n in (-3, -2, -1, 1, 1, 2, 3) if n >= least])}"

    def angle():
        return R.choice(["", "pi*"]) + f"S({R.randint(1, 40)})/{R.randint(1, 60)}"

    for _ in range(scaled(200)):
        names = R.sample(["x", "y", "z", "a", "r", "p"], 4)
        k = R.randint(0, 9)
        if k == 0:
            e = " + ".join(f"{rat()}*{v}" for v in names[:R.randint(1, 4)]) + f" + {rat()}"
        elif k == 1:
            e = "*".join([rat()] + [power(v, -3) for v in names[:R.randint(1, 3)]])
        elif k == 2:
            e = " + ".join([rat()] + [f"{rat()}*{surd()}" for _ in range(R.randint(1, 3))])
        elif k == 3:
            e = f"{rat()}*{power(names[0])}*{power(names[1])} + {rat()}*{power(names[2])} + {rat()}*{surd()}"
        elif k == 4:
            e = f"{rat()}*{surd()}*{power(names[0], -3)}"
        elif k == 5:
            e = f"{rat()} + {R.choice(['', rat() + '*'])}tan({angle()})"
        elif k == 6:
            e = f"{rat()}*{surd()} + {rat()}*tan({angle()}) + {rat()}"
        elif k == 7:
            e = f"x*(x - {rat()}) - x**2 + {rat()}*x"
        elif k == 8:
            e = f"(x + {names[0]})*(x - {names[0]}) - x**2 + {names[0]}**2"
        else:
            e = f"{rat()}*{power('x')} + {rat()}*{power('x')} + {rat()}*y"
        add(f"Point({e}, 0) + Point(0, 1)")
    for _ in range(scaled(40)):
        add(f"Ray({pt(2)}, angle={R.choice(['', '-'])}{angle()})")
        add(f"Ray({pt(2)}, angle={R.choice(['1', '2.5', '-pi', '3*pi/4', '0.3*pi', '11*pi/3', '-7*pi/6'])})")
    for c in ["(0, 0, 0, 0)", "(1, 2, 3, 4)", "(1, 1, 1, 1)", "(2, 4, 6, 8)", "(1, 2)", "(0, 1, 0, x)"]:
        for cls in ("Line", "Ray", "Segment"):
            e = f"{cls}((0, 0, 0, 0), (1, 2, 3, 4))"
            add(f"{cls}((1, 2, 3, 4), {c})", "text")
            for m in ("contains", "intersection", "distance", "parallel_line", "perpendicular_line", "projection"):
                add(f"{e}.{m}({c})")
            for m in ("intersection", "contains", "angle_between", "is_parallel", "is_perpendicular", "equals"):
                add(f"{e}.{m}({R.choice(['Line', 'Ray', 'Segment'])}((1, 1, 1, 1), {c}))")
    for m in LINEAR0:
        add(f"Line((0, 0, 0, 0), (1, 2, 3, 4)).{m}")
        add(f"Segment((0, 0, 0, 0), (1, 2, r, 4)).{m}")
    for cls in ("Line", "Line2D", "Line3D", "Ray", "Ray2D", "Ray3D", "Segment", "Segment2D", "Segment3D"):
        for c in ["", "(0, 0)", "(0, 0), (1, 2)", "(0, 0, 0), (1, 2, 3)", "(0, 0), (0, 0)", "(0, 0), (1, 2, 3)",
                  "(0, 0), slope=2", "(0, 0), slope=oo", "(0, 0), slope=-oo", "(0, 0), (1, 1), slope=1",
                  "(0, 0), angle=1", "(0, 0), angle=pi/2", "(0, 0), angle=-pi/2", "(1, 1), angle=3*pi/2",
                  "(1, 1), angle=pi", "(1, 1), angle=5*pi/2", "(0, 0), angle=2.5", "(0, 0), angle='a'",
                  "(0, 0), slope=x", "(0, 0, 0), direction_ratio=[1, 2, 3]", "(1, 2, 3), direction_ratio=(0, 0, 0)",
                  "(0, 0, 0), direction_ratio=[1, 2]", "(0, 0, 0), (1, 1, 1), direction_ratio=[1, 1, 1]",
                  "Line((0, 0), (1, 1))", "Segment((0, 0), (1, 1))", "Line((0, 0, 0), (1, 1, 1))",
                  "Ray((0, 0, 0), (1, 1, 1))", "Line((0, 0), (1, 1)), (1, 2)", "2*x + 3*y - 4", "Eq(2*x + y, 3)",
                  "x - 3", "y + 1", "3*a + 2*b - 1, x='a', y='b'", "x**2 + y", "x + y + z", "3", "1, 2",
                  "(0, 0, 0, 0), (1, 1, 1, 1)", "(x, y), (x, y)", "(x, y), (y, x)", "(1, 2), None",
                  "(0, 0), (1, 2), foo=1", "x*y - 1", "a*x + b*y"]:
            add(f"{cls}({c})", "text" if len(c) < 18 else "eval")
    for c in ["(0, 0, 0)", "(0, 0, 0), (1, 0, 0), (0, 1, 0)", "(0, 0, 0), (1, 1, 1), (2, 2, 2)",
              "(0, 0, 0), normal_vector=(0, 0, 0)", "(0, 0, 0), normal_vector=(1, 2)", "(0, 0), normal_vector=(1, 2, 3)",
              "(0, 0, 0), (1, 2, 3)", "(0, 0), (1, 0), (0, 1)", "(0, 0, 0), normal_vector=(x, y, z)",
              "Point(1, 2, 3), normal_vector=[S(1)/2, 1, 0.5]", "(0, 0, 0), normal_vector=3", "1, 2, 3"]:
        add(f"Plane({c})", "text" if len(c) < 40 else "eval")

    for _ in range(scaled(700)):
        n = R.choice([2, 2, 3])
        a, b = related(n)
        if R.random() < 0.15:
            a, b = b, a
        add(f"({a}).{R.choice(LINEAR1 if '(' in a and a[0] in 'LRS' else POINT1)}({b})")
    for _ in range(scaled(220)):
        a, b = related(R.choice([2, 2, 3]))
        add(f"({a}).intersection({b})")
    for _ in range(scaled(450)):
        n = R.choice([2, 2, 3])
        add(f"{linear(n)}.{R.choice(LINEAR1)}({any_(n) if R.random() < .93 else R.choice(OTHER)})")
    for _ in range(scaled(450)):
        add(f"{linear(R.choice([2, 2, 3]))}.{R.choice(LINEAR0)}")
    for _ in range(scaled(300)):
        n = R.choice([2, 2, 3])
        o = pt(n) if R.random() < .8 else any_(n) if R.random() < .6 else R.choice(OTHER)
        add(f"Point({coords(n)}).{R.choice(POINT1)}({o})")
    for _ in range(scaled(250)):
        add(f"Point({coords(R.choice([2, 2, 3]))}).{R.choice(POINT0)}")
    for _ in range(scaled(330)):
        k = R.random()
        o = plane_() if k < .3 else pt(3) if k < .5 else linear(3) if k < .85 else any_() if k < .95 else R.choice(OTHER)
        add(f"{plane_()}.{R.choice(PLANE1)}({o})")
    for _ in range(scaled(130)):
        add(f"{plane_()}.{R.choice(PLANE0)}")
    for _ in range(scaled(60)):
        add(f"{plane_()}.{R.choice(['is_coplanar', 'perpendicular_plane', 'are_concurrent'])}({pt(3)}, {pt(3)})")
    for _ in range(scaled(60)):
        add(f"{linear(3)}.parameter_value({pt(3)}, t)")
        add(f"{linear(2)}.parameter_value({pt(2)}, '{R.choice('tu')}')")
        add(f"{plane_()}.parameter_value({pt(3)}, {R.choice(['t', 'x, y', 'x', 'x, x'])})")

    ops = ["+", "-", "*", "/", "==", "!=", "in", "&", "|", "^", "**"]
    for _ in range(scaled(260)):
        n = R.choice([2, 2, 3])
        a = any_(n) if R.random() < .85 else R.choice(OTHER)
        b = any_(n) if R.random() < .5 else num() if R.random() < .4 else R.choice(OTHER)
        if R.random() < .5:
            a = f"Point({coords(n)})"
        add(f"{a} {R.choice(ops)} {b}")
    for a in ["Point(1, 2)", "Line((0, 0), (1, 1))", "Plane((0, 0, 0), normal_vector=(1, 1, 1))", "Point(-1, x, 3)"]:
        for f in ["-{}", "+{}", "abs({})", "len({})", "list({})", "{}[0]", "{}[-1]", "{}[5]", "bool({})",
                  "not {}", "{}(1)", "{}.is_Point", "str({})", "sympify({})", "{}*S.Reals",
                  "simplify({})", "{}.is_EmptySet", "hash({}) == hash({})", "FiniteSet({}, 1)", "Tuple({}, 1)",
                  "Interval(0, {})", "sin({})", "{} + x", "x*{}", "2*{}", "Eq({}, 1)", "{}.evalf(5, subs={{x: 2}})"]:
            add(f.replace("{}", a).replace("{{", "{").replace("}}", "}"))

    for c in ["Circle((0, 0), 2)", "Ellipse((1, 2), 300, 90)", "Triangle((0, 0), (1, 0), (0, 1))", "Point(1, 2)",
              "RegularPolygon((0, 0), 60, 5)", "Segment((0, 0), (0, 500))", "Segment((0, 0), (120, 1))",
              "Line((0, 0), (1, 3))", "Ray((x, 0), (1, 1))", "Parabola((0, 0), Line((1, 1), (2, 2)))"]:
        add(f"{c}._repr_svg_()")
        add(f"{c}._svg(1, 'red')")
    line = "Line((0, 0), (1, 1))"
    for c in ["L|1", "L|Interval(0, 1)", "L**2", "L**0", "L**-1", "L**x", "L**2.0", "L**L", "2**L", "L|Point(1, 2)",
              "Point(1, 2)|L", "L**S(2)", "L%2", "L//2", "L.is_closed", "L.interior", "L.closure", "L.sup",
              "L.is_iterable", "L.is_FiniteSet", "L & L", "L ^ L", "L & Segment((0, 0), (1, 1))", "L*L", "L - L",
              "L*S.Reals", "L + Interval(0, 1)", "L|S.EmptySet", "L & S.Reals"]:
        add(c.replace("L", line).replace(line + "ine", "Line"))
    for _ in range(scaled(330)):
        n = R.choice([2, 2, 3])
        m = R.randint(1, 5)
        f = R.choice(["intersection", "intersection", "are_coplanar", "are_similar", "centroid", "closest_points",
                      "farthest_points", "convex_hull", "Point.is_collinear", "Point.affine_rank",
                      "Point.is_concyclic", "Point.are_coplanar", "Point._normalize_dimension", "Point.project",
                      "Point3D.are_collinear", "Line.are_concurrent", "Plane.are_concurrent", "Point.midpoint",
                      "Line.angle_between"])
        if f in ("are_similar", "Point.project", "Point.midpoint", "Line.angle_between"):
            m = 2
        g = pt
        if f in ("intersection", "are_coplanar", "are_similar", "Line.are_concurrent", "Line.angle_between"):
            g = any_ if R.random() < .3 else linear
        elif f == "Plane.are_concurrent":
            args = ", ".join(plane_() for _ in range(m))
            add(f"{f}({args})")
            continue
        elif f == "centroid" and R.random() < .5:
            g = linear
        elif f in ("closest_points", "farthest_points", "convex_hull"):
            m = R.randint(1, 8)
            args = ", ".join(f"({R.randint(-5, 5)}, {R.randint(-5, 5)})" for _ in range(m))
            if R.random() < .2:
                args += ", " + pt(2)
            tail = ", polygon=False" if f == "convex_hull" and R.random() < .8 else ""
            add(f"{f}({args}{tail})")
            continue
        args = ", ".join(g(n) for _ in range(m))
        tail = ", pairwise=True" if f == "intersection" and R.random() < .3 else ""
        add(f"{f}({args}{tail})")
    for c in ["x**2 + y**2 - 4, y, x", "x**2 + y**2 - 4, y, x, 2", "x*y - 1, y, x", "x*y - 1, y, x, 3",
              "Eq(y, x**2), y, x", "x + a + y, [y, a], x", "x + a + y, (y, a), x, 2", "x, y, x", "y, x, x",
              "f(x) - y, y, x", "x**2 + y**2 - 4, 1, x", "x*y, y, x, 0", "y*exp(x) - 1, y, x"]:
        if not c.startswith("f("):
            add(f"idiff({c})")
    for c in ["x, x + y", "'x', x + y", "'q', x + y", "x, y + z", "r, r*2"]:
        add(f"find({c})")

    sets = ["Interval(0, 1)", "S.Reals", "FiniteSet(Point(0, 0), 5)", "FiniteSet(Point(9, 9))", "S.EmptySet",
            "S.UniversalSet", "FiniteSet(x)", "Line((0, 0), (0, 1))", "Segment((0, 0), (1, 1))",
            "Point(0, 0)", "Point(3, 4)", "Segment((1, 1), (2, 2))", "Line((0, 0), (1, 1))",
            "Union(Segment((0, 0), (1, 1)), FiniteSet(1))"]
    for a in sets[-8:]:
        for b in sets:
            for f in ("Union", "Intersection", "Complement", "SymmetricDifference"):
                if f[0] in "CS" and "Point(" in (a[:6], b[:6]):
                    continue
                if R.random() < .5:
                    add(f"{f}({a}, {b})")
                    continue
                add(f"{f}({b}, {a})")


def orders():
    """The codes that make sets of sets, whose order follows the hash seed."""
    names = ("union", "intersect", "is_", "Union", "Intersection", "Complement", "SymmetricDifference",
             "projection", "Set", "concurrent", "concyclic", "convex_hull", "closest", "farthest", "find")
    return [i for i, v in enumerate(VECTORS) if any(n in str(v["args"][0]) for n in names)]


def check():
    """In a child with another hash seed: the answers to the codes read."""
    for op, code in json.load(sys.stdin):
        add(code, op)
    seen = {json.dumps([v["op"], v["args"]]): v["out"] for v in VECTORS}
    json.dump(seen, sys.stdout)


def main():
    generate()
    picked = orders()
    codes = json.dumps([[VECTORS[i]["op"], CODES[i]] for i in picked])
    drop = set()
    for seed in ("1", "2", "4", "6", "7"):
        out = subprocess.run([sys.executable, __file__, "check"], input=codes, text=True, check=True,
                             stdout=subprocess.PIPE, env={**os.environ, "PYTHONHASHSEED": seed}).stdout
        seen = json.loads(out)
        for i in picked:
            v = VECTORS[i]
            if seen.get(json.dumps([v["op"], v["args"]])) != json.loads(json.dumps(v["out"])):
                drop.add(i)
    kept = [v for i, v in enumerate(VECTORS) if i not in drop]
    write("geometry", kept, "entity.py, point.py, line.py, plane.py and util.py of sympy.geometry")


if sys.argv[1:] == ["check"]:
    check()
else:
    main()
