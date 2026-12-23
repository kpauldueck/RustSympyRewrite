"""Differential vectors for `sympy.geometry`'s polygon.py, ellipse.py,
parabola.py and curve.py: every method and property, on entities chosen at
random with a fixed seed.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_geometry_b.py

Writes oracle/diff/core_geometry_b.json, replayed by
crates/rsympy-core/tests/diff_geometry_b.rs. The op `eval` is Python source,
evaluated by both sides with the names of `LOCALS`; `eq` is whether two are
equal, both ways, and if so they must have one hash. Answers that need
SymPy's general `simplify` or `solve` are kept: rsympy says that it has not
ported those. GEOB_SLOW=1 lists the vectors that take long.
"""

import itertools
import os
import random
import re
import time
import warnings

import sympy as sp
from sympy import Basic, Dummy, Rational, S, Symbol, pi
from sympy.geometry import (Circle, Curve, Ellipse, Line, Parabola, Point,
                            Polygon, Ray, RegularPolygon, Segment, Triangle)
from sympy.geometry import polygon

from exprenc import _Encoder, fresh_state, vector, write

warnings.simplefilter("ignore")
R = random.Random(int(os.environ.get("GEOB_SEED", "20251223")))
COUNT = float(os.environ.get("GEOB_COUNT", "0.5"))
SLOW = os.environ.get("GEOB_SLOW")

LOCALS = {n: getattr(sp, n) for n in dir(sp) if not n.startswith("_")}
LOCALS.update(
    x=Symbol("x"), y=Symbol("y"), t=Symbol("t", real=True), a=Symbol("a"),
    b=Symbol("b"), r=Symbol("r", real=True), u=Symbol("u", real=True),
    p=Symbol("p", positive=True), q=Symbol("q", positive=True),
    n=Symbol("n", integer=True), rad=polygon.rad, deg=polygon.deg)
VECTORS = {}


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
        return ["set", *sorted(map(repr, map(val, o)))]
    if o is None or type(o) in (bool, int, float, str):
        return o
    raise Drop


# (they take SymPy seconds)
TOO_SLOW = {
    "RegularPolygon((a, b), r, 5, u).scale(2, 3, (1, 2))",
    "RegularPolygon((a, b), r, 5, u).scale(2, 3)", "RegularPolygon((a, b), r, 5, u).perimeter"}


def ev(source):
    """Records the value of the Python `source`."""
    if source in VECTORS or source in TOO_SLOW:
        return
    start = time.time()
    try:
        v = vector("eval", [source], lambda s: val(eval(s, dict(LOCALS))))
    except Drop:
        return
    if SLOW and time.time() - start > .1:
        print(round(time.time() - start, 2), source, flush=True)
    # a Drop is an answer to vector()
    if v["out"] != {"error": "Drop"} and len(repr(v["out"])) < 900:
        VECTORS[source] = v


def eq(e, o):
    def both(e, o):
        e, o = eval(e, dict(LOCALS)), eval(o, dict(LOCALS))
        assert (e == o) == (o == e)
        return e == o
    VECTORS.setdefault((e, o), vector("eq", [e, o], both))


def count(n):
    return round(n*COUNT)


def pick(v, n):
    n = count(n)
    return R.sample(v, n) if n < len(v) else list(v)


def num():
    if R.random() < .8:
        return S(R.randint(-7, 8))
    return Rational(R.randint(-9, 9), R.choice([2, 3, 5]))


def exact(e):
    """`str(e)`, with its fractions as Rationals."""
    return re.sub(r"(-?\d+)/(\d+)", r"Rational(\1, \2)", str(e)).replace("Point2D", "Point")


def pt():
    return exact(Point(num(), num()))


def distinct(n):
    out = []
    while len(out) < n:
        c = Point(num(), num())
        if c not in out:
            out.append(c)
    return out


POLYGONS = [f"Polygon({c})" for c in (
    "(0, 0), (4, 0), (4, 3), (0, 3)", "(0, 0), (6, 0), (6, 6), (3, 2), (0, 6)",
    "(0, 0), (0, 5), (5, 5), (5, 0)", "(0, 0), (4, 4), (4, 0), (0, 4)",
    "(1, 1), (5, 0), (7, 3), (4, 6), (0, 4)", "(10, 10), (14, 10), (14, 13), (10, 15)",
    "(0, 0), (3, 1), (1, 3), (-2, 2)")]
TRIANGLES = [f"Triangle({c})" for c in (
    "(0, 0), (4, 0), (0, 3)", "(0, 0), (6, 0), (3, 4)", "(1, 1), (5, 2), (2, 7)",
    "(0, 0), (2, 0), (1, sqrt(3))", "(-5, 0), (5, 0), (0, 12)", "(0, 0), (8, 6), (0, 15)")]
SYM_POLYGONS = ["Polygon((0, 0), (p, 0), (p, q), (0, q))", "Polygon((0, 0), (1, 0), (a, b), (0, 1))",
                "Triangle((0, 0), (r, 0), (0, u))", "Triangle((0, 0), (p, 0), (p, p))"]
REGULAR = [f"RegularPolygon({c})" for c in (
    "(0, 0), 1, 3", "(0, 0), 5, 4", "(1, 2), 2, 6", "(0, 0), 3, 4, pi/4", "(1, 1), -2, 4")]
SYM_REGULAR = [f"RegularPolygon({c})" for c in ("(0, 0), p, 4", "(a, b), r, 5, u", "(0, 0), 1, n")]
CIRCLES = [f"Circle({c})" for c in (
    "(0, 0), 1", "(1, 2), 5", "(-3, 0), 2", "(4, 0), Rational(3, 2)", "(0, 0), 3",
    "(1, 1), -2", "(0, 0), sqrt(2)")]
ELLIPSES = [f"Ellipse({c})" for c in (
    "(0, 0), 5, 3", "(0, 0), 3, 5", "(1, 0), 3, 2", "(2, -1), 13, 12", "(3, 0), 1, 2",
    "(0, 0), -5, 3", "(1, 1), Rational(5, 2), Rational(3, 2)")]
SYM_ROUNDS = ["Circle((0, 0), p)", "Circle((a, b), r)", "Ellipse((0, 0), p, q)",
              "Ellipse((a, b), r, u)"]
LINES = [f"Line({c})" for c in (
    "(0, 0), (1, 0)", "(0, 0), (0, 1)", "(0, 1), (1, 1)", "(2, 0), (2, 5)", "(0, 0), (1, 1)",
    "(1, 0), (3, 4)", "(-9, 20), (9, 21)")]
SEGMENTS = ["Segment((0, 0), (4, 4))", "Segment((-1, 2), (9, 2))", "Ray((1, 1), (2, 1))",
            "Ray((0, 0), (0, -1))", "Segment((1, 0), (3, 0))", "Segment((30, 1), (31, 2))"]
PARABOLAS = [f"Parabola({f}, Line({l}))" for f, l in (
    ("(0, 0)", "(4, 0), (4, 9)"), ("(3, 7)", "(7, 6), (3, 6)"), ("(0, 4)", "(7, 6), (3, 6)"),
    ("(7, 8)", "(3, 7), (2, 9)"), ("(1, -2)", "(0, 0), (1, 0)"), ("(-2, 1)", "(1, 0), (1, 1)"))]
SYM_PARABOLA = "Parabola((a, a), Line((b, 0), (b, 1)))"
CURVES = [f"Curve({c})" for c in (
    "(t, t**2), (t, 0, 2)", "(x, 2*x + a), (x, 0, 1)", "(cos(t), sin(t)), (t, 0, pi)",
    "(a*t, 3), (t, -1, b)", "(x**2, x*y), (y, 0, 1)")]
PLAIN = POLYGONS + TRIANGLES + REGULAR
ROUNDS = CIRCLES + ELLIPSES
SYM = SYM_POLYGONS + SYM_REGULAR + SYM_ROUNDS + [SYM_PARABOLA] + CURVES
ENTITIES = PLAIN + ROUNDS + LINES + SEGMENTS + PARABOLAS + SYM


def constructors():
    for _ in range(count(110)):
        n = R.choice([1, 2, 3, 3, 4, 4, 5, 6])
        v = distinct(n)
        if R.random() < .5 and n > 1:
            # repeated and collinear vertices
            i = R.randrange(len(v))
            v.insert(R.randrange(len(v) + 1), R.choice([v[i], (v[i] + v[i - 1])/2]))
        ev(f"Polygon({', '.join(map(exact, v))})")
    for _ in range(count(40)):
        v = distinct(3)
        if R.random() < .4:
            v[R.randrange(3)] = R.choice([v[0], (v[0] + v[1])/2, (v[1] + v[2])*2 - v[1]*3])
        ev(f"Triangle({', '.join(map(exact, v))})")
    for c in ("", "(0, 0), (1, 1), (2, 2, 2)", "(0, 0), (1.5, 0), (1, 3)",
              "(0, 0), (1.5, 0), (1, 3), evaluate=False", "(a, 0), (0, b), (a, 0), (0, b)",
              "(0, 0), 1, n=5", "(0, 0), 1, pi/3, n=5", "(0, 0), 1, 2, 3, n=5", "(0, 0), n=5"):
        ev(f"Polygon({c})")
    ev("Triangle((0, 0), (1, 1))")
    for c in ("1, 2", "1, Rational(7, 2)", "1, 5, 9*pi", "1, 5, r", "1, 5, 1", "0, 5", "1, a",
              "1, 4, pi", "2, 6, -pi/9"):
        ev(f"RegularPolygon((0, 0), {c})")
    ev("RegularPolygon((1, 2, 3), 1, 5)")
    for k in ("sss", "sas", "asa"):
        for v in ((3, 4, 5), (1, 90, 2), (1, 1, 5), (45, 4, 45))[3 if k == "asa" else 0:]:
            ev(f"Triangle({k}={v})")
    for v in ("0", "180", "60", "a", "Rational(1, 2)"):
        ev(f"rad({v})")
        ev(f"deg({v})")
    for c in ("(0, 0), 1", "(0, 0), 0", "(1, 2), a", "(0, 0), I", "(0, 0)", "", "(1, 2, 3), 1",
              "(0, 0), (1, 0), (0, 1)", "(0, 0), (1, 1), (2, 2)", "(0, 0), (4, 0), (0, 4)",
              "(0, 0), (0, 0), (0, 0)", "(0, 0), 1, 2, 3", "x**2 + y**2 - 4",
              "x**2 + y**2 + 2*x - 6*y - 6", "x**2 + 2*y**2 - 4", "x**2 + y**2 + x*y",
              "Eq((x - 1)**2 + y**2, 9)", "2*x**2 + 2*y**2 - 8", "x**2 - 4", "x**2 + y**2 - x**3",
              "Eq(x**2 + y**2, a)", "a**2 + b**2 - 9, x='a', y=b", "a**2 + b**2 - 9, x='a', y=x"):
        ev(f"Circle({c})")
    for c in ("(0, 0), 3, 1", "(0, 0), 3, 3", "(0, 0), 0, 3", "(1, 2), 3, 0", "None, 3, 1",
              "(0, 0), 3", "(0, 0), 3, 1, S.Half", "(0, 0), I, 1", "(1, 2, 3), 1, 2",
              "(0, 0), a, b", "(0, 0), None, 2, S.Half", "(0, 0), 5, None, Rational(3, 5)",
              "(0, 0), 5, None, -1", "(0, 0), 5, None, 0", "(0, 0), 5, None, 1",
              "(0, 0), 5, None, a", "(0, 0), -3, 1", "(0, 0), 1.5, 1", "(0, 0), a, a",
              "hradius=2, vradius=4", "hradius=2, eccentricity=S.Half"):
        ev(f"Ellipse({c})")
    for f in ("None", "(0, 0)", "(1, 2)", "(a, b)"):
        for l in pick(LINES[:6] + SEGMENTS[:3], 5):
            ev(f"Parabola({f}, {l})")
    ev("Parabola((0, 0), Point(1, 2))")
    for c in ("(t, t**2), (t, 0, 1)", "(t,), (t, 0, 1)", "(t, 1, 2), (t, 0, 1)", "(t, 1), (t, 0)",
              "[t, 1], [t, 0, 1]", "Point(t, 1), (t, 0, 1)"):
        ev(f"Curve({c})")


COMMON = ["args", "free_symbols", "ambient_dimension", "bounds"]
POLY = ["angles", "area", "centroid", "perimeter", "sides", "vertices"]
REG = ["apothem", "center", "circumcenter", "circumcircle", "circumradius", "exterior_angle",
       "incircle", "inradius", "interior_angle", "length", "radius", "rotation"]
TRI = ["altitudes", "circumcenter", "circumcircle", "circumradius", "eulerline", "excenters",
       "exradii", "incenter", "incircle", "inradius", "medial", "medians",
       "nine_point_circle", "orthocenter"]
ELL = ["apoapsis", "area", "center", "circumference", "eccentricity", "foci",
       "focus_distance", "hradius", "major", "minor", "periapsis", "semilatus_rectum",
       "vradius", "radius"]
PAR = ["axis_of_symmetry", "directrix", "eccentricity", "focal_length", "focus",
       "p_parameter", "vertex"]
CUR = ["functions", "limits", "parameter"]


def properties():
    for entities, names in [(POLYGONS, POLY), (TRIANGLES, POLY + TRI), (REGULAR, POLY + REG),
                            (CIRCLES, ELL), (ELLIPSES, ELL), (PARABOLAS, PAR), (CURVES, CUR)]:
        for e in entities:
            for name in COMMON + names:
                ev(f"{e}.{name}")
    for entities, names in [(SYM_POLYGONS[:2], POLY[1:]), (SYM_POLYGONS[2:], POLY[1:] + ["medians"]),
                            (SYM_REGULAR, POLY + REG), (SYM_ROUNDS, ELL), ([SYM_PARABOLA], PAR)]:
        for e in entities:
            for name in COMMON + names:
                ev(f"{e}.{name}")


def methods():
    for e in PLAIN + SYM_REGULAR:
        for m in ("second_moment_of_area", "first_moment_of_area", "section_modulus"):
            if e in PLAIN and e not in REGULAR:
                ev(f"{e}.{m}()")
        for m in ("is_convex()", "polar_second_moment_of_area()"):
            if e not in SYM_REGULAR:
                ev(f"{e}.{m}")
        for m in ("arbitrary_point()", "arbitrary_point('a')", "arbitrary_point(r)",
                  "plot_interval()"):
            if e != SYM_REGULAR[1] or m == "plot_interval()":
                ev(f"{e}.{m}")
    for e in POLYGONS + TRIANGLES:
        ev(f"{e}.second_moment_of_area(Point(1, 2))")
        ev(f"{e}.section_modulus(Point(1, 2))")
    for e in POLYGONS[:1] + POLYGONS[2:4]:
        ev(f"{e}.bisectors()")
        ev(f"{e}.bisectors(3)")
    for e in TRIANGLES + SYM_POLYGONS[2:]:
        for m in ("is_equilateral", "is_isosceles", "is_scalene", "is_right"):
            ev(f"{e}.{m}()")
    for e in TRIANGLES:
        for o in TRIANGLES + POLYGONS[:1] + CIRCLES[:1]:
            ev(f"{e}.is_similar({o})")
    for e in ROUNDS + SYM_ROUNDS:
        for m in ("second_moment_of_area()", "second_moment_of_area(Point(1, 2))",
                  "section_modulus()", "section_modulus(Point(1, 2))",
                  "polar_second_moment_of_area()", "auxiliary_circle()", "director_circle()",
                  "evolute()", "equation()", "equation('a', y)", "arbitrary_point()",
                  "arbitrary_point('a')", "plot_interval()", "random_point(seed=3)"):
            ev(f"{e}.{m}")
    for e in ELLIPSES[:4]:
        for s in ("1", "a", "Rational(1, 2)"):
            ev(f"{e}.equation(_slope={s})")
    for e in PARABOLAS:
        ev(f"{e}.equation()")
        ev(f"{e}.equation('u', 'v')")
    for e in CURVES:
        for m in ("arbitrary_point()", "arbitrary_point('a')", "arbitrary_point(None)",
                  "arbitrary_point(r)", "plot_interval()", "length"):
            if m != "length" or e in CURVES[:2]:
                ev(f"{e}.{m}")
        ev(f"{e}(3)")
        ev(f"{e}(t)")


def relations():
    points = [pt() for _ in range(12)] + ["Point(2, 1)", "Point(0, 0)", "Point(4, 1)", "(3, 0)",
                                          "Point(5, 0)", "Point(0, 5)", "Point(-1, 0)"]
    for e in PLAIN + ROUNDS:
        for o in pick(points, 4):
            ev(f"{e}.encloses_point({o})")
            ev(f"{o} in {e}")
            ev(f"{e}.intersection({o})")
        for o in pick(points, 3):
            if e in PLAIN:
                ev(f"{e}.distance({o})")
            else:
                ev(f"{e}.is_tangent({o})")
        for o in pick(points, 5):
            if e in ROUNDS:
                ev(f"{e}.tangent_lines({o})")
        for o in pick(POLYGONS + TRIANGLES + SEGMENTS, 3):
            ev(f"{e}.encloses({o})")
            ev(f"{o} in {e}")
        for o in pick(LINES + SEGMENTS, 1 if e in REGULAR else 4):
            ev(f"{e}.intersection({o})")
            if e in ROUNDS:
                ev(f"{e}.is_tangent({o})")
        if e not in REGULAR:
            ev(f"{e}.intersection({e})")
    for e in ROUNDS:
        ev(f"{e}.normal_lines({e}.center)")
        ev(f"{e}.normal_lines(({e}.center.x, 7))")
        for o in pick(POLYGONS, 1):
            ev(f"{o}.intersection({e})")
    for _ in range(count(45)):
        # conics on a line, or with a common axis
        x, y, circle, other = num(), num(), "Circle({}, {})", "Ellipse({}, {}, {})"
        kind = R.randrange(4)
        k = circle if kind == 3 else R.choice([circle, other])
        c = [(x, y), (x, num()), (num(), y), (num(), num())][kind]
        e, o = (exact(k.format(c, R.randint(1, 5), R.randint(1, 5)))
                for k, c in ((k, (x, y)), (circle if kind == 3 else other, c)))
        ev(f"{e}.intersection({o})")
        ev(f"{e}.is_tangent({o})")
        ev(f"{e}.intersection(Line({pt()}, {pt()}))")
        ev(f"{e}.tangent_lines({pt()})")
    ev(f"{REGULAR[2]}.cut_section({LINES[3]})")
    for e in POLYGONS + TRIANGLES:
        for l in pick(LINES, 3):
            ev(f"{e}.cut_section({l})")
        for o in pick(POLYGONS + TRIANGLES, 1):
            ev(f"{e}.intersection({o})")
    whole = POLYGONS + TRIANGLES[:3]
    for e, o in zip(whole, whole[3:] + whole[:3]):
        ev(f"{e}.distance({o}.translate(30, 40))")
        ev(f"{o}.translate(-30, 7).distance({e})")
        ev(f"{e}.distance({o})")
    for e in PARABOLAS:
        for o in [e, "Point(0, 0)", "Point(3, 5)", "Point(2, 0)", "Point(1, 2, 3)",
                  *LINES[:2], *pick(LINES + SEGMENTS, 4)]:
            ev(f"{e}.intersection({o})")
    for o in ("Circle((0, 0), 2)", "Circle((-1, 0), 3)", "Ellipse((3, 0), 1, 2)",
              "Parabola((3, 0), Line((-1, 0), (-1, 1)))", "Parabola((1, 2), Line((3, 0), (3, 1)))"):
        ev(f"{PARABOLAS[0]}.intersection({o})")
    for e in PLAIN[::5] + CURVES[:1]:
        for v in ("(2, 0)", "(0, 1)", "(4, 3)"):
            ev(f"{e}.parameter_value({v}, t)")


def moves():
    for e in PLAIN + ROUNDS:
        for l in pick(LINES, 3):
            ev(f"{e}.reflect({l})")
        angle = R.choice(["0", "pi", "-pi/3", *["r"]*(e in ROUNDS)])
        ev(f"{e}.rotate({angle})")
        ev(f"{e}.scale({R.choice(['', '1, 0', 'a, a', '-1, 1', '-2, -2'])})")
    for e in PLAIN + ROUNDS + CURVES + SYM_REGULAR + SYM_ROUNDS:
        ev(f"{e}.rotate(pi/2)")
        ev(f"{e}.rotate(pi/2, Point(1, 2))")
        for m in ("2, 3", "2, 3, (1, 2)", "2, 2, Point(1, 2)"):
            ev(f"{e}.scale({m})")
        ev(f"{e}.translate(2, a)")
        ev(f"{e}.translate(Rational(1, 2))")
        ev(f"{e}.evalf(5)")
    for e in SYM:
        for m in ("a, 3", "p, 2", "r, a", "x, y", "t, 5", "0, 1", "1, a", "y, u", "p, q"):
            ev(f"{e}.subs({m})")
        ev(f"{e}.evalf()")
    for e in REGULAR[:2]:
        ev(f"{e}.spin(pi)")


def equality():
    for e in POLYGONS + TRIANGLES + SYM_POLYGONS:
        name, v = e.split("(", 1)[0], list(eval(e, dict(LOCALS)).args)
        for _ in range(3):
            k = R.randrange(len(v))
            w = v[k:] + v[:k]
            if R.random() < .5:
                w.reverse()
            eq(e, f"{name}({', '.join(map(exact, w))})")
        w = v[1:2] + v[:1] + v[2:]
        eq(e, f"{name}({', '.join(map(exact, w))})")
    # the same vertex twice
    c = ["(0, 0)", "(1, 0)", "(0, 1)", "(3, 3)"]
    rings = [f"Polygon({', '.join(c[i] for i in w)})" for w in itertools.product(range(4), repeat=5)
             if len(set(w)) > 2 and all(w[i] != w[i - 1] for i in range(5))]
    for _ in range(count(50)):
        e = R.choice(rings)
        v = list(eval(e, dict(LOCALS)).args)
        k = R.randrange(len(v))
        w = v[k:] + v[:k]
        eq(e, R.choice(rings))
        eq(e, f"Polygon({', '.join(map(exact, R.choice([w, w[::-1]])))})")
    pool = ENTITIES + ["Circle((0, 0), -1)", "Ellipse((0, 0), 1, 2)", "Ellipse((1, 1), -2, 2)",
                       "Ellipse((0, 0), 3, 3)", "Point(0, 0)", "Circle((1, 1), 2)"]
    for _ in range(count(50)):
        eq(R.choice(pool), R.choice(pool))
    for e in pool[::9]:
        for o in ("0", "None", "(1, 2)", e, "'x'"):
            eq(e, o)
    eq("Circle((1, 1), -2)", "Ellipse((1, 1), -2, 2)")


if __name__ == "__main__":
    for part in (constructors, properties, methods, relations, moves, equality):
        start, n = time.time(), len(VECTORS)
        part()
        if SLOW:
            print(part.__name__, len(VECTORS) - n, round(time.time() - start, 1), flush=True)
    write("geometry_b", list(VECTORS.values()), __doc__.split("\n\n")[0].replace("\n", " "))
