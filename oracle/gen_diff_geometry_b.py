"""Differential vectors for `sympy.geometry`'s polygon.py, ellipse.py,
parabola.py and curve.py: every method and property, on entities chosen at
random with a fixed seed.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_geometry_b.py

Writes oracle/diff/core_geometry_b.json, replayed by
crates/rsympy-core/tests/diff_geometry_b.rs through the evaluator's routes.
The ops are `call` (a class or function), `method`, `attr`, `eq`, `in` and
`hash` (whether two objects have one hash), with the name first. A SymPy
object travels as its `enc()` text; a Python string has a `$` in front.
"""

import itertools
import random
import signal
import warnings

from sympy import (Basic, Eq, Float, Rational, S, Symbol, oo, pi, sqrt, symbols, sin, cos)
from sympy.geometry import (Circle, Curve, Ellipse, Line, Parabola, Point,
                            Polygon, Ray, RegularPolygon, Segment, Triangle)
from sympy.geometry import curve, ellipse, parabola, polygon

from exprenc import _Encoder, fresh_state, vector, write

warnings.simplefilter("ignore")
R = random.Random(20251223)
VECTORS = {}
x, y, a, b = symbols("x y a b")
r, u = symbols("r u", real=True)
p, q = symbols("p q", positive=True)
t = Symbol("t", real=True)


def text(e):
    return _Encoder({"order": "none"}).doprint(e)


def val(o):
    if isinstance(o, Basic):
        return text(o)
    if isinstance(o, str):
        return "$" + o
    if isinstance(o, dict):
        return {k: val(v) for k, v in ((val(k), v) for k, v in o.items())}
    if isinstance(o, tuple):
        return tuple(map(val, o))
    if isinstance(o, list):
        return list(map(val, o))
    if isinstance(o, (set, frozenset)):
        return sorted(map(val, o))
    assert o is None or type(o) in (bool, int, float), o
    return o


class TooLong(Exception):
    pass


def alarm(*_):
    raise TooLong


signal.signal(signal.SIGALRM, alarm)


def run(op, name, args, kw=None):
    kw = kw or {}
    fresh_state()
    signal.setitimer(signal.ITIMER_REAL, 1.0)
    try:
        if op == "call":
            out = getattr(MODULES[name.split(".")[0]], name.split(".")[1])(*args, **kw)
        elif op == "method":
            out = getattr(args[0], name)(*args[1:], **kw)
        elif op == "attr":
            out = getattr(args[0], name)
        elif op == "eq":
            out = args[0] == args[1]
        elif op == "in":
            out = args[1] in args[0]
        elif op == "hash":
            out = hash(args[0]) == hash(args[1])
        out = val(out)
    except TooLong:
        return
    except Exception as e:
        out = e
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if not isinstance(out, Exception) and len(repr(out)) > 1500:
        return
    args = [val(v) for v in args]
    v = vector(op, ["$" + name, *args, *(("$" + k, val(w)) for k, w in kw.items())], out,
               kw=len(kw))
    VECTORS.setdefault(repr((op, name, args, sorted(kw))), v)


MODULES = dict(curve=curve, ellipse=ellipse, parabola=parabola, polygon=polygon)


def num(small=False):
    k = R.random()
    if k < .75:
        return S(R.randint(-4, 4) if small else R.randint(-7, 8))
    return Rational(R.randint(-9, 9), R.choice([2, 3, 5]))


def pt():
    return Point(num(), num())


def distinct(n):
    out = []
    while len(out) < n:
        c = pt()
        if c not in out:
            out.append(c)
    return out


SYM_POINTS = [Point(a, b), Point(r, 0), Point(0, u), Point(p, q), Point(p, -q),
              Point(x + 1, y), Point(sqrt(2), 1)]
POLYGONS = [Polygon(*c) for c in (
    [(0, 0), (4, 0), (4, 3), (0, 3)], [(0, 0), (6, 0), (6, 6), (3, 2), (0, 6)],
    [(0, 0), (0, 5), (5, 5), (5, 0)], [(0, 0), (4, 4), (4, 0), (0, 4)],
    [(1, 1), (5, 0), (7, 3), (4, 6), (0, 4)], [(10, 10), (14, 10), (14, 13), (10, 15)],
    [(0, 0), (3, 1), (1, 3), (-2, 2)], [(0, 0), (p, 0), (p, q), (0, q)],
    [(0, 0), (1, 0), (a, b), (0, 1)])]
TRIANGLES = [Triangle(*c) for c in (
    [(0, 0), (4, 0), (0, 3)], [(0, 0), (6, 0), (3, 4)], [(1, 1), (5, 2), (2, 7)],
    [(0, 0), (2, 0), (1, sqrt(3))], [(-5, 0), (5, 0), (0, 12)], [(0, 0), (r, 0), (0, u)],
    [(0, 0), (p, 0), (p, p)])]
REGULAR = [RegularPolygon(*c) for c in (
    [(0, 0), 1, 3], [(0, 0), 5, 4], [(1, 2), 2, 6], [(0, 0), 3, 4, pi/4],
    [(1, 1), -2, 4], [(0, 0), p, 4], [(a, b), r, 5, u], [(0, 0), 2, 6, Rational(7, 2)*pi],
    [(0, 0), 1, Symbol("n", integer=True)])]
CIRCLES = [Circle(*c) for c in (
    [(0, 0), 1], [(1, 2), 5], [(-3, 0), 2], [(0, 0), p], [(a, b), r], [(1, 1), -2],
    [(4, 0), Rational(3, 2)], [(0, 0), sqrt(2)])]
ELLIPSES = [Ellipse(*c) for c in (
    [(0, 0), 5, 3], [(0, 0), 3, 5], [(1, 0), 3, 2], [(2, -1), 13, 12],
    [(0, 0), p, q], [(a, b), r, u], [(0, 0), -5, 3], [(1, 1), Rational(5, 2), Rational(3, 2)])]
LINES = [Line(*c) for c in (
    [(0, 0), (1, 0)], [(0, 0), (0, 1)], [(0, 1), (1, 1)], [(2, 0), (2, 5)],
    [(0, 0), (1, 1)], [(1, 0), (3, 4)], [(0, a), (1, a)], [(-9, 20), (9, 21)])]
SEGMENTS = [Segment((0, 0), (4, 4)), Segment((-1, 2), (9, 2)), Ray((1, 1), (2, 1)),
            Ray((0, 0), (0, -1)), Segment((1, 0), (3, 0)), Segment((30, 1), (31, 2))]
PARABOLAS = [Parabola(f, Line(*l)) for f, l in (
    ((0, 0), [(4, 0), (4, 9)]), ((3, 7), [(7, 6), (3, 6)]), ((0, 4), [(7, 6), (3, 6)]),
    ((a, a), [(b, 0), (b, 1)]), ((7, 8), [(3, 7), (2, 9)]), ((1, -2), [(0, 0), (1, 0)]))]
CURVES = [Curve(*c) for c in (
    [(t, t**2), (t, 0, 2)], [(x, 2*x + a), (x, 0, 1)], [(cos(t), sin(t)), (t, 0, pi)],
    [(a*t, 3), (t, -1, b)], [(x**2, x*y), (y, 0, 1)])]
ENTITIES = (POLYGONS + TRIANGLES + REGULAR + CIRCLES + ELLIPSES + LINES + SEGMENTS
            + PARABOLAS + CURVES)


def constructors():
    for _ in range(130):
        n = R.choice([1, 2, 3, 3, 4, 4, 5, 6])
        v = distinct(n)
        if R.random() < .5 and n > 1:
            # repeated and collinear vertices
            i = R.randrange(len(v))
            v.insert(R.randrange(len(v) + 1), R.choice([v[i], (v[i] + v[i - 1])/2]))
        if R.random() < .2:
            v = [tuple(c) for c in v]
        run("call", "polygon.Polygon", v)
    for _ in range(40):
        v = distinct(3)
        if R.random() < .4:
            v[R.randrange(3)] = R.choice([v[0], (v[0] + v[1])/2, (v[1] + v[2])*2 - v[1]*3])
        run("call", "polygon.Triangle", v)
    run("call", "polygon.Polygon", [])
    run("call", "polygon.Triangle", [(0, 0), (1, 1)])
    run("call", "polygon.Polygon", [(0, 0), (1, 1), (2, 2, 2)])
    run("call", "polygon.Polygon", [(0, 0), (Float("1.5"), 0), (1, 3)])
    run("call", "polygon.Polygon", [(0, 0), (Float("1.5"), 0), (1, 3)], {"evaluate": False})
    run("call", "polygon.Polygon", [Point(a, 0), Point(0, b), Point(a, 0), Point(0, b)])
    for extra in ([(0, 0), 1], [(0, 0), 1, pi/3], [(0, 0), 1, 2, 3], [(0, 0)]):
        run("call", "polygon.Polygon", extra, {"n": 5})
    for args in ([(0, 0), 1, 2], [(0, 0), 1, Rational(7, 2)], [(0, 0), 1, 5, 9*pi],
                 [(0, 0), 1, 5, r], [(0, 0), 1, 5, 1], [(0, 0), 0, 5], [(0, 0), 1, a],
                 [(1, 2, 3), 1, 5], [(0, 0), 1, 4, pi], [(0, 0), 2, 6, -pi/9]):
        run("call", "polygon.RegularPolygon", args)
    for k in ("sss", "sas", "asa"):
        for v in ((3, 4, 5), (1, 90, 2), (1, 1, 5), (45, 4, 45)):
            run("call", "polygon.Triangle", [], {k: v})
    for v in (0, 180, 60, a, Rational(1, 2)):
        run("call", "polygon.rad", [v])
        run("call", "polygon.deg", [v])
    for args in ([(0, 0), 1], [(0, 0), 0], [(1, 2), a], [(0, 0), S.ImaginaryUnit], [(0, 0)], [],
                 [(1, 2, 3), 1], [(0, 0), (1, 0), (0, 1)], [(0, 0), (1, 1), (2, 2)],
                 [(0, 0), (4, 0), (0, 4)], [(0, 0), (0, 0), (0, 0)], [(0, 0), 1, 2, 3],
                 [x**2 + y**2 - 4], [x**2 + y**2 + 2*x - 6*y - 6], [x**2 + 2*y**2 - 4],
                 [x**2 + y**2 + x*y], [Eq((x - 1)**2 + y**2, 9)], [2*x**2 + 2*y**2 - 8],
                 [x**2 - 4], [x**2 + y**2 - x**3], [Eq(x**2 + y**2, a)]):
        run("call", "ellipse.Circle", args)
    run("call", "ellipse.Circle", [a**2 + b**2 - 9], {"x": "a", "y": b})
    run("call", "ellipse.Circle", [a**2 + b**2 - 9], {"x": "a", "y": x})
    for args in ([(0, 0), 3, 1], [(0, 0), 3, 3], [(0, 0), 0, 3], [(1, 2), 3, 0], [None, 3, 1],
                 [(0, 0), 3], [(0, 0), 3, 1, S.Half], [(0, 0), S.ImaginaryUnit, 1],
                 [(1, 2, 3), 1, 2], [(0, 0), a, b], [(0, 0), None, 2, S.Half],
                 [(0, 0), 5, None, Rational(3, 5)], [(0, 0), 5, None, -1],
                 [(0, 0), 5, None, 0], [(0, 0), 5, None, 1], [(0, 0), 5, None, a],
                 [(0, 0), -3, 1], [(0, 0), Float("1.5"), 1], [(0, 0), a, a]):
        run("call", "ellipse.Ellipse", args)
    run("call", "ellipse.Ellipse", [], {"hradius": 2, "vradius": 4})
    run("call", "ellipse.Ellipse", [], {"hradius": 2, "eccentricity": S.Half})
    for f in (None, (0, 0), (1, 2), (a, b)):
        for l in LINES[:6] + SEGMENTS[:3]:
            run("call", "parabola.Parabola", [f, l])
    run("call", "parabola.Parabola", [(0, 0), Point(1, 2)])
    for args in ([(t, t**2), (t, 0, 1)], [(t,), (t, 0, 1)], [(t, 1, 2), (t, 0, 1)],
                 [(t, 1), (t, 0)], [[t, 1], [t, 0, 1]], [Point(t, 1), (t, 0, 1)]):
        run("call", "curve.Curve", args)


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
KINDS = [(POLYGONS, POLY), (TRIANGLES, POLY + TRI), (REGULAR, POLY + REG), (CIRCLES, ELL),
         (ELLIPSES, ELL), (PARABOLAS, PAR), (CURVES, CUR)]


def properties():
    for entities, names in KINDS:
        for e in entities:
            for name in COMMON + names:
                run("attr", name, [e])


def methods():
    polys = POLYGONS + TRIANGLES + REGULAR
    rounds = CIRCLES + ELLIPSES
    for e in polys:
        run("method", "is_convex", [e])
        for m in ("second_moment_of_area", "first_moment_of_area", "section_modulus"):
            run("method", m, [e])
        run("method", "second_moment_of_area", [e, Point(1, 2)])
        run("method", "section_modulus", [e, Point(1, 2)])
        run("method", "polar_second_moment_of_area", [e])
        run("method", "bisectors", [e])
    for e in POLYGONS[:3]:
        run("method", "bisectors", [e, 3])
    for e in TRIANGLES:
        for m in ("is_equilateral", "is_isosceles", "is_scalene", "is_right"):
            run("method", m, [e])
        for o in TRIANGLES + POLYGONS[:1] + CIRCLES[:1]:
            run("method", "is_similar", [e, o])
    for e in rounds:
        for m in ("second_moment_of_area", "section_modulus"):
            run("method", m, [e])
            run("method", m, [e, Point(1, 2)])
        for m in ("polar_second_moment_of_area", "auxiliary_circle", "director_circle",
                  "evolute", "equation", "arbitrary_point", "plot_interval"):
            run("method", m, [e])
        run("method", "equation", [e, "a", y])
        run("method", "arbitrary_point", [e, "a"])
        run("method", "random_point", [e], {"seed": 3})
        run("method", "_svg", [e])
        if isinstance(e, Circle):
            continue
        for s in (1, 2, a, Rational(1, 2)):
            run("method", "equation", [e], {"_slope": s})
    for e in PARABOLAS:
        run("method", "equation", [e])
        run("method", "equation", [e, "u", "v"])
    for e in polys + CURVES:
        for args in ([], ["a"], [r]):
            run("method", "arbitrary_point", [e, *args])
            run("method", "plot_interval", [e, *args])
    for e in polys[:12]:
        run("method", "_svg", [e, 2, "#FFAAFF"])
    run("method", "arbitrary_point", [CURVES[1], None])

    points = [pt() for _ in range(9)] + SYM_POINTS + [Point(2, 1), Point(0, 0), Point(4, 1)]
    for e in polys + rounds:
        for o in R.sample(points, 6):
            run("method", "encloses_point", [e, o])
            run("in", "", [e, o])
        for o in R.sample(points, 3):
            if e in polys:
                run("method", "distance", [e, o])
            else:
                run("method", "tangent_lines", [e, o])
                run("method", "is_tangent", [e, o])
        for o in R.sample(ENTITIES, 5):
            run("method", "encloses", [e, o])
            run("in", "", [e, o])
        for o in R.sample(LINES + SEGMENTS, 5):
            run("method", "intersection", [e, o])
            if e in rounds:
                run("method", "is_tangent", [e, o])
        for o in R.sample(points, 2):
            run("method", "intersection", [e, o])
        run("method", "intersection", [e, e])
    for e in rounds:
        run("method", "normal_lines", [e, e.center])
        run("method", "normal_lines", [e, (e.center.x, 7)])
    for e in polys:
        for l in R.sample(LINES, 4):
            run("method", "cut_section", [e, l])
        for o in R.sample(POLYGONS[:7] + TRIANGLES[:5], 4):
            run("method", "intersection", [e, o])
            run("method", "distance", [e, o])
    far = [Polygon(*[c + Point(30, 40) for c in e.vertices]) for e in POLYGONS[:7] + TRIANGLES[:5]]
    for e, o in zip(POLYGONS[:7] + TRIANGLES[:5], far[3:] + far[:3]):
        run("method", "distance", [e, o])
        run("method", "distance", [o, e])
    for e in PARABOLAS:
        for o in [e, PARABOLAS[0], Point(0, 0), Point(3, 5), Point(2, 0), Point(1, 2, 3), *LINES[:2]]:
            run("method", "intersection", [e, o])

    moves = polys + rounds + CURVES
    for e in moves:
        for l in R.sample(LINES, 3) + LINES[:2]:
            if e not in CURVES:
                run("method", "reflect", [e, l])
        for ang in (pi/2, pi, 0, -pi/3, r):
            run("method", "rotate", [e, ang])
        run("method", "rotate", [e, pi/2, Point(1, 2)])
        for s in ([2, 2], [2, 3], [-1, 1], [-2, -2], [], [a, a], [1, 0], [Rational(1, 2)]):
            run("method", "scale", [e, *s])
        run("method", "scale", [e, 2, 3, (1, 2)])
        run("method", "scale", [e, 2, 2, Point(1, 2)])
        run("method", "translate", [e, 2, a])
        run("method", "translate", [e])
        run("method", "translate", [e, Rational(1, 2)])
    for e in polys + rounds + CURVES + PARABOLAS:
        for k, v in ((a, 3), (p, 2), (r, a), (x, y), (t, 5), (0, 1), (1, a), (y, u)):
            run("method", "subs", [e, k, v])
        run("method", "xreplace", [e, {a: b, S.Zero: S(7)}]) if False else None
        run("method", "evalf", [e])
        run("method", "evalf", [e, 5])
    for e in REGULAR[:4]:
        run("method", "spin", [e, pi])


def equality():
    for e in POLYGONS + TRIANGLES:
        v = list(e.args)
        for _ in range(4):
            k = R.randrange(len(v))
            w = v[k:] + v[:k]
            if R.random() < .5:
                w.reverse()
            o = Basic.__new__(type(e), *w)
            run("eq", "", [e, o])
            run("hash", "", [e, o])
        w = v[1:2] + v[:1] + v[2:]
        o = Basic.__new__(type(e), *w)
        run("eq", "", [e, o])
    # the same vertex twice
    c = [Point(0, 0), Point(1, 0), Point(0, 1)]
    rings = [Basic.__new__(Polygon, *(c[i] for i in w))
             for w in itertools.product(range(3), repeat=4) if len(set(w)) > 1]
    for e, o in R.sample(list(itertools.combinations(rings, 2)), 60):
        run("eq", "", [e, o])
        if e == o:
            run("hash", "", [e, o])
    pool = ENTITIES + [Circle((0, 0), -1), Ellipse((0, 0), 1, 2), Ellipse((1, 1), -2, 2),
                       Point(0, 0)]
    for e, o in R.sample(list(itertools.product(pool, repeat=2)), 60):
        run("eq", "", [e, o])
    for e in pool[::5]:
        for o in (0, None, (1, 2), e, "x"):
            run("eq", "", [e, o])
    run("eq", "", [Circle((1, 1), -2), Ellipse((1, 1), -2, 2)])
    run("eq", "", [Ellipse((1, 1), -2, 2), Circle((1, 1), -2)])


if __name__ == "__main__":
    constructors()
    properties()
    methods()
    equality()
    print(len(VECTORS), "vectors")
    write("geometry_b", list(VECTORS.values()), __doc__.split("\n\n")[0].replace("\n", " "))
