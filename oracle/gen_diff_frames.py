"""Differential vectors for sympy.physics.vector: ReferenceFrame and Point.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_frames.py

Writes oracle/diff/core_frames.json, replayed by
crates/rsympy-core/tests/diff_frames.rs.

A vector is a small program, because these objects are all state. Each
argument is a step `(object, method, *args)` on the frames N, A, B, C and the
points O, P, Q; an argument `("R", "N")` is that object, `("X", "N", i)` the
axis i of a frame, `("V", [frame, x, y, z], ...)` a Vector and `("M", rows,
cols, *entries)` a Matrix. The answer has what each step gave (or the class
of its exception) and then all that the dicts of all objects hold, in order.
"""

import random
import warnings

import sympy as sp
from sympy import Float, Rational, S, cos, sin, sqrt, symbols
from sympy.physics.vector import Point, ReferenceFrame, Vector, dynamicsymbols

from exprenc import vector, write

a, b, r = symbols("a b r")
t = dynamicsymbols._t
q, u, w = dynamicsymbols("q u w")
FRAMES, POINTS = "NABC", "OPQ"
FRAME_DICTS = ("_dcm_dict", "_dcm_cache", "_ang_vel_dict", "_ang_acc_dict", "_var_dict")
POINT_DICTS = ("_pos_dict", "_vel_dict", "_acc_dict")
VECTORS = []


def read(x, objects):
    """The object that an argument stands for."""
    if isinstance(x, list):
        return [read(i, objects) for i in x]
    if isinstance(x, tuple) and x and x[0] in ("R", "X", "V", "M"):
        tag, *items = x
        if tag == "R":
            return objects[items[0]]
        if tag == "X":
            f = objects[items[0]]
            return (f.x, f.y, f.z)[items[1]]
        if tag == "M":
            return sp.Matrix(items[0], items[1], items[2:])
        return Vector([(sp.ImmutableMatrix(m), objects[i]) for i, *m in items])
    return x


def show(o):
    """The answer as plain values."""
    if isinstance(o, Vector):
        return ("V", *([f.name, *m] for m, f in o.args))
    if isinstance(o, sp.MatrixBase):
        return ("M", isinstance(o, sp.ImmutableMatrix), *o)
    if isinstance(o, (ReferenceFrame, Point)):
        return ("R", o.name)
    if isinstance(o, dict):
        return ("var", len(o))
    if isinstance(o, (list, tuple)):
        return [show(x) for x in o]
    return o


def key(k):
    return k[0].name if isinstance(k, tuple) else k.name


def run(*steps):
    objects = {n: ReferenceFrame(n) for n in FRAMES} | {n: Point(n) for n in POINTS}
    out = []
    for name, method, *args in steps:
        args = [read(x, objects) for x in args]
        try:
            result = getattr(objects[name], method)(*args)
        except Exception as e:  # noqa: BLE001: the exception is the answer
            out.append(("error", type(e).__name__))
        else:
            out.append(show(result))
            if method in ("orientnew", "locatenew"):
                objects[result.name] = result
    state = []
    for name, o in objects.items():
        dicts = FRAME_DICTS if isinstance(o, ReferenceFrame) else POINT_DICTS
        shared = getattr(o, "_dlist", None) or o._pdlist
        assert all(any(d is getattr(o, n) for n in dicts) for d in shared)
        state.append([name, *([[key(k), show(v)] for k, v in getattr(o, d).items()]
                              for d in dicts)])
    return [out, state]


def script(*steps):
    VECTORS.append(vector("script", list(steps), run))


N, A, B, C, O, P, Q = (("R", n) for n in FRAMES + POINTS)
ORDERS = ["123", "231", "312", "132", "213", "321", "121", "131", "212", "232", "313", "323"]
AXES = [("V", ["N", a, S(0), S(0)]), ("V", ["N", S(1), S(2), S(-2)]), ("V", ["N", a, b, S(1)]),
        ("X", "N", 0), ("X", "N", 2)]
# (no trigonometric functions: `trigsimp` is ported elsewhere)
MATRICES = [
    ("M", 3, 3, S(0), S(1), S(0), S(-1), S(0), S(0), S(0), S(0), S(1)),
    ("M", 3, 3, Rational(3, 5), Rational(4, 5), S(0), Rational(-4, 5), Rational(3, 5), S(0),
     S(0), S(0), S(1)),
    ("M", 3, 3, q, sqrt(1 - q**2), S(0), -sqrt(1 - q**2), q, S(0), S(0), S(0), S(1)),
    ("M", 3, 3, a, b, S(0), -b, a, S(0), S(0), S(0), S(1)),
]
QUATERNIONS = [[q, u, w, r], (S(1), S(0), S(0), S(0)), [cos(q), S(0), sin(q), 0], [a, b, 1, 2.5]]
READS = [("A", "dcm", N), ("N", "dcm", A), ("A", "ang_vel_in", N), ("N", "ang_acc_in", A)]


def orientations():
    for axis in AXES:
        for angle in (q, a * t, r, 0, 1.5):
            script(("A", "orient_axis", N, axis, angle), *READS)
    script(("A", "orient_axis", N, q, ("X", "N", 1)), *READS)
    script(("A", "orient_axis", N, ("X", "A", 2), q), *READS)
    script(("A", "orient_axis", N, ("V", ["N", u, S(0), S(0)]), q), *READS)
    script(("A", "orient_axis", N, a, q), ("A", "orient_axis", 3, ("X", "N", 0), q))
    script(("A", "orient_axis", N, ("V",), q), *READS)
    for order in ORDERS + ["XYZ", "zxz", 123, "", "112", "abc", "12"]:
        for kind in ("orient_body_fixed", "orient_space_fixed"):
            script(("A", kind, N, [q, u, w], order), *READS)
        script(("A", "orient", N, "Body", [q, r, 0], order), *READS)
        script(("A", "orient", N, "space", (a, u**2, 1.5), order), *READS)
    script(("A", "orient_body_fixed", N, [q, u], "123"), ("A", "orient_body_fixed", N, a, "123"))
    script(("A", "orient_body_fixed", N, [q, u, w, r], "123"), *READS)
    for numbers in QUATERNIONS:
        script(("A", "orient_quaternion", N, numbers), *READS)
        script(("A", "orient", N, "quaternion", numbers), *READS)
    script(("A", "orient_quaternion", N, [q, u, w]), ("A", "orient_quaternion", N, q))
    for m in MATRICES:
        script(("A", "orient_dcm", N, m), *READS)
        script(("A", "orient_explicit", N, m), *READS)
        script(("A", "orient", N, "DCM", m), *READS)
    script(("A", "orient_dcm", N, [1, 2]), ("A", "orient_explicit", N, a),
           ("A", "orient_dcm", P, MATRICES[0]))
    script(("A", "orient", N, "Euler", [q, u, w], "123"), ("A", "orient", N, 3, [q]),
           ("A", "orient", N, "Axis", [q]), ("A", "orient", P, "Axis", [q, ("X", "N", 0)]))
    for args in [("Axis", [q, ("X", "N", 1)]), ("Axis", [q, ("V", ["N", a, b, r])]),
                 ("Body", [q, u, w], "XZX"), ("Space", [q, u, 0], 312),
                 ("DCM", MATRICES[2]), ("Quaternion", QUATERNIONS[0])]:
        script(("N", "orientnew", "D", *args), ("D", "dcm", N), ("D", "ang_vel_in", N),
               ("D", "variable_map", N), ("N", "variable_map", ("R", "D")),
               ("N", "ang_acc_in", ("R", "D")))
    script(("N", "orientnew", "D", "Nothing", [q]), ("N", "orientnew", 3, "Axis", [q, ("X", "N", 1)]))


def frames():
    chain = [("A", "orient_axis", N, ("X", "N", 2), q), ("B", "orient_axis", A, ("X", "A", 0), u),
             ("C", "orient_body_fixed", B, [w, r, 0], "323")]
    for f in (N, A, B, C):
        script(*chain, ("N", "dcm", f), ("C", "dcm", f), ("C", "ang_vel_in", f),
               ("A", "ang_acc_in", f), ("B", "variable_map", f), ("B", "variable_map", f))
    # orienting again drops what followed from the old orientation
    script(*chain, ("C", "dcm", N), ("B", "orient_axis", A, ("X", "A", 1), w), ("C", "dcm", N))
    script(*chain, ("C", "dcm", N), ("C", "orient_axis", N, ("X", "N", 1), w), ("B", "dcm", N))
    script(*chain, ("A", "orient_dcm", N, MATRICES[1]), ("C", "dcm", N), ("C", "ang_vel_in", N))
    script(*chain, ("N", "dcm", N), ("N", "orient_axis", A, ("X", "A", 1), r), ("C", "dcm", N))
    script(*chain, ("C", "orient_axis", N, ("X", "N", 1), w), ("C", "dcm", N))
    script(("A", "dcm", N), ("A", "ang_vel_in", N), ("A", "ang_acc_in", N), ("A", "dcm", P),
           ("A", "ang_vel_in", 1), ("A", "ang_acc_in", a), ("A", "variable_map", O))
    for value in (0, ("V",), ("V", ["N", a, u, S(0)]), ("V", ["N", a, S(0), S(0)],
                                                       ["A", S(0), q, S(1)]), a, 1, None):
        script(("A", "set_ang_vel", N, value), ("A", "ang_vel_in", N), ("N", "ang_acc_in", A))
        script(chain[0], ("A", "set_ang_vel", N, value), ("N", "ang_vel_in", A),
               ("A", "ang_acc_in", N))
        script(("A", "set_ang_acc", N, value), ("N", "ang_acc_in", A), ("B", "set_ang_acc", 1, value))
    script(("A", "_dict_list", N, 0), ("A", "_dict_list", N, 3), ("A", "_dict_list", A, 1),
           ("N", "__str__"), ("N", "__getitem__", "x"), ("N", "__getitem__", "w"),
           ("N", "__getitem__", 3), ("N", "_rot", 1, q), ("N", "_rot", 4, q))
    for i, j in zip("NABC", "ABCN"):
        script(("A", "set_ang_vel", N, ("X", "N", 0)), ("B", "set_ang_vel", A, ("X", "A", 1)),
               ("C", "set_ang_vel", B, ("X", "B", 2)), ("N", "set_ang_vel", C, ("X", "C", 0)),
               (i, "ang_vel_in", ("R", j)), (i, "_dict_list", B, 1), (i, "_dict_list", C, 0))


def points():
    base = [("A", "orient_axis", N, ("X", "N", 2), q), ("P", "set_pos", O, ("V", ["A", a, S(0), u])),
            ("O", "set_vel", N, ("V", ["N", w, S(0), b]))]
    script(*base, ("P", "vel", N), ("P", "acc", N), ("P", "vel", A), ("O", "acc", N))
    script(*base, ("O", "set_acc", N, 0), ("P", "acc", N), ("P", "set_acc", N, ("X", "A", 0)),
           ("P", "acc", N), ("O", "vel", A), ("P", "vel", B))
    script(*base, ("Q", "set_pos", P, ("X", "N", 1)), ("Q", "vel", N), ("Q", "pos_from", O),
           ("O", "pos_from", Q), ("Q", "pos_from", Q))
    # two ways to a velocity, and a loop
    script(*base, ("Q", "set_pos", P, ("X", "N", 1)), ("Q", "set_pos", O, ("X", "A", 1)),
           ("Q", "vel", N), ("P", "vel", N), ("P", "pos_from", Q))
    script(*base, ("Q", "set_pos", O, ("X", "B", 1)), ("Q", "set_pos", P, ("X", "A", 1)),
           ("Q", "vel", N))
    for theory, x, y in [("v1pt_theory", N, A), ("v2pt_theory", N, A), ("a1pt_theory", N, A),
                         ("a2pt_theory", N, A), ("v1pt_theory", A, N), ("a2pt_theory", N, B),
                         ("v2pt_theory", 1, A), ("a1pt_theory", N, O)]:
        script(*base, ("P", "set_vel", A, ("V", ["A", S(0), q, S(1)])), ("P", theory, O, x, y))
        script(*base, ("P", theory, Q, x, y), ("P", theory, N, x, y))
        script(*base, ("P", "set_vel", A, 0), ("O", "set_acc", N, ("X", "N", 1)),
               ("P", "v2pt_theory", O, N, A), ("P", theory, O, x, y), ("P", "acc", N))
    for value in (0, ("V",), ("V", ["N", a, q, S(0)]), a, 1.5, ("X", "A", 1)):
        script(("O", "locatenew", "D", value), ("O", "set_pos", P, value), ("O", "set_vel", N, value),
               ("O", "set_acc", N, value), ("P", "pos_from", ("R", "O")), ("O", "vel", N))
    script(("O", "locatenew", 3, 0), ("O", "set_pos", N, 0), ("O", "set_vel", P, 0),
           ("O", "vel", P), ("O", "acc", 1), ("O", "vel", N), ("O", "acc", N), ("O", "pos_from", P),
           ("O", "__str__"), ("O", "_check_point", N), ("O", "_pdict_list", P, 0))


def mixed(rng):
    """A random program."""
    # (axes with a length that is a number, or the products grow)
    vectors = [("V", ["N", a, S(0), S(1)]), ("V", ["A", S(0), q, S(0)]), ("V",),
               ("V", ["B", S(1), S(0), Float(0.5)], ["N", S(0), b, S(0)]), 0]
    vectors += [("X", f, i) for f in "NABC" for i in range(3)]

    def step():
        f, g = rng.sample(FRAMES, 2)
        p, o = rng.sample(POINTS, 2)
        f_, g_, o_, v = ("R", f), ("R", g), ("R", o), rng.choice(vectors)
        return rng.choice([
            (f, "orient_axis", g_, ("X", g, rng.randrange(3)), rng.choice([q, u, r, a * t])),
            (f, "orient_axis", g_, ("X", g, rng.randrange(3)), rng.choice([q, u, r, a * t])),
            (f, "orient_axis", g_, ("X", f, rng.randrange(3)), rng.choice([q, w])),
            (f, "orient_body_fixed", g_, rng.sample([q, u, w, r, S(0)], 3), rng.choice(ORDERS)),
            (f, "orient_space_fixed", g_, rng.sample([q, u, w, r, S(0)], 3), rng.choice(ORDERS)),
            (f, "orient_dcm", g_, rng.choice(MATRICES[:2])),
            (f, "dcm", g_), (f, "dcm", g_), (f, "ang_vel_in", g_), (f, "ang_acc_in", g_),
            (f, "variable_map", g_), (f, "set_ang_vel", g_, v), (f, "set_ang_acc", g_, v),
            (p, "set_pos", o_, v), (p, "set_pos", o_, v), (p, "set_pos", o_, v),
            (p, "set_vel", f_, v), (p, "set_vel", f_, v), (p, "set_acc", f_, v),
            (p, "vel", f_), (p, "vel", f_), (p, "acc", f_), (p, "pos_from", o_),
            (p, rng.choice(["v1pt_theory", "v2pt_theory", "a1pt_theory", "a2pt_theory"]),
             o_, f_, g_),
        ])
    script(*(step() for _ in range(rng.randrange(4, 12))))


def main():
    warnings.simplefilter("ignore")
    orientations()
    frames()
    points()
    rng = random.Random(7)
    for _ in range(60):
        mixed(rng)
    write("frames", VECTORS, __doc__)


if __name__ == "__main__":
    main()
