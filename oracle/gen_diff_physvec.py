"""Differential vectors for sympy.physics.vector: Vector, Dyadic, the
functions of `functions` and the printers.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_physvec.py

Writes oracle/diff/core_physvec.json, replayed by
crates/rsympy-core/tests/diff_physvec.rs.

Every vector has the frames N, A (turned by q(t) about N.z) and B (turned by
r about A.x). An argument that is a Vector is written `("V", [frame, x, y,
z], ...)`, a Dyadic `("D", [x, frame, axis, frame, axis], ...)`, a frame
`("F", i)`; the answers likewise, with the names of the frames.
"""

import itertools

import sympy as sp
from sympy import Float, Rational, S, cos, sin, sqrt, symbols
from sympy.physics.vector import (Dyadic, ReferenceFrame, Vector, dynamicsymbols, functions,
                                  printing)

from exprenc import vector, write

a, b, c, r = symbols("a b c r")
t = dynamicsymbols._t
q, u, w = dynamicsymbols("q u w")
NAMES = "NAB"
VECTORS = []


def frames():
    N, A, B = (ReferenceFrame(n) for n in NAMES)
    A.orient_axis(N, N.z, q)
    B.orient_axis(A, A.x, r)
    return N, A, B


def read(x, fs):
    """The object that an argument stands for."""
    if isinstance(x, tuple) and x and x[0] in ("V", "D", "F"):
        tag, *items = x
        if tag == "F":
            return fs[items[0]]
        if tag == "V":
            return Vector([(sp.ImmutableMatrix(m), fs[i]) for i, *m in items])
        axis = lambda i, j: (fs[i].x, fs[i].y, fs[i].z)[j]  # noqa: E731
        return Dyadic([(m, axis(i, j), axis(k, l)) for m, i, j, k, l in items])
    return x


def show(o):
    """The answer as plain values."""
    if isinstance(o, Vector):
        return ("V", *([f.name, *m] for m, f in o.args))
    if isinstance(o, Dyadic):
        return ("D", *([m, str(x), str(y)] for m, x, y in o.args))
    if isinstance(o, sp.MatrixBase):
        return list(o)
    if isinstance(o, (list, tuple)):
        return type(o)(show(x) for x in o)
    if isinstance(o, (set, frozenset)):
        return sorted((show(x) for x in o), key=str)
    return o


def push(op, args, fn, **params):
    def run(*args):
        fs = frames()
        return show(fn(*(read(x, fs) for x in args)))
    VECTORS.append(vector(op, args, run, **params))


def function(name, *args, kw=None):
    """`functions.name(*args)` or `printing.name(*args)`."""
    module = printing if hasattr(printing, name) and name.startswith("v") else functions
    kw = kw or {}
    push("call", list(args), lambda *x: getattr(module, name)(*x, **kw),
         path=f"{module.__name__}.{name}", kw=kw)


def method(name, *args):
    push("method", list(args), lambda o, *x: getattr(o, name)(*x), name=name)


N, A, B = ("F", 0), ("F", 1), ("F", 2)
VS = [
    ("V",),
    ("V", [0, a, S(0), -b]),
    ("V", [1, q, S(1), S(-1)]),
    ("V", [0, a + b, S(1), u], [2, S(0), sin(q), a / b]),
    ("V", [1, Float(2.5), -a - b, -q.diff(t)], [0, sqrt(a), 2 * u.diff(t, 2), S(0)]),
]
DS = [
    ("D",),
    ("D", [a, 0, 0, 0, 1], [S(-1), 0, 1, 0, 1]),
    ("D", [q, 1, 0, 0, 2], [a / b + c, 0, 1, 1, 1], [S(1), 1, 2, 1, 2]),
    ("D", [-a - b, 0, 0, 0, 0], [Float(0.5), 1, 0, 0, 0], [-c * u, 0, 2, 0, 2]),
]
SCALARS = [
    q, q.diff(t), q.diff(t, 2), q.diff(t, 4), q.diff(t, 5), q**2, q.diff(t) ** 2,
    q.diff(t) ** u, 1 / q.diff(t), sqrt(q.diff(t)), sin(q) ** 2, sin(q.diff(t)) / a,
    sp.Function("f")(a), sp.Function("f")(a).diff(a), sp.Function("f")(t, a).diff(t),
    sp.Function("f")(t, a).diff(t, a), sp.Derivative(a, t), q.diff(t) * u.diff(t),
    dynamicsymbols("q_1").diff(t), dynamicsymbols("alpha_1", 2) ** 3, dynamicsymbols("f^2") ** 2,
    sp.Function("f")(q), sp.Function("f")(q.diff(t)) + 1, sp.Max(q, u), abs(q), -q.diff(t, 3),
    [q, "q", (u.diff(t),)], {"a": q}, sp.Tuple(q, u.diff(t)), None, "text", 3,
]
ORDERS = ["123", "231", "312", "132", "213", "321", "121", "131", "212", "232", "313", "323"]


def main():
    speeds, coords = list(dynamicsymbols("u1:4")), list(dynamicsymbols("q1:4"))
    for kind, order in itertools.product(["body", "Space"], ORDERS + ["xyz", "ZXZ", "1", "11"]):
        function("kinematic_equations", speeds, coords, kind, order)
    function("kinematic_equations", [0, 0, 0], coords, "body", "123")
    function("kinematic_equations", [a, 0, b], [r, S(0), a * t], "space", 321)
    function("kinematic_equations", speeds, coords + [q], "quaternion")
    function("kinematic_equations", tuple(speeds), coords + [q], "quaternion")
    function("kinematic_equations", speeds, coords, "quaternion")
    function("kinematic_equations", speeds[:2], coords, "body", "123")
    function("kinematic_equations", a, coords, "body", "123")
    function("kinematic_equations", speeds, coords, "euler")

    for v in VS + DS:
        for name in ("vsprint", "vlatex", "vpprint", "vsstrrepr"):
            function(name, v)
        function("vpprint", v, kw={"use_unicode": False, "wrap_line": False})
        method("__str__", v)
        method("__neg__", v)
        method("doit", v)
        method("evalf", v)
        method("evalf", v, 5, {a: 2, b: 3})
        method("subs", v, {a: 0, b: Rational(1, 2)})
        method("subs", v, a, b)
        method("xreplace", v, {a: q, b: S(1)})
        for x in (0, 2, a, 1.5, q, "a", [a], None):
            method("__mul__", v, x)
            method("__truediv__", v, x)
            method("__eq__", v, x)
            method("__add__", v, x)
            method("__sub__", v, x)
            method("__rsub__", v, x)
            method("dot", v, x)
            method("cross", v, x)
        for f in (N, A, B, 1):
            method("express", v, f)
            method("dt", v, f)
            method("to_matrix", v, f)
            function("time_derivative", v, f, 2)
            function("time_derivative", v, f, 0)
        function("time_derivative", v, N, -1)
        function("time_derivative", v, N, Rational(1, 2))
        function("express", v, N, B)
        function("express", v, N, kw={"variables": True})
    for d in DS:
        method("express", d, N, A)
        method("to_matrix", d, N, B)
    for x, y in itertools.product(VS + DS, repeat=2):
        for name in ("__add__", "__sub__", "__eq__", "__mul__"):
            method(name, x, y)
        for name in ("dot", "cross", "outer"):
            function(name, x, y)
    for v in VS:
        for name in ("magnitude", "normalize"):
            method(name, v)
        for f, x, flag in itertools.product((N, B), (a, r, q, t), (True, False)):
            method("diff", v, x, f, flag)
        method("free_symbols", v, A)
        method("free_dynamicsymbols", v, A)
        method("angle_between", v, VS[1])
        function("get_motion_params", N, kw={})
    for x in SCALARS:
        for name in ("vsprint", "vlatex", "vpprint", "vsstrrepr"):
            function(name, x)
        function("vpprint", x, kw={"use_unicode": False})
    function("vlatex", q.diff(t) / 2, kw={"mode": "inline", "fold_short_frac": True})
    function("vsprint", Float(2.5) * q, kw={"full_prec": True})
    function("vsprint", q, kw={"nonsense": True})
    for x in (a, q, a * q + t, cos(t), 3):
        function("express", x, N)
        function("express", x, N, kw={"variables": True})
        for order in (0, 1, 2, -1, 0.5):
            function("time_derivative", x, N, order)
    for name in ("dot", "cross", "outer"):
        function(name, a, VS[1])
    write("physvec", VECTORS, __doc__)


if __name__ == "__main__":
    main()
