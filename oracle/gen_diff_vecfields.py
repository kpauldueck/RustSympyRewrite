"""Differential vectors for the field operators of `sympy.vector`
(operators.py, functions.py, integrals.py).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_vecfields.py

Writes oracle/diff/core_vecfields.json, replayed by
crates/rsympy-core/tests/diff_vecfields.rs.

Answers that `areaenc` cannot write as constructor calls are left out, and so
are sums over two coordinate systems: SymPy then works in the system that
comes first in a set.
"""

import json
import random

from sympy import (Add, Function, Integer, Mul, Rational,
                   cos, exp, log, sin, sqrt, symbols)
from sympy.vector import (CoordSys3D, Curl, Divergence, Gradient, Laplacian,
                          Vector, curl,
                          directional_derivative, divergence, gradient,
                          is_conservative, is_solenoidal, laplacian)
from sympy.vector.functions import orthogonalize, scalar_potential_difference
from sympy.vector.operators import _split_mul_args_wrt_coordsys

from areaenc import vector, write

R = random.Random(20261224)
a, b, q = symbols("a b q")
VECTORS = []
C = CoordSys3D("C")
D = C.locate_new("D", a*C.i + 2*C.k)
P = C.orient_new_axis("P", q, C.k)


def add(op, args, fn):
    v = vector(op, args, fn)
    if "New_(" not in json.dumps(v):
        VECTORS.append(v)


def number():
    return R.choice([Integer(R.randint(-4, 5)), Rational(R.randint(-9, 9), R.randint(1, 5)), a, b])


def scalar(s, depth=2):
    """an expression in the three `s`"""
    if depth == 0 or R.random() < 0.15:
        return R.choice([*s, *s, *s, number(), s[0]**2, s[1]**3, 1/s[2], sqrt(s[0])])
    kind = R.random()
    if kind < 0.45:
        return Mul(*[scalar(s, depth - 1) for _ in range(R.randint(2, 3))])
    if kind < 0.8:
        return Add(*[scalar(s, depth - 1) for _ in range(R.randint(2, 3))])
    if R.random() < 0.15:
        return Function("f")(R.choice(s))  # (of other than a symbol: random Dummies)
    f = R.choice([sin, cos, exp, log, lambda e: e**2])
    return f(scalar(s, depth - 1))


def field(c, depth=1, scalars=None):
    s = scalars or c.base_scalars()
    v = Vector.zero
    for unit in c.base_vectors():
        if R.random() < 0.75:
            v += scalar(s, depth)*unit
    return v


def operators(s, v):
    for d in (True, False):
        add("gradient", [s, d], lambda e, d: gradient(e, doit=d))
        add("curl", [v, d], lambda e, d: curl(e, doit=d))
        add("divergence", [v, d], lambda e, d: divergence(e, doit=d))
    add("laplacian", [s], laplacian)
    for cls, e in ((Gradient, s), (Curl, v), (Divergence, v), (Laplacian, s), (Laplacian, v)):
        add("doit", [cls(e)], lambda e: e.doit())


for i in range(36):
    c = (C, D, C, P)[i % 4]
    s, v = scalar(c.base_scalars()), field(c)
    operators(s, v)
    if i % 3 == 0:
        add("laplacian", [v], laplacian)
    add("directional_derivative", [s, field(c, 0)], directional_derivative)
    add("directional_derivative", [v, field(c, 0)], directional_derivative)
# what is no field of one system
for e in (Vector.zero, a*b, Integer(3), C.i, C.x, a*C.k):
    if isinstance(e, Vector):
        operators(C.x, e)
    else:
        operators(e, Vector.zero)
        for op in (curl, divergence, is_conservative, is_solenoidal):
            add(op.__name__, [e] + [True]*(op in (curl, divergence)), op)
# products over two systems
for i in range(16):
    other = (D, P)[i % 2]
    s = scalar(other.base_scalars(), 0)*R.choice([C.x, C.y, C.x*C.z])
    v = R.choice([*other.base_scalars()])*R.choice(C.base_vectors())
    add("split", [s*a], _split_mul_args_wrt_coordsys)
    add("gradient", [s, True], lambda e, d: gradient(e, doit=d))
    if i % 2 == 0:  # (P would need trigsimp)
        add("curl", [v, True], lambda e, d: curl(e, doit=d))
        add("divergence", [v, True], lambda e, d: divergence(e, doit=d))

# conservative and solenoidal fields, with nothing for simplify() to do
x, y, z = C.base_scalars()
for f in (y*z*C.i + x*z*C.j + x*y*C.k, x*C.i + y*C.j, y*C.i, C.i, a*C.j - C.k,
          x*C.i - y*C.j, 2*x*C.i, Vector.zero, y*C.i - x*C.j, z*C.i + x*C.k):
    add("is_conservative", [f], is_conservative)
    add("is_solenoidal", [f], is_solenoidal)
points = [C.origin, C.origin.locate_new("P1", 2*C.i + C.j), C.origin.locate_new("P2", a*C.k)]
for i in range(12):
    add("potential_difference", [scalar((x, y, z), 1), C, R.choice(points), R.choice(points)],
        scalar_potential_difference)

for i in range(20):
    vs = [sum((R.randint(-2, 3)*w for w in C.base_vectors()), Vector.zero)
          for _ in range(R.randint(1, 3))]
    for normal in (False, True):
        add("orthogonalize", [normal, *vs],
            lambda normal, *vs: tuple(orthogonalize(*vs, orthonormal=normal)))

# Curvilinear systems, whose Lambda has Dummies: the components of the field
# in, and those of the answer out, with symbols for the base scalars.
u = symbols("u1:4")


def curvilinear(op):
    def fn(kind, *f):
        c = CoordSys3D("S", transformation=kind)
        given = [e.xreplace(dict(zip(u, c.base_scalars()))) for e in f]
        if len(given) == 3:
            given = [sum((e*w for e, w in zip(given, c.base_vectors())), Vector.zero)]
        out = op(given[0])
        back = dict(zip(c.base_scalars(), u))
        if not isinstance(out, Vector):
            return out.xreplace(back)
        return tuple(out.components.get(w, Integer(0)).xreplace(back) for w in c.base_vectors())
    return fn


for i in range(24):
    kind = ("spherical", "cylindrical")[i % 2]
    s = scalar(u)
    v = [scalar(u, 1) for _ in range(3)]
    add("curvilinear gradient", [kind, s], curvilinear(gradient))
    add("curvilinear laplacian", [kind, s], curvilinear(laplacian))
    add("curvilinear curl", [kind, *v], curvilinear(curl))
    add("curvilinear divergence", [kind, *v], curvilinear(divergence))

write("vecfields", VECTORS,
      "gradient, curl, divergence and what is made of them "
      "(oracle/gen_diff_vecfields.py)",
      {f"<{e}>": e for c in (C, D, P) for e in (*c.base_vectors(), *c.base_scalars(), c)})
