"""Differential vectors for the classes of `sympy.vector`: vectors, dyadics,
coordinate systems, points and orienters, and how they print.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_vector.py

Writes oracle/diff/core_vector.json, replayed by
crates/rsympy-core/tests/diff_vector.rs. A dict comes back as the list of its
values in the order of the keys' names; answers that `areaenc` cannot write
as constructor calls are left out.
"""

import json
import random

from sympy import (Function, Integral, Integer, Rational, cos, diff, latex, pi, pretty, sin, sqrt,
                   sstr, symbols, trigsimp)
from sympy.vector import CoordSys3D, Vector, express, matrix_to_vector
from sympy.vector.dyadic import Dyadic
from sympy.vector.scalar import BaseScalar

from areaenc import enc, vector, write

R = random.Random(20261223)
a, b, q, t = symbols("a b q t")
f = Function("f")
VECTORS = []
C = CoordSys3D("C")
P = C.orient_new_axis("P", q, C.k)
D = C.locate_new("D", a*C.i + 2*C.k)
B = D.orient_new_body("B", q, pi/2, 0, "XYZ")
W = C.create_new("W", transformation="cylindrical")
SYSTEMS = [C, P, D]
BUSY = [C, P, D, B]


# A base scalar rebuilt from its args loses its name but still equals the
# original, so which of the two an answer holds is up to SymPy's cache, and
# changes with the hash seed. Both are written as the original.
RENAMED = {enc(BaseScalar(i, c)): enc(x)
           for c in (*BUSY, W) for i, x in enumerate(c.base_scalars())}


def named(v):
    if isinstance(v, str):
        for old, new in RENAMED.items():
            v = v.replace(old, new)
        return v
    if isinstance(v, dict):
        return {k: named(x) for k, x in v.items()}
    return [named(x) for x in v] if isinstance(v, list) else v


def add(op, args, fn):
    v = named(vector(op, args, fn))
    if "New_(" not in json.dumps(v):
        VECTORS.append(v)


def scalar(c):
    x = R.choice(c.base_scalars())
    return R.choice([Integer(R.randint(-3, 4)), Integer(1), Integer(-1), Rational(1, 2), a, -b,
                     a + b, a - 1, a/b, sqrt(a), x, x**2, x + a, cos(q), a*x, 1/x, f(t),
                     Integral(f(t), t), a**2/b + x])


def vect(c=None, most=3):
    v = Vector.zero
    for _ in range(R.randint(1, most)):
        s = c or R.choice(SYSTEMS)
        v += scalar(s)*R.choice(s.base_vectors())
    return v


def dyad(c=None):
    d = Dyadic.zero
    for _ in range(R.randint(1, 3)):
        s = c or R.choice(SYSTEMS)
        d += scalar(s)*(R.choice(s.base_vectors()) | R.choice(s.base_vectors()))
    return d


def values(d):
    return [v for _, v in sorted(d.items(), key=lambda kv: str(kv[0]))]


def printed(e):
    add("str", [e], sstr)
    add("latex", [e], latex)
    add("pretty", [e], lambda e: pretty(e, use_unicode=True, wrap_line=False))


for i in range(24):
    c = R.choice(SYSTEMS) if i % 3 else None
    u, v, d, e = vect(c), vect(c), dyad(c), dyad(c)
    printed(u)
    printed(d)
    if i % 3 == 0:
        printed(R.choice([u + v, a*(u + v), scalar(C)*C.x, u/a, C.x + a]))
        add("neg", [u], lambda u: -u)
        add("components", [u], lambda u: values(u.components))
    s = scalar(c or C)
    for op, x, y in (("add", u, v), ("sub", u, v), ("add", d, e), ("mul", s, v), ("mul", e, s),
                     ("div", u, s)):
        fn = {"add": lambda x, y: x + y, "sub": lambda x, y: x - y,
              "mul": lambda x, y: x*y, "div": lambda x, y: x/y}[op]
        if i % 2 == 0:
            add(op, [x, y], fn)
    if c is not None:
        for op, x, y in (("dot", u, v), ("cross", u, v), ("outer", u, v), ("dot", d, u),
                         ("cross", d, u), ("dot", u, d), ("cross", u, d), ("dot", d, e)):
            add(op, [x, y], lambda x, y, op=op: getattr(x, op)(y))
        add("magnitude", [u], lambda u: u.magnitude())
        add("normalize", [u], lambda u: u.normalize())
        add("projection", [u, v], lambda u, v: u.projection(v))
        add("to_matrix", [u, c], lambda u, c: u.to_matrix(c))
        add("to_matrix", [d, c], lambda u, c: u.to_matrix(c))
        add("diff", [u, R.choice([a, q, t, c.x])], diff)
        add("subs", [u, a, R.choice([Integer(0), b, c.x + 1])], lambda u, x, y: u.subs(x, y))

for c in (*BUSY, W):
    add("str", [c], sstr)
    add("lame", [c], lambda c: list(c.lame_coefficients()))
    for u in (*c.base_vectors(), *c.base_scalars()):
        printed(u)
for c in BUSY:
    for d in BUSY:
        if (c, d) in ((B, C), (P, B), (B, P)):
            continue  # (slow)
        add("position_wrt", [c, d], lambda c, d: c.position_wrt(d))
        if c != d:
            add("rotation_matrix", [c, d], lambda c, d: c.rotation_matrix(d))
            add("scalar_map", [c, d], lambda c, d: values(c.scalar_map(d)))
            add("express", [vect(c, 2), d], lambda e, d: express(e, d))
            add("express_variables", [c.x*c.i + a*c.y*c.k, d],
                lambda e, d: express(e, d, variables=True))
for i in range(12):
    u = vect(None, 2)
    add("trigsimp", [(sin(q)**2 + cos(q)**2)*u], trigsimp)
    add("matrix_to_vector", [vect(P, 2).to_matrix(P), P], matrix_to_vector)

write("vector", VECTORS, "the classes of sympy.vector (oracle/gen_diff_vector.py)",
      {f"<{e}>": e for c in (*BUSY, W) for e in (*c.base_vectors(), *c.base_scalars(), c)})
