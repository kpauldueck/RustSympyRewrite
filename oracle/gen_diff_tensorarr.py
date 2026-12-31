"""Differential vectors for `replace_with_arrays` (sympy.tensor.tensor): the
components of tensor expressions.

Writes oracle/diff/core_tensorarr.json, replayed by
crates/rsympy-core/tests/diff_tensorarr.rs. Run from the repository root:

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_tensorarr.py
"""

import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402
from sympy import Array, Integer, Rational, sympify, symbols  # noqa: E402
from sympy.tensor.array import NDimArray  # noqa: E402
from sympy.tensor.tensor import (  # noqa: E402
    TensAdd, TensMul, TensorElement, TensorHead, TensorIndexType, TensorManager,
    tensor_indices)
from sympy.tensor.toperators import PartialDerivative  # noqa: E402

from exprenc import fresh_state, write  # noqa: E402

rng = random.Random(3)
L = TensorIndexType("L")
E2 = TensorIndexType("E", dim=2)
x, y, z, t = symbols("x y z t")
i, j, k, l = tensor_indices("i j k l", L)
e, f = tensor_indices("e f", E2)
A = TensorHead("A", [L])
B = TensorHead("B", [L])
H = TensorHead("H", [L, L])
K = TensorHead("K", [L, L])
T = TensorHead("T", [L] * 3)
V = TensorHead("V", [E2])
M = TensorHead("M", [E2, L])
S = TensorHead("S", [])

a1, b1 = [x, 2 * y], [3, x * y]
h1, k1 = [[1, x], [y, 4]], [[x, 2], [0, z]]
t1 = [[[1, 2], [x, 0]], [[y, 3], [5, z]]]
METRICS = [{}, {L: [[1, 0], [0, -1]]}, {L: [[2, 1], [1, 3]]},
           {L: [[1, 2], [0, 5]], E2: [[0, 1], [1, 0]]}]
VALUES = {A(i): a1, A(-i): a1, B(i): b1, B(-j): b1, H(i, j): h1, H(i, -j): h1,
          H(-j, i): h1, K(i, j): k1, K(-i, -j): k1, K(i, -i): k1, T(i, j, k): t1,
          T(i, -j, k): t1, V(e): [z, 1], V(-e): [z, 1], M(e, i): [[1, z], [2, 3]],
          M(-e, i): [[1, z], [2, 3]]}
BY_HEAD = {}
for key, val in VALUES.items():
    BY_HEAD.setdefault(key.args[0], []).append((key, val))

EXPRS = [
    A(i), A(-i), A(j), H(i, j), H(j, i), H(-i, j), H(i, -j), H(-i, -j), H(i, -i),
    H(-i, i), K(i, -i), K(-i, i), T(i, j, k), T(k, j, i), T(i, -i, k), T(i, k, -k),
    T(-k, i, -j), T(i, j, -i), A(i) * B(j), A(i) * B(-i), A(-i) * B(i), 2 * A(i),
    x * A(i) * B(j), A(i) + B(i), A(i) - 3 * B(i), H(i, j) + H(j, i),
    H(i, j) / 2 - H(j, i) / 2, H(i, j) + A(i) * B(j), H(i, j) * A(-j),
    H(i, j) * A(-i) * B(-j), H(i, j) * K(-j, k), H(i, j) * K(-j, -i),
    T(i, j, k) * A(-k), T(i, j, k) * H(-j, -k), A(i) * B(-i) + 5, H(i, -i) + x,
    A(i) * A(-i) * B(j), (A(i) + B(i)) * A(-i), V(e), V(-e), V(e) * V(-e),
    M(e, i), M(-e, -i), M(e, i) * A(-i), M(e, i) * V(-e), M(e, i) * M(-e, j),
    H(i, j) * K(k, l), A(l) * T(i, -l, j) + H(i, j),
    TensorElement(H(i, j), {i: 1}), TensorElement(H(i, j), {j: 0}),
    TensorElement(H(i, -j), {i: 0, j: 1}), TensorElement(T(i, j, k), {j: 1}),
    TensorElement(A(i) * B(j), {i: 1}),
    TensAdd(H(i, j), K(j, i)), TensMul(3, A(i), B(j)), S(),
]
DERIVS = [
    PartialDerivative(A(i), A(j)), PartialDerivative(A(i), A(-j)),
    PartialDerivative(A(i), B(j)), PartialDerivative(A(i), A(i)),
    PartialDerivative(H(i, j), A(k)), PartialDerivative(H(i, j), A(j)),
    PartialDerivative(A(i) * A(j), A(k)), PartialDerivative(A(i) * A(-i), A(j)),
    PartialDerivative(A(i) + B(i), A(j)), PartialDerivative(A(i), A(j), A(k)),
    PartialDerivative(A(i) * B(-i), A(j), A(k)), PartialDerivative(A(i), x),
    PartialDerivative(A(-i), A(-j)), PartialDerivative(A(i) * B(j), A(j)),
]
# (derivatives by these)
BASES = {A: [x, y], B: [2 * x, x * y]}

vectors = []


def norm(v):
    if isinstance(v, NDimArray):
        return Array(v) if not v.shape or len(v) else v.as_immutable()
    return sympify(v)


def vec(expr, repl, indices):
    c = codec.Codec()
    pairs = [(key, Array(val)) for key, val in repl.items()]
    try:
        texts = [c.encode(expr), c.encode(pairs), c.encode(indices)]
    except codec.Unencodable:
        return
    fresh_state()
    TensorManager.clear()
    v = {"op": "replace_with_arrays", "args": texts}
    ex, pr, ix = map(codec.decode, texts)
    try:
        out = norm(ex.replace_with_arrays(dict(pr), ix))
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        v["out"] = {"error": type(exc).__name__}
    else:
        v["out"] = c.encode(out)
    vectors.append(v)


def orders(expr):
    free = list(expr.get_free_indices())
    yield None
    yield free
    if len(free) > 1:
        yield free[::-1]
    if free:
        yield [-free[0], *free[1:]]
        yield [-q for q in free]
        yield [q.args[0] if q.is_up else -q.args[0] for q in free]
        yield [-q.args[0] for q in free]
        yield free[1:]
        yield [free[0]] * len(free)
        yield [*free, l]


def heads(expr):
    return sorted({q.args[0] for q in expr.atoms(type(A(i)))}, key=lambda h: h.name)


for expr in EXPRS:
    for metric in METRICS:
        for order in orders(expr):
            if rng.random() < 0.5:
                continue
            repl = {}
            for h in heads(expr):
                if h in BY_HEAD:
                    key, val = rng.choice(BY_HEAD[h])
                    repl[key] = val
            vec(expr, {**repl, **metric}, order)
for expr in DERIVS:
    for metric in METRICS:
        for order in orders(expr):
            if rng.random() < 0.3:
                continue
            repl = {}
            for h in heads(expr):
                key = rng.choice([h(i), h(-i)]) if h.rank == 1 else H(i, j)
                repl[key] = BASES.get(h, [[x**2, x * y], [y, x + y]])
            vec(expr, {**repl, **metric}, order)
# (shapes that do not fit)
vec(V(e), {V(e): [1, 2, 3]}, [e])
vec(V(e), {V(e): [[1, 2], [3, 4]]}, [e])
vec(A(i), {L: [1, 2], A(i): [1, 2]}, [i])
vec(A(i), {B(i): [1, 2]}, [i])
vec(A(i) * A(-i), {A(i): [1, Rational(1, 2), Integer(3)]}, [])

# (`@A@` stands for the long text of a head, as in core_tensor.json)
NAMES = {}
for obj in (L, E2, A, B, H, K, T, V, M, S):
    text = codec.Codec().encode(obj)["expr"]
    for name, long in NAMES.items():
        text = text.replace(long, f"@{name}@")
    NAMES[str(obj.args[0])] = text
for name, obj in {"i": i, "j": j, "k": k, "l": l, "-i": -i, "-j": -j, "-k": -k}.items():
    NAMES[name] = codec.Codec().encode(obj)["expr"].replace(NAMES["L"], "@L@")


def short(v):
    if isinstance(v, str):
        for name, long in NAMES.items():
            v = v.replace(long, f"@{name}@")
        return v
    if isinstance(v, list):
        return [short(x) for x in v]
    if isinstance(v, dict):
        return {name: short(x) for name, x in v.items()}
    return v


if __name__ == "__main__":
    write("tensorarr", [short(v) for v in vectors],
          "replace_with_arrays of sympy.tensor.tensor", names=NAMES)
