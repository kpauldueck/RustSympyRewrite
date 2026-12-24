"""Differential vectors for sympy.physics.hep.gamma_matrices.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_gamma.py

Writes oracle/diff/core_gamma.json, replayed by
crates/rsympy-core/tests/diff_gamma.rs. Random lines of gamma matrices with
all patterns of contraction, alone, times momenta and in sums, go through
every function of the module. An answer that is a matrix is written as
(class, rows, columns, *entries).
"""

import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402
from sympy import MatrixBase, S, eye, symbols  # noqa: E402
from sympy.physics.hep import gamma_matrices as gm  # noqa: E402
from sympy.tensor.tensor import (  # noqa: E402
    TensMul, TensorHead, TensorIndex, TensorIndexType, TensorManager)

from exprenc import fresh_state, write  # noqa: E402

rng = random.Random(7)
L = gm.LorentzIndex
G = gm.GammaMatrix
E = TensorIndexType("Euclid", dummy_name="E", dim=3)
p, q = TensorHead("p", [L]), TensorHead("q", [L])
T = TensorHead("T", [L, L])
N = TensorHead("N", [L], comm=1)
X = TensorHead("X", [E])
x, y = symbols("x y")

vectors = []
seen = set()


def show(o):
    if isinstance(o, MatrixBase):
        return (type(o).__name__, *o.shape, *o)
    if isinstance(o, tuple):
        return tuple(show(i) for i in o)
    return o


def vec(name, *args):
    c = codec.Codec()
    texts = [c.encode(a) for a in args]
    key = codec.dumps([name, texts])
    if key in seen:
        return
    seen.add(key)
    fresh_state()
    TensorManager.clear()
    v = {"op": name, "args": texts}
    try:
        out = getattr(gm, name)(*map(codec.decode, texts))
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        if type(exc).__name__ == "UnboundLocalError":
            return  # (a slip of SymPy's that rsympy says it has not ported)
        v["out"] = {"error": type(exc).__name__}
    else:
        try:
            v["out"] = c.encode(show(out))
        except codec.Unencodable:
            return
    vectors.append(v)


def index(i, up=True):
    return TensorIndex(f"m{i}", L, up)


def line(n, pairs):
    """n gamma matrices, `pairs` pairs of which are contracted."""
    where = list(range(n))
    rng.shuffle(where)
    out = [index(i) for i in range(n)]
    for _ in range(pairs):
        a, b = sorted((where.pop(), where.pop()))
        out[a], out[b] = index(a), index(a, False)
        if rng.random() < 0.3:
            out[a], out[b] = out[b], out[a]
    return out


def product(factors):
    r = S.One
    for f in factors:
        r = r * f
    return r


def slashed(names):
    out = []
    for i, h in enumerate(names):
        k = TensorIndex(f"s{i}", L)
        out += [h(k), G(-k)]
    return product(out)


ALL = ("kahane_simplify", "_simplify_single_line", "simplify_gamma_expression",
       "_trace_single_line", "gamma_trace")


def study(t, names=ALL):
    for name in names:
        vec(name, t)


terms = []
for n in range(1, 9):
    for pairs in range(n // 2 + 1):
        for _ in range(4 if n > 3 else 2):
            t = product(G(i) for i in line(n, pairs))
            names = ALL if n < 7 else ALL[:2] + ALL[-1:]
            # (the trace of six or more different ones has very many terms)
            study(t, names if n - 2 * pairs < 7 and pairs else ALL[:2])
            if n < 6:
                terms.append(t)

# gamma matrices among other tensors
for _ in range(45):
    n = rng.randint(1, 5)
    idx = line(n, rng.randint(0, n // 2))
    factors = [G(i) for i in idx]
    for h in rng.sample([p, q, N, p], rng.randint(1, 3)):
        i = -rng.choice(idx) if rng.random() < 0.5 else TensorIndex(
            f"f{rng.randint(0, 2)}", L)
        if sum(i in f.indices or -i in f.indices for f in factors) > 1:
            continue
        if any(i in f.indices for f in factors):
            continue
        factors.insert(rng.randint(0, len(factors)), h(i))
    if rng.random() < 0.5:
        factors.insert(0, rng.choice([2, -3, x, x + y, S.Half]))
    try:
        t = product(factors)
    except ValueError:
        continue
    study(t, ALL[1:])
    vec("extract_type_tens", t, G)
    vec("extract_type_tens", t, p)
    if any(f == G(i) for f in factors for i in idx):
        vec("simplify_gpgp", t)

for names in ([p], [p, p], [p, q], [q, p, p], [p, q, q], [p, q, p, q], [p, p, p, p],
              [q, q, p, p], [p, p, q, p, p], [N, N], [N, N, p, p],
              [p, q, p, q, p, q], [p, p, q, q, p]):
    t = slashed(names)
    for s in (t, 3 * t, x * t):
        study(s, ALL[1:])
        vec("simplify_gpgp", s)
        vec("simplify_gpgp", s, False)
vec("simplify_gpgp", slashed([p, p]) * T(index(8), index(9)))
vec("simplify_gpgp", T(index(8), index(9)) * slashed([p, p, q, q]))

# sums
for free in ([], [0], [0, 1]):
    same = [t for t in terms if hasattr(t, "get_free_indices")
            and [i.name for i in t.get_free_indices()] == [f"m{i}" for i in free]
            and all(i.is_up for i in t.get_free_indices())]
    for a in same[:4]:
        for b in same[1:4]:
            study(a + 2 * b)

# other things
m0, m1, m2, m3 = map(index, range(4))
g = [G(i) for i in (m0, m1, m2, m3)]
for n in range(5):
    vec("_gamma_trace1", *g[:n])
vec("_gamma_trace1", *g, g[0], g[1])
for t in (x, 2 * x, S.One, S.Zero, x + y, eye(4).as_immutable(), 3 * eye(4).as_immutable(), p(m0), p(m0) * q(m1),
          X(TensorIndex("e", E)), 5 * g[0], L.metric(m0, m1), T(m0, -m0), g[0] * T(m0, -m0),
          TensMul(S(2), g[0]), TensMul(S(3)), G(m0) * X(TensorIndex("e", E)) * G(-m0)):
    study(t)
    vec("extract_type_tens", t, G)
    vec("simplify_gpgp", t)

# (the text of a head is in every vector many times: `@p@` stands for it)
NAMES = {}
for obj in (L, E, G, p, q, T, N, X, L.metric):
    text = codec.Codec().encode(obj)["expr"]
    for k, v in NAMES.items():
        text = text.replace(v, f"@{k}@")
    NAMES[str(obj.args[0])] = text


def short(v):
    if isinstance(v, str):
        for k, text in NAMES.items():
            v = v.replace(text, f"@{k}@")
        return v
    if isinstance(v, (list, tuple)):
        return [short(x) for x in v]
    if isinstance(v, dict):
        return {k: short(x) for k, x in v.items()}
    return v


if __name__ == "__main__":
    write("gamma", [short(v) for v in vectors],
          "sympy.physics.hep.gamma_matrices", names=NAMES)
