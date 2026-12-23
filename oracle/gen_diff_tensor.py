"""Differential vectors for sympy.tensor.tensor and sympy.tensor.toperators.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_tensor.py

Writes oracle/diff/core_tensor.json, replayed by
crates/rsympy-core/tests/diff_tensor.rs. Random products and sums of tensors
of two index types (a symmetric metric, an antisymmetric one), with each kind
of symmetry and commutation, go through the operators, canonicalization,
contraction, substitution, printing, derivatives and matching. Objects travel
as in the recordings of SymPy's own tests (oracle/suite/codec.py), and SymPy
works on what was read back, as rsympy does.
"""

import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402
from sympy import Symbol, latex, pretty, symbols  # noqa: E402
from sympy.core.symbol import Wild  # noqa: E402
from sympy.tensor.indexed import Indexed  # noqa: E402
from sympy.tensor.tensor import (  # noqa: E402
    TensAdd, TensMul, TensorHead, TensorIndex, TensorIndexType, TensorSymmetry,
    TensorManager, WildTensorHead, WildTensorIndex, TensorElement,
    riemann_cyclic, tensor_indices)
from sympy.tensor.toperators import PartialDerivative  # noqa: E402

from exprenc import fresh_state, write  # noqa: E402

rng = random.Random(2)

L = TensorIndexType("Lorentz", dummy_name="L")
Q = TensorIndexType("Spinor", dummy_name="S", dim=4, metric_symmetry=-1,
                    metric_name="C")
N = TensorIndexType("Nosym", dummy_name="N", dim=3, metric_symmetry=0)
x, y = symbols("x y")
sym = TensorSymmetry.fully_symmetric
A = TensorHead("A", [L])
B = TensorHead("B", [L])
F = TensorHead("F", [L, L], sym(-2))
H = TensorHead("H", [L, L], sym(2))
R = TensorHead("R", [L] * 4, TensorSymmetry.riemann())
T = TensorHead("T", [L] * 3)
P = TensorHead("P", [L] * 3, TensorSymmetry.direct_product(1, -2))
ps = TensorHead("psi", [Q], None, 1)
ch = TensorHead("chi", [Q], None, 1)
M = TensorHead("M", [Q, Q])
G = TensorHead("G", [L, Q, Q], None, 2)
V = TensorHead("V", [N])
W2 = TensorHead("W", [N, N], sym(2))
O = TensorHead("O", [])

HEADS = [A, A, B, F, F, H, R, T, P, ps, ch, M, G, V, W2, L.metric, L.metric,
         L.delta, Q.metric, Q.metric, N.metric, O]
COEFFS = [2, -1, x, x + y, -3 * x, Symbol("k") / 2]


def product(n, free_names=("a", "b", "c", "e", "f", "g")):
    """A product of n tensors in which many indices are contracted."""
    heads = [rng.choice(HEADS) for _ in range(n)]
    slots = [(i, j) for i, h in enumerate(heads) for j in range(h.rank)]
    idx = {}
    k = 0
    for typ in (L, Q, N):
        of = [s for s in slots if heads[s[0]].index_types[s[1]] == typ]
        rng.shuffle(of)
        while of:
            s = of.pop()
            name = f"{'dup'[k % 3]}{k}" if k % 4 else f"{typ.args[1]}_{k}"
            k += 1
            if of and rng.random() < 0.75:
                i = TensorIndex(name, typ)
                if rng.random() < 0.5:
                    i = -i
                idx[s] = i
                idx[of.pop()] = -i
            else:
                i = TensorIndex(f"{free_names[k % 6]}{k}", typ)
                idx[s] = i if rng.random() < 0.6 else -i
    out = [h(*[idx[i, j] for j in range(h.rank)]) for i, h in enumerate(heads)]
    if rng.random() < 0.5:
        out.insert(0, rng.choice(COEFFS))
    r = out[0]
    for t in out[1:]:
        r = r * t
    return r


def shuffled(t):
    """A term with the free indices of t: its factors in another order, or
    two of its free indices exchanged."""
    if isinstance(t, TensMul) and rng.random() < 0.5:
        args = list(t.args)
        rng.shuffle(args)
        return TensMul(*args).doit(deep=False)
    free = t.get_free_indices()
    pairs = [(i, j) for i in free for j in free
             if i.name < j.name and i.tensor_index_type == j.tensor_index_type]
    if pairs and hasattr(t, "substitute_indices"):
        i, j = rng.choice(pairs)
        if i.is_up != j.is_up:
            return -t
        return t.substitute_indices((i, j), (j, i))
    return t * rng.choice(COEFFS)


vectors = []
seen = set()


def vec(op, fn, *args):
    c = codec.Codec()
    try:
        texts = [c.encode(a) for a in args]
    except codec.Unencodable:
        return
    key = codec.dumps([op, texts])
    if key in seen:
        return
    seen.add(key)
    fresh_state()
    TensorManager.clear()
    v = {"op": op, "args": texts}
    try:
        out = fn(*map(codec.decode, texts))
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        v["out"] = {"error": type(exc).__name__}
    else:
        v["out"] = c.encode(out)
    vectors.append(v)


def method(name, t, *args):
    vec("method " + name, lambda t, *a: getattr(t, name)(*a), t, *args)


def binary(op, a, b):
    fn = {"+": lambda a, b: a + b, "-": lambda a, b: a - b,
          "*": lambda a, b: a * b, "/": lambda a, b: a / b,
          "**": lambda a, b: a**b}[op]
    vec("op " + op, fn, a, b)


def getters(t):
    for name in ("rank", "free", "dum", "components", "index_types", "coeff",
                 "nocoeff", "ext_rank", "free_args", "free_in_args",
                 "dum_in_args"):
        vec("getattr " + name, lambda t, n=name: getattr(t, n), t)


def study(t):
    vec("str", str, t)
    vec("latex", latex, t)
    vec("pretty", lambda t: pretty(t, use_unicode=True), t)
    vec("pretty ascii", lambda t: pretty(t, use_unicode=False), t)
    method("canon_bp", t)
    method("get_indices", t)
    method("get_free_indices", t)
    method("doit", t)
    method("expand", t)
    for g in (L.metric, L.delta, Q.metric):
        if rng.random() < 0.6:
            method("contract_metric", t, g)


for n in (1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5):
    for _ in range(4):
        t = product(n)
        study(t)
        getters(t)
        u = t.sorted_components() if hasattr(t, "sorted_components") else t
        method("sorted_components", t)
        method("split", t)
        method("equals", t, u)
        method("equals", t, 0)
        binary("*", t, rng.choice(COEFFS))
        binary("/", t, rng.choice(COEFFS))
        vec("unary -", lambda a: -a, t)
        try:
            s = t + shuffled(t) * rng.choice(COEFFS) + shuffled(t)
        except ValueError:
            continue
        study(s)
        binary("-", s, t)
        binary("+", t, x)
        method("equals", s, s.canon_bp() if hasattr(s, "canon_bp") else s)
        w = product(rng.choice([1, 2]), ("h", "i", "j", "l", "m", "n"))
        binary("*", s, w)
        binary("*", w, t)
        vec("method rewrite", lambda t: t.rewrite(Indexed), t)
        free = t.get_free_indices()
        if free:
            i = rng.choice(free)
            new = TensorIndex("new", i.tensor_index_type)
            method("substitute_indices", t, (i, new))
            method("substitute_indices", s, (-i, new))
            method("subs", t, i, new)
            method("subs", t, i, TensorIndex(f"{i.tensor_index_type.args[1]}_0",
                                              i.tensor_index_type))
            method("xreplace", t, {i: new})
            args = t.free_args if hasattr(t, "free_args") else free
            vec("call", lambda t, *a: t(*a), t,
                *[TensorIndex(f"z{k % 2}", j.tensor_index_type,
                              rng.random() < 0.7) for k, j in enumerate(args)])
            vec("TensorElement", TensorElement, t, {i: 1})

i, j, k, l, m, n = tensor_indices("i j k l m n", L)
vec("riemann_cyclic", riemann_cyclic, R(i, j, k, l) + R(i, k, l, j) + R(i, l, j, k))
vec("riemann_cyclic", riemann_cyclic, R(i, j, k, l) * R(-i, -k, -j, -l))
vec("riemann_cyclic", riemann_cyclic, R(i, j, k, l) * A(-l))
for a in (A(i), F(i, j), A(i) * B(-i), A(i) * B(j) + F(i, j)):
    binary("**", a, 2)
    binary("**", 2, a)
    binary("/", 1, a)
    binary("*", 0, a)
    binary("+", a, 0)
    binary("+", 0, a)
    binary("-", x, a)

# derivatives
TERMS = [A(i), A(-i), B(j), 3 * A(i), A(i) * A(j), A(i) * B(-i), A(i) * A(-i),
         A(i) + B(i), x * A(i) + B(i), A(i) * A(j) * B(k), H(i, j) * A(-j),
         H(i, j) * A(-i) * A(-j), F(i, j), T(i, j, -j), A(i) * H(-i, j),
         x * A(i), x**2 * y * A(i), (A(i) + B(i)) * A(j)]
VARS = [(A(j),), (A(-k),), (A(i),), (B(l),), (A(k), A(l)), (A(k), B(-k)),
        (H(k, l),), (x,), (A(m), x), (A(m), A(n), B(k)), (F(m, n),)]
for t in TERMS:
    for v in VARS:
        args = (t, *v)
        vec("PartialDerivative", PartialDerivative, *args)
        try:
            d = PartialDerivative(*args)
        except Exception:  # noqa: BLE001
            continue
        for name in ("get_indices", "get_free_indices", "doit",
                     "_perform_derivative", "_expand_partial_derivative"):
            method(name, d)
        vec("str", str, d)
        vec("latex", latex, d)
        vec("pretty", lambda t: pretty(t, use_unicode=True), d)
        vec("pretty ascii", lambda t: pretty(t, use_unicode=False), d)
        method("_replace_indices", d, {i: n, -i: -n, j: l})

# matching: only patterns for which one form of the tensors matches
W = WildTensorHead("W")
U = WildTensorHead("U", unordered_indices=True)
a_, b_, c_ = (WildTensorIndex(s, L) for s in ("a_", "b_", "c_"))
u_ = WildTensorIndex("u_", L, ignore_updown=True)
w = Wild("w")
PATTERNS = [W(), W(i), W(a_), W(-a_), W(u_), W(i, j), W(j, i), W(a_, b_), W(b_, i),
            U(i, j), U(j, i), U(a_, i), U(u_, i), A(a_), A(-a_), A(u_), A(a_) * A(b_),
            A(i) * W(), A(a_) * W(), A(i) * W(j), w * A(i), w * A(a_) * B(b_),
            T(a_, b_, c_), T(a_, -b_, b_), A(a_) * T(-a_, b_, c_), W(i) + A(i),
            TensAdd(W(), A(i)), w * A(i) + B(i), TensAdd(A(i), 2 * W()), B(a_) * T(i, j, -a_)]
TARGETS = [A(i), A(-i), 3 * A(i), B(i), A(i) * B(j), A(j) * B(i), A(i) * A(j), F(i, j),
           T(i, j, k), T(i, -j, j), A(l) * T(-l, i, j), A(i) + B(i),
           3 * A(i) + B(i), A(i) + B(i) + T(i, j, -j), x * A(i) * B(j), A(i) * B(-i),
           B(l) * T(i, j, -l), A(i) * A(-i)]
for p in PATTERNS:
    vec("str", str, p)
    for t in TARGETS:
        method("matches", p, t)

# The text of an index type or a head is long, and in every vector many times:
# `@A@` stands for it (`names` in the file).
NAMES = {}
for obj in (L, Q, N, *dict.fromkeys(HEADS)):
    text = codec.Codec().encode(obj)["expr"]
    for k, v in NAMES.items():
        text = text.replace(v, f"@{k}@")
    NAMES[str(obj.args[0])] = text


def short(v):
    if isinstance(v, str):
        for k, text in NAMES.items():
            v = v.replace(text, f"@{k}@")
        return v
    if isinstance(v, list):
        return [short(x) for x in v]
    if isinstance(v, dict):
        return {k: short(x) for k, x in v.items()}
    return v


if __name__ == "__main__":
    write("tensor", [short(v) for v in vectors],
          "sympy.tensor.tensor and sympy.tensor.toperators", names=NAMES)
