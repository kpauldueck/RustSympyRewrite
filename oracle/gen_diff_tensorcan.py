"""Differential vectors for combinatorics.tensor_can and the parts of the
permutation groups it uses.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_tensorcan.py

Writes oracle/diff/core_tensorcan.json, replayed by
crates/rsympy-core/tests/diff_tensorcan.rs. Permutations travel as array
forms. Products of random tensors (no symmetry, symmetric, antisymmetric,
Riemann, partly symmetric, and non-minimal bases) with random free and dummy
indices of one or two types, each metric symmetry and each commutation.
"""

import random

from sympy.combinatorics.perm_groups import PermutationGroup
from sympy.combinatorics.permutations import Permutation, _af_new
from sympy.combinatorics import tensor_can as tc
from sympy.combinatorics.testutil import canonicalize_naive, graph_certificate

from exprenc import vector, write

rng = random.Random(14)


def af(v):
    """Permutations to lists, all the way down."""
    if isinstance(v, Permutation):
        return list(v._array_form)
    if isinstance(v, (list, tuple)):
        return type(v)(af(x) for x in v)
    if isinstance(v, dict):
        return [(k, af(x)) for k, x in v.items()]
    return v


def perms(gens):
    return [_af_new(list(g)) for g in gens]


def comps(v):
    return [(list(b), perms(g), n, s) for b, g, n, s in v]


OPS = {
    "canonicalize": lambda g, d, m, v: af(tc.canonicalize(_af_new(g), d, m, *comps(v))),
    "canonicalize_naive": lambda g, d, m, v: af(canonicalize_naive(_af_new(g), d, m, *comps(v))),
    "dummy_sgs": tc.dummy_sgs,
    "sym_sgs": lambda n, a: af(tc.get_symmetric_group_sgs(n, a)),
    "direct_product": lambda b1, g1, b2, g2, s: af(
        tc.bsgs_direct_product(b1, perms(g1), b2, perms(g2), s)),
    "minimal": lambda b, g: tc._is_minimal_bsgs(b, perms(g)),
    "get_minimal": lambda b, g: af(tc.get_minimal_bsgs(b, perms(g))),
    "transversals": lambda b, g: af(tc.get_transversals(b, perms(g))),
    "tensor_gens": lambda b, g, f, s: af(tc.tensor_gens(b, perms(g), f, s)),
    "canonical_free": lambda b, g, p, n: af(tc.canonical_free(b, perms(g), _af_new(p), n)),
    "incremental": lambda g, b: af(PermutationGroup(perms(g)).schreier_sims_incremental(base=b)),
    "generate": lambda g: list(PermutationGroup(perms(g)).generate(af=True)),
    "graph": lambda d: af(graph_certificate(dict(d))),
}


def v(op, *args):
    return vector(op, args, OPS[op])


def sgs(n, a=0):
    return af(tc.get_symmetric_group_sgs(n, a))


def product(*parts):
    b, g = parts[0]
    for b2, g2 in parts[1:]:
        b, g = tc.bsgs_direct_product(b, perms(g), b2, perms(g2))
        g = af(g)
    return b, g


KINDS = {
    1: [sgs(1)],
    2: [sgs(2), sgs(2, 1), product(sgs(1), sgs(1))],
    3: [sgs(3), sgs(3, 1), product(sgs(1), sgs(2)), product(sgs(2, 1), sgs(1)),
        # cyclic
        ([0], [[1, 2, 0, 3, 4]]),
        # a base that is not minimal
        ([1], [[0, 2, 1, 4, 3]]), ([1, 0], [[1, 0, 2, 3, 4], [0, 2, 1, 3, 4]])],
    4: [af(tc.riemann_bsgs), sgs(4), sgs(4, 1), product(sgs(2), sgs(2, 1)),
        ([0], [[1, 2, 3, 0, 5, 4]]), ([0], [[2, 3, 0, 1, 4, 5]]),
        ([2, 0], [[1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 5, 4], [2, 3, 0, 1, 4, 5]])],
}


def tensor(max_rank, small):
    """The slots of a random product, and the arguments of canonicalize."""
    comp, rank = [], 0
    for _ in range(rng.randint(1, 4)):
        r = rng.randint(1, 4)
        n = rng.choice([1, 1, 1, 2, 2, 3])
        if rank + n * r > max_rank:
            continue
        b, g = rng.choice(KINDS[r][:3] if small else KINDS[r])
        comp.append((b, g, n, rng.choice([0, 0, 0, 1, None])))
        rank += n * r
    if not comp:
        b, g = rng.choice(KINDS[2])
        comp, rank = [(b, g, 1, 0)], 2
    ndum = rng.choice([rank // 2] * 3 + list(range(rank // 2 + 1)))
    g = list(range(rank))
    rng.shuffle(g)
    return comp, rank, ndum, g + [rank, rank + 1]


out = []
for n in range(6):
    out += [v("sym_sgs", n, a) for a in (False, True)]
    for s in (0, 1, None):
        out.append(v("dummy_sgs", list(range(n)), s, max(n, 4)))
        out.append(v("dummy_sgs", list(range(2, 2 + 2 * (n // 2))), s, 8))
out.append(v("dummy_sgs", list(range(6)), 0, 4))
every = [k for ks in KINDS.values() for k in ks]
for b, g in every:
    out += [v("minimal", b, g), v("get_minimal", b, g), v("transversals", b, g),
            v("generate", g)]
    n = len(g[0]) - 2
    for free in ([[]], [[], []], [[0]], [[0], []], [[], [n - 1]], [[], [0], []], [[n - 1, 0], [0]]):
        for s in (0, 1, None):
            out.append(v("tensor_gens", b, g, free, s))
    for base in ([], [0], [n - 1], list(range(n))[::-1]):
        out.append(v("incremental", g, base))
    b2, g2 = rng.choice(every)
    out += [v("direct_product", b, g, b2, g2, s) for s in (True, False)]
for i in range(60):
    n = rng.randint(3, 7)
    gens = [rng.sample(range(n), n) for _ in range(rng.randint(1, 3))]
    if n < 6:
        out.append(v("generate", gens))
    out += [v("incremental", gens, []), v("incremental", gens, [rng.randrange(n)])]
for i in range(700):
    comp, rank, ndum, g = tensor(8 if i % 2 else 12, False)
    nfree = rank - 2 * ndum
    dum = list(range(nfree, rank))
    if i % 3:
        out.append(v("canonicalize", g, dum, rng.choice([0, 0, 0, 1, None]), comp))
    else:
        k = 2 * rng.randint(0, ndum)
        out.append(v("canonicalize", g, [dum[:k], dum[k:]],
                     [rng.choice([0, 0, 1, None]) for _ in range(2)], comp))
    if i % 7 == 0:
        size, b, gens = tc.gens_products(*[(b, perms(g), [[]] * n, s) for b, g, n, s in comp])
        if size < 10:
            out.append(v("canonical_free", b, af(gens), g, nfree))
for i in range(60):
    comp, rank, ndum, g = tensor(4, True)
    dum = list(range(rank - 2 * ndum, rank))
    out.append(v("canonicalize_naive", g, dum, rng.choice([0, 0, 1, None]), comp))
g = [0, 1, 2, 3, 4, 5]
R = (*KINDS[4][0], 1, 0)
out += [v("canonicalize", g, d, m, [R]) for d, m in (
    ([0, 1, 2, 3], 2), ([[0, 1], [2, 3]], [0]), ([[0, 1], [2, 3]], [0, 2]),
    ([1, 2, 0, 3], 0), ([], 0), ([], 1), ([[]], [0]), ([], []))]
out += [v("canonicalize", list(range(8)), [0, 1], 0, [R]),
        v("canonicalize_naive", g, [[0, 1, 2, 3]], [0], [R])]
for i in range(12):
    n = rng.randint(3, 6)
    edges = {frozenset(rng.sample(range(n), 2)) for _ in range(rng.randint(n - 1, 2 * n))}
    d = [(i, [j for j in range(n) if frozenset((i, j)) in edges and i != j]) for i in range(n)]
    out.append(v("graph", d))

write("tensorcan", out, __doc__.split("\n")[0])
