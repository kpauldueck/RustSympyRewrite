"""Vectors for sympy.polys.matrices and sympy.polys.numberfields.

Every vector is one call of a SymPy function, a method (`f` is `.name`) or an
operator (`f` is its sign) on random arguments, written with the texts of
oracle/suite/codec.py: `a` are the arguments, `k` those by keyword and `r`
is the result.

By hand, for a throwaway comparison with other arguments:
    ... gen_diff_numberfields.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_NUMBERFIELDS=/tmp/x.json cargo test -p rsympy-core --test all diff_numberfields::
"""

import argparse
import json
import operator
import pathlib
import random
import sys
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "suite"))

import codec  # noqa: E402
import exprenc  # noqa: E402
from slow import Slow, SlowList  # noqa: E402
from sympy import FF, QQ, ZZ, I, Integer, Poly, Rational, ring, sqrt, symbols  # noqa: E402
from sympy.polys.matrices import DomainMatrix  # noqa: E402
from sympy.polys.numberfields.basis import round_two  # noqa: E402
from sympy.polys.numberfields.exceptions import ClosureFailure  # noqa: E402
from sympy.polys.numberfields.modules import PowerBasis, to_col  # noqa: E402
from sympy.polys.numberfields.primes import prime_decomp  # noqa: E402
from sympy.polys.polyclasses import ANP  # noqa: E402

M = "sympy.polys.matrices."
N = "sympy.polys.numberfields."
SIGNS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "/": operator.truediv,
         "**": operator.pow, "==": operator.eq, "neg": operator.neg, "%": operator.mod,
         "//": operator.floordiv}
R = random.Random()
x, y = symbols("x y")
slow = SlowList("numberfields")


class Out:
    def __init__(self, limit, longest):
        self.vectors, self.seen, self.left_out = [], set(), {}
        self.limit, self.longest = limit, longest

    def add(self, f, *args, **kw):
        c = codec.Codec()
        texts = [c.text(v) for v in args]
        keywords = {k: c.text(v) for k, v in kw.items()}
        key = json.dumps([f, texts, keywords])
        if key in self.seen:
            return
        self.seen.add(key)
        exprenc.fresh_state()
        args = list(args)
        v = {"f": f, "a": texts}
        if keywords:
            v["k"] = keywords
        try:
            if f in SIGNS:
                func = SIGNS[f]
            else:
                func = getattr(args.pop(0), f[1:]) if f[0] == "." else codec.resolve(f)
            with slow.limit(key, self.limit):
                r = func(*args, **kw)
            v["r"] = codec.Codec().text(r)
        except Slow:
            return
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            v["r"] = {"error": type(exc).__name__}
        if len(json.dumps(v)) < self.longest:
            self.vectors.append(v)


# ---------------------------------------------------------------------------
# matrices

def entry(k):
    if R.random() < 0.25:
        return k.zero
    if k.is_PolynomialRing:
        g = k.gens[0]
        return k(R.randint(-3, 3))*g**R.randint(0, 2) + k(R.randint(-3, 3))
    if k == QQ and R.random() < 0.5:
        return QQ(R.randint(-6, 6), R.randint(1, 5))
    return k(R.randint(-7, 7))


def matrix(k, m, n, rank=None):
    def full(m, n):
        return DomainMatrix([[entry(k) for _ in range(n)] for _ in range(m)], (m, n), k)
    a = full(m, n) if rank is None else full(m, rank)*full(rank, n)
    return a.to_sparse() if R.random() < 0.5 else a


def matrices(o):
    k = R.choice([ZZ, ZZ, QQ, QQ, FF(5), FF(7), ZZ[x], QQ[x]])
    m, n = R.randint(1, 4), R.randint(1, 4)
    a, b, c = matrix(k, m, n), matrix(k, m, n), matrix(k, n, m)
    low = matrix(k, m, n, R.randint(1, 2))
    s = matrix(k, n, n)
    for sign in "+-":
        o.add(sign, a, b)
    o.add("*", a, c)
    o.add("*", a, R.randint(-1, 2))
    o.add("*", a, matrix(R.choice([ZZ, QQ]), n, 2))
    o.add("**", s, R.randint(0, 5))
    for name in ("transpose", "to_dense", "to_sparse", "to_field", "nnz", "content", "primitive", "to_dok",
                 "to_flat_nz", "clear_denoms", "clear_denoms_rowwise", "rref_den"):
        o.add("." + name, R.choice([a, low]))
    for name in ("rref", "rank", "columnspace", "rowspace", "nullspace"):
        o.add("." + name, low)
        o.add("." + name, low.to_field())
    for name in ("charpoly", "det", "adj_det", "inv_den", "adjugate", "scc", "charpoly_factor_list"):
        if not (k.is_PolynomialRing and name == "charpoly_factor_list"):
            o.add("." + name, s)
    field = s.to_field()
    for name in ("inv", "lu", "det"):
        o.add("." + name, field)
    rhs = matrix(k, n, R.randint(1, 2)).to_field()
    rhs = rhs.to_dense() if field.rep.fmt == "dense" else rhs
    o.add(".lu_solve", field, rhs)
    o.add(".solve_den", field, rhs)
    o.add(".hstack", a, b)
    o.add(".vstack", a, b)
    o.add("==", a, R.choice([a, b]))


def integers(o):
    m, n = R.randint(1, 4), R.randint(1, 4)
    a = matrix(ZZ, m, n, R.choice([None, None, 1, 2]))
    o.add(M + "normalforms.smith_normal_form", a)
    o.add(M + "normalforms.smith_normal_decomp", a)
    o.add(M + "normalforms.invariant_factors", a)
    o.add(M + "normalforms.hermite_normal_form", a)
    s = matrix(ZZ, n, n)
    d = int(s.to_field().det())
    if d:
        o.add(M + "normalforms.hermite_normal_form", s, D=ZZ(abs(d)))
        o.add(M + "normalforms.hermite_normal_form", s, D=ZZ(abs(d)), check_rank=True)
    if m <= n:
        o.add(".lll", a)
        o.add(".lll_transform", a)


# ---------------------------------------------------------------------------
# number fields

def field_poly():
    while True:
        n = R.choice([2, 2, 2, 3, 3, 4])
        c = [1] + [R.randint(-6, 6) for _ in range(n)]
        t = Poly(c, x, domain=R.choice([ZZ, ZZ, QQ]))
        if t.degree() == n and t.is_irreducible:
            return t


def rational():
    return R.choice([R.randint(-3, 4), QQ(R.randint(-5, 5), R.randint(1, 4))])


def element(m):
    e = m(to_col([ZZ(R.randint(-4, 4)) for _ in range(m.n)]), denom=R.choice([1, 1, 2, 3, 6]))
    return e


def submodule(m, square=False):
    while True:
        cols = m.n if square else R.randint(1, m.n)
        b = DomainMatrix([[ZZ(R.randint(-4, 4)) for _ in range(cols)] for _ in range(m.n)], (m.n, cols), ZZ)
        if b.convert_to(QQ).rank() == cols:
            return m.submodule_from_matrix(b, denom=R.choice([1, 1, 2, 3]))


def modules(o):
    t = field_poly()
    o.add(N + "modules.PowerBasis", t)
    a = PowerBasis(t)
    b = submodule(a, square=R.random() < 0.6)
    c = submodule(b, square=R.random() < 0.6)
    d = submodule(a)
    for m in (a, b, c):
        for name in ("starts_with_unity", "one", "zero", "basis_elements", "whole_submodule",
                     "ancestors", "power_basis_ancestor"):
            o.add("." + name, m)
        o.add(".element_from_rational", m, rational())
        e = element(m)
        for name in ("reduced", "over_power_basis", "to_parent"):
            o.add("." + name, e)
        o.add(".reduced_mod_p", e, R.choice([2, 3, 5]))
        o.add("neg", e)
        o.add("**", e, R.randint(0, 4))
        o.add(".equiv", e, rational())
        o.add(".represent", m, element(R.choice([a, b, c])))
        gens = [element(m) for _ in range(R.randint(1, 3))]
        o.add(".submodule_from_gens", m, gens, hnf=R.random() < 0.7)
        o.add(N + "modules.find_min_poly", element(m), QQ, x=x)
    o.add(".mult_tab", a)
    o.add(".mult_tab", b)
    o.add(".nearest_common_ancestor", c, d)
    e, f = element(R.choice([a, b, c])), element(R.choice([a, b, c, d]))
    for sign in ("+", "-", "*", "==", "//"):
        o.add(sign, e, f)
    for sign in ("+", "-", "*", "//"):
        o.add(sign, e, rational())
        o.add(sign, rational(), f)
    o.add(".unify", e, f)
    e = element(a)
    for name in ("numerator", "poly", "norm", "inverse", "as_expr"):
        o.add("." + name, e)
    o.add("**", e, -R.randint(1, 3))
    o.add("%", e, R.randint(2, 5))
    o.add("%", e, submodule(a).reduced())
    o.add(".element_from_poly", a, Poly([rational() for _ in range(R.randint(1, 6))], x, domain=QQ))
    o.add(".reduced", b)
    o.add(".basis_element_pullbacks", b)
    o.add(".is_sq_maxrank_HNF", b)
    o.add(".discard_before", b, R.randint(0, 1))
    for s in (d, c, e, rational()):
        o.add("+", b, s)
        o.add("*", b, s)
        o.add("*", s, b)
    o.add("**", b, R.randint(0, 3))
    o.add("==", b, R.choice([b, d]))


def rings(o):
    t = field_poly()
    o.add(N + "basis.round_two", t)
    o.add(N + "utilities.AlgIntPowers", t.set_domain(ZZ), R.choice([None, 5, 7]))
    t = t.make_monic_over_integers_by_scaling_roots()[0]
    d = t.discriminant()
    p = int(R.choice([2, 3, 5, *[q for q in (2, 3, 5, 7, 11, 13) if d % q**2 == 0]*2]))
    o.add(N + "primes.prime_decomp", p, t)
    order, discriminant = round_two(t)
    o.add(N + "primes.prime_decomp", p, ZK=order, dK=discriminant)
    o.add(N + "basis.nilradical_mod_p", order, p)
    try:
        primes = prime_decomp(p, t)
    except (ClosureFailure, AssertionError):  # round_two is wrong for some polynomials
        return
    a, b = R.choice(primes), R.choice(primes)
    for name in ("as_submodule", "test_factor", "repr"):
        o.add("." + name, a)
    for sign in ("+", "*", "=="):
        o.add(sign, a, b)
    o.add("*", a, order)
    o.add("*", rational(), a)
    n = R.randint(0, 3)
    o.add("**", a, n)
    o.add(".valuation", b, a**max(n, 2))
    o.add(".valuation", a, p**2*order)
    o.add(".reduce_element", a, element(order.parent))


def numbers(o):
    n = 4*R.randint(-300, 300) + R.choice([0, 1])
    o.add(N + "utilities.extract_fundamental_discriminant", n)
    k = FF(R.choice([2, 3, 5, 7]))
    n = R.randint(1, 4)
    a = matrix(k, n, R.randint(1, n))
    o.add(N + "utilities.supplement_a_subspace", a)


def anps(o):
    """The elements of a number field, alone and in a ring over the field."""
    t = R.choice([x**2 - 2, x**2 + 1, x**2 + x + 1, x**3 - 2, x**2 - 1, x**3 - 3*x + 1])
    mod = [QQ(int(c)) for c in Poly(t, x).all_coeffs()]

    def anp():
        rep = [QQ(R.randint(-4, 4), R.randint(1, 3)) for _ in range(R.randint(0, len(mod) - 1))]
        return ANP(rep, mod, QQ)

    a, b = anp(), anp()
    ints = ANP(a.to_list(), [ZZ(int(c)) for c in mod], QQ)
    c = R.choice([0, 1, -2, 7, QQ(3, 2), Integer(2), Rational(1, 3), 0.5, "1", None, x])
    for sign in ("+", "-", "*", "/", "%", "=="):
        o.add(sign, a, b)
        o.add(sign, a, c)
        o.add(sign, c, a)
    o.add("==", a, ints)
    o.add("+", ints, b)
    o.add("//", a, b)
    o.add("neg", a)
    o.add("**", a, R.choice([0, 1, 2, 3, 5, -1, -2, Integer(2), b]))
    o.add("==", a, ANP(a.to_list(), [*mod, QQ(1)], QQ))
    if t in (x**2 - 2, x**2 + 1):
        k = QQ.algebraic_field(sqrt(2) if t == x**2 - 2 else I)
        ring_, u, v = ring("u v", k)
        p = R.choice([ring_(a), u*a + v, u*0, u*v + 1, ring_(1)])
        for sign in ("+", "-", "*", "=="):
            o.add(sign, a, p)
            o.add(sign, p, a)
            o.add(sign, p, b)
        o.add("sympy.polys.polytools.Poly", a, x, domain=k)
        o.add(".convert", k, a)


AREAS = [(anps, 25), (matrices, 12), (integers, 14), (modules, 9), (rings, 22), (numbers, 20)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(HERE / "diff" / "core_numberfields.json"))
    p.add_argument("--only")
    args = p.parse_args()
    warnings.simplefilter("ignore")
    codec._global_names()
    o = Out(1.0, 7000)
    for area, times in AREAS:
        if args.only and area.__name__ not in args.only.split(","):
            continue
        for i in range(times*args.times):
            R.seed(f"{area.__name__} {args.seed} {i}")
            area(o)
    for (f, why) in o.left_out:
        print("left out", f, why, file=sys.stderr)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(args.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {args.out} ({len(body)} vectors)")


if __name__ == "__main__":
    main()
