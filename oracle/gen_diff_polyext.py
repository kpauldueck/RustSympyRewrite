"""Vectors for the rest of sympy.polys: monomial orders, distributed modules,
the options of polyoptions, multivariate resultants, dispersion, and functions
of the dense polynomials.

Every vector is one call of a SymPy function, a method (`f` is `.name`), an
attribute (`f` is `@name`), a call of the object (`f` is `()`) or an operator
(`f` is its sign) on random arguments, written with the texts of
oracle/suite/codec.py: `a` are the arguments, `k` those by keyword and `r`
is the result.

By hand, for a throwaway comparison with other arguments:
    ... gen_diff_polyext.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_POLYEXT=/tmp/x.json cargo test -p rsympy-core --test diff_polyext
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
from sympy import FF, GF, QQ, QQ_I, ZZ, Integer, symbols  # noqa: E402
from sympy.polys import distributedmodules as dm  # noqa: E402
from sympy.polys import orderings as od  # noqa: E402

SIGNS = {"==": operator.eq}
R = random.Random()
FUNCTION = type(exprenc.fresh_state)
x, y, z, t = symbols("x y z t")


class Out:
    def __init__(self, longest):
        self.vectors, self.seen, self.left_out = [], set(), {}
        self.longest = longest

    def add(self, f, *args, **kw):
        c = codec.Codec()
        try:
            texts = [f"{v.__module__}.{v.__name__}" if type(v) is FUNCTION else c.text(v) for v in args]
            keywords = {k: c.text(v) for k, v in kw.items()}
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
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
            elif f == "()":
                func = args.pop(0)
            elif f[0] == "@":
                func = getattr
                args.append(f[1:])
            elif f[0] == ".":
                func = getattr(args.pop(0), f[1:])
            else:
                func = codec.resolve(f)
            r = func(*args, **kw)
            v["r"] = codec.Codec().text(r)
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            v["r"] = {"error": type(exc).__name__}
        if len(json.dumps(v)) < self.longest:
            self.vectors.append(v)


# ---------------------------------------------------------------------------
# orderings

NAMED = [od.lex, od.grlex, od.grevlex, od.ilex, od.igrlex, od.igrevlex]
O = "sympy.polys.orderings."


def an_order(n, depth=2):
    """A monomial order on n generators."""
    if depth and n > 1 and R.random() < 0.35:
        k = R.randint(1, n - 1)
        order = od.ProductOrder((an_order(k, 0), od._ItemGetter(range(k))),
                                (an_order(n - k, 0), od._ItemGetter(range(k, n))))
        return od.InverseOrder(order) if R.random() < 0.2 else order
    if depth and R.random() < 0.1:
        return od.InverseOrder(an_order(n, depth - 1))
    return R.choice([*NAMED, od.LexOrder(), od.GradedLexOrder(), od.ReversedGradedLexOrder()])


def orders(o):
    n = R.randint(1, 4)
    a, b = an_order(n), an_order(n)
    m = tuple(R.randint(0, 4) for _ in range(n))
    o.add("()", a, m)
    o.add("()", a, R.choice([m[:-1], (), 3, None, list(m)]))
    o.add("==", a, b)
    o.add("==", a, R.choice([1, "lex", None, x, od.InverseOrder(b)]))
    for name in ("is_global", "alias", "is_default", "args", "O"):
        o.add("@" + name, a)
    o.add("builtins.str", a)
    o.add(O + "InverseOrder", a)
    o.add(O + "monomial_key", R.choice(["lex", "grlex", "grevlex", "ilex", "igrlex", "igrevlex", "Lex", "", 1, None,
                                        symbols("grlex"), symbols("ilex"), x, Integer(2), a]))
    gens = [x, y, z, t][:n]
    names = ["lex", "grlex", "ilex", "grevlex", od.grlex, "no"]
    cut = R.randint(0, n)
    arg = ((R.choice(names), *gens[:cut]), (R.choice(names), *gens[cut:]))
    o.add(O + "build_product_order", arg, R.choice([gens, tuple(gens), gens[::-1], gens[:1]]))


# ---------------------------------------------------------------------------
# distributedmodules

S = "sympy.polys.distributedmodules."


def number(k):
    if k == QQ:
        return QQ(R.randint(-5, 5), R.randint(1, 3))
    if k == QQ_I:
        return QQ_I(R.randint(-2, 2), R.randint(-2, 2))
    if k.is_PolynomialRing or k.is_FractionField:
        return k(R.randint(-2, 2))*k.gens[0] + k(R.randint(-2, 2))
    return k(R.randint(-5, 5))


def element(k, rank, n, order, most, top=2):
    d = {(R.randrange(rank), *(R.randint(0, top) for _ in range(n))): number(k) for _ in range(R.randint(0, most))}
    return dm.sdm_from_dict(d, order)


def modules(o):
    n, rank = R.randint(1, 3), R.randint(1, 3)
    k = R.choice([QQ, QQ, QQ, FF(5), GF(7, symmetric=False), QQ_I, ZZ, QQ.frac_field(t)])
    order = an_order(n + 1)
    f, g = element(k, rank, n, order, 4), element(k, rank, n, order, 4)
    m1, m2 = (tuple(R.randint(0, 3) for _ in range(n + 1)) for _ in range(2))
    o.add(S + "sdm_monomial_mul", m1, m2[1:])
    o.add(S + "sdm_monomial_deg", m1)
    o.add(S + "sdm_monomial_lcm", m1, m2)
    o.add(S + "sdm_monomial_divides", m1, R.choice([m2, tuple(2*e if i else e for i, e in enumerate(m1))]))
    o.add(S + "sdm_add", f, g, order, k)
    o.add(S + "sdm_add", f, [(m, -c) for m, c in f[1:]], order, k)
    o.add(S + "sdm_LC", f, k)
    for name in ("sdm_LM", "sdm_LT", "sdm_deg", "sdm_ecart", "sdm_to_dict"):
        o.add(S + name, f)
    term = (m2[1:], R.choice([number(k), k.one, k.zero]))
    o.add(S + "sdm_mul_term", f, term, order, k)
    loose = [(m, number(k)) for m in {m1: 1, m2: 1, (0,)*(n + 1): 1}]
    o.add(S + "sdm_from_dict", dict(loose), order)
    o.add(S + "sdm_sort", loose, order)
    o.add(S + "sdm_strip", loose)
    if not k.is_FiniteField:
        gens = [x, y, z][:n]
        o.add(S + "sdm_to_vector", f, gens, k)
        o.add(S + "sdm_to_vector", f, gens, k, R.randint(0, 4))
        vec = [e.as_expr() if hasattr(e, "as_expr") else e for e in dm.sdm_to_vector(g, gens, k, rank)]
        vec = R.choice([vec, tuple(vec)])
        o.add(S + "sdm_from_vector", vec, order, k)
        o.add(S + "sdm_from_vector", vec, order, k, gens=R.choice([gens, tuple(gens), gens[::-1]]))
    if k == ZZ:
        return
    o.add(S + "sdm_spoly", f, g, order, k)
    if f and g and f[0][0][0] == g[0][0][0]:
        o.add(S + "sdm_spoly", f, g, order, k, phantom=(g, f))


def bases(o):
    n, rank = R.randint(1, 3), R.randint(1, 2)
    k = R.choice([QQ, QQ, QQ, FF(5), QQ_I])
    order = R.choice([od.lex, od.grlex, od.grevlex, od.ilex, od.igrlex, an_order(n + 1)])
    top = 1 if n > 1 else 2
    gs = [element(k, rank, n, order, 3, top) for _ in range(R.randint(1, 3))]
    if R.random() < 0.9:
        gs = [g for g in gs if g] or [element(k, 1, n, order, 1)]
    f = element(k, rank, n, order, 4)
    ones = [dm.sdm_from_dict({(i, *[0]*n): k.one}, order) for i in range(len(gs) + 1)]
    ph = (ones[0], ones[1:])
    local = order.is_global is not True
    if all(gs):
        o.add(S + "sdm_nf_mora", f, gs, order, k)
        o.add(S + "sdm_nf_mora", f, gs, order, k, phantom=ph)
        if not local:
            o.add(S + "sdm_nf_buchberger", f, gs, order, k)
            o.add(S + "sdm_nf_buchberger", f, gs, order, k, phantom=ph)
            o.add(S + "sdm_nf_buchberger_reduced", f, gs, order, k)
    o.add(S + "sdm_groebner", gs, dm.sdm_nf_mora, order, k)
    o.add(S + "sdm_groebner", gs, dm.sdm_nf_mora, order, k, extended=True)
    if not local:
        o.add(S + "sdm_groebner", gs, dm.sdm_nf_buchberger, order, k, True)
        o.add(S + "sdm_groebner", gs, dm.sdm_nf_buchberger_reduced, order, k)


AREAS = [(orders, 16), (modules, 16), (bases, 24)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(HERE / "diff" / "core_polyext.json"))
    p.add_argument("--only")
    args = p.parse_args()
    warnings.simplefilter("ignore")
    codec._global_names()
    o = Out(7000)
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
