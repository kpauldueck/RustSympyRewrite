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
from sympy import (  # noqa: E402
    EX, FF, GF, QQ, QQ_I, ZZ, Float, I, Integer, Poly, Rational, S, Tuple, sqrt, symbols,
)
from sympy.polys import distributedmodules as dm  # noqa: E402
from sympy.polys import orderings as od  # noqa: E402
from sympy.polys import polyoptions as po  # noqa: E402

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

SDM = "sympy.polys.distributedmodules."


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
    o.add(SDM + "sdm_monomial_mul", m1, m2[1:])
    o.add(SDM + "sdm_monomial_deg", m1)
    o.add(SDM + "sdm_monomial_lcm", m1, m2)
    o.add(SDM + "sdm_monomial_divides", m1, R.choice([m2, tuple(2*e if i else e for i, e in enumerate(m1))]))
    o.add(SDM + "sdm_add", f, g, order, k)
    o.add(SDM + "sdm_add", f, [(m, -c) for m, c in f[1:]], order, k)
    o.add(SDM + "sdm_LC", f, k)
    for name in ("sdm_LM", "sdm_LT", "sdm_deg", "sdm_ecart", "sdm_to_dict"):
        o.add(SDM + name, f)
    term = (m2[1:], R.choice([number(k), k.one, k.zero]))
    o.add(SDM + "sdm_mul_term", f, term, order, k)
    loose = [(m, number(k)) for m in {m1: 1, m2: 1, (0,)*(n + 1): 1}]
    o.add(SDM + "sdm_from_dict", dict(loose), order)
    o.add(SDM + "sdm_sort", loose, order)
    o.add(SDM + "sdm_strip", loose)
    if not k.is_FiniteField:
        gens = [x, y, z][:n]
        o.add(SDM + "sdm_to_vector", f, gens, k)
        o.add(SDM + "sdm_to_vector", f, gens, k, R.randint(0, 4))
        vec = [e.as_expr() if hasattr(e, "as_expr") else e for e in dm.sdm_to_vector(g, gens, k, rank)]
        vec = R.choice([vec, tuple(vec)])
        o.add(SDM + "sdm_from_vector", vec, order, k)
        o.add(SDM + "sdm_from_vector", vec, order, k, gens=R.choice([gens, tuple(gens), gens[::-1]]))
    if k == ZZ:
        return
    o.add(SDM + "sdm_spoly", f, g, order, k)
    if f and g and f[0][0][0] == g[0][0][0]:
        o.add(SDM + "sdm_spoly", f, g, order, k, phantom=(g, f))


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
        o.add(SDM + "sdm_nf_mora", f, gs, order, k)
        o.add(SDM + "sdm_nf_mora", f, gs, order, k, phantom=ph)
        if not local:
            o.add(SDM + "sdm_nf_buchberger", f, gs, order, k)
            o.add(SDM + "sdm_nf_buchberger", f, gs, order, k, phantom=ph)
            o.add(SDM + "sdm_nf_buchberger_reduced", f, gs, order, k)
    o.add(SDM + "sdm_groebner", gs, dm.sdm_nf_mora, order, k)
    o.add(SDM + "sdm_groebner", gs, dm.sdm_nf_mora, order, k, extended=True)
    if not local:
        o.add(SDM + "sdm_groebner", gs, dm.sdm_nf_buchberger, order, k, True)
        o.add(SDM + "sdm_groebner", gs, dm.sdm_nf_buchberger_reduced, order, k)


# ---------------------------------------------------------------------------
# polyoptions

P = "sympy.polys.polyoptions."
BOOLEAN = ["Expand", "Field", "Greedy", "Composite", "Split", "Gaussian", "Symmetric", "Strict", "Auto", "Frac",
           "Formal", "Polys", "Include", "All", "Series"]
nc = symbols("nc", commutative=False)
DOMAINS = ["ZZ", "Z", "QQ", "Q", "ZZ_I", "QQ_I", "EX", "RR", "R", "CC", "RR_20", "C_100", "RR_", "FF(5)", "GF(12)",
           "GF(0)", "ZZ[z]", "QQ[y,z]", "RR[z]", "CC[z]", "C[z]", "ZZ_I[z]", "QQ_I[t]", "ZZ(z)", "QQ(y, z)", "RR(z)",
           "QQ<sqrt(2)>", "QQ<sqrt(2),I>", "ZZ<I>", "ZZ[]", "EXRAW", "foo", "", None, 5, z, ZZ, QQ, QQ_I, FF(3), EX,
           ZZ[z], QQ.frac_field(x), QQ[x, z]]
ANY = [True, False, 0, 1, 2, 1.0, 2.5, "x", "", "sqrt(2)", None, (), [], [1], {x: 1}, {x, y}, S.true, S.false,
       Integer(1), Integer(0), Integer(5), Rational(1, 2), sqrt(2), x, nc, Tuple(x, y), Tuple(), [x, y], (x, y),
       [sqrt(3)], {sqrt(2)}, "x, y", "x > y", " x  y ,z", "x,", Float(1.0)]
VALUES = {
    "gens": [(x, y), [x], x, (), (None,), ((x, z),), (x, x), (x, nc), nc, [[x, y]], (1,), (x, "y"), Tuple(x, y),
             (Tuple(x, y),), [None]],
    "wrt": ["x", "y,x", " x y ", "x,", "", x, [x, y], (y,), Tuple(x, y), 3, {x: 1}, {x}],
    "sort": ["x > y", "y>x", "", [y, x], (x,), Tuple(x, y), 0, x, {x}, {x: 2}],
    "order": ["lex", "grlex", "ilex", "bad", od.grevlex, od.ilex, None, 1, od.InverseOrder(od.lex), symbols("grlex")],
    "domain": DOMAINS,
    "extension": [True, False, 1, 0, sqrt(2), I, [sqrt(2)], [], (I,), {sqrt(3)}, 1.0, "ab", Tuple(I), x],
    "modulus": [2, 5, 7, 0, -3, Integer(3), 1.5, "7", "x", x, None, [5], 12],
    "gen": [x, 1, 0, "x", None, True, x + y, 1.5],
    "symbols": [x, 1, None],
    "method": ["F5B", "groebner", 10, None, x],
}


def an_option(name=None):
    name = name or R.choice([*VALUES, *map(str.lower, BOOLEAN)])
    if name in VALUES:
        return name, R.choice(VALUES[name] if R.random() < 0.9 else ANY)
    return name, R.choice([True, True, False, 1, 0, None]) if R.random() < 0.85 else R.choice(ANY)


def options(o):
    for _ in range(3):
        name, v = an_option()
        o.add(".preprocess", codec.resolve(P + name.capitalize()), v)
    cls = codec.resolve(P + an_option()[0].capitalize())
    for name in ("option", "is_Flag", "excludes", "requires"):
        o.add("@" + name, cls)
    o.add(".default", cls)

    given = dict(an_option(R.choice([None, "domain", "field", "gens", "modulus", "extension"]))
                 for _ in range(R.choice([0, 1, 1, 2, 2, 3])))
    if "modulus" in given and R.random() < 0.5:
        given["symmetric"] = R.choice([True, False])
    if R.random() < 0.05:
        given["nothing"] = 1
    if R.random() < 0.2:
        given["defaults"] = dict([an_option(R.choice(["extension", "domain", "auto"]))])
    given = {k: (v.copy() if isinstance(v, (dict, list)) else v) for k, v in given.items()}
    gens = R.choice([(), (), (x,), (x, y), ((x, y),), (x, x), x, [y, x]])
    o.add(P + "build_options", gens, given)
    o.add(P + "build_options", given)
    flags = R.sample(["auto", "frac", "formal", "polys", "include", "all", "method", "gen"], 2)
    o.add(P + "Options", gens, given, flags, R.random() < 0.7)
    o.add(P + "allowed_flags", given, flags)
    o.add(P + "set_defaults", given, extension=True)
    try:
        opt = po.Options(gens, dict(given))
    except Exception:  # noqa: BLE001
        return
    for name in ("args", "options", R.choice(list(po.Options.__options__))):
        o.add("@" + name, opt)
    o.add(".clone", opt, dict([an_option()]))
    o.add(".clone", opt)
    o.add(".get", opt, R.choice(["gens", "domain", "auto", "sort"]))
    o.add("==", opt, R.choice([opt, dict(opt), po.Options((x,), {}), 1]))
    o.add(P + "build_options", (), {"opt": opt})


def polified(o):
    """Options as an answer, after poly_from_expr."""
    def expr():
        gens = [x, y, sqrt(2), I]
        e = sum(R.randint(-3, 3)*R.choice(gens)**R.randint(0, 2)*R.choice(gens) for _ in range(R.randint(1, 3)))
        e = R.choice([e, e, e/2, Integer(3), 1, (x + 1)**2])
        if R.random() < 0.3 and getattr(e, "free_symbols", ()):
            return Poly(e, *R.choice([(x,), (x, y), (y,)]))
        return e
    kw = dict([an_option(R.choice(["domain", "field", "expand", "extension", "greedy", "composite", "polys",
                                   "order", "auto"]))]) if R.random() < 0.6 else {}
    gens = R.choice([(), (x,), (x, y), (y, x)])
    o.add("sympy.polys.polytools.poly_from_expr", expr(), *gens, **kw)
    o.add("sympy.polys.polytools.parallel_poly_from_expr", [expr() for _ in range(R.randint(1, 3))], *gens, **kw)


AREAS = [(orders, 16), (modules, 16), (bases, 24), (options, 40), (polified, 40)]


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
