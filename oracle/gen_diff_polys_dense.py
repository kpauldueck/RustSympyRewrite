"""Differential vectors for crates/rsympy-poly: domains, the dense layer
(densebasic .. factortools), galoistools, rings and fields.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_polys_dense.py

Each vector calls one function of SymPy on random polynomials over a domain
named by a string and records the result, or the exception's class. The
Rust side is crates/rsympy-poly/tests/diff.rs.

POLYS_SEED, POLYS_N and POLYS_OUT make other vectors for a stress run.
"""

import json
import os
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

import sympy as sp
from sympy.core.random import seed as seed_sympy
from sympy.ntheory import factor_
from sympy.polys import densearith, densebasic, densetools, euclidtools, factortools
from sympy.polys import galoistools, sqfreetools
from sympy.polys.domains import CC, GF, QQ, QQ_I, RR, ZZ, ZZ_I
from sympy.polys.domains.gaussiandomains import GaussianElement
from sympy.polys.domains.modularinteger import ModularInteger
from sympy.polys.fields import FracElement, field
from sympy.polys.orderings import grevlex, grlex, ilex, lex
from sympy.polys.polyclasses import ANP
from sympy.polys.rings import PolyElement, ring

SEED = int(os.environ.get("POLYS_SEED", "1"))
N = int(os.environ.get("POLYS_N", "4"))
OUT = os.environ.get("POLYS_OUT") or str(Path(__file__).parent / "diff" / "poly_dense.json")

rng = random.Random(SEED)

DOMAINS = {
    "ZZ": ZZ,
    "QQ": QQ,
    "GF2": GF(2),
    "GF5": GF(5),
    "GF7u": GF(7, symmetric=False),
    "ZZ_I": ZZ_I,
    "QQ_I": QQ_I,
    "ZZ[t]": ZZ["t"],
    "QQ[t]": QQ["t"],
    "ZZ[s,t]": ZZ["s", "t"],
    "ZZ(t)": ZZ.frac_field("t"),
    "QQ(t)": QQ.frac_field("t"),
    "GF5[t]": GF(5)["t"],
    "ZZ[t][s]": ZZ["t"]["s"],
    "RR": RR,
    "CC": CC,
    "QQ<sqrt2>": QQ.algebraic_field(sp.sqrt(2)),
    "QQ<cbrt2>": QQ.algebraic_field(sp.cbrt(2)),
}
NAME = {id(k): n for n, k in DOMAINS.items()}


def enc(x):
    """A result as JSON: numbers and elements as strings, lists as lists."""
    if x is None or isinstance(x, bool):
        return x
    if isinstance(x, (list, tuple)):
        return [enc(e) for e in x]
    if isinstance(x, int):
        return str(x)
    if isinstance(x, QQ.dtype):
        return f"{x.numerator}/{x.denominator}"
    if isinstance(x, ModularInteger):
        return str(x.val)
    if isinstance(x, GaussianElement):
        # (QQ_I(..)**0 has ints)
        return "|".join(enc(x.base(c)) for c in (x.x, x.y))
    if hasattr(x, "_mpf_") and not isinstance(x, sp.Basic):
        return " ".join(map(str, x._mpf_))
    if hasattr(x, "_mpc_"):
        return " ".join(map(str, x._mpc_[0] + x._mpc_[1]))
    if isinstance(x, ANP):
        return "a:" + ",".join(enc(c) for c in x.to_list())
    if isinstance(x, PolyElement):
        return "{" + ";".join(f"{','.join(map(str, m))}:{enc(c)}" for m, c in x.items()) + "}"
    if isinstance(x, FracElement):
        return f"({enc(x.numer)})/({enc(x.denom)})"
    if x == densebasic.ninf:
        return "-oo"
    if isinstance(x, sp.Integer):
        return str(int(x))
    raise TypeError(type(x))


def small():
    return rng.choice([0, 0, 1, -1, 2, -2, 3, rng.randint(-9, 9), rng.randint(-60, 60)])


def el(k):
    """A random element."""
    if k in (ZZ, QQ) or k.is_FiniteField or k.is_RR:
        n = k(small())
        if k is QQ or k.is_RR:
            n = n / k(rng.choice([1, 1, 2, 3, 4, 7]))
        return n
    if k is ZZ_I or k is QQ_I:
        d = 1 if k is ZZ_I else rng.choice([1, 1, 2, 5])
        return k(k.dom(small()), k.dom(small())) / d if d > 1 else k(small(), small())
    if k.is_CC:
        return k(small() / 4, small() / 8)
    if k.is_Algebraic:
        return k([QQ(small(), rng.choice([1, 1, 2, 3])) for _ in range(k.mod.degree())])
    if k.is_PolynomialRing:
        r = k.ring
        return r.from_dict({tuple(rng.randint(0, 2) for _ in r.symbols): el(r.domain)
                            for _ in range(rng.randint(0, 3))})
    r = k.field.ring
    while True:
        d = r.from_dict({(rng.randint(0, 1),): el(r.domain) for _ in range(rng.randint(1, 2))})
        if d:
            return k.field.new(el(ZZ["t"] if r.domain is ZZ else QQ["t"]), d)


def poly(k, u, deg=None, dense=0.7):
    """A random polynomial of level u."""
    deg = rng.randint(0, 4 - min(u, 2)) if deg is None else deg
    if u == 0:
        return densebasic.dup_strip([el(k) if rng.random() < dense else k.zero
                                     for _ in range(deg + 1)])
    rows = [poly(k, u - 1, rng.randint(0, 2)) if rng.random() < dense else
            densebasic.dmp_zero(u - 1) for _ in range(deg + 1)]
    return densebasic.dmp_strip(rows, u)


vectors = []


def fresh():
    factor_.factor_cache.clear()
    seed_sympy(0)


def record(name, dom, u, args, call):
    fresh()
    case = {"f": name, "k": dom, "a": args}
    if u is not None:
        case["u"] = u
    try:
        case["r"] = enc(call())
    except Exception as e:  # the class is what is compared
        case["x"] = type(e).__name__
    vectors.append(case)


def arg(x):
    return x if isinstance(x, int) and not isinstance(x, bool) else enc(x)


MODULES = [densebasic, densearith, densetools, euclidtools, sqfreetools, factortools]


def fun(name):
    for m in MODULES:
        if hasattr(m, name):
            return getattr(m, name)
    raise KeyError(name)


def dense(name, kinds, doms, us=(0, 1, 2), n=None, dup=True):
    """Calls dup_<name> and dmp_<name>. `kinds` has one letter for each
    argument before (u, K): p polynomial, c element, i small int, C element
    of level u - 1."""
    for dom in doms:
        k = DOMAINS[dom]
        for u in us:
            for _ in range(n or N):
                args, enc_args = [], []
                for kind in kinds:
                    if kind == "p":
                        a = poly(k, u)
                    elif kind == "c":
                        a = el(k)
                    elif kind == "C":
                        a = poly(k, u - 1) if u else el(k)
                    elif kind == "i":
                        a = rng.randint(0, 4)
                    elif kind == "j":
                        a = rng.randint(0, u)
                    args.append(a)
                    enc_args.append(a if kind in "ij" else enc(a))
                if u == 0 and dup:
                    f = fun("dup_" + name)
                    record(name, dom, 0, enc_args, lambda: f(*args, k))
                else:
                    f = fun("dmp_" + name)
                    tail = (u,) if name == "degree_list" else (u, k)
                    record(name, dom, u, enc_args, lambda: f(*args, *tail))


RINGS = ["ZZ", "QQ", "GF5", "ZZ_I", "QQ_I", "ZZ[t]", "QQ[t]", "ZZ(t)", "QQ<sqrt2>", "RR", "CC"]
BASIC = ["ZZ", "QQ", "GF7u", "ZZ[t]", "RR"]


def do_dense():
    for name, kinds in [("add", "pp"), ("sub", "pp"), ("mul", "pp"), ("sqr", "p"),
                        ("add_mul", "ppp"), ("sub_mul", "ppp"), ("neg", "p")]:
        dense(name, kinds, RINGS, n=max(1, N // 2))
    for name in ["add_term", "sub_term", "mul_term"]:
        dense(name, "pCi", BASIC)
    for name in ["mul_ground", "quo_ground", "exquo_ground", "add_ground", "sub_ground"]:
        dense(name, "pc", BASIC)
    dense("abs", "p", ["ZZ", "QQ", "RR"])
    dense("pow", "pi", ["ZZ", "QQ", "GF5", "QQ<sqrt2>"], n=max(1, N // 2))
    for name in ["pdiv", "prem", "pquo", "pexquo", "div", "rem", "quo", "exquo"]:
        dense(name, "pp", ["ZZ", "QQ", "GF5", "ZZ[t]", "QQ(t)", "QQ_I", "RR"], n=max(1, N // 2))
    for name in ["max_norm", "l1_norm", "l2_norm_squared"]:
        dense(name, "p", ["ZZ", "QQ", "RR"])
    dense("diff", "pi", BASIC)
    dense("integrate", "pi", ["QQ", "RR", "QQ<sqrt2>"])
    dense("diff_in", "pij", ["ZZ", "GF5"], us=(1, 2))
    dense("integrate_in", "pij", ["QQ"], us=(1, 2))
    dense("eval", "pc", BASIC + ["CC", "QQ_I"])
    dense("eval_in", "pcj", ["ZZ", "QQ"], us=(1, 2))
    dense("ground_trunc", "pc", ["ZZ", "QQ", "GF5"], dup=False)
    dense("trunc", "pC", ["ZZ", "QQ"], us=(1, 2))
    dense("ground_monic", "p", ["ZZ", "QQ", "GF5", "QQ(t)", "RR"], dup=False)
    dense("ground_content", "p", RINGS, dup=False)
    dense("ground_primitive", "p", RINGS, dup=False)
    dense("ground_extract", "pp", ["ZZ", "QQ", "ZZ[t]"], dup=False)
    dense("compose", "pp", ["ZZ", "QQ", "GF5"])
    dense("degree_list", "p", ["ZZ"], dup=False)
    dense("terms_gcd", "p", ["ZZ", "QQ"])
    dense("deflate", "p", ["ZZ"])
    dense("exclude", "p", ["ZZ"], us=(1, 2))
    dense("list_terms", "p", ["ZZ"], dup=False)
    dense("swap", "pjj", ["ZZ"], us=(1, 2))
    dense("ground_LC", "p", ["ZZ"], us=(1, 2))
    dense("ground_TC", "p", ["ZZ"], us=(1, 2))
    dense("true_LT", "p", ["ZZ"], us=(1, 2))
    for name, kinds in [("mirror", "p"), ("scale", "pc"), ("shift", "pc"), ("transform", "ppp"),
                        ("real_imag", "p"), ("sign_variations", "p"), ("revert", "pi"),
                        ("reverse", "p"), ("slice", "pii")]:
        doms = ["ZZ", "QQ"] if name in ("real_imag", "sign_variations", "slice") else BASIC
        for dom in doms:
            k = DOMAINS[dom]
            for _ in range(N):
                args = [poly(k, 0) if c == "p" else el(k) if c == "c" else rng.randint(1, 6)
                        for c in kinds]
                f = getattr(densetools, "dup_" + name, None) or getattr(densebasic, "dup_" + name)
                tail = () if name == "reverse" else (k,)
                record(name, dom, 0, [a if isinstance(a, int) and c == "i" else enc(a)
                                      for a, c in zip(args, kinds)], lambda: f(*args, *tail))
    # composed polynomials, so that there is something to find
    for dom in ["ZZ", "QQ"]:
        k = DOMAINS[dom]
        for _ in range(3 * N):
            f, g = poly(k, 0, rng.randint(1, 4)), poly(k, 0, rng.randint(1, 3))
            h = densetools.dup_compose(f, g, k)
            record("decompose", dom, 0, [enc(h)], lambda: densetools.dup_decompose(h, k))
    for dom in ["QQ", "ZZ(t)", "QQ(t)", "QQ_I", "QQ<sqrt2>", "ZZ"]:
        k = DOMAINS[dom]
        for u in (0, 1):
            for conv in (False, True):
                for _ in range(N):
                    f = poly(k, u)
                    record("clear_denoms", dom, u, [enc(f), conv],
                           lambda: densetools.dmp_clear_denoms(f, u, k, convert=conv))
    for dom in ["ZZ_I", "QQ_I", "QQ<sqrt2>", "QQ<cbrt2>"]:
        k = DOMAINS[dom]
        for u in (0, 1):
            for _ in range(N):
                f = poly(k, u, 2)
                record("lift", dom, u, [enc(f)], lambda: densetools.dmp_lift(f, u, k))


def product(k, u, *fs):
    return densearith.dmp_expand(list(fs), u, k)


def do_euclid():
    for name in ["half_gcdex", "gcdex", "invert"]:
        dense(name, "pp", ["ZZ", "QQ", "GF5", "QQ(t)", "QQ<sqrt2>", "RR"], us=(0, 1))
    for dom in ["ZZ", "QQ", "GF5", "ZZ[t]", "QQ[t]", "QQ(t)", "ZZ(t)", "ZZ_I", "QQ_I",
                "QQ<sqrt2>", "RR", "GF5[t]"]:
        k = DOMAINS[dom]
        for u in (0, 1, 2):
            if u == 2 and dom not in ("ZZ", "QQ"):
                continue
            for i in range(2 * N):
                h, f, g = (poly(k, u, rng.randint(0, 2)) for _ in range(3))
                f, g = product(k, u, h, f), product(k, u, h, g)
                a = [enc(f), enc(g)]
                for name in ["inner_gcd", "lcm", "cancel", "resultant", "subresultants"][:5]:
                    if name == "resultant" and u == 2 and i > N:
                        continue
                    c = getattr(euclidtools, "dmp_" + name)
                    if name == "cancel":
                        inc = bool(i % 2)
                        record(name, dom, u, a + [inc], lambda: c(f, g, u, k, include=inc))
                    else:
                        record(name, dom, u, a, lambda: c(f, g, u, k))
                record("discriminant", dom, u, a[:1],
                       lambda: euclidtools.dmp_discriminant(f, u, k))
                if u:
                    record("primitive", dom, u, a[:1],
                           lambda: euclidtools.dmp_primitive(f, u, k))
    for dom, name in [("ZZ", "zz_collins_resultant"), ("QQ", "qq_collins_resultant")]:
        k = DOMAINS[dom]
        for u in (1, 2):
            for _ in range(N):
                f, g = poly(k, u, 2), poly(k, u, 1)
                c = getattr(euclidtools, "dmp_" + name)
                record(name, dom, u, [enc(f), enc(g)], lambda: c(f, g, u, k))
    for dom, name in [("ZZ", "primitive_prs"), ("QQ", "euclidean_prs")]:
        k = DOMAINS[dom]
        for _ in range(N):
            f, g = poly(k, 0, 5), poly(k, 0, 3)
            c = getattr(euclidtools, "dup_" + name)
            record(name, dom, 0, [enc(f), enc(g)], lambda: c(f, g, k))


def do_factor():
    for dom in ["ZZ", "QQ", "GF2", "GF5", "GF7u", "ZZ_I", "QQ_I", "ZZ[t]", "QQ[t]", "ZZ(t)",
                "QQ(t)", "QQ<sqrt2>", "QQ<cbrt2>", "RR", "ZZ[s,t]", "GF5[t]"]:
        k = DOMAINS[dom]
        for u in (0, 1, 2):
            if u and k.is_FiniteField or u == 2 and dom not in ("ZZ", "QQ"):
                continue
            heavy = k.is_Algebraic or k in (ZZ_I, QQ_I) or u and k.is_Composite
            for i in range(N if heavy else 3 * N):
                parts = [poly(k, u, rng.randint(0, 1 if u and heavy else 2 if u or heavy else 3))
                         for _ in range(rng.randint(1, 2 if u == 2 or heavy else 3))]
                if rng.random() < 0.4:
                    parts.append(parts[0])
                f = product(k, u, *parts)
                a = [enc(f)]
                sq = sqfreetools
                every = bool(i % 2)
                record("sqf_p", dom, u, a, lambda: sq.dmp_sqf_p(f, u, k) if u else sq.dup_sqf_p(f, k))
                record("sqf_part", dom, u, a, lambda: sq.dmp_sqf_part(f, u, k))
                if k is not RR:  # may not end
                    record("sqf_list", dom, u, a + [every],
                           lambda: sq.dmp_sqf_list(f, u, k, all=every))
                    record("sqf_list_include", dom, u, a, lambda: sq.dmp_sqf_list_include(f, u, k))
                record("factor_list", dom, u, a, lambda: factortools.dmp_factor_list(f, u, k))
                record("factor_list_include", dom, u, a,
                       lambda: factortools.dmp_factor_list_include(f, u, k))
                record("irreducible_p", dom, u, a, lambda: factortools.dmp_irreducible_p(f, u, k))
    k = ZZ
    for i in range(6 * N):
        # more modular factors than true ones
        f = [k(1)]
        for _ in range(rng.randint(1, 4)):
            f = densearith.dup_mul(f, poly(k, 0, rng.randint(2, 6), 1.0) or [k(1)], k)
        record("factor_list", "ZZ", 0, [enc(f)], lambda: factortools.dup_factor_list(f, k))
        record("zz_mignotte_bound", "ZZ", 0, [enc(f)],
               lambda: factortools.dup_zz_mignotte_bound(f, k))
    for n in list(range(1, 25)) + [30, 36, 60, 105]:
        record("zz_cyclotomic_poly", "ZZ", 0, [n], lambda: factortools.dup_zz_cyclotomic_poly(n, k))
        for c in (1, -1):
            f = [k(1)] + [k(0)] * (n - 1) + [k(c)]
            record("factor_list", "ZZ", 0, [enc(f)], lambda: factortools.dup_factor_list(f, k))
        g = factortools.dup_zz_cyclotomic_poly(n, k)
        record("cyclotomic_p", "ZZ", 0, [enc(g)], lambda: factortools.dup_cyclotomic_p(g, k))
    for dom in ["ZZ", "QQ"]:
        k = DOMAINS[dom]
        for _ in range(N):
            f = poly(k, 0, 5)
            record("cyclotomic_p", dom, 0, [enc(f)], lambda: factortools.dup_cyclotomic_p(f, k))
            g = product(k, 0, f, densetools.dup_shift(f, k(1), k))
            record("gff_list", dom, 0, [enc(g)], lambda: sqfreetools.dup_gff_list(g, k))
    for dom in ["QQ<sqrt2>", "QQ<cbrt2>", "ZZ"]:
        k = DOMAINS[dom]
        for u in (0, 1):
            for _ in range(N):
                f = sqfreetools.dmp_sqf_part(poly(k, u, 2), u, k)
                record("sqf_norm", dom, u, [enc(f)], lambda: sqfreetools.dmp_sqf_norm(f, u, k))
                record("norm", dom, u, [enc(f)], lambda: sqfreetools.dmp_norm(f, u, k))


def do_galois():
    g = galoistools
    for p in [2, 3, 5, 11, 17, 65537, 2**61 - 1]:
        def gf(deg):
            return g.gf_trunc([rng.randrange(min(p, 60)) for _ in range(deg + 1)], p)

        def rec(name, args, *tail):
            f = getattr(g, name)
            record(name, "ZZ", None, [p] + [arg(a) for a in args], lambda: f(*args, *tail))

        for _ in range(N):
            a, b, c = gf(rng.randint(0, 7)), gf(rng.randint(0, 5)), gf(rng.randint(0, 3))
            for name in ["gf_add", "gf_sub", "gf_mul", "gf_div", "gf_gcd", "gf_lcm", "gf_gcdex",
                         "gf_cofactors", "gf_exquo", "gf_compose"]:
                rec(name, [a, b], p, ZZ)
            rec("gf_sqr", [a], p, ZZ)
            rec("gf_diff", [a], p, ZZ)
            rec("gf_monic", [a], p, ZZ)
            rec("gf_sqf_p", [a], p, ZZ)
            rec("gf_pow", [b, rng.randint(0, 5)], p, ZZ)
            if len(c) > 1:
                n = rng.randint(0, 40)
                record("gf_pow_mod", "ZZ", None, [p, enc(a), n, enc(c)],
                       lambda: g.gf_pow_mod(a, n, c, p, ZZ))
                record("gf_compose_mod", "ZZ", None, [p, enc(a), enc(b), enc(c)],
                       lambda: g.gf_compose_mod(a, b, c, p, ZZ))
            if a:
                rec("gf_irred_p_rabin", [a], p, ZZ)
                rec("gf_irred_p_ben_or", [a], p, ZZ)
            f = g.gf_mul(g.gf_mul(a, b, p, ZZ), c, p, ZZ)
            if f:
                rec("gf_factor", [f], p, ZZ)
                if p < 1000:
                    rec("gf_sqf_list", [f], p, ZZ)
                    rec("gf_sqf_part", [f], p, ZZ)
                s = g.gf_sqf_part(f, p, ZZ) if p < 1000 else f
                if g.gf_sqf_p(s, p, ZZ):
                    for m in ["berlekamp", "zassenhaus", "shoup"][p > 100:]:
                        record("gf_factor_sqf", "ZZ", None, [p, enc(s), m],
                               lambda: g.gf_factor_sqf(s, p, ZZ, method=m))
        for n in (1, 3, 6):
            rec("gf_random", [n], p, ZZ)
            rec("gf_irreducible", [n], p, ZZ)
    for _ in range(2 * N):
        m = [ZZ(x) for x in rng.sample([3, 5, 7, 11, 13, 16, 17], 3)]
        u = [ZZ(rng.randint(0, 99)) for _ in m]
        record("gf_crt", "ZZ", None, [enc(u), enc(m)], lambda: g.gf_crt(u, m, ZZ))


ORDERS = {"lex": lex, "grlex": grlex, "grevlex": grevlex, "ilex": ilex}


def do_rings():
    for dom in ["ZZ", "QQ", "GF5", "ZZ[t]", "QQ(t)", "QQ_I", "QQ<sqrt2>", "RR"]:
        k = DOMAINS[dom]
        for gens in ("x", "x,y", "x,y,z"):
            for order in ["lex", "grlex", "grevlex"]:
                r = ring(gens, k, ORDERS[order])[0]
                n = r.ngens

                def rp(terms=3):
                    return r.from_dict({tuple(rng.randint(0, 2) for _ in range(n)): el(k)
                                        for _ in range(rng.randint(0, terms))})

                def rec(name, args, call):
                    fresh()
                    case = {"f": "ring." + name, "k": dom, "n": n, "o": order,
                            "a": [arg(a) for a in args]}
                    try:
                        case["r"] = enc(call())
                    except Exception as e:
                        case["x"] = type(e).__name__
                    vectors.append(case)

                for _ in range(max(1, N // 2)):
                    f, g, h = rp(), rp(), rp(2)
                    a, i, e = el(k), rng.randrange(n), rng.randint(0, 5)
                    rec("add", [f, g], lambda: f + g)
                    rec("sub", [f, g], lambda: f - g)
                    rec("mul", [f, g], lambda: f * g)
                    rec("pow", [f, e], lambda: f**e)
                    rec("div", [f, g], lambda: f.div(g))
                    rec("div_list", [f * h, g, h], lambda: (f * h).div([g, h]))
                    rec("rem", [f * h, g, h], lambda: (f * h).rem([g, h]))
                    rec("quo_ground", [f, a], lambda: f.quo_ground(a))
                    rec("terms", [f], lambda: f.terms())
                    rec("diff", [f, i], lambda: f.diff(r.gens[i]))
                    rec("evaluate", [f, i, a], lambda: f.evaluate(r.gens[i], a))
                    rec("subs", [f, i, a], lambda: f.subs(r.gens[i], a))
                    rec("compose", [f, i, g], lambda: f.compose(r.gens[i], g))
                    rec("primitive", [f], lambda: f.primitive())
                    rec("cofactors", [f * h, g * h], lambda: (f * h).cofactors(g * h))
                    if h:
                        rec("cancel", [f * h, h * h], lambda: (f * h).cancel(h * h))
                        rec("lcm", [f * h, h], lambda: (f * h).lcm(h))
                    rec("prem", [f, g, i], lambda: f.prem(g, r.gens[i]))
                    rec("symmetrize", [f], lambda: f.symmetrize()[:2])
                    if dom == "ZZ" or k.is_Field:
                        fr = field(gens, k, ORDERS[order])[0]
                        if g and h:
                            p, q = fr.new(f, g), fr.new(h, g * h)
                            rec("fadd", [p, q], lambda: p + q)
                            rec("fsub", [p, q], lambda: p - q)
                            rec("fmul", [p, q], lambda: p * q)
                            rec("fdiv", [p, q], lambda: p / q)
                            rec("fpow", [p, -2], lambda: p**-2)
                            rec("fdiff", [p, i], lambda: p.diff(fr.gens[i]))


def do_domains():
    names = [n for n in DOMAINS if n != "QQ<cbrt2>"]
    for a in names:
        k0 = DOMAINS[a]
        for b in names:
            k1 = DOMAINS[b]
            if a != b and "sqrt2" in a + b and ("_I" in a + b or "RR" in a + b or "CC" in a + b):
                continue  # goes through expressions
            record("unify", b, None, [a], lambda: Name(k1.unify(k0)))
            for i in range(N):
                x = el(k0) if i else k0.convert(ZZ(3), ZZ)
                record("convert", b, None, [a, enc(x)], lambda: k1.convert_from(x, k0))
    for a in names + ["QQ<cbrt2>"]:
        k = DOMAINS[a]
        for _ in range(2 * N):
            x, y, e = el(k), el(k), rng.randint(0, 6)
            two = [enc(x), enc(y)]
            for name, call in [
                ("add", lambda: x + y), ("sub", lambda: x - y), ("mul", lambda: x * y),
                ("truediv", lambda: x / y),
                ("quo", lambda: k.quo(x, y)), ("rem", lambda: k.rem(x, y)),
                ("div", lambda: k.div(x, y)), ("exquo", lambda: k.exquo(x, y)),
                ("gcd", lambda: k.gcd(x, y)), ("lcm", lambda: k.lcm(x, y)),
                ("cofactors", lambda: k.cofactors(x, y)), ("gcdex", lambda: k.gcdex(x, y)),
                ("invert", lambda: k.invert(x, y)),
            ]:
                if name != "truediv" or k is not ZZ:  # a float
                    record("el." + name, a, None, two, call)
            record("el.pow", a, None, [enc(x), e], lambda: x**e)
            for name in ["neg", "numer", "denom", "is_negative", "is_positive", "is_nonnegative",
                         "is_nonpositive", "is_one", "is_zero", "canonical_unit", "revert",
                         "is_square", "exsqrt", "is_unit"]:
                record("el." + name, a, None, [enc(x)], lambda: getattr(k, name)(x))


class Name(int):
    """A domain as a result."""

    def __new__(cls, k):
        self = int.__new__(cls, 0)
        self.k = k
        return self

    def __str__(self):
        return str(self.k)


do_domains()
do_dense()
do_euclid()
do_factor()
do_galois()
do_rings()

with open(OUT, "w") as out:
    out.write("[\n")
    out.write(",\n".join(json.dumps(v, separators=(",", ":")) for v in vectors))
    out.write("\n]\n")
print(len(vectors), "vectors", os.path.getsize(OUT))
