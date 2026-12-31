"""Vectors for sympy.polys.ring_series, subresultants_qq_zz, modulargcd, and
what goes with them (specialpolys, heuristicgcd, some methods of PolyElement).

The vectors are as in gen_diff_numberfields.py. `as_expr <function>` is the
result as an expression: the rings of some results have their generators in
the order of a Python set.

By hand, for a throwaway comparison with other arguments:
    ... gen_diff_polyrings.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_POLYRINGS=/tmp/x.json cargo test -p rsympy-core --test all diff_polyrings::
"""

import argparse
import json
import pathlib
import random
import sys
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "suite"))

import codec  # noqa: E402
import gen_diff_numberfields as base  # noqa: E402
from slow import Slow, SlowList  # noqa: E402
from sympy import (  # noqa: E402
    EX, FF, QQ, QQ_I, RR, ZZ, Integer, Rational, atan, cos, cosh, exp, log, ring, sin, sinh, sqrt, symbols, tan, tanh,
)
from sympy.polys import modulargcd, ring_series  # noqa: E402
from sympy.polys.orderings import grevlex, lex  # noqa: E402
from sympy.polys.rings import PolyElement  # noqa: E402

P = "sympy.polys."
S = P + "ring_series."
Q = P + "subresultants_qq_zz."
R = random.Random()
x, y, a, b = symbols("x y a b")

ONE = ["rs_log", "rs_LambertW", "rs_exp", "_exp1", "rs_atan", "_atan", "rs_asin", "rs_tan", "_tan1", "rs_cot", "rs_sin",
       "rs_cos", "rs_atanh", "_atanh", "rs_asinh", "rs_sinh", "rs_cosh", "rs_tanh", "_tanh", "rs_newton", "rs_trunc",
       "rs_square", "rs_series_inversion", "_series_inversion1", "rs_cos_sin", "rs_cosh_sinh"]


class Out(base.Out):
    def series(self, name, *args):
        """A call that may make a ring from a set of symbols."""
        try:
            with base.slow.limit(json.dumps([name, [codec.Codec().text(v) for v in args]]), self.limit):
                r = getattr(ring_series, name)(*args)
        except Slow:
            return None
        except Exception:  # noqa: BLE001: add() asks again
            return self.add(S + name, *args)
        if isinstance(r, PolyElement) and r.ring.ngens > 1 and (
                name == "rs_series" or r.ring.symbols != args[0].ring.symbols):
            texts = [codec.Codec().text(v) for v in args]
            self.vectors.append({"f": "as_expr " + name, "a": texts, "r": codec.Codec().text(r.as_expr())})
        elif not (isinstance(r, tuple) and r[0].ring.symbols != args[0].ring.symbols):
            self.add(S + name, *args)
        return None

    def fun(self, name, p, v, prec):
        """`rs_fun` of a function."""
        try:
            r = codec.Codec().text(ring_series.rs_fun(p, getattr(ring_series, name), v, prec))
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            r = {"error": type(exc).__name__}
        texts = [codec.Codec().text(v) for v in (p, v, prec)]
        self.vectors.append({"f": "rs_fun " + name, "a": texts, "r": r})


# ---------------------------------------------------------------------------
# power series

def coeff(k):
    if k.is_PolynomialRing:
        g = k.gens[0]
        return k(R.randint(-2, 2))*g + k(R.randint(-2, 2))
    if k in (QQ, QQ_I) or k == EX and R.random() < 0.7:
        return k.convert(QQ(R.randint(-4, 4), R.randint(1, 4)))
    if k == EX:
        return k.from_sympy(R.choice([a, a + 1, sqrt(2), 1/a]))
    if k == RR:
        return k(R.randint(-8, 8)/4)
    return k(R.randint(-4, 4))


def poly(r, terms, degree, constant=0.0):
    p = r.zero
    for _ in range(terms):
        m = [R.randint(0, degree) for _ in range(r.ngens)]
        m[0] = max(m[0], 1)
        p += r({tuple(m): coeff(r.domain)})
    if R.random() < constant:
        p += coeff(r.domain)
    if r.ngens > 1 and R.random() < constant/2:
        p += r.gens[1]*coeff(r.domain)
    return p


def series_ring():
    k = R.choice([QQ, QQ, QQ, QQ, ZZ, RR, EX, FF(7), QQ[a], QQ_I])
    order = R.choice([lex, lex, grevlex])
    return ring(R.choice(["x", "x", "x,y"]), k, order)[0]


def series(o):
    r = series_ring()
    v = r.gens[0]
    p = poly(r, R.randint(0, 3), 3, 0.35)
    q = poly(r, R.randint(1, 3), 3, 0.5)
    prec = R.choice([0, 1, 2, 3, 4, 5, 6, 8])
    for name in R.sample(ONE, 7):
        f = p
        if name in ("rs_log", "rs_series_inversion", "_series_inversion1") and R.random() < 0.7:
            f = p + 1
        o.series(name, f, v, prec if r.ngens == 1 or r.domain in (QQ, ZZ) else min(prec, 4))
    o.add(S + "rs_mul", p, q, v, prec)
    o.series("rs_pow", p + R.randint(0, 1), R.choice([-2, -1, 0, 1, 2, 3, 4, 5, 7, Rational(1, 2), Rational(3, 2)]), v, prec)
    o.series("rs_nth_root", R.choice([p + 1, p + 1, q, 1 + 4*p, 4 + 4*p]), R.choice([-3, -2, -1, 0, 1, 2, 3]), v, prec)
    o.add(S + "rs_diff", q, R.choice(r.gens))
    o.add(S + "rs_integrate", q, R.choice(r.gens))
    o.add(S + "_has_constant_term", q, v)
    o.add(S + "_get_constant_term", q, v)
    o.add(S + "rs_subs", q, {v: p}, v, prec)
    c = [R.choice([R.randint(-3, 3), coeff(r.domain), q]) for _ in range(R.randint(1, 7))]
    o.add(S + "rs_series_from_list", p, c, v, prec, concur=R.choice([0, 1]))
    if r.ngens > 1:
        o.add(S + "rs_series_reversion", p + v, v, R.randint(1, 4), r.gens[1])
        o.fun(R.choice(["rs_tan", "_tan1", "rs_sin"]), p, v, prec)
    if R.random() < 0.4:
        o.series(R.choice(ONE), v*0 + sum(v**i for i in range(1, 23)), v, 24 if r.domain == QQ else 4)
    o.add(S + "rs_exp", p, R.choice([p, r.one, 0]), prec)
    if r.ngens == 1:
        o.add(S + "_invert_monoms", q)
        o.add(S + "rs_hadamard_exp", q, inverse=R.random() < 0.5)
        o.add(S + "rs_compose_add", q + v**2, p + v)


def expression(depth):
    if depth == 0:
        return R.choice([x, x, x**2, 2*x, x + 1, a*x, x + a, Integer(3), a])
    n = R.random()
    if n < 0.5:
        return R.choice([sin, cos, exp, tan, log, atan, sinh, cosh, tanh])(expression(depth - 1))
    if n < 0.7:
        return expression(depth - 1) + expression(depth - 1)
    if n < 0.9:
        return expression(depth - 1)*expression(depth - 1)
    return expression(depth - 1)**R.choice([2, 3, -1])


def expressions(o):
    e = expression(R.choice([0, 1, 1, 2]))
    if e.has(x):
        o.series("rs_series", e, x, R.randint(1, 5))


# ---------------------------------------------------------------------------
# subresultants

def univariate(degree):
    while True:
        def c():
            return R.choice([0, 1, R.randint(-9, 9), R.randint(-9, 9), Rational(R.randint(-5, 5), 2)
                             if R.random() < 0.3 else R.randint(-3, 3)])
        e = sum(c()*x**i for i in range(degree)) + R.choice([1, 1, -1, 2, 3, -4])*x**degree
        if e:
            return Integer(1)*e


def subresultants(o):
    m, n = R.randint(0, 5), R.randint(0, 4)
    f, g = univariate(m), univariate(n)
    if R.random() < 0.15:
        h = univariate(1)
        f, g = (f*h).expand(), (g*h).expand()
    if R.random() < 0.05:
        f = Integer(0)
    for name in ("subresultants_sylv", "modified_subresultants_sylv", "subresultants_bezout",
                 "modified_subresultants_bezout", "sturm_pg", "sturm_q", "sturm_amv", "euclid_pg", "euclid_q", "euclid_amv",
                 "modified_subresultants_pg", "subresultants_pg", "subresultants_amv_q", "subresultants_amv",
                 "modified_subresultants_amv", "subresultants_rem", "subresultants_vv", "subresultants_vv_2",
                 "res", "res_q", "res_z", "rem_z", "quo_z"):
        if R.random() < 0.5:
            o.add(Q + name, f, g, x)
    o.add(Q + "sturm_pg", f, g, x, 1)
    o.add(Q + "sturm_amv", f, g, x, 1)
    if R.random() < 0.3:
        o.add(Q + "sylvester", f, g + a, x, R.choice([1, 2]))
        o.add(Q + "bezout", f + a*x, g, x, R.choice(["bz", "prs"]))
        o.add(Q + "subresultants_sylv", f + a, g, x)
        o.add(Q + "backward_eye", R.randint(0, 4))
    o.add(Q + "sign_seq", [f, g], x)
    o.add(Q + "rotate_l", [1, 2, 3, 4][:R.randint(0, 4)], R.randint(0, 5))
    o.add(Q + "rotate_r", [1, 2, 3, 4][:R.randint(0, 4)], R.randint(0, 5))
    o.add(Q + "compute_sign", Integer(R.randint(-2, 2)), Integer(R.randint(0, 4)))


# ---------------------------------------------------------------------------
# greatest common divisors

def member(r, terms, degree, size=9):
    p = r.zero
    for _ in range(terms):
        p += r({tuple(R.randint(0, degree) for _ in range(r.ngens)): r.domain(R.randint(-size, size))})
    return p


def gcds(o):
    n = R.choice([1, 1, 2, 2, 3])
    r = ring("x,y,z"[:2*n - 1], ZZ)[0]
    f, g, h = (member(r, R.randint(1, 4), 2) for _ in range(3))
    if R.random() < 0.1:
        f = r.zero
    f, g = R.choice([(f, g), (f*h, g*h), (f*h, g*h), (6*f*h, 4*g*h)])
    name = ["modgcd_univariate", "modgcd_bivariate", "modgcd_multivariate"][n - 1]
    o.add(P + "modulargcd." + name, f, g)
    o.add(P + "modulargcd.modgcd_multivariate", f, g)
    o.add(P + "heuristicgcd.heugcd", f, g)


def field_gcds(o):
    k = QQ.algebraic_field(R.choice([sqrt(2), sqrt(3), 2**Rational(1, 3)]))
    n = R.choice([1, 1, 2])
    r = ring("x,y"[:2*n - 1], k)[0]

    def element():
        p = r.zero
        for _ in range(R.randint(1, 3)):
            c = k([QQ(R.randint(-3, 3), R.choice([1, 1, 2])), QQ(R.randint(-3, 3))])
            p += r({tuple(R.randint(0, 2 if n == 1 else 1) for _ in range(n)): c})
        return p

    f, g, h = element(), element(), element()
    f, g = R.choice([(f, g), (f*h, g*h), (f*h, g*h), (f*h, r.zero)])
    o.add(P + "modulargcd.func_field_modgcd", f, g)
    r1 = ring("x,z", ZZ)[0] if n == 1 else ring("x,z", ZZ[y])[0]
    if f:
        o.add(P + "modulargcd._to_ZZ_poly", f, r1)
        o.add(P + "modulargcd._to_ANP_poly", modulargcd._to_ZZ_poly(f, r1), r)
    r1 = ring("x,y", ZZ[a])[0]
    p = sum((r1({(i, j): R.randint(-30, 30)*r1.domain.gens[0] + R.randint(-30, 30)}) for i in (0, 1) for j in (0, 1)), r1.zero)
    o.add(".trunc_ground", p, R.choice([2, 5, 7, 12]))
    o.add("%", p, R.choice([2, 5, 7, 12]))


# ---------------------------------------------------------------------------
# the rest

def others(o):
    r = ring(R.choice(["x", "x", "x,y"]), R.choice([ZZ, QQ, FF(5)]))[0]
    f, g = member(r, 3, 4), member(r, 2, 3)
    o.add(".shift", f, R.choice([0, 1, -2, r.domain(3)]))
    if r.domain != ZZ:
        o.add(".sturm", f)
    o.add(".subresultants", f, r.zero)
    o.add(".subresultants", r.zero, g)
    o.add(".subresultants", r.zero, r.zero)


def special(o):
    for n in range(-1, 5):
        for polys in (False, True):
            o.add(P + "specialpolys.swinnerton_dyer_poly", n, x, polys=polys)
        for i in "123":
            if n > 0:
                o.add(P + "specialpolys.fateman_poly_F_" + i, n)
                for k in (ZZ, QQ):
                    o.add(P + f"specialpolys.dmp_fateman_poly_F_{i}", n, k)
    for names in ("x,y", "x,y,z"):
        r = ring(names, ZZ)[0]
        for i in "123":
            o.add(".fateman_poly_F_" + i, r)
        f = member(r, 3, 2)*member(r, 3, 2)
        o.add(".dmp_zz_wang", r, r.gens[0]**2 - r.gens[1]**2, seed=[3, -5, 7, 11, 0, 2, 4, 6]*4)
        o.add(P + "heuristicgcd.heugcd", f, f*2)


AREAS = [(special, 1), (series, 34), (expressions, 90), (subresultants, 30), (gcds, 40), (field_gcds, 22), (others, 20)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(HERE / "diff" / "core_polyrings.json"))
    p.add_argument("--only")
    args = p.parse_args()
    warnings.simplefilter("ignore")
    codec._global_names()
    base.slow = SlowList("polyrings")
    o = Out(1.0, 3000)
    for area, times in AREAS:
        if args.only and area.__name__ not in args.only.split(","):
            continue
        for i in range(times*args.times):
            R.seed(f"{area.__name__} {args.seed} {i}")
            random.seed(i)
            area(o)
    for (f, why) in o.left_out:
        print("left out", f, why, file=sys.stderr)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(args.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {args.out} ({len(body)} vectors)")


if __name__ == "__main__":
    main()
