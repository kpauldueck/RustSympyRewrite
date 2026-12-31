"""Vectors for sympy.polys.agca (modules, ideals, homomorphisms, finite
extensions), the old polynomial rings and fraction fields, the quotient rings,
DMF, the operators of DMP and dom_eigenvects.

Most of these objects have no text that could be read back, so a vector is a
small program: `p` are its statements, `name = expression` or an expression,
and `r` is what each of them gives: {"t": the text of oracle/suite/codec.py},
{"s": class and repr}, {"l": [the items of a list or tuple]}, {"error": the
exception} or null for what is not compared.

By hand, for a throwaway comparison with other programs:
    ... gen_diff_agca.py --seed 7 --times 10 --out /tmp/a.json
    RSYMPY_AGCA=/tmp/a.json cargo test -p rsympy-core --test all diff_agca::
"""

import argparse
import json
import pathlib
import random
import re
import signal
import sys
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "suite"))

import codec  # noqa: E402
import exprenc  # noqa: E402
import sympy  # noqa: E402
from sympy.polys.agca import modules  # noqa: E402
from sympy.polys.agca.extensions import FiniteExtension  # noqa: E402
from sympy.polys.agca.homomorphisms import homomorphism  # noqa: E402
from sympy.polys.matrices import DomainMatrix  # noqa: E402
from sympy.polys.matrices.eigen import dom_eigenvects, dom_eigenvects_to_sympy  # noqa: E402
from sympy.polys.polyclasses import DMF, DMP  # noqa: E402

R = random.Random()
NAMES = {n: getattr(sympy, n) for n in "ZZ QQ RR GF Poly Matrix EX Rational S ilex sqrt sin ZZ_I QQ_I CC EXRAW srepr latex".split()}
NAMES |= dict(zip("xyzt", sympy.symbols("x y z t")))
NAMES |= dict(homomorphism=homomorphism, FiniteExtension=FiniteExtension, DMP=DMP, DMF=DMF, DomainMatrix=DomainMatrix,
              dom_eigenvects=dom_eigenvects, dom_eigenvects_to_sympy=dom_eigenvects_to_sympy,
              FreeModule=modules.FreeModule, FreeModulePolyRing=modules.FreeModulePolyRing)
SHOWN = re.compile(r"sympy\.polys\.(agca\.(modules|ideals|homomorphisms)|domains\.quotientring)$")


class Late(Exception):
    pass


def late(*_):
    raise Late


def shown(v):
    cls = type(v)
    if SHOWN.match(cls.__module__):
        return {"s": f"{cls.__name__}: {v!r}"}
    if cls in (list, tuple):
        return {"l": [shown(x) for x in v]}
    return {"t": renumbered(codec.Codec().text(v))}


def renumbered(text):
    """`text` with the indices of its Dummies counted from 0."""
    seen = {}
    return re.sub(r"dummy_index=(\d+)", lambda m: "dummy_index=%d" % seen.setdefault(m[1], len(seen)), text)


class Out:
    def __init__(self, longest):
        self.vectors, self.left_out, self.longest = [], {}, longest

    def program(self, lines):
        ns = dict(NAMES)
        p, r = [], []
        exprenc.fresh_state()
        for line in lines:
            m = re.match(r"([A-Za-z]\w*) = (.*)", line)
            name, code = m.groups() if m else (None, line)
            signal.setitimer(signal.ITIMER_REAL, 4)
            try:
                v = eval(code, {}, ns)
                signal.setitimer(signal.ITIMER_REAL, 0)
                if name:
                    ns[name] = v
                try:
                    a = shown(v)
                except Late:
                    raise
                except Exception as exc:  # noqa: BLE001: no text for it
                    self.left_out[str(exc)[:90]] = line
                    a = None
            except Late:
                break
            except NameError:
                continue
            except Exception as exc:  # noqa: BLE001: the exception is the answer
                a = {"error": type(exc).__name__}
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            if len(json.dumps(a)) > 2500:
                a = None
            p.append(line)
            r.append(a)
        v = {"p": p, "r": r}
        if len(json.dumps(v)) < self.longest:
            self.vectors.append(v)


# ---------------------------------------------------------------------------
# texts of random arguments

def some(n, *v):
    """n of the statements."""
    return R.sample(v, min(n, len(v)))


def poly(gens, terms=2, degree=2):
    """The text of a polynomial."""
    out = []
    for _ in range(R.randint(1, terms)):
        m = [f"{g}**{R.randint(1, degree)}" if R.random() < 0.3 else g for g in gens if R.random() < 0.55]
        out.append("*".join([str(R.choice([1, 1, 1, -1, 2, -3])), *m]))
    return " + ".join(out) if R.random() < 0.93 else "0"


def ring(name, gens, local=None, dom=None):
    order = R.choice(["'ilex'", "ilex", "'igrevlex'", "'igrlex'"] if local else ["", "", "'lex'", "'grlex'"])
    if local is None and R.random() < 0.35:
        order = R.choice(["'ilex'", "'igrevlex'"])
    if len(gens) == 2 and R.random() < 0.12:
        order = "(('lex', x), ('ilex', y))" if local is not False else "(('lex', x), ('grlex', y))"
    order = f", order={order}" if order else ""
    return f"{name} = {dom or R.choice(['QQ']*6 + ['GF(5)'])}.old_poly_ring({', '.join(gens)}{order})"


def scalar(gens):
    return R.choice([poly(gens, 1), poly(gens), "2", "S(1)/2", "0", f"1/(1 + {gens[0]})", "R.convert(%s)" % poly(gens),
                     "'a'", "t", "1.5", "QQ(1, 2)"] + [poly(gens)]*5)


def vector(gens, n):
    v = ", ".join(poly(gens) for _ in range(n))
    return f"[{v}]"


# ---------------------------------------------------------------------------
# programs

def free(o):
    gens = ["x", "y", "z"][:R.randint(1, 2)]
    n = R.randint(1, 3)
    m = R.choice(["R.free_module(%d)", "R.free_module(%d)", "FreeModule(R, %d)"])
    c, d = scalar(gens), scalar(gens)
    o.program([
        ring("R", gens), f"F = {m % n}", f"G = R.free_module({R.choice([n, n, n + 1])})",
        f"a = F.convert({vector(gens, n)})", f"b = G.convert({vector(gens, n)})",
        *some(14, "a + b", "a - b", "-a", f"a*({c})", f"({c})*a", f"a/({d})", "a == b", "a == a*1", "a != 0", "a + 0",
              f"a + {vector(gens, n)}", f"{vector(gens, n)} + a", f"{vector(gens, n)} - a", f"a == {vector(gens, n)}",
              "a - 1", "0 - a", "a[0]", "a[1]", "a[0:1]", "list(a)", "a.module", "a.data", "a**2", "a*a", "a % 2", "bool(a)",
              "len(a)", "F == G", "F.is_submodule(G)", "F.basis()", "F.is_zero()", "F.rank", "F.ring", "a in F", "a in G",
              f"{vector(gens, n)} in F", "0 in F", "F.convert(0)", "F.convert(S(0))", "F.convert('a')", "F.convert(1)",
              "F.convert((x, 1))", "F.convert(Matrix([[x, 1]]))", "F.convert({x: 1})", "F.contains([1])", "F.subset([a, [1]])",
              "F.submodule()", "F.submodule(a, b)", "F.identity_hom()", "F.convert(b)", f"F.convert([{c}]*{n})",
              "F*x", "F/[a]", "F/G", "F.multiply_ideal(R.ideal(x))", "F.quotient_module(F)", "R.free_module(0).basis()",
              "R.free_module(0).is_zero()", "F.gens", "F + a", "F/1", "F == 1", "hash(F)")])


def modules_of(gens, n, names, options=True):
    out = []
    for name in names:
        k = R.randint(1, 3)
        gen = ", ".join(vector(gens, n) for _ in range(k))
        opts = ""
        if options and R.random() < 0.3:
            opts = f", order={R.choice(['ilex', repr('lex'), repr('grlex')])}"
        if options and R.random() < 0.3:
            opts += f", TOP={R.choice([True, False])}"
        out.append(f"{name} = F.submodule({gen}{opts})")
    return out


def submodules(o):
    gens = ["x", "y", "z"][:R.choice([1, 2, 2, 2, 3])]
    n = R.randint(1, 3) if len(gens) < 3 else 1
    v, w = vector(gens, n), vector(gens, n)
    p, q = poly(gens), poly(gens)
    o.program([
        ring("R", gens), f"F = R.free_module({n})", *modules_of(gens, n, "MN"),
        f"a = M.gens[0]*({p}) + M.gens[-1]*({q})",
        *some(15, f"{v} in M", "a in M", "M.contains(a)", "M.convert(a)", f"M.convert({w})", "M.is_zero()", "M.is_full_module()",
              "M == N", "M != N", "M == M.submodule(*M.gens)", "M.is_submodule(N)", "M.is_submodule(F)", "F.is_submodule(M)",
              "M.union(N)", "M.intersect(N)", "M.intersect(N, relations=True)", "M.module_quotient(N)",
              "M.module_quotient(F.submodule(N.gens[0]), relations=True)", "M.module_quotient(N, relations=True)",
              "M.syzygy_module()", "M.syzygy_module(order='ilex', TOP=False)", "M.in_terms_of_generators(a)",
              "M.in_terms_of_generators(M.gens[0])", f"M.in_terms_of_generators({v})", f"M.reduce_element(F.convert({w}))",
              f"M.reduce_element({w})", "M.reduce_element(a)", "M.submodule(a)", f"M.submodule({v})", "M._groebner_vec()",
              "M._groebner_vec(extended=True)", "M.gens", "M.container", "M.rank", f"M*({p})", f"({p})*M", f"M*R.ideal({p}, {q})",
              f"M + {v}", f"{v} + M", "M + a", "M.identity_hom()", "M.inclusion_hom()", "F/M", "F.quotient_module(M)",
              "M/N", "M/[a]", "M.quotient_module(M.submodule(a))", "M.subset([a, a])", "M.union(F)", "M.intersect(1)", "0 in M")])


def quotients(o):
    gens = ["x", "y"][:R.choice([1, 2, 2])]
    n = R.randint(1, 2)
    v, w = vector(gens, n), vector(gens, n)
    p, q = poly(gens), poly(gens)
    o.program([
        ring("R", gens), f"F = R.free_module({n})", *modules_of(gens, n, "MN"), "Q = F/M", f"a = Q.convert({v})",
        f"b = Q.convert({w})", f"S1 = Q.submodule(a, {w})", "T1 = Q.submodule(b)",
        *some(14, "a + b", "a - b", "-a", f"a*({p})", f"({p})*a", f"a/2", "a == b", f"a == {v}", "a == a + M.gens[0]", "a == 0",
              "a.data", "a.module", "a[0]", "Q.is_zero()", "Q.base", "Q.killed_module", "Q.is_submodule(S1)", "Q.is_submodule(Q)",
              "Q == F/N", "Q == F/M", "a in S1", "a in T1", "b in S1", f"{v} in T1", "S1 == T1", "S1.is_submodule(T1)",
              "S1.is_submodule(Q)", "S1.is_zero()", "S1.is_full_module()", "S1.syzygy_module()", "S1.in_terms_of_generators(a)",
              f"S1.in_terms_of_generators(a*({p}) + b*({q}))", "S1.union(T1)", "S1.intersect(T1)", "S1.gens", "S1.base",
              f"S1*({p})", "S1.submodule(b)", "Q.identity_hom()", "Q.quotient_hom()", "S1.quotient_hom()", "S1.identity_hom()",
              "S1.inclusion_hom()", "(F/N).convert(a)", "F.convert(a)", "M.convert(a)", "Q.convert(b)", "Q.submodule()", "Q/M",
              "Q.contains(M.gens[0])", "S1 + a", "S1.reduce_element(a)", "Q*x", "N/(M.intersect(N))",
              "(N/(M.intersect(N))).gens", "Q.convert(0)", "S1.quotient_module(T1)")])


def ideals(o):
    gens = ["x", "y", "z"][:R.choice([1, 2, 2, 3])]
    i = ", ".join(poly(gens) for _ in range(R.randint(1, 3)))
    j = ", ".join(poly(gens) for _ in range(R.randint(1, 2)))
    p, q, c = poly(gens), poly(gens), scalar(gens)
    o.program([
        ring("R", gens), f"I = R.ideal({i})", f"J = R.ideal({j})",
        *some(16, "I + J", "I*J", "I == J", "I != J", "I**2", "I**3", "I**1", "I**0", "I**-1", f"I*({p})", f"({p})*I", f"I + ({c})",
              f"({c}) + I", "I.union(J)", "I.product(J)", "I.intersect(J)", "I.quotient(J)",
              f"I.quotient(R.ideal({q}), relations=True)", f"I.contains({p})", f"I.contains({c})", f"I.subset([{p}, {q}])",
              "I.subset(J)", "I.subset(I*J)", "I.is_zero()", "I.is_whole_ring()", "list(I.gens)", "I.ring", "I._module",
              f"I.reduce_element(R.convert({p}))", f"I.reduce_element({p})", "I.in_terms_of_generators(1)",
              f"I.in_terms_of_generators(R.convert({i.split(', ')[0]})*R.convert({p}))", "I.is_prime()", "I.radical()",
              "I.saturate(J)", "I.union(1)", "I == 1", "I - J", "I/J", "bool(I)", "R.ideal()", "R.ideal().is_zero()", "R.ideal(1)",
              "R.ideal(J)", f"R.ideal({c})", "R/I", "R/J == R/I", "R.quotient_ring(I)", f"R/[{p}]", f"(R/[{p}]).convert({q})",
              "R/1", "I*'a'", "-I")])


def quotient_rings(o):
    gens = ["x", "y"][:R.choice([1, 1, 2])]
    i = ", ".join(poly(gens, 2, 3) for _ in range(R.randint(1, 2)))
    p, q, c = poly(gens), poly(gens), scalar(gens)
    n = R.randint(1, 2)
    v, w = vector(gens, n), vector(gens, n)
    o.program([
        ring("R", gens), f"I = R.ideal({i})", "Q = R/I", f"a = Q.convert({p})", f"b = Q.convert({q})", f"F = Q.free_module({n})",
        f"M = F.submodule({v}, {w})", f"N = F.submodule({w})",
        *some(18, "a + b", "a - b", "a*b", "-a", "a/b", "b/a", f"a + ({c})", f"({c}) + a", f"a - ({c})", f"({c}) - a", f"a*({c})",
              f"({c})*a", f"a/({c})", f"({c})/a", "a**2", "a**-1", "a**0", "a == b", f"a == {p}", "a == Q(R.convert(%s))" % p,
              "bool(a)", "a.data", "a.ring", "Q.revert(a)", "Q.is_unit(a)", "Q.is_zero(a)", "Q.one", "Q.zero", "Q.ring",
              "Q.base_ideal", "Q.to_sympy(a)", f"Q.from_sympy({q})", f"Q.convert({c})", "Q.convert(R.convert(x), R)", "Q.convert(a, Q)",
              "Q.convert(QQ(1, 2), QQ)", "Q.convert(3, ZZ)", f"({c}) in Q", "Q == R/I", f"Q == R/[{q}]", "Q.convert(a.data)",
              "Q.convert([1])", "R.convert(a)", "R.convert(a, Q)", "Q.poly_ring(t)", "Q.frac_field(t)", "Q.ideal(a)", "Q.ideal(a, b)*2",
              f"F.convert({v})", f"F.convert({v}) + {w}", "F.basis()", "F.rank", "F.quot", f"F.lift(F.convert({v}))", "F/M", "F == F",
              f"F.unlift(F.lift(F.convert({v})))", "M == N", "M.contains(N.gens[0])", "N.is_submodule(M)", "M.is_submodule(N)",
              "M.syzygy_module()", "N.syzygy_module()", "M.in_terms_of_generators(N.gens[0])", f"N.in_terms_of_generators({v})",
              "M.union(N)", "M.intersect(N)", "M.module_quotient(N)", "M.is_full_module()", "M.is_zero()", f"M*({p})",
              "F.multiply_ideal(Q.ideal(a))", "(F/N).submodule(M.gens[0])", "F.identity_hom()", "homomorphism(F, F, F.basis())",
              "homomorphism(F, F/N, F.basis()).kernel()", "M.quot", "M.reduce_element(M.gens[0])", "hash(a)")])


def homs(o):
    gens = ["x", "y"][:R.choice([1, 2, 2])]
    n, m = R.randint(1, 2), R.randint(1, 2)
    if R.random() < 0.5:
        m = n
    p, q = poly(gens), poly(gens)
    rows = [", ".join(vector(gens, m) for _ in range(n)) for _ in range(2)]
    v, w = vector(gens, n), vector(gens, m)
    head = [ring("R", gens)]
    if R.random() < 0.15:
        head += [f"B = {head[0][4:]}", f"R = B/[{poly(gens, 2, 3)}]"]
    o.program([
        *head, f"F = R.free_module({n})", f"G = R.free_module({m})", f"f = homomorphism(F, G, [{rows[0]}])",
        f"g = homomorphism(F, G, [{rows[1]}])", f"M = F.submodule({v}, {vector(gens, n)})", f"N = G.submodule({w})",
        *some(17, "f + g", "f - g", f"f*({p})", f"({p})*f", "f/2", f"f/({q})", "f*g", "g*f", "f == g", "f == f", "f == 1", "f + 1",
              "f.kernel()", "f.image()", "f.is_zero()", "(f - f).is_zero()", "f.is_injective()", "f.is_surjective()",
              "f.is_isomorphism()", f"f({v})", "f(M.gens[0])", "f(0)", "f([1])", "f.matrix", "f.domain", "f.codomain", "f.ring",
              "f.restrict_domain(M)", "f.restrict_domain(M).kernel()", "f.restrict_domain(M).image()", "f.restrict_domain(M)(M.gens[0])",
              "f.restrict_codomain(f.image())", "f.restrict_codomain(N)", "f.quotient_codomain(N)", "f.quotient_codomain(N).kernel()",
              "f.quotient_codomain(N).is_surjective()", "f.quotient_domain(f.kernel())", "f.quotient_domain(f.kernel()).is_injective()",
              "f.quotient_domain(M)", "homomorphism(F/M, G, [%s])" % rows[0], "homomorphism(M, G, [%s])" % rows[0],
              "homomorphism(F, G/N, [%s])" % rows[0], "homomorphism(F, N, [%s])" % rows[0], "homomorphism(F, G, [%s])" % rows[0][:-1],
              "homomorphism(F, G, [])", "homomorphism((F/M).submodule(%s), G/N, [%s])" % (v, rows[0]),
              "homomorphism(F, QQ.old_poly_ring(x, t).free_module(1), [[1]]*%d)" % n, "-f", "f**2",
              "f.restrict_domain(M)*f", "f*f.restrict_domain(M)", "F.identity_hom()", "f*F.identity_hom()", "G.identity_hom()*f",
              "f.restrict_domain(M) == g.restrict_domain(M)", "f._sympy_matrix()", "f.restrict_domain(G)", "f.kernel() == M")])


FRACTIONS = ["x", "1/x", "1/(1 + x)", "(x + 1)/(x - 1)", "x**2/(2*x + 4)", "3", "0", "S(1)/2", "x*y/(x + y)", "1/y", "(x - y)**2/(x + 2)"]


def fraction(gens):
    e = R.choice(FRACTIONS)
    return e if "y" not in e or "y" in gens else "x/(x + 2)"


def old_rings(o):
    gens = ["x", "y"][:R.randint(1, 2)]
    more = R.choice([["x"], ["x", "y"], ["y", "x"], ["x", "y", "z"], gens])
    make = {
        "R": R.choice([ring("R", gens, True), ring("R", gens, False), f"R = QQ.old_frac_field({', '.join(gens)})"]),
        "P": R.choice([ring("P", more, True, "QQ"), ring("P", more, False, R.choice(["QQ", "ZZ"])),
                       f"P = {R.choice(['QQ', 'ZZ'])}.old_frac_field({', '.join(more)})"]),
    }
    p, q = R.choice([poly(gens), fraction(gens)]), R.choice([poly(gens), fraction(gens)])
    c = scalar(gens)
    new = R.choice(["QQ[x]", "ZZ[x, y]", "QQ.frac_field(x)", "ZZ", "QQ", "RR", "EX", "GF(5)", "QQ[y]", "QQ_I" if False else "ZZ_I"])
    o.program([
        *make.values(), f"K = {new}", f"a = R.convert({p})", f"b = R.convert({q})", "u = R.one", "d = P.convert(x)",
        *some(20, "a + b", "a - b", "a*b", "a/b", "b/a", "a**2", "a**-1", "-a", "a == b", "a != b", "a < b", "a >= b", "a % b", "a // b",
              f"a + ({c})", f"({c}) + a", f"a - ({c})", f"({c}) - a", f"a*({c})", f"({c})*a", f"a/({c})", f"({c})/a", f"a == ({c})",
              "a + d", "d - a", "a*d", "d/a", "bool(a)", "R.convert(d, P)", "P.convert(a, R)", "P.convert(b, R)", "P.convert(a)",
              "R.convert(d)", "K.convert(a, R)", "R.convert(K.one, K)", "K.convert(u, R)", "R.convert(K.convert(x), K)", "R.to_sympy(a)",
              f"R.from_sympy({q})", f"R.convert({c})", f"({c}) in R", "R.revert(a)", "R.is_unit(a)", "R.is_unit(u)", "R.exquo(a, b)",
              "R.exquo(a*b, b)", "R.is_zero(a)", "R.is_one(u)", "R.get_field()", "R.get_ring()", "R == P", "R.set_domain(ZZ)",
              "R.get_exact()", "R.characteristic()", "R.gcd(a, b)", "R.div(a, b)", "R.numer(a)", "R.denom(a)", "R.is_negative(a)",
              "R.gens", "R.dom", "R.zero", "R.is_Exact", "R.poly_ring(t)", "R.free_module(2)", "R.ideal(x)", "str(R)", "repr(P)",
              "R._vector_to_sdm([a, b], ilex)", "R._sdm_to_vector([((0,) + (1,)*%d, QQ(1)), ((1,) + (0,)*%d, QQ(2))], 2)"
              % (len(gens), len(gens)), "R([QQ(1), QQ(0)])" if len(gens) == 1 else "R([[QQ(1)], []])", "R(1)", "R(a)",
              "R.of_type(a)", "R.of_type(d)", "R.get_field().convert(a, R)", "R.unify(P)")])


def dense(lev, dom, zero=0.2):
    if not lev:
        n = R.randint(0, 3)
        v = [R.randint(-4, 4) for _ in range(n)]
        while v and not v[0]:
            v.pop(0)
        if dom == "QQ":
            return "[" + ", ".join(f"QQ({c}, {R.randint(1, 3)})" for c in v) + "]"
        return "[" + ", ".join(f"{dom}({c})" for c in v) + "]"
    v = [dense(lev - 1, dom) for _ in range(R.randint(1, 3))]
    while len(v) > 1 and v[0].strip("[]") == "":
        v.pop(0)
    return "[" + ", ".join(v) + "]"


def polyclasses(o):
    lev = R.randint(0, 1)
    k, m = R.choice(["ZZ", "QQ", "ZZ", "QQ", "GF(5)"]), R.choice(["ZZ", "QQ"])
    c = R.choice(["2", "0", "S(1)/2", "QQ(1, 2)", "x", "1.5", "'a'", "[1]", "None", "3"])
    lists = [dense(lev, k) for _ in range(4)]
    o.program([
        f"p = DMP({lists[0]}, {k}, {lev})", f"q = DMP({dense(lev, m)}, {m}, {lev})", f"a = DMF(({lists[0]}, {lists[1]}), {k}, {lev})",
        f"b = DMF({dense(lev, m)}, {m}, {lev})", f"d = DMF(({lists[2]}, {lists[3]}), {k}, {R.choice([lev, 'None'])})",
        *some(22, *[f"{s} {op} {t}" for s, t in [("p", "q"), ("q", "p"), ("a", "b"), ("a", "d"), ("a", "p"), ("q", "a"), ("p", c), (c, "p"),
                                                 ("a", c), (c, "a")]
                    for op in R.sample(["+", "-", "*", "/", "//", "%", "==", "<", ">=", "!="], 4)],
              "p**2", "a**2", "a**-1", "p**-1", "p**x", "a**x", "divmod(p, q)", "divmod(p, 2)", "-p", "-a", "a.invert()", "a.cancel()",
              "a.numer()", "a.denom()", "a.num", "a.den", "a.neg()", "a.add(d)", "a.quo(d)", "a.is_zero", "a.is_one", "a.pow(2)",
              "bool(a)", f"DMP.from_dict({{{(1, 1)[:lev + 1]}: 1}}, {lev}, {m})", f"DMP.from_list({lists[2]}, {lev}, QQ)",
              f"DMP.from_sympy_list({'[S(0), S(2), S(1)/2]' if not lev else '[[S(1)], [S(0)]]'}, {lev}, {m})", "p.sturm()", "q.sturm()",
              "p.pow(x)", "p.nth(x)", "p.diff(x)", "p.integrate(1, x)", "p.eval(1, x)", "p.degree(x)", "a.half_per(1)" if False else "a.lev")])


MODULI = ["x**2 - 2", "x**2 + 1", "x**3 + x + 1", "x**3 - 2", "x**2", "x**2 - 1", "2*x**2 - 1", "x**4 + 1", "x**2 + x + 1", "x - 3"]


def extensions(o):
    m, dom = R.choice(MODULI), R.choice(["QQ", "QQ", "ZZ", "GF(5)", "GF(3)"])
    if R.random() < 0.15:
        m, dom = "x**2 - t", R.choice(["QQ[t]", "QQ.frac_field(t)", "ZZ[t]"])
    p, q = poly(["x"], 3, 4), poly(["x"], 3, 4)
    c = R.choice(["2", "0", "S(1)/2", "QQ(1, 2)", "x", "1.5", "'a'", "[1]", "t", "1/x", "x**2", "QQ[x].one", "sqrt(2)"])
    o.program([
        f"K = FiniteExtension(Poly({m}, x, domain={dom}))", f"L = FiniteExtension(Poly({R.choice(MODULI)}, x, domain=QQ))",
        f"a = K.convert({p})", f"b = K.convert({q})", f"d = L.convert({q})",
        *some(20, "a + b", "a - b", "a*b", "a/b", "b/a", "a//b", "a % b", "a**2", "a**-1", "a**-3", "a**0", "a**x", "-a", "+a", "a == b",
              "a != b", "a == a.as_expr()", "a < b", f"a + ({c})", f"({c}) + a", f"a - ({c})", f"({c}) - a", f"a*({c})", f"({c})*a",
              f"a/({c})", f"({c})/a", f"({c}) % a", f"a % ({c})", f"a == ({c})", "a + d", "a == d", "K == L", "bool(a)", "a.rep", "a.ext",
              "a.is_ground", "a.to_ground()", "a.inverse()", "a.parent()", "a.as_expr()", "str(a)", "str(K)", "K.rank", "K.basis",
              "K.generator", "K.zero", "K.one", "K.symbol", "K.modulus", "K.mod", "K.ring", "K.domain", "K.is_Field", "K.set_domain(QQ)",
              "K.set_domain(GF(7))", "K.set_domain(QQ[t])", "K.drop(x)", "K.drop(t)", "K.quo(a, b)", "K.exquo(a, b)", "K.is_unit(a)",
              "K.is_negative(a)", "K.to_sympy(a)", f"K.from_sympy({q})", f"K.convert({c})", "K.convert(d, L)", "K.convert(d)",
              "K.unify(QQ)", "K.unify(L)", "QQ.unify(K)", "K.unify(QQ[y])", "K.convert(QQ(1, 2), QQ)", "QQ.convert(a, K)",
              "QQ[x].convert(a, K)", "K.poly_ring(t)" if False else "K.characteristic()", f"({c}) in K", "K.is_Exact", "K.convert(L.one, L)"), *some(2, "srepr(K)", "srepr([a])", "srepr(a.rep)", "latex(K)", "srepr(b)", "latex(a)")])


def eigen(o):
    n = R.randint(1, 3)
    k = R.choice(["QQ", "QQ", "QQ", "GF(5)", "ZZ"])
    num = (lambda: str(R.randint(-3, 3))) if R.random() < 0.2 else (lambda: f"{k}({R.randint(-3, 3)})")
    rows = [[num() if R.random() < 0.7 else f"{k}(0)" for _ in range(n)] for _ in range(n)]
    rows = "[" + ", ".join("[" + ", ".join(r) + "]" for r in rows) + "]"
    o.program([
        f"A = DomainMatrix({rows}, ({n}, {n}), {k})", "E = dom_eigenvects(A, t)", "dom_eigenvects_to_sympy(E[0], E[1], Matrix)",
        "dom_eigenvects_to_sympy(E[0], E[1], Matrix, multiple=True, cubics=False)", "E[1][0][3].rep", "E[1][0][3].to_Matrix()"])


def conversions(o):
    r = R.choice(["QQ.old_poly_ring(x)/[x**2 + 1]", "QQ.old_poly_ring(x)", "QQ.old_poly_ring(x, order='ilex')",
                  "ZZ.old_poly_ring(x)", "QQ.old_frac_field(x)", "GF(5).old_poly_ring(x)", "QQ.old_poly_ring(x, y)",
                  "QQ.old_poly_ring(x, order='ilex')/[x**2 + x]", "FiniteExtension(Poly(x**2 + 1))",
                  "FiniteExtension(Poly(x**2 - 2, x, domain=QQ))", "QQ.old_poly_ring(y)", "ZZ.old_poly_ring(x)/[2*x]"])
    lines = [f"R = {r}", "c = R.convert(4 + 3*x)", "str(c)", "repr(c)"]
    for i, k in enumerate(some(6, "ZZ", "QQ", "GF(5)", "GF(3)", "RR", "ZZ_I", "QQ_I", "EX", "EXRAW", "QQ[x]", "ZZ[x]",
                               "ZZ[y]", "QQ[x, y]", "QQ.frac_field(x)", "ZZ.frac_field(y)", "QQ.algebraic_field(sqrt(2))",
                               "FiniteExtension(Poly(x**2 + 1))", "FiniteExtension(Poly(x**2 - 2, x, domain=QQ))",
                               "QQ.old_poly_ring(x)", "ZZ.old_poly_ring(x)", "QQ.old_poly_ring(x, y)",
                               "QQ.old_poly_ring(x)/[x**2 + 1]", "QQ.old_poly_ring(x, order='ilex')",
                               "QQ.old_frac_field(x)", "ZZ.old_frac_field(x, y)")):
        e = R.choice(["2", "3", "x", "x**2 + 3", "y", "0"])
        lines += [f"K{i} = {k}", f"a{i} = K{i}.convert({e})", f"b{i} = K{i}.one", f"R.convert(a{i}, K{i})",
                  f"R.convert(a{i})", f"R.convert_from(b{i}, K{i})", f"R.convert(b{i})", f"K{i}.convert(R.one, R)",
                  f"K{i} == R"]
    o.program(lines)


AREAS = [(free, 8), (submodules, 26), (quotients, 18), (ideals, 22), (quotient_rings, 24), (homs, 24), (old_rings, 40),
         (polyclasses, 24), (extensions, 30), (eigen, 12),
         (conversions, 14)]


def main(out=HERE / "diff" / "core_agca.json", doc=__doc__):
    p = argparse.ArgumentParser(description=doc.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(out))
    p.add_argument("--only")
    args = p.parse_args()
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGALRM, late)
    codec._global_names()
    o = Out(40000)
    for area, times in AREAS:
        if args.only and area.__name__ not in args.only.split(","):
            continue
        for i in range(times*args.times):
            R.seed(f"{area.__name__} {args.seed} {i}")
            area(o)
    for why, line in o.left_out.items():
        print("left out", why, "|", line, file=sys.stderr)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(args.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {args.out} ({len(body)} programs, {sum(len(v['r']) for v in o.vectors)} statements)")


if __name__ == "__main__":
    main()
