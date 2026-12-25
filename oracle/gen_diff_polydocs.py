"""Differential vectors for sympy.polys as its docstrings use it: elements,
domains and matrices in all four printers, the helpers with a name of their
own, and calls with arguments that do not fit.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_polydocs.py

Writes oracle/diff/core_polydocs.json, replayed by
crates/rsympy-core/tests/diff_polydocs.rs. A vector is the code of one line
as `oracle/example_lines.py` writes it (the lines before the last one say
what its names are), and SymPy's srepr, str, latex and pretty of the answer.
"""

import collections
import random

import sympy
import example_lines
import fuzz
from exprenc import vector, write

LINES = """
from sympy.abc import a, b, t, x, y
from sympy.polys.domains import EXRAW
from sympy.polys.matrices import DM, DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.matrices.dfm import DFM
from sympy.polys.matrices.sdm import SDM
from sympy.polys.matrices.dense import ddm_idet, ddm_iinv, ddm_imatmul
from sympy.polys.matrices.domainmatrix import _collect_factors
from sympy.polys.matrices.linsolve import _lin_eq2dict, _linear_eq_to_dict
from sympy.polys.galoistools import gf_edf_zassenhaus
from sympy.polys.modulargcd import _LC, _deg, _primitive
from sympy.polys.monomials import monomial_deg
from sympy.polys.numberfields.basis import round_two
from sympy.polys.numberfields.minpoly import _minimal_polynomial_sq, _minpoly_pow
from sympy.polys.polyclasses import DMP
from sympy.polys.polyroots import _integer_basis, _inv_totient_estimate, _roots_quartic_euler
from sympy.polys.polytools import _torational_factor_list
from sympy.polys.puiseux import puiseux_ring
from sympy.polys.ring_series import rs_cot, rs_exp, rs_puiseux, rs_series_inversion
from sympy.polys.rings import vring
from sympy.polys.solvers import solve_lin_sys, sympy_eqs_to_ring
from sympy.polys.densearith import dmp_sub
from sympy.polys.densebasic import dmp_inject, dmp_validate
from sympy.polys.densetools import dmp_alg_inject, dmp_eval_tail, dup_sign_variations
from sympy.polys.euclidtools import dmp_primitive_prs
from sympy.polys.factortools import dmp_qq_i_factor, dup_zz_irreducible_p
from sympy.polys.sqfreetools import dmp_gff_list
QQ(1, 2)
QQ(3)
ZZ(3)
GF(5)(3)
GF(5, symmetric=False)(3)
QQ_I(1, 2)
ZZ_I(1, -2)
RR(1.5)
CC(1.5, 2)
CC(0, 2)
EX(x/2)
EXRAW(x/2)
QQ.algebraic_field(sqrt(2))([1, 2])
[QQ(1, 2), ZZ(2), GF(7)(5)]
{QQ(1, 2): RR(0.5)}
ZZ_I
QQ_I.get_ring()
GF(5)
RR
CC
EX
ZZ[x, y]
QQ.frac_field(x)
QQ.algebraic_field(sqrt(2))
ZZ.dtype
R, u, v = ring('u, v', QQ)
u**2/3 - 2*u*v + 1
Kf, p, q = field('p, q', ZZ)
(p + 1)/(q - p)
DDM([[1, 2], [3, 4]], (2, 2), QQ).to_dfm()
DFM([[1, 2], [3, 4]], (2, 2), ZZ)
DomainMatrix([[1, 2], [3, 4], [5, 6]], (3, 2), QQ).qr()
ddm_idet([[QQ(1), QQ(2)], [QQ(3), QQ(4)]], QQ)
ddm_idet([[1, 2], [3, 4]], QQ)
ddm_imatmul([[QQ(1)]], [[QQ(1)]], [[None]])
DDM.from_dod({0: {0: 1}, 2: {0: 2}}, (2, 2), QQ)
DDM.from_dok({(0, 0): 1, (0, 3): 2}, (2, 2), QQ)
SDM.from_dok({(0, 0): QQ(1), (0, 1): QQ(2)}, (2, 2), QQ)
DomainMatrix([[1, 2], [3, 4]], (2, 2), ZZ).__eq__(DomainMatrix([[1, 2], [3, 4]], (2, 2), ZZ))
_collect_factors([([1, 2], 2), ([1, 4], 3), ([1, 2], 5)])
_collect_factors([([1, 2, 3], 2), ([1, 4], 3), ([1, -2], 3)])
_lin_eq2dict(x + 2*y + 3, {x, y})
_lin_eq2dict(x*y + 3, {x, y})
_linear_eq_to_dict([2*x + 3, Eq(x, 5)], {x})
Z, r, s = ring('r, s', ZZ)
_LC(r**2*s**2 + r**2*s - 1)
_deg(r**2*s**2 + r**2*s - 1)
_deg(Z(3))
_primitive(r**2*s**2 + r**2*s - s**2 - s, 3)
monomial_deg((1, 2))
(r + s**2).imul_num(3)
r.imul_num(3)
r.imul_num(3) is r
r.imul_num(0)
(r + s).imul_num(0)
(r**4 + 2*s)._iadd_monom(((1, 2), 5))
(r**4 + 2*s)._iadd_monom(((0, 1), -2))
(r**4 + 2*s)._iadd_poly_monom(r + s, ((1, 2), 3))
r - Z
2*Z
vring('m,n', ZZ, lex)
Z.dmp_rr_lcm(r**2 + 2*r*s + s**2, r**2 + r*s)
Z.dmp_inner_subresultants(3*r**2*s - s**3 - 4, r**2 + r*s**3 - 9)
R.dmp_ff_lcm(QQ(1, 4)*u**2 + u*v + v**2, QQ(1, 2)*u**2 + u*v)
S1, w = ring('w', ZZ)
S1.dup_rr_lcm(w**2 - 1, w**2 - 3*w + 2)
S1.dup_rr_lcm(-2*w, 4*w)
S2, z = ring('z', QQ)
S2.dup_ff_lcm(QQ(1, 2)*z**2 + QQ(7, 4)*z + QQ(3, 2), QQ(1, 2)*z**2 + z)
S2.dup_mul(w, z)
sympy_eqs_to_ring([x - y, x + a*y], [x, y])
sympy_eqs_to_ring([x - y, x + sqrt(2)*y], [x, y])
solve_lin_sys(*sympy_eqs_to_ring([x - y, x + y - 2], [x, y]))
solve_lin_sys(*sympy_eqs_to_ring([x - y, x + a*y - 1], [x, y]))
Poly(x**2 + 1).per(DMP([ZZ(1), ZZ(1)], ZZ), gens=[y])
Poly(x**2 + 1).per(DMP([ZZ(1), ZZ(1)], ZZ), gens=[x, y])
DMP([[[ZZ(2)], [ZZ(1), ZZ(0)]], [[]]], ZZ).permute([1, 0, 2])
DMP([[[ZZ(2)], [ZZ(1), ZZ(0)]], [[]]], ZZ).permute([1, 2, 0])
dmp_permute(ZZ.map([[[2], [1, 0]], []]), [1, 0, 3], 2, ZZ)
dmp_permute(ZZ.map([[[2], [1, 0]], []]), [1, 0, -1], 2, ZZ)
dmp_to_tuple(ZZ.map([[1], [1, 2]]), 1)
dup_to_tuple(ZZ.map([1, 2]))
dmp_nth(ZZ.map([1, 2]), 5, 0, ZZ)
A2 = QQ.algebraic_field(sqrt(2))
dmp_alg_inject([A2.from_sympy(sqrt(2)), A2.zero, A2.one], 0, A2)
_integer_basis(Poly(x**5 + 512*x + 1024, x, domain='ZZ'))
_integer_basis(Poly(x**5 + 3*x + 7, x, domain='ZZ'))
_inv_totient_estimate(192)
_inv_totient_estimate(400)
_roots_quartic_euler(-S(64)/5, -S(512)/125, -S(1024)/3125, S(0))
_minpoly_pow(sqrt(1 + sqrt(2)), 2, x, QQ)
_minpoly_pow(sqrt(2), -1, x, QQ)
_minpoly_pow(y, Rational(1, 3), x, QQ.frac_field(y))
_minimal_polynomial_sq(1 + sqrt(2) + sqrt(3), 3, x)
_minimal_polynomial_sq(1 + sqrt(2), 1, x)
_minimal_polynomial_sq(1 + 2**Rational(1, 3), 1, x)
S3, X3 = puiseux_ring('X', QQ)
rs_puiseux(rs_exp, X3**QQ(2, 5) + X3**QQ(2, 3) + X3, X3, 1)
X3.ground_new(2)
X3.from_poly(z)
rs_cot(z, z, 6)
rs_series_inversion(z + z**2, z, 4)
B = QQ.alg_field_from_poly(Poly(t**3 + t**2 - 2*t + 8))
Zk = B.maximal_order()
Zk.parent(2)
Zk.parent(2) - 3*Zk.parent(0)
((Zk.parent(2) - 3*Zk.parent(0))*Zk).reduce_element(Zk.parent(2))
round_two(B)
galois_group(x**4 + 1, by_name=True)
galois_group(x**4 + 1, by_name=True)[0].get_perm_group()
dmp_slice(ZZ.map([[1, 2], [3], [4, 5]]), 1, 2, 1, ZZ)
dmp_slice(ZZ.map([1, 2, 3]), 0, 2, 0, ZZ)
dmp_nth(ZZ.map([1, 2, 3]), 0, 0, ZZ)
dmp_sub([[ZZ(1)]], [[ZZ(2)]], 0, ZZ)
dmp_validate([[ZZ(1)]], 1, ZZ)
dmp_inject([[ZZ(1)]], 1, ZZ)
dmp_primitive_prs([[ZZ(1)]], [[ZZ(2)]], 1, ZZ)
dmp_gff_list([[ZZ(1)]], 1, ZZ)
dmp_qq_i_factor([[ZZ(1)], [ZZ(1)]], 1, ZZ)
dup_zz_irreducible_p([], ZZ)
dup_sign_variations([], GF(5))
dup_sign_variations([ZZ(1), ZZ(-2), ZZ(0), ZZ(3)], ZZ)
dmp_eval_tail([], [ZZ(2)], 0, ZZ)
gf_edf_zassenhaus([1, 1, 1, 1], 0, 5, ZZ)
gf_edf_zassenhaus([1, 1, 1, 1], 1, 5, ZZ)
Poly(x + 2, x).revert(0)
Poly(x + 1, x).revert(0)
_torational_factor_list(expand(((x**2)*(x - 2)).subs({x: x - sqrt(2)})), x)
_torational_factor_list(expand((x**2 - 1).subs({x: 1 + x*(1 + sqrt(2))})), x)
"""

ONE = ("ground_LC", "degree", "degree_list", "degree_in", "zero_p", "one_p",
       "negative_p", "copy", "to_tuple", "to_dict", "deflate", "list_terms",
       "nth", "slice", "strip")
MORE = {"nth": ["1"], "degree_in": ["1"], "slice": ["0", "1"]}
NO_DOMAIN = ("degree", "degree_list", "degree_in", "zero_p", "copy",
             "to_tuple", "strip")


def nested(r, depth):
    """The text of a random dense polynomial of the level `depth`."""
    n = r.randint(1, 3)
    if depth == 0:
        return f"[{', '.join([str(r.randint(1, 4)) for _ in range(n)])}]"
    return f"[{', '.join(nested(r, depth - 1) for _ in range(n))}]"


def levels(r):
    """Dense functions with polynomials of the right level."""
    for _ in range(90):
        name = r.choice(ONE)
        u = r.randint(0, 2)
        j = ["0"] if name == "degree_in" and u == 0 else MORE.get(name, [])
        domain = [] if name in NO_DOMAIN else ["ZZ"]
        yield f"dmp_{name}({', '.join([nested(r, u), *j, str(u), *domain])})"


def matrices(r):
    """Matrices over QQ with ints and with elements of QQ."""
    for _ in range(60):
        n = r.randint(1, 3)

        def one():
            i = r.randint(-3, 4)
            return str(i) if r.random() < 0.7 else f"QQ({i}, {r.randint(1, 3)})"

        def matrix():
            rows = [f"[{', '.join(one() for _ in range(n))}]" for _ in range(n)]
            return f"DomainMatrix([{', '.join(rows)}], ({n}, {n}), QQ)"

        m = matrix()
        m = r.choice([m, m, f"{m}.to_sparse()", f"{m}.to_dense().rep",
                      f"{m}.to_sparse().rep"])
        raw = m.endswith("rep")
        yield m + "." + r.choice([
            "det()", "charpoly()", "transpose()", "to_list()", "to_list_flat()",
            "to_dod()", "to_dok()", "to_flat_nz()", "to_sdm()", "to_ddm()",
            "neg()", "nnz()", "copy()", "convert_to(QQ)",
            f"matmul({m})", f"add({m})", f"sub({m})",
        ] + ([] if raw else ["to_field()", "extract([0], [0])"]))


def main():
    names = {}
    exec("from sympy import *", names)
    known = {n for n in names if not n.startswith("__")} | set(dir(__builtins__))
    r = random.Random(1)
    head = LINES.strip().split("\n")
    dense = {*(f"dmp_{n}" for n in ONE), "dmp_permute", "dup_to_tuple"}
    head.insert(0, f"from sympy.polys.densebasic import {', '.join(sorted(dense))}")
    source = head + list(levels(r)) + list(matrices(r))
    line = collections.namedtuple("Line", "source")
    vectors = []
    for code in dict.fromkeys(example_lines.lines([line(s) for s in source], known)):
        *imports, last = code.split("\n")
        given = dict(map(fuzz.imported, imports))

        def ask(_, last=last, given=given):
            o = sympy.sympify(last, locals=given or None)

            def text(f):
                try:
                    return f(o)
                except Exception as x:
                    return f"!{type(x).__name__}"

            return (text(lambda o: sympy.srepr(o, order="none")), text(sympy.sstr),
                    text(sympy.latex), text(lambda o: sympy.pretty(o, use_unicode=True)))

        vectors.append(vector("code", [code], ask))
    write("polydocs", vectors, "sympy.polys as its docstrings use it")


if __name__ == "__main__":
    main()
