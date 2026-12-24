"""Vectors for AlgebraicNumber, sympy.polys.numberfields.subfield, algebraic
fields with aliases, Galois groups, endomorphisms of modules and
sympy.polys.polymatrix: small programs, as in gen_diff_agca.py.

By hand, for a throwaway comparison with other programs:
    ... gen_diff_algnum.py --seed 7 --times 10 --out /tmp/a.json
    RSYMPY_ALGNUM=/tmp/a.json cargo test -p rsympy-core --test diff_agca
"""

import pathlib

import gen_diff_agca as base
import sympy
from gen_diff_agca import R, some
from sympy.polys.numberfields import galoisgroups, modules, subfield
from sympy.polys.polymatrix import PolyMatrix

base.NAMES |= {n: getattr(sympy, n) for n in "I Symbol AlgebraicNumber minimal_polynomial galois_group".split()}
base.NAMES |= {n: getattr(subfield, n) for n in "field_isomorphism primitive_element to_number_field is_isomorphism_possible "
               "field_isomorphism_pslq field_isomorphism_factor".split()}
base.NAMES |= {n: getattr(modules, n) for n in "PowerBasis ModuleEndomorphism InnerEndomorphism EndomorphismRing".split()}
base.NAMES |= {"PolyMatrix": PolyMatrix, "tschirnhausen_transformation": galoisgroups.tschirnhausen_transformation}

ROOTS = ["sqrt(2)", "sqrt(3)", "I", "sqrt(5)", "-sqrt(2)", "sqrt(2) + 1", "sqrt(2)/2", "2*sqrt(3) - 5", "I*sqrt(2)", "sqrt(-7)",
         "1 + I", "S(3)/2", "S(0)", "S(1)", "sqrt(2) + sqrt(3)", "sqrt(2) - sqrt(3)", "2**(S(1)/3)", "1 + 2**(S(1)/3)",
         "sqrt(2)*I + 1", "sqrt(2) + I", "2**(S(1)/4)", "sqrt(6)", "sqrt(1 + sqrt(2))", "(1 + sqrt(5))/2", "sqrt(8)",
         "x", "pi"]
SMALL = ROOTS[:14]


def root(v=ROOTS[:-2]):
    return R.choice(v)


def coeffs(n=3):
    return "[" + ", ".join(R.choice(["1", "2", "-3", "0", "S(1)/2", "S(-2)/3", "5"]) for _ in range(R.randint(1, n))) + "]"


def numbers(o):
    r = root(ROOTS) if R.random() < 0.2 else root()
    c = f", {coeffs()}" if R.random() < 0.7 else ""
    o.program([
        f"a = AlgebraicNumber({r}{c})", f"b = AlgebraicNumber({root() if R.random() < 0.6 else r}, {coeffs()})",
        *some(26, "a.coeffs()", "a.native_coeffs()", "a.minpoly", "a.root", "a.rep", "a.args", "a.as_expr()", "a.as_expr(x)",
              "a.as_poly()", "a.as_poly(x)", "a.is_aliased", "a.alias", "a.is_primitive_element", "a.primitive_element()",
              "a.to_primitive_element()", "a.to_primitive_element(radicals=False)", "a.minpoly_of_element()",
              "a.to_root()", "a.to_root(radicals=False)", "a.to_algebraic_integer()", "a.field_element([1, 2])",
              "a.field_element((3,))", "str(a)", "srepr(a)", "latex(a)", "a == b", "a != b", "a + b", "a*b", "a**2", "a - 1",
              "a + sqrt(2)", "-a", "a.evalf()", "a.evalf(5)", "a.n(30)", "a.is_real", "a.is_number", "a.is_algebraic",
              "a.is_zero", "a.is_rational", "a.is_positive", "a.simplify()", "a.free_symbols", "a.subs(sqrt(2), 3)",
              "minimal_polynomial(a, x)", "minimal_polynomial(a, x, compose=False)", "minimal_polynomial(a + 1, x)",
              "minimal_polynomial(a*sqrt(5), x)", "AlgebraicNumber(a)", "AlgebraicNumber(a, [2, 1])", "sqrt(a)", "a < b", "a > 1",
              "a.func(*a.args)", "to_number_field(a, b)", "to_number_field(b)", "a.expand()", "a.diff(x)", "hash(a) == hash(b)",
              "a.has(sqrt(2))", "bool(a)", "Poly(a*x, x)", "Poly(a*x + b, x)", "QQ.algebraic_field(a)")])


def isomorphisms(o):
    v = SMALL if R.random() < 0.4 else ROOTS[:-2]
    a, b = root(v), root(v)
    if R.random() < 0.35:
        a = f"({b})*{R.choice(['2', 'S(1)/3', '-1'])} + {R.choice(['0', '1', '-S(1)/2'])}"
    o.program([
        f"a = AlgebraicNumber({a})", f"b = AlgebraicNumber({b})", "is_isomorphism_possible(a, b)", "field_isomorphism(a, b)",
        "field_isomorphism(a, b, fast=False)", f"field_isomorphism({a}, {b})", f"to_number_field({a}, {b})",
        f"to_number_field([{a}, {b}])", f"to_number_field([{a}, {b}], gen=x)", f"to_number_field([{a}, {b}]).coeffs()",
        f"primitive_element([{a}, {b}], x)", f"primitive_element([{a}, {b}], x, polys=True)",
        f"primitive_element([{a}, {b}], x, ex=True)", f"primitive_element([{a}], x, ex=True)",
        f"to_number_field({a}, {b}, alias='c').alias", f"to_number_field({a}, alias='c').coeffs()"])


def fields(o):
    r = root(SMALL)
    alias = R.choice(["", "", ", alias='alpha'", ", alias=t"])
    e = f"[{coeffs()[1:-1]}]"
    more = f", {root(SMALL)}" if R.random() < 0.25 else ""
    f = R.choice(["x**2 + 7", "x**3 - 2", "x**2 - 2", "x**4 + 1", "x**3 + x + 1", "x**2 + x + 1"])
    k = f"K = QQ.algebraic_field({r}{more}{alias})" if R.random() < 0.5 else \
        f"K = QQ.alg_field_from_poly(Poly({f}, x){alias}{R.choice(['', ', root_index=0', ', root_index=-1'])})" if R.random() < 0.7 \
        else f"K = QQ.cyclotomic_field({R.choice([3, 4, 5, 7, 8, 12])}{R.choice(['', ', ss=True', ', gen=x', ', root_index=0'])})"
    o.program([
        k, "str(K)", "K.ext.minpoly", "K.ext.coeffs()", "K.ext.alias", "K.ext.root", "K.mod", "K.ngens", "K.zero", "K.one", "K.unit",
        f"a = K({e})", "b = K.unit**2 + 1", "K.to_sympy(a)", "K.to_alg_num(a).coeffs()", "K.to_alg_num(a).as_expr()", "a*b", "a/b",
        "K.is_positive(a)", "K.numer(a)", "K.maximal_order()", "K.discriminant()", "K.integral_basis()", "K.integral_basis('sympy')",
        "[str(p) for p in K.primes_above(2)]", "[repr(p) for p in K.primes_above(3)]", "[str(p) for p in K.primes_above(5)]",
        "P = K.primes_above(7)", "[p.e for p in P]", "[p.f for p in P]", "K.convert(2)", f"K.from_sympy({root(SMALL)})",
        "K == QQ.algebraic_field(sqrt(2))", "K.unify(QQ.algebraic_field(sqrt(3)))", "K[x]", "K.poly_ring(x)", "Poly(x**2 - 2, x, domain=K)",
        "Poly(x**2 - 2, x, domain=K).factor_list()", "B = PowerBasis(K)", "B.element_from_alg_num(K.ext)", "B(range(1, B.n + 1)).to_alg_num().coeffs()",
        "B(range(1, B.n + 1)).as_expr()"])


def polynomial():
    n = R.choice([1, 2, 3, 3, 4, 4, 4, 5, 5, 6])
    if R.random() < 0.35:
        return R.choice(["x**4 + 1", "x**4 - 2", "x**5 - 2", "x**5 - x - 1", "x**4 + x**3 + x**2 + x + 1", "x**3 - 3*x + 1", "x**6 + x + 1",
                         "x**6 - 2", "x**6 + 3", "x**5 + 20*x + 16", "x**5 - 5*x + 12", "x**4 + 8*x + 12", "x**6 + x**3 + 1",
                         "x**5 + x**4 - 4*x**3 - 3*x**2 + 3*x + 1", "x**6 - 3*x**2 - 1", "2*x**3 + x + 1", "x**3/2 - x + 1", "x**2 - 1",
                         "x**7 + x + 1", "x**4 + 2*x**2 + 1"])
    c = [R.choice([1, 1, 1, 2, -1])] + [R.randint(-4, 4) for _ in range(n)]
    return " + ".join(f"({a})*x**{n - i}" for i, a in enumerate(c))


def galois(o):
    p = polynomial()
    o.program([
        f"f = Poly({p}, x)", "galois_group(f, by_name=True)", "g = f.galois_group()", "g[0].order()", "g[1]", "galois_group(f)[0].is_transitive()",
        f"galois_group({p}, x, by_name=True)", "f.has_square_disc" if False else "f.discriminant()",
        "tschirnhausen_transformation(f, fixed_order=True)", "tschirnhausen_transformation(f, max_coeff=2, max_tries=5, fixed_order=True)",
        "galois_group(f, by_name=True, max_tries=1)"])


def endomorphisms(o):
    f = R.choice(["x**4 + x**3 + x**2 + x + 1", "x**2 + 1", "x**3 - 2", "x**2 - x + 3"])
    v = [R.randint(-3, 3) for _ in range(5)]
    p = R.choice(["", "", "2", "3", "5"])
    o.program([
        f"B = PowerBasis(Poly({f}, x))", f"a = B(({v})[:B.n])", f"b = B(({v})[1:B.n + 1], denom=2)", "E = B.endomorphism_ring()", "E == E", "E.domain",
        "f = E.inner_endomorphism(a)", "f.multiplier", "f.domain == B", "f.matrix()", f"f.matrix(modulus={p or None})",
        f"f.kernel(modulus={p or 2})", "E.represent(f)", "g = InnerEndomorphism(B, b)", "g.matrix()", "E.represent(g)", "g.mapping(a)",
        "h = ModuleEndomorphism(B, lambda y: y**2)", "h.matrix()", f"h.matrix(modulus={p or 3})", f"h.kernel(modulus={p or 3})",
        "h.mapping(a)", "E.represent(h)", "E.represent(a)", "f.kernel()"])


def matrices(o):
    gens = R.choice([["x"], ["x"], ["x", "y"], []])
    names = gens or ["x"]
    m, n = R.randint(1, 3), R.randint(1, 3)
    cell = lambda: base.poly(names) if R.random() < 0.6 else R.choice(["0", "1", "2", "S(1)/2", f"Poly({names[0]}, {names[0]})"])
    rows = lambda a, b: "[" + ", ".join("[" + ", ".join(cell() for _ in range(b)) + "]" for _ in range(a)) + "]"
    g = "".join(f", {v}" for v in gens)
    ring = R.choice(["", "", "", ", ring='QQ[x]'", ", ring=QQ[x, y]"])
    o.program([
        f"A = PolyMatrix({rows(m, n)}{g}{ring})", f"B = PolyMatrix({rows(m, n)}{g}{ring})", f"C = PolyMatrix({rows(n, m)}{g})",
        "A.ring", "A.gens", "A.domain", "A.shape",
        *some(26, "A + B", "A - B", "A*C", "C*A", "A*2", "2*A", "x*A", "A*x", "A/2", "-A", "A.T" if False else "A.transpose()", "A.T", "A == B",
              "A == A", "A != B", "A[0, 0]", "A[0]", "A[-1, -1]", "A[0, :]", "A[:, 0]", "A[:]", "A[1, 5]", "len(A)", "list(A)", "repr(A)", "str(A)",
              "A.rref()", "A.nullspace()", "A.rank()", "C.rref()", "C.nullspace()", "A.row_join(B)", "A.col_join(B)", "A.applyfunc(lambda e: 2*e)",
              "A.to_Matrix()", "A.set_gens((x, y))", "A.set_gens((x,))", "PolyMatrix.eye(2, x)", "PolyMatrix.zeros(1, 2, x)",
              f"PolyMatrix({m}, {n}, [{', '.join(cell() for _ in range(m*n))}]{g})", "PolyMatrix([])", "PolyMatrix([], x)",
              "PolyMatrix(2, 2, [], x)", "PolyMatrix.from_Matrix(Matrix([[x, 1], [2, y]]), x)", "PolyMatrix(Matrix([[x, 1], [2, y]]), x, y)",
              "PolyMatrix([x, 2*x], x)", "PolyMatrix(2, 2, lambda i, j: i*x + j, x)", "A*B", "A + 1", "A*Matrix([[x]])", "A.foo")])


AREAS = [(numbers, 40), (isomorphisms, 34), (fields, 24), (galois, 40), (endomorphisms, 12), (matrices, 40)]

if __name__ == "__main__":
    base.AREAS = AREAS
    base.main(pathlib.Path(__file__).resolve().parent / "diff" / "core_algnum.json", __doc__)
