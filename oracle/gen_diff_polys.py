"""Differential vectors for sympy.polys above the dense layer: Poly, polytools, domains and rings.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_polys.py

Writes oracle/diff/core_polys.json, replayed by
crates/rsympy-core/tests/diff_polys.rs. Every vector is one line of Python
(`parse_expr(code, LOCALS, transformations=())`) and the text of its value
(`show`), in the spelling of oracle/suite/codec.py. The terms of a
PolyElement, which is a dict, are written in sorted order.

A stress run takes other polynomials: POLYS_SEED (default 0), POLYS_N (how
many times as many) and POLYS_OUT (the file).
"""

import importlib
import itertools
import json
import os
import random
import signal
import sys
import warnings
from pathlib import Path

import sympy as sp
from sympy import Function, Symbol
from sympy.parsing.sympy_parser import parse_expr
from sympy.polys.rings import PolyElement

from exprenc import fresh_state, write

sys.path.insert(0, str(Path(__file__).parent / "suite"))
import codec

SEED = int(os.environ.get("POLYS_SEED", "0"))
SCALE = int(os.environ.get("POLYS_N", "1"))
OUT = os.environ.get("POLYS_OUT")
rng = random.Random(SEED)

# (diff_polys.rs has its own copy)
LOCALS = {n: Symbol(n) for n in "xyzta"}
LOCALS["A"] = Symbol("A", commutative=False)
LOCALS["B"] = Symbol("B", commutative=False)
LOCALS["p"] = Symbol("p", positive=True)
LOCALS["f"] = Function("f")
LOCALS["b"] = Symbol("b")
for _path in (
    "orthopolys.gegenbauer_poly", "orthopolys.spherical_bessel_fn", "appellseqs.bernoulli_poly", "appellseqs.bernoulli_c_poly", "appellseqs.genocchi_poly", "appellseqs.euler_poly", "appellseqs.andre_poly",
    "solvers.solve_lin_sys", "polyroots.root_factors", "numberfields.minpoly.minimal_polynomial", "numberfields.subfield.primitive_element", "constructor.construct_domain",
):
    _module, _name = _path.rsplit(".", 1)
    LOCALS[_name] = getattr(importlib.import_module("sympy.polys." + _module), _name)

_plain = codec._structured


def _sorted(v, p):
    if isinstance(v, PolyElement):
        terms = codec._tuple(f"({tuple(m)!r}, {codec._elem_text(c, p)})" for m, c in sorted(dict.items(v), key=lambda t: t[0]))
        return f"PolyElement_({codec._ring_text(v.ring, p)}, {terms})"
    return _plain(v, p)


codec._structured = _sorted


ROOTS = (
    "1, x", "0, x", "x, x", "x**5, x", "x - 1, x", "x**2 - 2*x + 1, x", "x**2 + 1, x", "x**2 + a*x + b, x", "a*x**2 + b*x + c, x", "x**2 - y", "x**2 - y, x", "x**2 - y, y", "x*y, x",
    "x**3 - 1, x", "x**3 + 3*x**2 + 3*x - 1, x", "x**3 + a*x + b, x", "x**3 - 3*x + 1, x, trig=True", "x**3 - 15*x - 4, x", "x**3 - x + 1, x", "2*x**3 - 3*x**2 - 3*x - 1, x",
    "x**4 - 4*x**2 + 1, x", "x**4 + 1, x", "x**4 - 4, x", "x**4 + x + 1, x", "x**4 + 2*x**3 + 3*x**2 + 4*x + 5, x", "x**4 - x**2 + a, x", "x**4 + a*x**3 + a*x + 1, x", "x**4 + x**3 + x + 1, x", "x**4 - 10*x**2 + 1, x", "x**4 + 3*x + a, x",
    "x**5 - x + 1, x", "x**5 - 5*x + 12, x", "x**5 + x**4 + x**3 + x**2 + x + 1, x", "x**6 + x**3 + 1, x", "x**6 - 3*x**3 + 2, x", "x**8 - 1, x", "x**10 + 1, x", "x**12 - 4096, x",
    "x**2 + I*x + 1, x", "x**3 - I, x", "x**2 - sqrt(2), x", "sqrt(2)*x**2 + x, x", "x**2*(x - 1)**3*(x + 2), x", "(x - a)*(x - b)*x**2, x", "(x**2 - 4)*(x**2 + 9), x, filter='R'", "(x**2 - 4)*(x**2 + 9), x, filter='I'", "(x**2 - 2)*(2*x - 1), x, filter='Q'", "x**2 - 1, x, filter='W'",
    "x**5 - x + 1, x, strict=True", "Poly(x**2 - 5*x + 6)", "Poly(x**3 + x**2 - 3, x)", "exp(2*x) - 1", "exp(2*x) - 1, exp(x)", "[1, 0, -4]", "[1, 2, 3, a]", "[1, 2], x", "x**2 + 2*a*x + a**2, x", "a**2*x**2 - b**2, x", "x**3 + (a + 1)**3, x", "x**4 - (a + 1)**2*b, x", "x**2 - 1.5, x", "5, x, multiple=True", "7", "x**6 - 4*x**4 + 4*x**3 - x**2, x", "x**16 - 1, x",
    "x**4 + 6*x**3 + 11*x**2 + 6*x + 1, x", "36*x**4 - 60*x**3 + 13*x**2 + 1, x", "x**3 - 3*a*x**2 + 3*a**2*x - a**3, x", "x**4 - 2*a*x**2 + a**2 - b, x", "x**8 - 4*x**4 + 2, x", "x**9 - 2*x**3 + 5, x",
)


SURDS = (
    "sqrt(2)", "sqrt(3)", "sqrt(2) + 1", "sqrt(2) + sqrt(3)", "2*sqrt(6)", "-sqrt(5)/3", "2**Rational(1, 3)", "I", "I + 1", "sqrt(2)*I", "sqrt(2) + I", "5**Rational(1, 4)", "sqrt(1 + sqrt(2))", "3**Rational(2, 3)", "1/(sqrt(2) + 1)", "sqrt(Rational(1, 2))", "(-1)**Rational(1, 3)", "Integer(3)", "Rational(2, 3)",
)
NUMBERS = SURDS + (
    "sqrt(3) - 2**Rational(1, 3)", "0", "GoldenRatio", "TribonacciConstant", "sin(pi/7)", "sin(pi/9)", "sin(2*pi/9)", "sin(pi/15)", "sin(pi/16)", "cos(pi/7)", "cos(pi/9)", "cos(2*pi/7)", "cos(2*pi/15)", "cos(pi/17)", "tan(pi/7)", "tan(2*pi/9)", "tan(pi/16)", "exp(I*pi/3)", "exp(2*I*pi/5)", "exp(I*pi/7)", "exp(I*pi/4)", "exp(4*I*pi/9)", "exp(-I*pi/10)", "pi", "E", "sin(1)", "x", "sqrt(x)", "1/x", "sqrt(x + 1) + sqrt(2)", "x**2 + sqrt(y)", "2**x", "sqrt(2)*3**Rational(1, 3)", "(sqrt(2) + sqrt(3))**3", "sqrt(2 + sqrt(3))/2", "sqrt(5 - 2*sqrt(6))", "(1 + I)**Rational(1, 3)", "sqrt(2) + sqrt(3) + sqrt(5)", "(2 + sqrt(3))**Rational(1, 3)*2", "2**Rational(1, 3) + 2**Rational(2, 3)", "sqrt(2)*sqrt(3)*I", "7**Rational(3, 4)",
)


def show(v):
    if v is None or isinstance(v, (bool, int, float)):
        return repr(v)
    if type(v) is str:
        return "str " + v
    if type(v) is tuple:
        return "(" + "".join(show(x) + ", " for x in v) + ")"
    if type(v) is list:
        return "[" + "".join(show(x) + ", " for x in v) + "]"
    if type(v) is dict:
        return "{" + "".join(f"{show(k)}: {show(x)}, " for k, x in v.items()) + "}"
    printer = codec._Text()
    return printer._print(v)


# --- polynomials -----------------------------------------------------------

def monomial(gens, deg):
    e = [0]*len(gens)
    for _ in range(rng.randint(0, deg)):
        e[rng.randrange(len(gens))] += 1
    return "*".join(f"{g}**{k}" if k > 1 else g for g, k in zip(gens, e) if k)


def coeff(kind):
    if kind == "Z":
        return str(rng.choice([1, 1, 1, -1, -1, 2, -2, 3, -3, 4, 6, -12, 35]))
    if kind == "Q":
        return f"Rational({rng.choice([1, -1, 2, 3, -5])}, {rng.choice([1, 2, 3, 4, 6])})"
    if kind == "F":
        return rng.choice(["1.0", "0.5", "2.0", "-1.5", "3"])
    if kind == "I":
        return rng.choice(["1", "-1", "2", "I", "-I", "(1 + I)", "(2 - 3*I)"])
    if kind == "R":
        return rng.choice(["1", "-1", "2", "sqrt(2)", "-sqrt(2)", "(1 + sqrt(2))"])
    return rng.choice(["1", "-1", "2", "a", "a**2", "(a + 1)", "-3*a"])


def poly(gens="x", deg=3, terms=3, kind="Z"):
    out = []
    for _ in range(rng.randint(1, terms)):
        m, c = monomial(gens, deg), coeff(kind)
        out.append(c if not m else m if c == "1" else f"{c}*{m}")
    return " + ".join(out)


def product(*parts):
    return "*".join(f"({p})" + (f"**{k}" if k > 1 else "") for p, k in parts)


def pair(gens="x", deg=2, kind="Z"):
    """two polynomials with a common factor, half of the time"""
    f, g, h = (poly(gens, deg, 3, kind) for _ in range(3))
    if rng.random() < .5:
        return product((f, 1), (h, 1)), product((g, 1), (h, 1))
    return f, g


def composite(gens="x", deg=2, kind="Z"):
    parts = [(poly(gens, deg, 3, kind), rng.randint(1, 2)) for _ in range(rng.randint(1, 3))]
    s = product(*parts)
    return f"({s}).expand()" if rng.random() < .7 else s


FIXED = [
    "0", "1", "-3", "x", "x**2", "-x", "x + 1", "x**2 - 1", "x**2 - 2", "x**2 + 1", "x**4 - 1", "x**4 + 4",
    "2*x**2 + 4*x", "x**2 + 2*x*y + y**2", "x**2*y - y", "x/2 + 1", "x**5 - x - 1", "x**8 - 1", "x**10 - y**10",
    "(x + 1)**3", "(x + y)*(x - y)", "x*(x + 1)/2", "1/x", "x/y", "(x**2 - 1)/(x - 1)", "1/x + 1/y",
    "sin(x)**2 - 1", "sin(x) + x", "exp(x)**2 - exp(2*x)", "exp(2*x) - 1", "sqrt(x) + x", "x**(1/2)", "x**y - 1",
    "2**x + 4**x", "x**a", "sqrt(2)*x + 2", "x**2 + sqrt(2)*x", "I*x + 1", "x**2 - I", "pi*x + 1", "0.5*x**2 - 0.125",
    "1.5*x + y", "f(x)**2 - 1", "f(x) + x", "x**2 + a*x", "a*x**2 - a", "p*x + p", "oo", "zoo", "nan", "x > 1", "Eq(x**2, 1)",
    "A*x + x", "A*B - B*A", "(A + x)**2", "x**3 + 3*x**2*y + 3*x*y**2 + y**3", "x**-2 + x", "x**20 - 1", "(x + 1)**100",
    "x**2*exp(x) + exp(x)", "(x, y)", "[x, x + 1]", "'x**2 - 1'", "Poly(x**2 - 1)", "Poly(x*y, x)", "Piecewise((x, x > 0), (x**2, True))",
]
ONE = [
    "factor", "factor_list", "sqf", "sqf_list", "sqf_part", "sqf_norm", "cancel", "together", "terms_gcd", "content", "primitive",
    "monic", "degree", "degree_list", "total_degree", "LC", "LM", "LT", "decompose", "discriminant", "gff_list", "Poly", "poly",
    "compose_self", "ratsimp", "PurePoly", "expand", "gff",
]
TWO = [
    "gcd", "lcm", "cofactors", "div", "rem", "quo", "exquo", "pdiv", "prem", "pquo", "pexquo", "half_gcdex", "gcdex", "invert",
    "subresultants", "resultant", "compose", "gcd_list", "lcm_list", "terms_gcd",
]
OPTIONS = [
    "", "x", "y", "x, y", "y, x", "polys=True", "domain='QQ'", "domain=ZZ", "domain=QQ", "modulus=2", "modulus=5", "modulus=7, symmetric=False",
    "extension=True", "extension=sqrt(2)", "gaussian=True", "extension=[sqrt(3)]", "x, domain=ZZ[y]", "x, domain='ZZ(y)'", "order='grlex'",
    "auto=False", "expand=False", "frac=True", "field=True", "domain=EX", "greedy=False", "greedy=True", "composite=False", "x, x", "gens=(x, y)", "domain=RR",
    "wrt=y", "sort='y, x'", "domain='nope'", "split=True", "x, field=True", "a", "z", "deep=True", "fraction=False", "2", "x, polys=False",
]
METHODS = [
    "all_coeffs()", "coeffs()", "monoms()", "terms()", "all_monoms()", "all_terms()", "as_dict()", "as_expr()", "as_dict(native=True)",
    "domain", "gens", "gen", "rep", "args", "free_symbols", "free_symbols_in_domain", "zero", "one", "unit", "length()", "degree()", "degree(y)", "degree(1)",
    "degree_list()", "total_degree()", "homogenize(z)", "homogeneous_order()", "LC()", "TC()", "EC()", "max_norm()", "l1_norm()",
    "clear_denoms()", "clear_denoms(convert=True)", "integrate()", "integrate(x)", "diff()", "diff(x)", "diff((x, 2))", "eval(2)", "eval(x, 1)", "eval({x: 2})", "eval(y)", "eval(Rational(1, 2))",
    "content()", "primitive()", "monic()", "decompose()", "shift(2)", "discriminant()", "sqf_part()", "sqf_list()", "sqf_list_include()", "sqf_norm()",
    "factor_list()", "factor_list_include()", "terms_gcd()", "to_ring()", "to_field()", "to_exact()", "retract()", "deflate()", "exclude()", "inject()", "ltrim(x)", "ltrim(y)", "has_only_gens(x)",
    "is_zero", "is_one", "is_sqf", "is_monic", "is_primitive", "is_ground", "is_linear", "is_quadratic", "is_monomial", "is_homogeneous", "is_irreducible",
    "is_univariate", "is_multivariate", "is_cyclotomic", "nth(1)", "nth(0, 1)", "coeff_monomial(x)", "coeff_monomial(1)", "abs()", "neg()", "sqr()", "pow(2)", "add_ground(1)",
    "mul_ground(3)", "quo_ground(2)", "exquo_ground(2)", "sub_ground(1)", "set_domain(QQ)", "set_modulus(3)", "get_modulus()", "get_domain()", "replace(x, z)", "replace(z)", "reorder(y, x)",
    "slice(0, 2)", "slice(x, 1, 2)", "trunc(3)", "gff_list()", "reverse_nope()", "revert(3)", "compose(Poly(x + 1))", "as_poly()", "as_poly(y)", "ground_roots()", "nth_power_roots_poly(2)",
    "transform(Poly(x + 1), Poly(x - 1))", "make_monic_over_integers_by_scaling_roots()", "has(x)", "subs(x, 2)", "subs(x, y)", "subs(y, x)", "xreplace({x: z})", "expand()", "is_number",
    "unify(Poly(y, y))", "eq(Poly(x))", "ne(Poly(x))", "mul(Poly(x + 1))", "add(Poly(y + 1))", "sub(Poly(x/2 + 1))", "div(Poly(x + 1))", "rem(Poly(2*x + 1))", "quo(Poly(2*x))",
    "exquo(Poly(x))", "gcd(Poly(x + 1))", "lcm(Poly(x))", "cofactors(Poly(x**2 - 1))", "cancel(Poly(x))", "cancel(Poly(x + 1), include=True)", "resultant(Poly(x + 2))", "subresultants(Poly(x + 2))",
    "gcdex(Poly(x))", "half_gcdex(Poly(x))", "invert(Poly(x))", "pdiv(Poly(2*x + 1))", "prem(Poly(3*x))", "pquo(Poly(2*x))", "pexquo(Poly(x))", "lift()", "norm()", "eject(y)", "eject(x)",
    "dispersion_nope", "is_commutative", "as_list()", "slice(0, 1)", "shift_list([1, 2])", "same_root_nope()", "is_Poly", "func", "count_roots_nope",
]
OPERATORS = ["{a} + {b}", "{a} - {b}", "{a} * {b}", "{a} == {b}", "{a} != {b}", "{a} // {b}", "{a} % {b}", "{a} / {b}", "divmod({a}, {b})"]
OPERANDS = [
    "Poly(x + 1)", "Poly(x*y - 1)", "Poly(x/2)", "Poly(y)", "Poly(x, x, modulus=5)", "Poly(a*x + 1, x)", "PurePoly(x)", "PurePoly(y)", "Poly(1.5*x)", "Poly(sqrt(2)*x)", "Poly(0, x)", "Poly(2, x)",
    "x", "x + y", "1", "Rational(1, 2)", "1/x", "sin(x)", "0", "1.5", "ZZ[x](x)", "QQ(1, 2)", "GF(5)(2)",
]
ELEMENTS = [
    "ZZ(6)", "ZZ(-4)", "QQ(3, 4)", "QQ(-2)", "GF(5)(3)", "GF(5)(0)", "GF(5, symmetric=False)(4)", "GF(7)(3)", "ZZ_I(2, 3)", "ZZ_I(0, 1)", "QQ_I(QQ(1, 2), 1)", "RR(1.5)", "CC(1, 2)",
    "ZZ[x](x**2 + 1)", "ZZ[x](x)", "ZZ[x](0)", "ZZ[x](3)", "ZZ[x, y](x*y - 2)", "QQ[x](x/2 + 1)", "QQ[x](x)", "QQ[y](y)", "ZZ.frac_field(x)(1/x)", "ZZ.frac_field(x)(x/(x + 1))", "QQ.frac_field(x, y)(x/y)",
    "ZZ.frac_field(x)(0)", "ZZ[y][x](x*y + 1)", "EX(x + sin(x))", "EX(sqrt(2))", "EXRAW(x)", "GF(3)[x](x + 2)", "ZZ_I[x](I*x)", "2", "-3", "0", "x", "Rational(1, 2)", "1.5", "I",
]
FAMILIES = {
    "jacobi_poly": ["2", "Rational(1, 3)"], "gegenbauer_poly": ["Rational(3, 2)"], "chebyshevt_poly": [], "chebyshevu_poly": [], "hermite_poly": [], "hermite_prob_poly": [], "legendre_poly": [], "laguerre_poly": ["2"],
    "bernoulli_poly": [], "bernoulli_c_poly": [], "genocchi_poly": [], "euler_poly": [], "andre_poly": [], "spherical_bessel_fn": [],
}
DOMAINS = [
    "ZZ", "QQ", "GF(5)", "GF(3)", "ZZ_I", "QQ_I", "RR", "CC", "EX", "EXRAW", "ZZ[x]", "QQ[x]", "ZZ[x, y]", "QQ[y]", "ZZ.frac_field(x)", "QQ.frac_field(y)", "ZZ[x].frac_field(y)", "GF(5)[x]",
    "QQ.algebraic_field(sqrt(2))", "QQ.algebraic_field(I)", "ZZ_I[x]", "RR[x]", "EX[x]", "QQ.algebraic_field(sqrt(2))[x]",
]
DOMAIN_ATTRIBUTES = [
    "zero", "one", "is_Field", "is_Exact", "is_Numerical", "is_Composite", "is_PID", "has_assoc_Ring", "has_assoc_Field", "characteristic()", "get_field()", "get_ring()", "get_exact()", "rep", "alias", "tp", "dtype_nope",
    "algebraic_field(sqrt(3))", "inject(z)", "drop(x)", "poly_ring(z)", "frac_field(z)", "gens", "symbols", "ngens", "is_ZZ", "is_FF", "is_RealField", "is_SymbolicDomain",
]
DOMAIN_VALUES = ["0", "1", "-7", "Rational(3, 2)", "x", "x**2 + 1", "x/y", "sqrt(2)", "sqrt(2) + 1", "I", "2 + I", "1.5", "pi", "1/x", "sin(x)", "oo"]
DOMAIN_METHODS = ["from_sympy", "convert", "of_type", "is_zero", "is_one", "is_positive", "is_negative"]
PAIR_METHODS = ["exquo", "quo", "rem", "div", "gcd", "lcm", "cofactors", "gcdex", "half_gcdex", "invert", "add", "sub", "mul", "log", "almosteq"]
RING_METHODS = [
    "as_expr()", "as_expr(y)", "leading_expv()", "LC", "LM", "LT", "leading_term()", "leading_monom()", "terms()", "monoms()", "coeffs()", "degree()", "degrees()", "tail_degree()", "tail_degrees()", "is_ground", "is_monomial",
    "is_term", "is_zero", "is_one", "is_monic", "is_primitive", "is_linear", "is_quadratic", "is_squarefree", "is_irreducible", "content()", "primitive()", "monic()", "max_norm()", "l1_norm()",
    "square()", "clear_denoms()", "deflate()", "sqf_list()", "sqf_part()", "factor_list()", "strip_zero_nope()", "itercoeffs_nope", "const()", "copy()", "as_expr_dict()", "listcoeffs()", "listterms()", "listmonoms()",
    "parent()", "ring", "diff(0)", "quo_ground(2)", "mul_ground(2)", "trunc_ground(3)", "mul_monom((1,))", "sort_key()",
]


# --- vectors ---------------------------------------------------------------

class Timeout(Exception):
    pass


def codes():
    n = SCALE
    if not OUT:
        for f, name in itertools.product(FIXED, ONE):
            yield f"{name}({f})"
        for i, (f, o) in enumerate(itertools.product(FIXED, OPTIONS)):
            if i % 5 > 2:
                continue
            for name in ("Poly", "factor_list", "cancel"):
                if name != "cancel" or "=" not in o or "polys" in o or "dom" in o:
                    yield f"{name}({f}, {o})"
            if o:
                yield f"factor({f}, {o})"
        for f, g in itertools.product(FIXED[::4], repeat=2):
            for name in ("gcd", "lcm", "div", "cancel_pair", "resultant"):
                yield f"cancel(({f}, {g}))" if name == "cancel_pair" else f"{name}({f}, {g})"
        for a, b in itertools.product(OPERANDS, repeat=2):
            if "ly(" in a or "ly(" in b:
                for o in OPERATORS:
                    yield o.format(a=a, b=b)
        for i, (a, b) in enumerate(itertools.product(ELEMENTS, repeat=2)):
            # (every pair, with two of the operators)
            for o in (OPERATORS[i % 8], OPERATORS[i // 8 % 8]):
                if (a[:2], b[:2], o[4]) != ("CC", "RR", "%"):  # endless recursion
                    yield o.format(a=a, b=b)
        for e in ELEMENTS:
            for k in ("0", "1", "3", "-1", "-2", "x", "0.5"):
                if (e[:2], k) not in (("QQ", "0"), ("ZZ", "0.5"), ("ZZ", "0"), ("QQ", "0.5")):  # (Python's own numbers)
                    yield f"{e}**{k}"
            yield from (f"-{e}", f"abs({e})", f"bool({e})", f"sympify({e})", f"{e}.nope")
        for k in DOMAINS:
            yield k
            yield from (f"{k}.{a}" for a in DOMAIN_ATTRIBUTES)
            yield from (f"{k}.unify({j})" for j in DOMAINS)
            yield from (f"{k} == {j}" for j in DOMAINS)
            yield from (f"{k}.{m}({v})" for m in DOMAIN_METHODS[:2] for v in DOMAIN_VALUES)
            yield from (f"{k}({v})" for v in DOMAIN_VALUES)
            yield from (f"{k}.to_sympy({k}.from_sympy({v}))" for v in DOMAIN_VALUES)
            vals = ["6", "-4", "1", "0"]
            if "x" in k:
                vals += ["2*x + 2", "x**2 - 1"]
            for m in PAIR_METHODS:
                if m == "log" and k != "ZZ" or m == "almosteq" and k in ("RR", "CC"):
                    continue
                yield from (f"{k}.{m}({k}.from_sympy(Integer({u}) if {u!r}.isdigit() else {u}), {k}.from_sympy({v}*Integer(1)))"
                            .replace(f"Integer({u}) if {u!r}.isdigit() else {u}", f"{u}*Integer(1)") for i, u in enumerate(vals) for v in vals[i % 2::2])
    for _ in range(12*n):
        gens = rng.choice(["x", "x", "xy", "xyz"])
        kind = rng.choice("ZZZQFIRa" if gens == "x" else "ZZZQa")
        for name in rng.sample(ONE, 12):
            o = rng.choice(["", "", "", "x"] + OPTIONS[:20])
            f = composite(gens, 2 if len(gens) > 1 else 3, kind)
            yield f"{name}({f}{', ' if o else ''}{o})"
        for name in rng.sample(TWO, 14):
            f, g = pair(gens, 2, kind)
            o = rng.choice(["", "", "", "", "x"] + OPTIONS[:20])
            if name.endswith("list"):
                f, g = f"[{f}, {g}, {poly(gens, 2, 2, kind)}]", ""
            yield f"{name}({f}{', ' if g else ''}{g}{', ' if o else ''}{o})"
        f, g = pair(gens, 2, kind)
        yield f"cancel(({f})/({g}))"
        yield f"together(1/({f}) + ({poly(gens, 1, 2, kind)})/({g}))"
        yield f"ratsimp(1/({f}) + 1/({g}))"
        yield f"factor(({f})/({g}))"
        yield f"cancel(({f})/({g}) + 1/({poly(gens, 1, 2, kind)}))"
        yield f"reduced({f}, [{g}, {poly(gens, 1, 2, kind)}])"
    for _ in range(15*n):
        gens = rng.choice(["x", "x", "xy"])
        kind = rng.choice("ZZZQFIRa" if gens == "x" else "ZZQa")
        o = rng.choice(["", "", "", ", modulus=5", ", x", ", domain=QQ", ", field=True"])
        f = f"Poly({composite(gens, 2, kind)}{o})"
        for m in rng.sample(METHODS, 40):
            yield f"{f}.{m}"
        for name in rng.sample(TWO[:17], 6):
            g = f"Poly({poly(gens, 2, 3, kind)}{o})"
            yield f"{name}({f}, {g})"
            if name in ("div", "gcd", "rem"):
                yield f"{f}.{name}({g})"
    for _ in range(12*n):
        k = rng.choice(["ZZ[x]", "ZZ[x, y]", "QQ[x]", "QQ[x, y]", "GF(5)[x]", "ZZ[a][x]"])
        gens = "xy" if "y" in k else "x"
        kind = "a" if "a" in k else "Q" if k[0] == "Q" else "Z"
        f, g = (f"{k}({s})" for s in pair(gens, 2, kind))
        yield from (f"({f}).{m}" for m in rng.sample(RING_METHODS, 25))
        for m in ("gcd", "lcm", "cofactors", "cancel", "div", "rem", "quo", "exquo", "resultant", "prem", "pdiv", "subresultants", "compose_nope"):
            yield f"({f}).{m}({g})"
        yield from (o.format(a=f, b=g) for o in OPERATORS)
        h = k.replace("[", ".frac_field(", 1).replace("]", ")", 1) if "a" not in k else "ZZ.frac_field(x, a)"
        u, v = pair(gens, 1, "Z" if kind == "a" else kind)
        w = poly(gens, 2, 2, "Z")
        yield from (f"({h}({u})/{h}({v}) {o} {h}({w})/{h}({v}))" for o in "+-*/")
        yield from (f"({h}({u})/{h}({v})).{m}" for m in ("numer", "denom", "as_expr()", "diff(x)"))
    for _ in range(40*n):
        items = ", ".join(rng.choice([poly("x", 2, 2, "Z"), poly("xy", 1, 2, "Q"), "sqrt(2)", "I", "1.5", "2", "Rational(1, 2)", "pi", "sin(x)", "1/x", "x/(y + 1)", "sqrt(3) + 1", "exp(x)", "E", "2*I + 1"])
                          for _ in range(rng.randint(1, 4)))
        o = rng.choice(["", "", "", ", extension=True", ", field=True", ", composite=False", ", composite=True", ", gaussian=True"])
        yield f"Poly([{items}], z{o})"
    if not OUT:
        for name, params in FAMILIES.items():
            for i in range(-1, 9):
                yield f"{name}({', '.join([str(i)] + params)}, x)" if name != "laguerre_poly" else f"{name}({i}, x, {params[0]})"
            yield f"{name}({', '.join(['4'] + params)}, x=y, polys=True)"
            yield f"{name}({', '.join(['5'] + params)}, x=x*y + 1)"
        yield from ("chebyshevt_poly(64, x)", "chebyshevt_poly(77, x)", "chebyshevt_poly(100, y, polys=True)", "laguerre_poly(3, x, a)", "laguerre_poly(4, x, y + 1, polys=True)", "jacobi_poly(3, a, b, x)", "gegenbauer_poly(3, a, x)")
        for i in (0, 1, 2, 6, 15, 36, 105, 210):
            yield f"cyclotomic_poly({i}, x)"
            yield f"cyclotomic_poly({i}, y, polys=True)"
        for i in range(-1, 5):
            yield f"symmetric_poly({i}, x, y, z)"
            yield f"symmetric_poly({i}, [x, y, a, b], polys=True)"
            yield f"interpolating_poly({max(i, 0)}, x)"
        yield from ("interpolating_poly(3, x, 'x')", "interpolating_poly(2, x, [x, y], [1, 2])", "interpolating_poly(2, x, [a, b], [y, z])", "random_poly(x, 5, -10, 10)", "random_poly(x, 3, 1, 4, domain=QQ, polys=True)")
        for f in FIXED:
            yield f"apart({f})"
            yield f"apart({f}, x)"
            yield f"apart({f}, y, full=False)"
        yield from (f"apart({f})" for f in ("1/(x**2 - 2)", "A/(x**2 - 1)", "1/(x**2 - 1) + A", "Eq((x + 1)/(x**2 - x), 1/(x**2 + x))", "sin(1/(x**2 - x))", "exp(x)/(exp(2*x) - 1)", "x/(x**2 + 1)**3", "1/(x**4 - 1)"))
        yield from ("apart(1/(x**2 - 2), extension=sqrt(2))", "apart(1/(x**2 + 1), gaussian=True)", "apart(1/(x*y + x), x)", "apart(1/(x**2 + a*x), x)", "apart((x + a)/(x**2*(x - b)), x)", "apart(1/(x**2 - 1), modulus=5)", "apart(1.5/(x**2 - x))")
    for _ in range(20*n):
        den = "*".join(f"({poly('x', rng.choice([1, 1, 2]), 2, 'Z')})**{rng.choice([1, 1, 2, 3])}" for _ in range(rng.randint(1, 3)))
        yield f"apart(({poly('x', 3, 3, 'Z')})/({den}))"
        yield f"apart(({poly('x', 3, 3, 'a')})/({den.replace('x)', 'x + a)')}), x)"
        eqs = ", ".join(poly("xyz", 1, 4, "Q") for _ in range(rng.randint(1, 4)))
        yield f"solve_lin_sys([QQ[x, y, z](e) for e in [{eqs}]], QQ[x, y, z].ring)".replace("[QQ[x, y, z](e) for e in [" + eqs + "]]", "[" + ", ".join(f"QQ[x, y, z]({e})" for e in eqs.split(", ")) + "]")
    if not OUT:
        yield from (f"roots({f})" for f in ROOTS)
        for f in NUMBERS:
            yield f"minimal_polynomial({f}, x)"
            yield f"minpoly({f}, x, polys=True)"
            yield f"minimal_polynomial({f}, z, compose=False)"
        yield from (f"minimal_polynomial({f}, x, domain={k})" for f in ("sqrt(2)", "I", "GoldenRatio", "sqrt(2) + sqrt(3)", "sqrt(6)", "sqrt(y)", "x*y") for k in ("QQ.algebraic_field(sqrt(2))", "QQ.algebraic_field(I)", "QQ.algebraic_field(sqrt(5))", "FractionField(QQ, [y])", "QQ"))
        yield from (f"roots({f}, multiple=True)" for f in ROOTS[::3])
        yield from (f"root_factors({f})" for f in ROOTS[::3])
    for _ in range(12*n):
        a, b, c = (rng.choice(SURDS) for _ in range(3))
        k = f"QQ.algebraic_field({rng.choice([a, a, a + ', ' + b])})"
        e = rng.choice([c, f"{c}*({a})", f"({a})**2 + {c}", f"{b} - ({a})/3", f"1/({a})"])
        yield from (k, f"{k}.from_sympy({e})", f"{k}.to_sympy({k}.from_sympy(({a})**3 + {a}))", f"{k}.ext + 0", f"{k}.unify(QQ.algebraic_field({c}))", f"primitive_element([{a}, {b}], x)", f"primitive_element([{a}, {c}], x, ex=True)")
        yield from (f"minimal_polynomial({e}, x)", f"minimal_polynomial(({a})*sqrt(y) + {c}, x)", f"Poly(({a})*x**2 + x*({e}) + ({b}), x, extension=True)", f"factor(x**{rng.choice([2, 3, 4])} - {rng.choice([1, 2, 3, 4, 6])}, extension=[{a}, {b}])", f"gcd(x**2 - {rng.choice([2, 3, 4])}, x - ({a}), extension=True)", f"construct_domain([{a}, {b}, {c}], extension=True)")
        yield from (f"factor((x - ({a}))*(x + {b}), extension=True)", f"Poly(x*({a}) + 1, extension={b})", f"Poly(x**2 - 3, domain=QQ.algebraic_field({a}, {b})).factor_list()")
    for _ in range(12*n):
        f = " * ".join(f"({poly('x', rng.choice([1, 2, 2, 3, 4]), rng.randint(2, 4), rng.choice('ZZZQa'))})" for _ in range(rng.choice([1, 1, 2])))
        o = rng.choice(["", "", "", ", multiple=True", ", filter='R'", ", filter='Z'", ", filter='I'", ", cubics=False", ", quartics=False", ", trig=True", ", strict=True", ", extension=I", ", extension=sqrt(2)", ", auto=False"])
        yield f"roots({f}, x{o})"
        k, c, d = rng.randint(2, 12), rng.choice(["1", "-1", "2", "-3", "16", "-27", "a", "a*b**2", "sqrt(2)", "I", "a + 1", "(a + b)**2", "1/a", "Rational(1, 4)"]), rng.choice([1, 1, 2, -3])
        yield f"roots({d}*x**{k} + {c}, x{o})"
        yield f"roots(({f}).expand().subs(x, x**2), x{o})"
        yield f"root_factors({f}, x)"
        yield f"roots([{', '.join(rng.choice(['1', '0', '-1', '2', '3', 'a', '-5', 'Rational(1, 2)']) for _ in range(rng.randint(2, 5)))}])"
    for _ in range(12*n):
        a, b = (rng.choice(["A + x", "A + B", "A - B", "A*x + B", "A**2 + 1", "2*A", "x*A*B + A"]) for _ in range(2))
        yield f"factor_nc((({a})*({b})).expand())"
        yield f"factor((({a})*({b})).expand())"


def run(code):
    fresh_state()
    vec = {"op": "eval", "args": [{"str": code}]}
    if OUT:
        signal.alarm(3)
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            v = parse_expr(code, dict(LOCALS), transformations=())
        signal.alarm(0)
    except Timeout:
        return None
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        signal.alarm(0)
        vec["out"] = {"error": type(exc).__name__}
        return vec
    try:
        vec["out"] = {"str": show(v)}
    except (codec.Unencodable, Exception):  # noqa: BLE001
        return None
    return vec if len(vec["out"]["str"]) < 6000 else None


def main():
    def stop(*_):
        raise Timeout

    signal.signal(signal.SIGALRM, stop)
    vectors = [v for c in dict.fromkeys(codes()) if (v := run(c)) is not None]
    if OUT:
        Path(OUT).write_text(json.dumps({"vectors": vectors}, indent=1))
        print(OUT, len(vectors))
    else:
        write("polys", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
