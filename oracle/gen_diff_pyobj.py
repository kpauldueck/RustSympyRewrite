"""Differential vectors for core classes and functions that work on Python's
own objects: the pseudoprime tests, elliptic curves, relations with
assumptions, attributes of undefined functions, Factors with Python numbers,
the interval arithmetic of plotting, textplot_str, and small methods that give
mpmath's numbers.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_pyobj.py

Writes oracle/diff/core_pyobj.json, replayed by
crates/rsympy-core/tests/diff_pyobj.rs. Every vector is a piece of Python as
in oracle/gen_diff_polys2.py (PYOBJ_SEED and PYOBJ_COUNT change the generator,
PYOBJ_OUT names another area, for a throwaway comparison).
"""

import os

import gen_diff_polys2 as code
from exprenc import write

PRIMETEST = "sympy.ntheory.primetest."
CURVE = {"use": {"EllipticCurve": "sympy.ntheory.elliptic_curve.EllipticCurve",
                 "EllipticCurvePoint": "sympy.ntheory.elliptic_curve.EllipticCurvePoint"}}
INTERVAL = "sympy.plotting.intervalmath.interval_arithmetic.interval"
MEMBERSHIP = "sympy.plotting.intervalmath.interval_membership.intervalMembership"
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 101, 103]
FACTS = ["real", "positive", "negative", "integer", "nonnegative", "nonpositive", "zero", "nonzero", "rational",
         "finite", "commutative", "imaginary", "complex", "even", "odd", "prime"]


def use(*paths):
    return {"use": {p.rsplit(".", 1)[1]: p for p in paths}}


def primetest_codes(p):
    n = p.pick([p.rng.randint(0, 60), 2 * p.rng.randint(1, 3000) + 1,
                p.pick([341, 561, 1105, 1729, 2047, 4181, 5777, 10877, 989, 3239, 5459, 65537, 97, 193, 257, 2**31 - 1])])
    a = p.rng.randint(1, 12)
    for name in ("is_fermat_pseudoprime", "is_euler_pseudoprime", "is_euler_jacobi_pseudoprime"):
        yield f"{name}({n}, {a})", use(PRIMETEST + name)
    yield f"is_extra_strong_lucas_prp({n})", use(PRIMETEST + "is_extra_strong_lucas_prp")
    m = p.pick([n, p.rng.randint(1, 40) * 2 ** p.rng.randint(1, 9) + 1])
    yield f"proth_test({m})", use(PRIMETEST + "proth_test")
    z = f"{p.int(20)} + {p.int(20)}*I" if p.chance(0.6) else p.pick([str(p.int(60)), f"{p.int(40)}*I"])
    yield f"is_gaussian_prime({z})", use(PRIMETEST + "is_gaussian_prime")


def curve_codes(p):
    weier = ", ".join(str(p.rng.randint(-6, 9)) for _ in range(p.pick([2, 2, 5])))
    q = p.pick(PRIMES[2:])
    finite = {**CURVE, "let": [["e", f"EllipticCurve({weier}, modulus={q})"]]}
    for attribute in ("str(e)", "e.discriminant", "e.is_singular", "e.j_invariant", "e.order", "e.minimal()",
                      "sorted(e.points())", f"e.points_x({p.rng.randint(0, q)})"):
        yield attribute, finite
    x = p.rng.randint(0, q)
    y = p.rng.randint(0, q)
    yield f"({x}, {y}) in e", finite
    points = {**finite, "let": finite["let"] + [["v", f"sorted(e.points())[{p.rng.randint(0, 3)}]"], ["p", "e(v[0], v[1])"],
                                                ["w", f"sorted(e.points())[{p.rng.randint(0, 6)}]"], ["q", "e(w[0], w[1])"]]}
    for made in ("str(p + q)", "str(p - q)", "str(-p)", f"str({p.int(9)}*p)", "int(p.x)"):
        yield made, points
    if weier.count(",") == 1:  # (the other curves' points can keep SymPy busy for ever)
        yield "0 if e.is_singular else e(v[0], v[1]).order()", points
    rational = {**CURVE, "let": [["e", f"EllipticCurve({weier})"]]}
    for attribute in ("str(e)", "e.discriminant", "e.is_singular", "e.j_invariant", "e.rank", "e.order",
                      "e.minimal()", "e.torsion_points()"):
        yield attribute, rational


def relation_codes(p):
    name = p.pick(["is_ge", "is_le", "is_gt", "is_lt", "is_eq", "is_neq"])
    number = f"Integer({p.pick([-1, 0, 0, 0, 1, 2])})"
    a, b = p.pick([("x", number), ("x", number), (number, "x"), ("x", "y"), ("x + 1", number), ("x", "-x")])
    fact = p.pick(["positive", "negative", "nonnegative", "nonpositive", "zero", "nonzero", "real", "extended_real"])
    fact = p.pick([f"Q.{fact}(x)", f"Q.{fact}(x)", f"~Q.{fact}(x)", f"Q.positive(x) & Q.{fact}(y)"])
    yield f"{name}({a}, {b}, {fact})", use("sympy.core.relational." + name)


def function_codes(p):
    facts = p.rng.sample(FACTS, p.rng.randint(1, 2))
    given = ", ".join(f"{f}={p.pick([True, True, False])}" for f in facts)
    let = {"let": [["f", f"Function('f', {given})"]]}
    asked = p.pick(FACTS)
    yield f"f(x).is_{asked}", let
    yield f"[f(x) == Function('f')(x), f(x) == Function('f', {given})(x)]", let
    # (what does not follow from the given facts is Python's property object on the class)
    yield f"[f.is_{facts[0]}, f(x, y).is_{facts[-1]}]", let


def factors_codes(p):
    def key():
        return p.pick(["x", "y", "I", "2", "-1", "1", "3", "-1.0", "1.0", "2.5", "x + 1", "Integer(-1)", "Float(-1)"])

    def exponent():
        return p.pick([str(p.int(4)), str(p.int(4)), "Rational(1, 2)", "Integer(2)", "y", "2.0", "0"])

    made = "Factors({%s})" % ", ".join(f"{key()}: {exponent()}" for _ in range(p.rng.randint(1, 3)))
    factors = use("sympy.core.exprtools.Factors")
    yield f"{made}.factors", factors
    yield f"{made}.as_expr()", factors
    yield f"Factors({key()}).factors", factors


def interval_codes(p):
    def number():
        return p.pick([str(p.int(5)), str(p.int(5)), "0", "0.5", "-1.5", "2.25", "0.1", "-0.3"])

    def interval(name):
        valid = p.pick(["", "", "", ", is_valid=False", ", is_valid=None"])
        return [name, f"interval({number()}, {number()}{valid})"]

    params = {**use(INTERVAL, MEMBERSHIP), "let": [interval("u"), interval("v")]}

    def shown(made):
        return "(w.start, w.end, w.is_valid)", {**params, "let": params["let"] + [["w", made]]}

    n = number()
    for sign in "+-*/":
        for code_ in (f"u {sign} v", f"u {sign} {n}", f"{n} {sign} u"):
            yield shown(code_)
    for e in (p.pick(["0", "1", "2", "3", "-1", "-2", "0.5", "1.5", "-0.5", "2.0", "0.2", "0.4"]),):
        yield shown(f"u**{e}")
        yield shown(f"{n if n[0] != '-' else f'({n})'}**u")
    yield shown("-u")
    for sign in ("<", "<=", ">", ">=", "==", "!="):
        for code_ in (f"u {sign} v", f"u {sign} {n}"):
            yield f"str({code_})", params
    yield f"[u.mid, u.width, str(u), repr(v), {n} in u, u in v]", params
    a, b, c, d = (p.pick(["True", "False", "None"]) for _ in range(4))
    m = {**use(MEMBERSHIP), "let": [["m", f"intervalMembership({a}, {b})"], ["n", f"intervalMembership({c}, {d})"]]}
    yield "[str(m & n), str(m | n), str(m ^ n), str(~m), m == n, m != n, list(m), len(m), m[1], m[-2]]", m
    yield f"m {p.pick('&|^')} {p.pick(['True', '1', '[1]'])}", m
    yield f"m[{p.pick(['2', '-3', '0'])}]", m


def text_codes(p):
    f = p.pick(["x", "1/x", "sqrt(x)", "1/sqrt(x)", "sin(x)", "cos(x)", "log(x)", "sin(x)/x", "x*sin(x)", "I",
                "cos(x)/x", "log(x)/sqrt(x)", "sin(1/x)", "x*y", "sqrt(sin(x))", "sin(x)*cos(x)"])
    a = p.pick(["-10", "-1", "0", "0.5", "-2.5", "1", "pi", "I"])
    b = p.pick(["1", "2", "5", "100", "2000", "12345678", "0.501"])
    size = p.pick(["", "", f", H={p.rng.randint(2, 30)}", f", W={p.rng.randint(2, 70)}, H=9"])
    yield f"list(textplot_str({f}, {a}, {b}{size}))", use("sympy.plotting.textplot.textplot_str")


def number_codes(p):
    e = p.pick([f"Float('{p.int(9)}.{p.rng.randint(1, 10**9)}', {p.pick([5, 15, 40])})",
                f"(sqrt({p.rng.randint(2, 50)})*10**{p.int(20)}).evalf({p.pick([10, 30])})"])
    yield f"{e}.num._mpf_", {}
    t = p.pick("ABCD") + str(p.rng.randint(4, 25))
    yield f"WeylGroup('{t}').group_order()._mpf_", use("sympy.liealgebras.weyl_group.WeylGroup")
    f = p.pick(["sin(x)", "x**3", "exp(2*x)", "x**2*cos(x)", "x*y", "log(x)"])
    yield f"Derivative({f}, x).doit_numerically({p.pick(['Integer(1)', 'Float(0.5)', 'Rational(7, 3)', '2'])})", {}
    yield f"str(N(Matrix([[{p.int(3)}, sqrt({p.rng.randint(2, 9)})]]), {p.rng.randint(3, 30)}))", {}


def misc_codes(p):
    abc = p.pick(["Number", "Complex", "Real", "Integral"])  # (numbers.Rational hides SymPy's)
    o = p.pick(["2", "2.5", "True", "Integer(3)", "Rational(1, 3)", "Float(2)", "pi", "x", "oo", "nan", "zoo", "I", "S(0)", "1/2"])
    yield f"isinstance({o}, {abc})", use("numbers." + abc)
    yield f"({o}).numerator", {}
    yield f"({o}).denominator", {}
    yield f"int({p.pick(['2.5', '-2.5', '1e20', '-0.3', 'True', '1e400'])})", {}
    yield f"float({p.pick(['2', '-7', '10**30', 'True', '2.5', '10**400'])})", {}
    n = p.rng.randint(1, 3)
    entry = ["0", "1", "x", "y", str(p.int(5)), str(p.int(5)), "Rational(2, 3)", "x + 1"]
    rows = ", ".join("[%s]" % ", ".join(p.pick(entry) for _ in range(n + 1)) for _ in range(n))
    kind = p.pick(["Matrix", "Matrix", "SparseMatrix"])
    solver = use("sympy.logic.algorithms.lra_theory.LRASolver")
    yield f"str(LRASolver._pivot({kind}([{rows}]), {p.rng.randrange(n)}, {p.rng.randrange(n + 1)}))", solver
    facts = {"use": {**solver["use"], "CNF": "sympy.assumptions.cnf.CNF", "EncodedCNF": "sympy.assumptions.cnf.EncodedCNF"}}
    fact = p.pick(["Q.gt(3, 2)", "Q.lt(3, 2)", "Q.eq(1, 1)", "Q.ge(I, 2)", "Q.gt(x**2, 1)", "Q.le(oo, x)", "Q.le(x, nan)", "true",
                   "Q.gt(x, x)", "Q.gt(x + 1, x)", "Q.prime(x)"])
    made = {**facts, "let": [["c", "EncodedCNF()"], ["d", f"c.from_cnf(CNF.from_prop({fact}))"], ["r", "LRASolver.from_encoded_cnf(c)"]]}
    yield "[r[1], r[0].check(), r[0].is_sat, r[0].slack]", made


FAMILIES = [
    (primetest_codes, 90), (curve_codes, 14), (relation_codes, 45), (function_codes, 90), (factors_codes, 150),
    (interval_codes, 45), (text_codes, 90), (number_codes, 40), (misc_codes, 70),
]


if __name__ == "__main__":
    code.FAMILIES = FAMILIES
    write(
        os.environ.get("PYOBJ_OUT", "pyobj"),
        code.vectors(int(os.environ.get("PYOBJ_SEED", "7")), float(os.environ.get("PYOBJ_COUNT", "1"))),
        "pseudoprimes, elliptic curves, relations with assumptions, attributes of undefined functions, Factors, "
        "interval arithmetic for plotting, textplot_str",
    )
