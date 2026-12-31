"""Differential vectors for the combinatorial, number-theoretic, gamma, delta
and Chebyshev functions (`functions.combinatorial`, `gamma_functions`,
`delta_functions`, `tensor_functions`, `zeta`, `chebyshevt`/`chebyshevu`) and
`LambertW`'s evalf.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_comb.py

Writes oracle/diff/core_comb.json, replayed by
crates/rsympy-core/tests/diff_comb.rs. The sources are those of
oracle/gen_diff_elementary.py, whose machinery this uses: the calls SymPy's
own tests make, a matrix of the classes on numbers, symbols with assumptions
and compound arguments with each operation on the applied expressions, and
the assumption facts. The LambertW vectors evaluate it near and far from its
branch points, on several branches.
"""

import itertools
import random
import warnings

import sympy as sp
from sympy import (E, Float, Function, I, Integer, LambertW, Mod, Mul,
                   Rational, S, Symbol, Tuple, binomial, catalan, chebyshevt,
                   chebyshevu, factorial, factorial2, ff, gamma, harmonic, oo,
                   pi, rf, sqrt, symbols, zoo)
from sympy.functions.combinatorial import numbers as cn

import gen_diff_elementary as el
from exprenc import write

HEADS = {c.__name__: c for c in (
    factorial, sp.subfactorial, factorial2, sp.RisingFactorial,
    sp.FallingFactorial, binomial, gamma, sp.loggamma, sp.polygamma,
    sp.digamma, sp.trigamma, sp.lowergamma, sp.uppergamma, sp.zeta,
    sp.DiracDelta, sp.Heaviside, sp.KroneckerDelta, sp.LeviCivita,
    chebyshevt, chebyshevu, LambertW, cn.fibonacci, cn.lucas, cn.tribonacci,
    cn.bernoulli, cn.bell, harmonic, cn.euler, catalan, cn.genocchi, cn.andre,
    cn.partition, cn.motzkin, cn.divisor_sigma, cn.legendre_symbol,
    cn.jacobi_symbol, cn.kronecker_symbol, cn.mobius, cn.primenu,
    cn.primeomega, cn.totient, cn.reduced_totient, cn.primepi)}

OPS = {
    **{k: el.OPS[k] for k in ("as_real_imag", "conjugate", "fdiff", "pow", "subs", "rewrite", "inverse",
                              "expand")},
    "call": lambda *a, cls, **kw: HEADS[cls](*a, **kw),
    "expand_func": lambda e: sp.expand_func(e),
    "mod": lambda e, q: Mod(e, q),
    "evalf": lambda e, n: e.evalf(n),
}
# (a Dummy's index is random, and Sum, Product and Integral are not this area's)
UNKNOWN = el.UNKNOWN - {sp.Heaviside, sp.Piecewise} | {
    sp.Sum, sp.Product, sp.Integral, sp.Derivative, sp.Limit,
    sp.functions.special.hyper.TupleArg}

TEST_FILES = ["combinatorial.tests.test_comb_factorials",
              "combinatorial.tests.test_comb_numbers",
              "special.tests.test_gamma_functions",
              "special.tests.test_delta_functions",
              "special.tests.test_tensor_functions",
              "special.tests.test_spec_polynomials",
              "special.tests.test_zeta_functions"]
# plotting, series, limits, integrals and simplification, or slow; `_expand_func`
# of harmonic numbers at rationals takes trigsimp
SLOW = ("series", "leading_term", "Mod_slow", "simplify", "deprecated", "nT", "harmonic_rational",
        "lambdify", "secondquant", "jacobi()", "gegenbauer", "legendre()", "hermite", "laguerre",
        "polylog", "lerchphi", "stieltjes", "dirichlet_eta", "riemann", "udivisor", "nD_", "carmichael",
        "multigamma", "deprecated")

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
r = Symbol("r", real=True)
n = Symbol("n", integer=True)
k = Symbol("k", integer=True, nonnegative=True)
m = Symbol("m", integer=True, positive=True)
u = Symbol("u", integer=True, negative=True)
ev = Symbol("ev", even=True, positive=True)
od = Symbol("od", odd=True, positive=True)
pr = Symbol("pr", prime=True, odd=True)
q = Symbol("q", negative=True)
ni = Symbol("ni", noninteger=True, real=True)
t = Symbol("t", imaginary=True)
i, j = symbols("i j", integer=True)
A = Symbol("A", commutative=False)
f = Function("f")
half = Rational(1, 2)


def raw(cls, *args):
    return cls(*args, evaluate=False)


NUMBERS = [Integer(v) for v in (0, 1, -1, 2, -2, 3, -3, 4, 5, 6, -7, 8, 9, 12, 15, 21, 30, 97)] + [
    half, -half, Rational(3, 2), Rational(-5, 2), Rational(1, 3), Rational(7, 4), Rational(-8, 3),
    Rational(9, 4), Float("2.0"), Float("-3.0"), Float("0.5"), Float("-1.25"), Float("7.3"),
    oo, -oo, zoo, S.NaN, I, -2*I, 1 + I, 2 - 3*I, half + I, pi, E, sqrt(2), -sqrt(3), pi/2, I*pi]
SYMBOLS = [x, p, r, n, k, m, u, ev, od, pr, q, ni, t, A]
COMPOSITES = [x + 1, x - 2, -x, 2*x, x/2, n + 1, n - 1, n + 3, k + 1, k + 2, -k, -k - 1, m - 1, 2*k,
              2*k + 1, n + half, k + half, k - half, x + half, x + y, x - y, -x - 1, m*k, 2*m, m**2,
              3*x + 2, x**2, f(x), x*y, k + I, r + I, ev + od, n + Rational(5, 3)]
UNEVALUATED = [raw(factorial, Integer(3)), raw(sp.Add, 1, 2), factorial(x), gamma(x), harmonic(n)]
ARGS = NUMBERS + SYMBOLS + COMPOSITES + UNEVALUATED

ONE_ARG = ["factorial", "subfactorial", "factorial2", "gamma", "loggamma", "digamma", "trigamma",
           "zeta", "DiracDelta", "Heaviside", "fibonacci", "lucas", "tribonacci", "bernoulli", "bell",
           "harmonic", "euler", "catalan", "genocchi", "andre", "partition", "divisor_sigma",
           "mobius", "primenu", "primeomega", "totient", "reduced_totient", "primepi"]
TWO_ARGS = ["binomial", "RisingFactorial", "FallingFactorial", "polygamma", "lowergamma",
            "uppergamma", "KroneckerDelta", "chebyshevt", "chebyshevu", "harmonic", "bernoulli",
            "euler", "genocchi", "fibonacci", "tribonacci", "bell", "divisor_sigma", "zeta",
            "legendre_symbol", "jacobi_symbol", "kronecker_symbol", "DiracDelta", "Heaviside"]
FIRST = [Integer(v) for v in (0, 1, -1, 2, 3, -4, 5, 9)] + [
    half, Rational(-3, 2), Float("2.0"), Float("1.5"), oo, -oo, I, pi, x, n, k, m, u, p, -n, k + 2,
    x + 1, x + n, S.NaN]
SECOND = [Integer(v) for v in (0, 1, -1, 2, 3, -4, 7, 15)] + [
    half, Rational(5, 2), Float("3.0"), Float("0.3"), oo, zoo, 1 + I, sqrt(2), x, -y, n, k, m, n + 1,
    pr, k + 2, x - 1, S.NaN]


def matrix_vectors(vs):
    for cls, a in itertools.product(ONE_ARG, ARGS):
        vs.add("call", a, cls=cls)
    for (c, cls), (i1, a), (i2, b) in itertools.product(
            enumerate(TWO_ARGS), enumerate(FIRST), enumerate(SECOND)):
        if (c + i1 + i2) % 2:
            vs.add("call", a, b, cls=cls)
    for cls, v in itertools.product(
            ["factorial", "subfactorial", "factorial2", "fibonacci", "lucas", "tribonacci",
             "bernoulli", "bell", "euler", "catalan", "genocchi", "partition", "harmonic", "zeta",
             "andre", "totient", "reduced_totient", "mobius", "primepi", "divisor_sigma", "primenu",
             "primeomega"], [10, 14, 24, 27, 36, 49, 64, 100, 210, 501, 840, 1024]):
        if not (cls == "zeta" and v > 100):
            vs.add("call", Integer(v), cls=cls)
    for v in (502, 510, 1000):
        vs.add("call", Integer(v), cls="bernoulli")
    for v in (1, 2, 3, 7, 12, 40):
        vs.add("call", Integer(v), cls="motzkin")
    for v in (10**6, 99991, 12345.5, -3, pi**9):
        vs.add("call", sp.sympify(v), cls="primepi")
    for a, b in itertools.product([k**2, 6*m, m*pr, pr**2, 2**k, 30, 105, 4*x], [None]):
        for cls in ("mobius", "totient", "primenu", "primeomega", "divisor_sigma"):
            vs.add("call", sp.sympify(a), cls=cls)
    for a, b in itertools.product([-7, -5, 3, 10, 2, 0, 14], [-9, -1, 0, 2, 8, 15, 21, 11, 13]):
        for cls in ("legendre_symbol", "jacobi_symbol", "kronecker_symbol"):
            vs.add("call", Integer(a), Integer(b), cls=cls)
    syms = Tuple(*symbols("a1:7"))
    for a, b in itertools.product(range(7), range(7)):
        vs.add("call", Integer(a), Integer(b), syms, cls="bell")
    vs.add("call", Integer(6), Integer(2), syms[:3], cls="bell")
    for a, b, lim in itertools.product([i, j, Integer(3)], [j, i + 1, Integer(5)],
                                       [(1, 4), (0, m), (3, 3)]):
        vs.add("call", a, b, Tuple(*map(sp.sympify, lim)), cls="KroneckerDelta")
    for args in itertools.product([i, j, Integer(1), Integer(2)], repeat=3):
        vs.add("call", *args, cls="LeviCivita")
    for args in itertools.permutations(map(Integer, range(1, 5))):
        vs.add("call", *args, cls="LeviCivita")
    for a in [x**2, x*y, 3*x, -2*x, x - pi, x**2 - 1, (x - 1)*x, I*x, 2*x + 4, p*x, r*A, x*(x + 1)]:
        for o in (S.Zero, S.One, Integer(2)):
            vs.add("call", a, o, cls="DiracDelta")
        vs.add("call", a, S.One, cls="Heaviside")
    for a in ARGS[::4]:
        for cls in ONE_ARG:
            vs.add("call", a, cls=cls, evaluate=False)

    for (a, b), c in itertools.product(
            [(7, 2), (12, 5), (30, 11), (100, 7), (253, 113), (1000, 321)],
            [1, 2, 3, 4, 7, 8, 9, 12, 25, 27, 97, 101, 1009, 128, 360, -7, 10007]):
        vs.add("mod", raw(binomial, Integer(a), Integer(b)), Integer(c))
        vs.add("mod", raw(factorial, Integer(a)), Integer(c))
    for a, b in itertools.product([k, m, x, Integer(0), Integer(4)], [k, k + 1, Integer(5), x, m]):
        vs.add("mod", raw(factorial, a), b)
        vs.add("mod", raw(binomial, a, b), Integer(6))
    for a, b in itertools.product([4, 9, 5, 12, n, 5*n + 4, 7*n + 5, 11*n + 6], [5, 7, 11, 2]):
        vs.add("mod", raw(cn.partition, sp.sympify(a)), Integer(b))
    for b, e, c in itertools.product([2, 3, 6, -5], [10**6, 2**70 + 1, 3**50], [7, 12, 97, 36, 1000]):
        vs.add("mod", raw(sp.Pow, Integer(b), Integer(e)), Integer(c))
        vs.add("mod", raw(sp.Pow, Integer(b), raw(sp.Pow, Integer(3), Integer(e % 1000 + 40))), Integer(c))
    # the gcd of small polynomials, and moduli whose terms reduce for ever
    for num in (x + sp.pi, x + E, 2*m*x**3 + sp.pi, x*y + 7*sp.pi, x + 100,
              x*y + y, 6*x + 4, x**2*y, 3*x*(y + 1)):
        for den in (sp.pi/2 - 1, E - 2, sp.pi - 3, sp.sqrt(2) - 1, sp.pi, x,
                  y + 1, 2*x, 6*x*y):
            vs.add("mod", num, den)

    applied = applied_exprs()
    for e in applied:
        vs.add("conjugate", e)
        vs.add("expand_func", e)
        for a in range(1, len(e.args) + 2):
            vs.add("fdiff", e, a)
        for name in sorted(dir(type(e))):
            # (subfactorial's is a Sum that is evaluated at numbers, slowly)
            if name.startswith("_eval_rewrite_as_") and (
                    not isinstance(e, sp.subfactorial) or not e.args[0].is_number):
                vs.add("rewrite", e, target=name[len("_eval_rewrite_as_"):])
        if hasattr(e, "inverse"):
            vs.add("inverse", e)
    for e in applied[::4]:
        for o in (Integer(2), S.NegativeOne, Integer(3), half, n):
            vs.add("pow", e, o)
    for e in [factorial(x), factorial(x + 1)*y, binomial(x, y), binomial(n, k), gamma(x), gamma(x)**2,
              rf(x, k), ff(x, k), rf(x, y), sp.polygamma(n, x), harmonic(n), harmonic(n, x),
              cn.fibonacci(n), cn.bernoulli(n, x), catalan(n), sp.KroneckerDelta(i, j), chebyshevt(n, x),
              chebyshevu(n, x), sp.Heaviside(x), sp.DiracDelta(x - y), sp.uppergamma(x, y),
              sp.lowergamma(x, y), sp.zeta(x), cn.totient(n), sp.LeviCivita(i, j, 3), cn.partition(n),
              LambertW(x), factorial2(n), sp.subfactorial(n), sp.loggamma(x)]:
        for old in (x, n, k, y, i, factorial(x), gamma(x)):
            for new in (Integer(0), Integer(3), Integer(-2), half, z, oo, Float("2.5"), j, 1 + I):
                vs.add("subs", e, old, new)
    for c in (I*x, x*A, r*x, factorial(2*k)/factorial(k), gamma(x + 2)*gamma(1 - x),
              raw(Mul, 2, factorial(x + 3)), binomial(n + 2, 3), rf(x, 4), ff(x + 1, 3)):
        vs.add("expand_func", c)
        vs.add("expand", c, how="expand")


def applied_exprs():
    """Unevaluated applications, for the operations on them."""
    ones = [x, p, r, k, n, x + 1, x + 2, x - 1, 2*x, n - 2, Rational(7, 3), Rational(-5, 2),
            Integer(5), half, x + I]
    out = [raw(HEADS[c], a) for c in ONE_ARG for a in ones]
    out += [raw(HEADS[c], a, b) for c in TWO_ARGS
            for a, b in [(x, y), (n, k), (k, m), (Integer(3), x), (x, Integer(3)), (x + 1, k), (m, Integer(1)),
                         (half, k), (n, r)]]
    out += [raw(LambertW, x), raw(LambertW, x, k), raw(sp.LeviCivita, i, j, 3), raw(cn.motzkin, m)]
    return out


# ---------------------------------------------------------------------------
# evalf

def evalf_vectors(vs):
    points = [Rational(1, 3), Rational(-7, 3), Float("0.1"), Float("-0.001"), Rational(5, 2), Rational(-9, 2),
              Integer(3), Integer(40), Integer(200), Rational(401, 2), Rational(100001, 7), pi, -pi, sqrt(2)*50,
              1 + I, -3 + I/7, Rational(1, 9) - 20*I, -30 - 40*I, 100 + I, I/1000, Integer(10)**12 + half,
              Rational(1, 10**8), 1 + Rational(1, 10**9), 2 - Rational(1, 10**12), -5 + Rational(1, 10**10),
              1 + I/10**9, -3 + I/10**25, Integer(10)**30]
    for cls in ("gamma", "factorial", "loggamma", "digamma", "trigamma", "harmonic", "factorial2",
                "catalan", "fibonacci", "bernoulli", "zeta", "euler", "genocchi", "subfactorial"):
        for a in points:
            if abs(sp.N(a)) < 10**10 or cls == "loggamma" or cls == "gamma" and abs(sp.N(a)) < 10**14:
                for d in (15, 50) if cls in ("gamma", "loggamma") else (15,):
                    vs.add("evalf", raw(HEADS[cls], a), n=d)
    for d in (3, 30, 100, 250):
        for a in points[:8] + points[14:17]:
            vs.add("evalf", raw(gamma, a), n=d)
            vs.add("evalf", raw(sp.digamma, a), n=d)
    pairs = [(half, Rational(1, 3)), (Integer(7), Rational(5, 2)), (Integer(-3), Integer(2)),
             (Rational(-7, 2), Integer(2)), (pi, E), (1 + I, half), (Integer(3), Integer(5)), (Integer(20), pi),
             (Integer(2), 1 + I), (Integer(1), Rational(-7, 3)), (Integer(4), Float("0.25"))]
    for cls, (a, b) in itertools.product(("binomial", "RisingFactorial", "FallingFactorial", "polygamma",
                                          "harmonic", "bernoulli", "lowergamma", "chebyshevt"), pairs):
        vs.add("evalf", raw(HEADS[cls], a, b), n=15)
        vs.add("evalf", raw(HEADS[cls], a, b), n=40)
    zs = [Integer(1), Integer(2), half, Rational(1, 10), Rational(-1, 10), Rational(-1, 4), Rational(-9, 25),
          Rational(-3678, 10000), Rational(-36788, 100000), Integer(-1), -pi, Integer(10), Integer(10)**10,
          Integer(10)**300, Rational(1, 10**20), I, -I, 1 + I, -1 - I/3, half + 3*I, half - 3*I, I/3, -I/3,
          Rational(-2, 5) + I/50, Rational(-3, 10) - I/100, 20 - 7*I, -Integer(10)**6 + I, Float("0.7"),
          Float("-0.367879441171442"), Integer(5), Rational(-1, 1000)]
    for a, b in itertools.product(zs, (0, -1, 1, 3, -2)):
        for d in (15, 40) if b in (0, -1) else (15,):
            vs.add("evalf", raw(LambertW, a, Integer(b)) if b else raw(LambertW, a), n=d)


def fact_exprs():
    ones = [x, p, r, n, k, m, u, ev, od, ni, k + 2, m + 3, Integer(8), Rational(-5, 2)]
    out = [raw(HEADS[c], a) for i1, c in enumerate(ONE_ARG)
           for i2, a in enumerate(ones) if (i1 + i2) % 2]
    out += [raw(HEADS[c], a, b) for i1, c in enumerate(TWO_ARGS) for i2, (a, b) in enumerate(
            [(n, k), (k, m), (x, k), (r, r), (p, p), (Integer(4), k), (half, Integer(3))])
            if (i1 + i2) % 2]
    seen = set()
    return [e for e in out if not (e in seen or seen.add(e))]


def main():
    warnings.simplefilter("ignore")
    vs = el.Vectors(OPS, UNKNOWN)
    heads = {name: c for name, c in HEADS.items() if name != "motzkin"}
    # (the tests check identities at random numbers)
    sp.core.random.seed(1)
    random.seed(1)
    el.test_vectors(vs, el.traced_calls(heads, TEST_FILES, SLOW))
    print(f"{len(vs.out)} vectors from SymPy's tests")
    matrix_vectors(vs)
    print(f"{len(vs.out)} with the matrix")
    evalf_vectors(vs)
    print(f"{len(vs.out)} with evalf")
    el.fact_vectors(vs, fact_exprs())
    print(f"left out {vs.skipped} vectors rsympy or exprenc cannot encode")
    write("comb", vs.out, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
