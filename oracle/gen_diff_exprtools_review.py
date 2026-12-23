"""Differential vectors for rsympy-core's `sympy.core.exprtools` on odd
input: what the review of the port against exprtools.py turned up.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_exprtools_review.py

Writes oracle/diff/core_exprtools_review.json, replayed by
crates/rsympy-core/tests/diff_exprtools.rs. Covers univariate polynomials in
`_monotonic_sign`; coefficients and exponents that are infinite or NaN;
objects that are not Exprs, alone and inside a sum; unevaluated input; and
`fraction(exact=True)`. The helpers and the encoding are those of
gen_diff_exprtools.py.
"""

import random
import warnings

from sympy import (Add, Eq, Expr, FiniteSet, Float, I, Integer, Lambda, Mul,
                   Pow, Rational, S, Symbol, Tuple, false, nan, oo,
                   preorder_traversal, sqrt, true, zoo)
from sympy.core.exprtools import (Factors, Term, _mask_nc, _monotonic_sign,
                                  decompose_power, factor_terms, gcd_terms)
from sympy.simplify.radsimp import fraction as radsimp_fraction

from exprenc import write
from gen_diff_exprtools import (A, B, FLAGS2, FLAGS3, FLAGS4, a, cmo,
                                dummy_vector, factors, fout, fresh, half, k,
                                n, ne, nk, nn, np_, p, pe, pk, pro, third,
                                tout, vec, x, y, z, zr)


def main():
    warnings.simplefilter("ignore")  # non-Expr arguments, on purpose
    rng = random.Random(8)
    vectors = []

    def tv(op, args, fn, make=vec, **params):
        try:
            v = make(op, args, fn, **params)
        except (AttributeError, IndexError, KeyError, TypeError,
                ValueError):
            return  # the arguments do not survive the encoding
        if v is not None:
            vectors.append(v)

    # _monotonic_sign of a polynomial in one symbol
    signed = [
        p, n, nn, np_, pk, nk, x, zr, pro, cmo, pe, ne,
        Symbol("nne", nonnegative=True, even=True),
        Symbol("nni", integer=True, nonnegative=True),
        Symbol("npi", integer=True, nonpositive=True)]
    coefs = [Integer(i) for i in (1, -1, 2, -2, 3, -3, 4, -4, 5, 7, -12)] + [
        half, -half, third, Rational(-7, 4), Float("1.5"), Float("-0.5")]

    def c():
        return rng.choice(coefs)

    def polynomial(s):
        kind = rng.randrange(6)
        if kind == 0:
            return Add(*[c() * s**i for i in range(rng.randint(2, 5))
                         if i < 2 or rng.random() < 0.6])
        if kind == 1:
            return Add(c(), c() * (s + c())**rng.randint(1, 3), c() * s)
        if kind == 2:
            return c() * (s + c()) * (s + c()) * (s + c()) + c()
        if kind == 3:
            return Add(c(), Mul(c(), s + 1, evaluate=False), c() * s,
                       evaluate=False)
        if kind == 4:
            return (s**2 + c())**2 + c() * s + c()
        return c() * (s + c())**2 * (s**2 - c()) + c()

    for _ in range(1000):
        tv("_monotonic_sign", [polynomial(rng.choice(signed))],
           _monotonic_sign, dummy_vector)

    # everything else, on random and on odd expressions
    numbers = [Integer(i) for i in (0, 1, -1, 2, -2, 3, 6, -9, 12)] + [
        half, -half, third, Rational(-3, 4), Float("1.5"), Float("-0.5"),
        Float("1.0"), oo, -oo, nan, zoo]
    leaves = [x, y, z, a, p, n, k, nn, np_, A, B]
    exps = [Integer(2), Integer(3), Integer(-1), Integer(-2), half, -half,
            third, Rational(-5, 3), x, y, -y, 2 * y, -2 * y, y / 2, y + 1,
            2 * y - 3, k, 2 * k, -k, x * y, p, -p, n, 2 * p]

    def expr(depth):
        c = rng.random()
        if depth == 0 or c < 0.15:
            pool = leaves if rng.random() < 0.7 else (
                numbers if rng.random() < 0.15 else numbers[1:16])
            return rng.choice(pool)
        evaluate = rng.random() > 0.15
        if c < 0.5:
            return Add(*[expr(depth - 1) for _ in range(rng.randint(2, 4))],
                       evaluate=evaluate)
        if c < 0.8:
            return Mul(*[expr(depth - 1) for _ in range(rng.randint(2, 3))],
                       evaluate=evaluate)
        return Pow(expr(depth - 1), rng.choice(exps), evaluate=evaluate)

    def small(e):
        return sum(1 for _ in preorder_traversal(e)) < 40

    def with_tuple(*args):
        return Add(*args, Tuple(Integer(-9), I), evaluate=False)

    odd = [
        S.Zero, S.One, oo, -oo, zoo, nan, false, true, x < y, Tuple(),
        Tuple(-1, 1), Tuple(1, 2), Tuple(1), Tuple(-1), Tuple(I, x),
        Tuple(x, -1), Tuple(x, 1), Tuple(x, y), Tuple(x, 2 * x + 2),
        FiniteSet(x, 1), Lambda(x, 2 * x + 2), S.EmptySet, Eq(2 * x + 2, y),
        S.IdentityFunction, with_tuple(x, y), with_tuple(x, 2 * n),
        with_tuple(A, x * B), x * y, x**oo, x**nan, oo * x, x + oo, n - oo * A]
    exprs = odd + [e for e in (expr(rng.choice((1, 2, 3))) for _ in range(120))
                   if small(e)]

    def result(r):
        if isinstance(r, tuple):
            return tuple(map(fout, r))
        return r if isinstance(r, bool) else fout(r)

    def term_result(r):
        return r if isinstance(r, bool) else tout(r)

    def apply(a, name, b):
        return a == b if name == "eq" else getattr(a, name)(b)

    for e in exprs:
        ra, cl, fr, si = rng.choice(FLAGS4)
        tv("factor_terms", [e], lambda e: factor_terms(
            e, radical=ra, clear=cl, fraction=fr, sign=si),
            radical=ra, clear=cl, fraction=fr, sign=si)
        ip, cl, fr = rng.choice(FLAGS3)
        tv("gcd_terms", [e], lambda e: gcd_terms(
            e, isprimitive=ip, clear=cl, fraction=fr),
            isprimitive=ip, clear=cl, fraction=fr)
        for ra, cl in FLAGS2[:2]:
            tv("as_content_primitive", [e],
               lambda e: e.as_content_primitive(radical=ra, clear=cl),
               radical=ra, clear=cl)
        tv("primitive", [e], lambda e: e.primitive())
        tv("as_powers_dict", [e], lambda e: dict(e.as_powers_dict()))
        tv("Factors", [e], lambda e: fout(Factors(e)))
        tv("Factors_as_expr", [e], lambda e: Factors(e).as_expr())
        tv("Term", [e], lambda e: tout(Term(e)))
        tv("Term_as_expr", [e], lambda e: Term(e).as_expr())
        tv("decompose_power", [e], decompose_power)
        tv("_mask_nc", [e], lambda e: _mask_nc(e, None), dummy_vector,
           name=None)
        for exact in (False, True):
            tv("fraction", [e], lambda e: radsimp_fraction(e, exact=exact),
               exact=exact)
        others = [rng.choice(numbers), expr(1), e, zoo, x]
        others += [arg for arg in e.args if isinstance(arg, Expr)][:2]
        if isinstance(e, Expr) and not e.has(Tuple, Lambda):
            others += [-e, e + 1, 2 * e]
        for o in others:
            tv("extract_multiplicatively", [e, o],
               lambda e, o: e.extract_multiplicatively(o))
            tv("extract_additively", [e, o],
               lambda e, o: e.extract_additively(o))
            name = rng.choice(["mul", "normal", "div", "quo", "rem", "gcd",
                               "lcm", "eq"])
            tv("Factors_" + name, [e, o],
               lambda e, o: result(apply(Factors(e), name, Factors(o))))
            tv("Factors_" + name + "_expr", [e, o],
               lambda e, o: result(apply(Factors(e), name, o)))
            name = rng.choice(["mul", "quo", "gcd", "lcm", "eq"])
            tv("Term_" + name, [e, o],
               lambda e, o: term_result(apply(Term(e), name, Term(o))))

    # Factors of dicts with odd keys and exponents
    keys = [x, y, z, S.NegativeOne, S.One, I, Integer(2), S.Zero, Float("1.0"),
            Float("-1.0"), A, x + 1, half, -x, sqrt(2), x**2, nan, oo]
    exponents = [0, 1, -1, 2, S.Zero, S.One, S.NegativeOne, half, -half, third,
                 Rational(5, 2), Float("2.0"), x, -x, x + 1, 2 * x + 3, y,
                 2 * y, oo, -oo, nan, zoo, I, k, Integer(4), p, n]

    def some(pool, most):
        return {key: rng.choice(exponents)
                for key in rng.sample(pool, rng.randint(1, most))}

    for _ in range(120):
        d1 = some(keys, 4)
        d2 = some(list(d1) + keys[:3], 3)
        tv("Factors_dict", [d1], lambda d: fout(Factors(fresh(d))))
        tv("Factors_dict_as_expr", [d1], lambda d: Factors(fresh(d)).as_expr())
        for name in ["mul", "normal", "div", "quo", "rem", "gcd", "lcm", "eq"]:
            tv("Factors_" + name, [d1, d2],
               lambda e, o: result(apply(factors(e), name, factors(o))))

    write("exprtools_review", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
