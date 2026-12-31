"""Differential vectors for Groebner bases, algebraic roots and what is built on them.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_polyrest.py

Writes oracle/diff/core_polyrest.json, replayed by
crates/rsympy-core/tests/diff_polyrest.rs. Covers `groebner` with both
algorithms, `GroebnerBasis` and `fglm`, `reduced`, `ratsimpmodprime`,
`trigsimp(method='groebner')`, `CRootOf`, `RootSum`, `real_roots`,
`nroots`, `count_roots`, `intervals`, `to_rational_coeffs`, quintics,
`apart(full=True)` and minimal polynomials of roots. A vector is one line
of Python, as in oracle/gen_diff_polys.py, whose helpers this uses.
"""

import random
import signal

from sympy.polys import polyroots, polytools, rootoftools
from sympy.polys.numberfields.minpoly import minimal_polynomial
from sympy.simplify.ratsimp import ratsimpmodprime

import gen_diff_polys as polys
from exprenc import write

rng = random.Random(1)

# (diff_polyrest.rs has its own copy)
polys.LOCALS.update(
    ratsimpmodprime=ratsimpmodprime, minimal_polynomial=minimal_polynomial,
    to_rational_coeffs=polytools.to_rational_coeffs, roots_quintic=polyroots.roots_quintic,
    roots_cyclotomic=polyroots.roots_cyclotomic, preprocess_roots=polyroots.preprocess_roots,
    rootof=rootoftools.rootof,
)

IDEALS = (
    "x**2 + 2*x*y**2, x*y + 2*y**3 - 1", "x - z**2, y - z**3", "x**2 + y + z - 1, x + y**2 + z - 1, x + y + z**2 - 1",
    "x*y - 2*y, 2*y**2 - x**2", "x**3 - 2*x*y, x**2*y - 2*y**2 + x", "x + y + z, x*y + y*z + z*x, x*y*z - 1",
    "x**2 + y**2 - 1, x*y - Rational(1, 4)", "1.5*x + y, x - y**2", "x**2 - 1, x + 1", "x, x + 1", "x**2 + 2*x + 1", "0, x*y", "x*y - 1, x**2 + y**2 - 4",
    "a*x + y, x*y - a", "2*x - y**2, 3*x*y - 6",
)
POLYS = (
    "x**5 - x + 1", "x**3 - x - 1", "x**5 + x**2 + 1", "x**4 - 2", "x**6 - 3*x**2 + 1", "x**5 - 2", "3*x**5 - 7*x**3 + 2", "x**7 - x**3 - 5*x + 1",
    "(x**3 - 2)*(x**2 - 3)", "(x - 1)**2*(x**3 + x + 1)", "x**4 + x**3 + 1", "2*x**4 - 4*x + 1", "x**8 + x + 7", "x**3 - 100*x + 1", "x**5 + 11*x + 7",
)
IRRATIONAL = (
    "x**2 - sqrt(2)", "sqrt(2)*x**3 + x - 1", "x**3 - sqrt(2)*x + 1", "x**2 - sqrt(2)*x - 1", "sqrt(3)*x**4 - x - sqrt(2)", "x**2 - (1 + sqrt(2))**2", "x**5 - sqrt(2)*x + 1",
)
QUINTICS = (
    "x**5 - 5*x + 12", "x**5 + 15*x + 12", "x**5 + 20*x + 32", "x**5 - 2", "x**5 + 5*x**3 + 5*x + 3", "x**5 - x + 1", "x**5 - 110*x**3 - 55*x**2 + 2310*x + 979",
    "x**5 + 300*x + 610", "x**5 + 11*x + 44",
)
SHIFTED = (
    "x**2 - 2*sqrt(2)*x + 1", "x**3 + 3*sqrt(2)*x**2 + 6*x", "x**2 - sqrt(2)", "x**4 - 4*sqrt(3)*x**3 + 1", "x**2 + 2*sqrt(2)*x + 4", "x**3 - sqrt(2)*x**2 + x - sqrt(2)", "sqrt(2)*x**2 + x + sqrt(2)",
)


def small(gens, degree, terms):
    return polys.poly(gens, degree, terms, "Z")


def groebner():
    for f in IDEALS:
        for o in ("lex", "grlex", "grevlex"):
            yield f"groebner([{f}], x, y, z, order='{o}').exprs"
            yield f"groebner([{f}], x, y, z, order='{o}', method='f5b').exprs"
        yield f"groebner([{f}])"
        yield f"groebner([{f}], y, x, field=True).exprs"
        yield f"groebner([{f}], x, y).is_zero_dimensional"
        yield f"groebner([{f}], x, y, modulus=7).exprs"
        yield f"groebner([{f}], x, y, order='grlex').contains(x**2 - y)"
        yield f"groebner([{f}], x, y).reduce(x**3*y + y**2 + 1)"
        yield f"groebner([{f}], x, y, order='grevlex').fglm('lex').exprs"
        yield f"reduced(x**3 + x*y**2 + 2, [{f}], x, y)"
        yield f"reduced(x**3 + x*y**2 + 2, [{f}], x, y, order='grlex', polys=True)"
    for _ in range(25):
        f = ", ".join(small("xy", 2, 3) for _ in range(2))
        yield f"groebner([{f}], x, y).exprs"
        yield f"groebner([{f}], x, y, order='grlex', method='f5b').exprs"
        yield f"groebner([{f}], x, y, order='grevlex').fglm('lex').exprs"


def simplified():
    for g in ("x**2 + y**2 - 1", "x*y - 1", "x**2 - y, y**2 - x", "x + y - 1"):
        for o in ("", ", order='lex'", ", order='grlex'", ", quick=False", ", polynomial=True"):
            for f in ("(x**4 - y**4)/(x**2 - y**2)", "x**2/(1 - y**2)", "(x**3 + x*y**2)/(x + y)", "x**4 + 2*x**2*y**2 + y**4 + x", "(1 - y)/(x*y + x)", "a*x**2 + a*y**2"):
                yield f"ratsimpmodprime({f}, [{g}], x, y{o})"
    for f in ("sin(x)**2 + cos(x)**2", "sin(x)**4 - cos(x)**4", "sin(x)/cos(x)", "(1 - cos(x)**2)/sin(x)", "sin(2*x)/cos(x)", "sinh(x)**2 - cosh(x)**2", "tan(x)*cos(x) + sin(x)", "cos(x)**2*y + sin(x)**2*y", "sin(x)*sin(y) - cos(x)*cos(y)"):
        yield f"trigsimp({f}, method='groebner')"
        yield f"trigsimp({f}, method='groebner', hints=[2])"


def roots():
    for f in POLYS:
        for i in (0, -1):
            yield f"rootof({f}, {i})"
            yield f"rootof({f}, {i}).eval_rational(n=5)"
        yield f"rootof({f}, -1).evalf(20)"
        for o in ("", ", multiple=False", ", radicals=False"):
            yield f"real_roots({f}{o})"
        yield f"Poly({f}).all_roots(radicals=False)"
        yield f"Poly({f}).nroots(n=12)"
        yield f"nroots({f}, n=25, maxsteps=100)"
        yield f"count_roots({f})"
        yield f"count_roots({f}, 0, 2)"
        yield f"count_roots({f}, 0, 2 + 2*I)"
        yield f"intervals({f})"
        yield f"intervals({f}, eps=Rational(1, 100))"
        yield f"intervals({f}, all=True)"
        yield f"intervals({f}, sqf=True, inf=0)"
        yield f"RootSum({f}).evalf(8)"
        yield f"RootSum({f}, Lambda(t, 1/(t**2 + 3)))"
        yield f"minimal_polynomial(rootof({f}, -1) + 1, x)"
    for f in ("x**4 - 2", "x**3 - 2", "x**5 - 2", "x**5 - x + 1"):
        yield f"RootSum({f}, Lambda(t, t*exp(t*y))).doit()"
    for f in IRRATIONAL:
        yield f"real_roots({f}, x)"
        yield f"real_roots({f}, x, multiple=False)"
        yield f"count_roots(Poly({f}, x, extension=True))"
        yield f"Poly({f}, x).nroots()"
    for f in SHIFTED:
        yield f"to_rational_coeffs(Poly({f}, x, domain='EX'))"
        yield f"factor({f})"
        yield f"roots({f}, x)"
    for f in QUINTICS:
        yield f"roots_quintic(Poly({f}, x))"
        # a root itself is too long to keep
        yield f"roots_quintic(Poly({f}, x))[3].count_ops()"
        yield f"roots_quintic(Poly({f}, x))[2].evalf(12)"
        yield f"roots({f}, x)"
        yield f"preprocess_roots(Poly({f}, x))"
    for n in (3, 5, 7, 9, 12):
        yield f"roots_cyclotomic(Poly(cyclotomic_poly({n}, x), x))"
        yield f"roots_cyclotomic(Poly(cyclotomic_poly({n}, x), x), factor=True)"


def fractions():
    for f in ("1/(x**2 + 1)", "1/(x**3 - x)", "x/(x**2 - 2)**2", "(x + 1)/(x**4 - 1)", "1/(x**3 - 2)", "1/(x**2 + a*x + b)", "x**5/(x**2 - x - 1)"):
        yield f"apart({f}, x, full=True).doit()"
    yield from ("apart(Matrix([[1/(x**2 - 1), x], [0, 1/(x**2 + x)]]), x).tolist()", "apart(Eq(1/(x**2 - 1), 1/(x**2 + x)), x)")


def codes():
    yield from groebner()
    yield from simplified()
    yield from roots()
    yield from fractions()


def main():
    signal.signal(signal.SIGALRM, lambda *_: None)
    vectors = [v for c in dict.fromkeys(codes()) if (v := polys.run(c)) is not None]
    write("polyrest", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
