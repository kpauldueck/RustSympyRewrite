"""Differential vectors for sympy.solvers.pde, the parts of
sympy.solvers.ode.systems that need no matrices, and collect() on functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_pde.py

Writes oracle/diff/core_pde.json, replayed by
crates/rsympy-solvers/tests/diff_pde.rs.
"""

import itertools
import random

from sympy import (Derivative, Eq, Function, Integer, Rational, collect, cos,
                   exp, log, sin, symbols)
from sympy.solvers.ode.systems import _component_division, _eqs2dict
from sympy.solvers.pde import (checkpdesol, classify_pde, pde_separate,
                               pdsolve)

from exprenc import vector, write

a, b, c, x, y, z, t = symbols("a b c x y z t")
f, g, u, X, Y = map(Function, ["f", "g", "u", "X", "Y"])
fxy = f(x, y)
fx = fxy.diff(x)
fy = fxy.diff(y)

HOMOGENEOUS = "1st_linear_constant_coeff_homogeneous"
# (The other hints need solve, dsolve or integrate.)
HINTS = ["default", HOMOGENEOUS, "no_such_hint", "all_Integral"]


def pdes():
    coeffs = [Integer(1), Integer(-3), Rational(2, 3), a, a + b]
    for p, q, r in itertools.product(coeffs[1:4], coeffs[2:], coeffs[2:4]):
        yield p*fx + q*fy + r*fxy
    for e in [x, exp(x + y), -sin(x)*y, a, g(x), log(y) + 1]:
        yield 2*fx - fy + 3*fxy + e
        yield fx + a*fy + e
        yield (fx + fy)/fxy + 1 + e/fxy
    # variable coefficients
    yield x*fx - y*fy + y**2*fxy - y**2
    yield x**2*fxy + x*fx + x*y*fy
    yield y*x**2*fxy + y*fx + fy
    yield exp(x)**2*fx + y
    yield exp(2*x)*fy + y*fxy - fxy
    yield g(x)*fx + cos(y)*fy - fxy
    # a power of f(x, y) to remove
    yield fxy**2*fx + 2*fxy**2*fy + fxy**3
    yield fxy**2*fx + 2*fxy*fy + fxy**3
    yield fxy**a*fx + fxy**a*fy + fxy**(a + 1)
    yield fx/fxy + 2*fy/fxy + 4
    # nonlinear, only one derivative, products to expand
    yield fx**2 + fy
    yield fx*fy + fxy
    yield 3*fx + fxy
    yield fy + fxy + x
    yield (fx + fy)*(1 + a) + fxy
    yield (x + 1)*(fx + 2*fxy)
    # other orders
    yield fxy + x
    yield fxy.diff(x, 2) + fxy.diff(y, 2)
    yield fxy.diff(x, y) + fxy
    # derivatives of more than f, and of other functions
    yield Derivative(fxy*x, x) + fy
    yield Derivative(fxy + g(x), x) + fy
    yield fx + g(x, y).diff(y)
    yield x + y
    yield f(x).diff(x) + f(x)
    yield f(x, y, z).diff(x) + f(x, y, z).diff(y)


def systems():
    names = [Function(n)(t) for n in ("f", "g", "h", "k", "p", "q")]
    rng = random.Random(5)
    for _ in range(40):
        n = rng.randint(1, 6)
        fs = names[:n]
        eqs = []
        for i, fi in enumerate(fs):
            # (one other function at most: the edges come from a set)
            j = rng.randrange(n + 1)
            rhs = Integer(rng.randint(-2, 2))*fi + rng.choice([0, t])
            if j < n:
                rhs += rng.choice([2, t])*fs[j]
            eqs.append(Eq(fi.diff(t), rhs, evaluate=False))
        rng.shuffle(eqs)
        yield eqs, fs


def eqs2dict(eqs, funcs):
    eqsmap, eqsorig = _eqs2dict(eqs, funcs)
    return ({k: list(v) for k, v in eqsmap.items()}, eqsorig)


def main():
    vectors = []

    def put(op, args, fn, **params):
        vectors.append(vector(op, args, fn, **params))

    def solve(eq, hint):
        return pdsolve(eq, hint=hint)

    for eq in pdes():
        put("classify", [eq], lambda e: classify_pde(e, dict=True))
        put("classify", [Eq(eq, 0, evaluate=False)],
            lambda e: classify_pde(e, dict=True))
        put("classify_eq", [Eq(eq, x, evaluate=False)], classify_pde)
        put("classify_func", [eq, fxy], classify_pde)
        try:
            found = classify_pde(eq)
        except Exception:  # noqa: BLE001: pdsolve raises it as well
            found = ()
        for hint in HINTS:
            if hint in (HOMOGENEOUS, "no_such_hint") or found in (
                    (), (HOMOGENEOUS,)):
                put("pdsolve", [eq, hint], solve)
    for eq in [fx + fy + fxy, a*fx + 2*fy]:
        put("pdsolve_func", [eq, fxy, g(x)],
            lambda e, func, s: pdsolve(e, func, solvefun=s.func))
        put("pdsolve_func", [eq, g(x, y), g(x)],
            lambda e, func, s: pdsolve(e, func, solvefun=s.func))

    # the paths of checkpdesol and pde_separate that end before simplify
    eq = x*fxy + fx + 3*fy
    for sol in [Eq(fxy - g(x), 0), Eq(fxy**2, x), x + y]:
        put("checkpdesol", [eq, sol],
            lambda e, s: checkpdesol(e, s, solve_for_func=False)[0]
            if not isinstance(s, Eq) else checkpdesol(e, s, solve_for_func=False))
    wave = Eq(u(x, y).diff(x), u(x, y).diff(y))
    for seps, strategy in itertools.product(
            [[X(x), Y(y)], [X(x), Y(z)], [X(x)], [X(x), Y(x)], [X(x, y), Y(y)],
             []], ["mul", "add", "div"]):
        put("separate", [wave, u(x, y), seps, strategy], pde_separate)
    for e in [Integer(0), u(x, y), u(x, y).diff(x)*Derivative(u(x, y), y)]:
        for strategy in ["mul", "add"]:
            put("separate", [e, u(x, y), [X(x), Y(y)], strategy], pde_separate)

    exprs = [
        2*fx + a*fx + b*fxy + fxy, fx*fxy + x*fxy**2 + a*fxy**2 + x,
        a*g(x)**2 + b*g(x)**2 + g(x)*a + g(x), exp(a*x)*b + exp(a*x)*c + x,
        fxy.diff(x, 2)*a + fxy.diff(x, 2) + fxy, x*(a*fxy + b*fxy),
        (a*fxy + b*fxy)**2, g(x).diff(x)*a + g(x).diff(x)*b + g(x)*a,
        a*g(x)**Rational(1, 2) + b*g(x)**Rational(1, 2), sin(g(x))*a + g(x)*b,
        a*exp(2*x) + b*exp(2*x) + c*exp(x) + a*exp(x),
        a*fx**2 + b*fx**2 + a*fx, g(x)**a*b + g(x)**a*c,
    ]
    syms = [[fxy], [g(x)], [fx], [fxy, fx], [g(x), a], [exp(x)], [exp(a*x)],
            [g(x).diff(x)], [2*g(x)], [exp(2*x), exp(x)]]
    for e, s, exact in itertools.product(exprs, syms, [False, True]):
        put("collect", [e, s], lambda e, s: collect(e, s, exact=exact),
            exact=exact)

    for eqs, fs in systems():
        put("eqs2dict", [eqs, fs], eqs2dict)
        put("component_division", [eqs, fs],
            lambda eqs, fs: _component_division(eqs, fs, t))

    write("pde", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
