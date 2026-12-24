"""Vectors for sympy.solvers' simplex, inequalities, polysys and recurr
(crates/rsympy-solvers/tests/diff_systems.rs).

An op is the full name of a function; its two arguments are the tuple of
positional and the dict of keyword arguments. Three files:

    core_simplex.json   simplex.py
    core_systems.json   the other three; many of these wait for Poly,
                        simplify, ..., and test the code around those as soon
                        as they are there
    core_combsimp.json  combsimp, hypersimp and hypersimilar, which recurr
                        calls
"""

import random
import sys

import sympy as sp
from sympy import (Abs, Eq, Function, Ge, Gt, I, Integer, Interval, Le, Lt, Mul,
                   Ne, Piecewise, Rational, S, Symbol, binomial, catalan, exp,
                   factorial, ff, gamma, harmonic, log, oo, pi, rf, sin, sqrt,
                   symbols, zoo)
from sympy.solvers import inequalities, polysys, recurr, simplex

from exprenc import dec, enc, vector, write

x, y, z = symbols("x y z")
xr, yr = symbols("x y", real=True)
n, k = symbols("n k", integer=True)
m = Symbol("m")
a, b, c = symbols("a b c")
u, v = Function("u"), Function("v")


def fresh(o):
    """A copy with no cached facts (`vector` does so at the top only)."""
    if isinstance(o, sp.Basic):
        return dec(enc(o))
    if isinstance(o, (list, tuple)):
        return type(o)(fresh(i) for i in o)
    if isinstance(o, dict):
        return {fresh(i): fresh(j) for i, j in o.items()}
    return o


def names(o):
    """The answer of _rel_as_nonpos with a Symbol for each Dummy (the Rust
    side does the same)."""
    if isinstance(o, (list, tuple)):
        return type(o)(names(i) for i in o)
    if isinstance(o, dict):
        return {i: names(j) for i, j in o.items()}
    if isinstance(o, sp.Basic):
        return o.xreplace({d: Symbol(d.name) for d in o.atoms(sp.Dummy)})
    return o


def call(mod, name, *args, **kw):
    def fn(args, kw):
        r = getattr(mod, name)(*fresh(args), **{i: fresh(j) for i, j in kw.items()})
        if name == "_rel_as_nonpos":
            return names(r)
        if name == "rsolve_hyper" and isinstance(r, tuple):
            # the order of a set
            return r[0], sorted(r[1], key=str)
        return r
    return vector(f"{mod.__name__}.{name}", [args, kw], fn)


def simplex_vectors():
    rnd = random.Random(5)
    out = []

    def add(*args, **kw):
        out.append(call(simplex, *args, **kw))

    def num(kind=0):
        i = rnd.randint(-4, 6)
        if kind == 1:
            return Rational(i, rnd.randint(1, 4))
        if kind == 2:
            return i / 4
        return i

    def mat(r, cols, kind=0):
        return [[num(kind) for _ in range(cols)] for _ in range(r)]

    # _simplex
    for i in range(60):
        r, w, kind = rnd.randint(1, 3), rnd.randint(1, 3), i % 3
        args = [mat(r, w, kind), [num(kind) for _ in range(r)],
                [[num(kind) for _ in range(w)]]]
        if i % 4 == 1:
            args.append([num(kind)])
        add("_simplex", *args, **({"dual": True} if i % 5 == 2 else {}))
    add("_simplex", [[1, 1]], [2], [[1, x]])
    add("_simplex", [[1, 1]], [2], [[I, 1]])
    add("_simplex", [[1, 1]], [2, 3], [[1, 1]])
    add("_simplex", [[1, 1]], [2], [[1, 1, 1]])
    add("_simplex", [[1, 1]], [2], [[1, 1]], [1, 2])
    add("_simplex", [[0, 0]], [0], [[0, 0]])
    add("_simplex", [[pi, 1]], [2], [[-sqrt(2), -1]])

    # linprog and show_linprog
    bounds = [None, (0, 5), (None, 3), (-2, None), [(0, 4), (None, 3)],
              [(None, None), (-1, 1)], {0: (1, 2)}, {1: (None, None)},
              [(0, None), (0, None)], [(3, 1), (0, 1)], {5: (1, 2)}, [], {},
              (0, None), (None, None), [(1, 1), (2, 2)], [(0, 1)], (3, 1)]
    for i in range(108):
        kind = i % 3
        kw = {}
        how = i % 4
        r = rnd.randint(1, 3)
        if how != 1:
            kw["A"] = mat(r, 2, kind)
            kw["b"] = [num(kind) for _ in range(r)]
        if how in (1, 2):
            kw["A_eq"] = mat(1, 2, kind)
            kw["b_eq"] = [num(kind)]
        kw["bounds"] = bounds[(i // 2) % len(bounds)]
        c = [num(kind), num(kind)]
        add("linprog", c, **kw)
        if i % 4 == 0:
            add("show_linprog", c, **kw)
    add("linprog", [1, 2])
    add("linprog", [1, 2], A=[[1, 1]])
    add("linprog", [1, 2], b=[1])
    add("linprog", [1, 2], A_eq=[[1, 1]])
    add("linprog", [1, 2], bounds=(1, 2))
    add("linprog", [1, 2], [], [], bounds=(1, 2))
    add("show_linprog", [1, 2], [[1, 1]], [4])
    add("show_linprog", [1, 2], [[1, 1]], [4], [[1, 2]], [3], (1, 2))
    add("show_linprog", [1, 2], [[1, 1]], [4], bounds=[(0, None), (None, 3)])
    add("show_linprog", [1, 2])

    # _primal_dual
    for i in range(24):
        r, w, kind = rnd.randint(1, 3), rnd.randint(1, 3), i % 3
        args = [mat(r, w, kind), [num(kind) for _ in range(r)],
                [[num(kind) for _ in range(w)]]]
        if i % 2:
            args.append([num(kind)])
        add("_primal_dual", args, **({"factor": False} if i % 3 == 0 else {}))
    add("_primal_dual", [])
    add("_primal_dual", [[1, 2], [3]])

    # _rel_as_nonpos: with two free symbols, the order of a set decides which
    # of them gets the name z1
    for constr, syms in [
            ([x >= 0], [x]), ([Eq(x, 2)], [x]),
            ([x + y <= 3, x >= 0, y >= 0], [x, y]), ([], []), ([], [x]),
            ([sp.true], [x]), ([sp.false], [x]), ([x >= 0, sp.false], [x]),
            ([x < 1], [x]), ([Ne(x, 1)], [x]), ([x >= 1, x <= 4], [x]),
            ([x**2 <= 1], [x]), ([a*x <= 1], [x]), ([x], [x]),
            ([x >= 3, x <= 1], [x]), ([x >= 2, x >= 1], [x]),
            ([2*x >= 3, 3*x <= 9], [x]), ([-x <= -3], [x]),
            ([x >= a], [x]), ([x <= oo], [x]), ([x >= -oo], [x]),
            ([Eq(x + y, 3), x >= 1, y >= 0], [x, y])]:
        add("_rel_as_nonpos", constr, syms)

    # lpmin, lpmax, _lp
    fs = [x + y, x - y, -x, 2*x + 3*y + 1, S(3), x, x/2 - y/3 + z]
    cs = [[x >= 0, y >= 0, x + y <= 4], [x <= 3, y <= 5], [x >= -2, y >= 1],
          [x + 2*y <= 8, 3*x + y <= 9, x >= 0, y >= 0],
          [Eq(x + y, 4), x >= 1, y >= 1], [Eq(x, 3), Eq(y, 2)], [],
          [x >= 1, x <= 0], [x + y >= 2, x + y <= 6, x - y <= 1, y - x <= 1],
          [x + y + z <= 5, x >= 0, y >= 0, z >= 0],
          [x >= 0, y >= 0, 2*x + y >= 3, x + 3*y >= 4],
          [x >= -3, x <= -1, y >= -5, y <= -2],
          [x <= Rational(1, 3), y <= 2.5, x >= 0, y >= 0.5]]
    for f in fs:
        for i, con in enumerate(cs):
            if f in (x + y, 3) and i in (4, 8) or f == x + y and i == 12:
                # more than one optimum, or a sum of Floats: the order of a
                # set decides
                continue
            add("lpmin", f, con)
            add("lpmax", f, con)
    for how in ("min", "max", "MIN", "x"):
        add("_lp", how, x + y, cs[0])
    add("lpmin", x*y, [x >= 0, y >= 0])
    add("lpmin", x**2, [x >= 0])
    add("lpmin", x, [x > 0])
    add("lpmin", x, [Ne(x, 0)])
    add("lpmin", x, [x**2 >= 0])
    add("lpmin", x, x >= 3)
    add("lpmin", x, [sp.true])
    add("lpmin", x, [sp.false])
    add("lpmin", x, [x >= a, a >= 2])
    add("lpmax", x, [x <= sqrt(2), x >= 0])
    return out


def systems_vectors():
    out = []

    def ineq(*args, **kw):
        out.append(call(inequalities, *args, **kw))

    def poly(*args, **kw):
        out.append(call(polysys, *args, **kw))

    def rec(*args, **kw):
        out.append(call(recurr, *args, **kw))

    ends = [S(0), S(1), S(-3), Rational(1, 2), pi, oo, -oo, a,
            Symbol("p", positive=True), Symbol("q", negative=True),
            Symbol("r", extended_real=True), sqrt(2), S(2.5)]
    for p in ends:
        for q in ends:
            ineq("_pt", p, q)

    # _solve_inequality
    rels = [x < 3, 2*x > 4, -x <= 5, x + 1 >= x, a*x < 2, a*x + b > 0,
            Eq(2*x, 4), Ne(3*x, 1), x/3 - 1 < y, x**2 < 4, x**2 + x > 2,
            1/x < 2, 1/x > 0, x*y > 1, 3 > x, exp(x) < 2, x < oo, x > -oo,
            Eq(x, x**2), Ne(1/x, 0), sqrt(x) < 1, 1.5*x > 3, x - pi < 0,
            I*x < 2, x*(x + 1) < x**2, Abs(x) < 3, y < 1]
    P = Symbol("P", positive=True)
    N = Symbol("N", negative=True)
    for r in rels:
        ineq("_solve_inequality", r, x)
        ineq("_solve_inequality", r, x, linear=True)
    for r in [P*x < 2, N*x < 2, P*x + a >= b, N*x - 1 <= P, x/P > 1, x/N > 1]:
        ineq("_solve_inequality", r, x)
        ineq("_solve_inequality", r, x, linear=True)

    # reduce_inequalities
    systems = [x < 3, [x < 3, x > 1], [], [sp.true], [sp.false], [x < 3, sp.true],
               [x < 3, sp.false], [Eq(x, 3)], [x**2 - 1, x >= 0], [Eq(x, 3), x < 5],
               [x < 3, y > 2], [x + y < 3], [Ne(x, 0)], [x > 1, x > 2],
               [x**2 <= 4], [x**2 <= 4, x > 0], [1/x > 1], [Abs(x) <= 2],
               [Abs(x - 1) + x > 3], [x + 1 > x], [x < oo], [x*y > 1, x > 1],
               [3 < x], [x**3 - x > 0], [x**4 < 1, Ne(x, 0)],
               [sin(x) > 0], [exp(x) < 1], [2*x + 3 <= 7]]
    for s in systems:
        ineq("reduce_inequalities", s)
        ineq("reduce_inequalities", s, [x])
        ineq("reduce_inequalities", s, x)
    ineq("reduce_inequalities", [xr < 3, xr**2 > 1])
    ineq("reduce_inequalities", [xr < 3, x > 1])
    ineq("reduce_inequalities", [x < 3], [1])
    ineq("reduce_inequalities", [x < 3], [x + 1])
    ineq("reduce_inequalities", [x < 3], [y])
    ineq("reduce_inequalities", [x < 3], [])
    ineq("reduce_inequalities", [n < 3])
    for e, r in [(Abs(x) - 2, "<"), (Abs(x - 5) - 3, "<="), (Abs(x + 2)*3 - 13, "<"),
                 (Abs(x) + Abs(x - 1) - 4, ">"), (Abs(x)**2 - 4, "<"),
                 (2**Abs(x), "<"), (Abs(x) + 1, "=="), (Abs(x)**-1 - 1, ">")]:
        ineq("reduce_abs_inequality", e, r, xr)
        ineq("reduce_abs_inequality", e.subs(x, xr), r, xr)
        ineq("reduce_abs_inequality", e, r, x)
    ineq("reduce_abs_inequalities",
         [(Abs(3*xr - 5) - 7, "<"), (Abs(xr + 25) - 13, ">")], xr)

    # solve_univariate_inequality
    for r in [x < 3, x >= 2, x**2 < 4, x**2 >= 0, x**2 + 1 < 0, Ne(x, 2),
              Eq(x, 2), 1/x > 0, 1/(x - 1) < x, sin(x) > Rational(1, 2),
              (x - 1)*(x - 2)*(x - 3) > 0, sqrt(x) > 1, sp.true, sp.false,
              x**2 > oo, Abs(x) < 2, exp(x) > 1, log(x) < 1]:
        for kw in ({}, {"relational": False},
                   {"relational": False, "domain": Interval(0, 5)}):
            ineq("solve_univariate_inequality", r, x, **kw)
    ineq("solve_univariate_inequality", x < 3, x, domain=S.Complexes)
    ineq("solve_univariate_inequality", x < 3, Symbol("w", imaginary=True))
    ineq("solve_univariate_inequality", I*x < 3, x)
    for e in [[[x**2 <= 0]], [[x**2 < 4], [x > 5]], [[(x + 1)/(x - 1) > 0]],
              [[x + 2 > 0]], [[(x**2 - 1, "<")]], [[x**2 - 1]], [[1.5*x > 2]]]:
        ineq("reduce_rational_inequalities", e, x)
        ineq("reduce_rational_inequalities", e, x, relational=False)

    # polysys
    for eqs, gens in [
            ([x*y - 1, x - y], [x, y]), ([x**2 + y**2 - 4, x*y - 1], [x, y]),
            ([x**2 - 1, y - x], [x, y]), ([x - 1, x - 2], [x]),
            ([x**2 + 1, x**2 + 1], [x]), ([y - x, y - x - 1], [x, y]),
            ([x + y + z, x*y + y*z + z*x, x*y*z - 1], [x, y, z]),
            ([x*y, x], [x, y]),
            ([2*x - 3, y*Rational(3, 2) - 2*x, z - 5*y], [x, y, z])]:
        poly("solve_poly_system", eqs, *gens)
        poly("solve_poly_system", eqs, *gens, strict=True)
        poly("solve_triangulated", eqs, *gens)
        poly("factor_system", eqs, gens)
        poly("factor_system_cond", eqs, gens)
        poly("factor_system_bool", eqs, gens)
    poly("solve_poly_system", [sin(x), y], x, y)
    poly("solve_poly_system", [], x)
    for eqs, gens in [([], []), ([x], []), ([x*(x - a)], [x]), ([a*x*(x - 1), b*y], [x, y]),
                      ([S(0)], [x]), ([S(1)], [x]), ([a], [x]), ([x**2 - 4, a*b], [x]),
                      ([sin(x)*cos(y) for cos in [sp.cos]], [])]:
        poly("factor_system", eqs, gens)
        poly("factor_system_cond", eqs, gens)
        poly("factor_system_bool", eqs, gens)
        poly("factor_system", eqs)

    # recurr
    for cs, f in [([-1, 1], n), ([-1, 1], S(0)), ([-n**2, n, S(-1), S(1)], n**2),
                  ([1, -2, 1], S(1)), ([n + 1, -n], S(0)), ([-n, 1], S(0)),
                  ([-1, 1], 1/n), ([-1, 1], a*n + b), ([S(2), S(1)], n**3),
                  ([-2*n**3 + n**2 + 2*n - 1, 2*n**3 + n**2 - 6*n], S(0)),
                  ([n*(n + 1), -2*n*(n + 2), n**2], S(0)), ([S(1)], n), ([], n)]:
        cs = [S(i) for i in cs]
        for name in ("rsolve_poly", "rsolve_ratio", "rsolve_hyper"):
            rec(name, cs, f, n)
            rec(name, cs, f, n, symbols=True)
    rec("rsolve_poly", [S(-1), S(1)], n, n, 3, symbols=True)
    rec("rsolve_hyper", [-1, -1, 1], S(0), n)
    rec("rsolve_hyper", [-1, 1], 1 + n, n)
    rec("rsolve_hyper", [-1, 1], factorial(n), n)

    fib = u(n + 2) - u(n + 1) - u(n)
    for f, y_, init in [
            (fib, u(n), None), (fib, u(n), [0, 1]), (fib, u(n), {u(0): 0, u(1): 1}),
            (fib, u(n), {}), (fib, u(n), []), (fib, u(n), {0: a, 1: b}),
            (fib, u(n), {v(0): 1}), (fib, u(n), {x: 1}),
            (u(n) - u(n - 1) - n, u(n), {0: 1}), (Eq(u(n + 1), 2*u(n)), u(n), None),
            (u(n + 1) - (n + 1)*u(n), u(n), {u(0): 1}),
            (u(n)/n - u(n + 1), u(n), None), (u(n) - u(k + 1), u(n), None),
            (u(n)*sin(n) - u(n + 1), u(n), None), (u(n) - sqrt(n)*u(n + 1), u(n), None),
            (u(n) - v(n + 1), u(n), None), (u(n) - u(2*n), u(n), None),
            (u(n) - u(n + x), u(n), None), (u(n) - u(n + S.Half), u(n), None),
            (u(n)**2 - u(n + 1), u(n), None), (u(n)*u(n + 1) - 1, u(n), None),
            (n, u(n), None), (S(0), u(n), None), (u(n), u(n), None),
            (u(n) - u(n + 1) + sin(n), u(n), None),
            (u(n) - u(n + 1) + n + 2**n, u(n), None),
            (u(n) + a*(u(n + 1) + u(n - 1))/2, u(n), None),
            (u(m + 1) - 3*u(m), u(m), {0: 5}), (u(n, k) - u(n + 1, k), u(n, k), None),
            (u(n + 3) - u(n) - binomial(n, 2), u(n), None),
            (u(n) - u(n + 1) + zoo, u(n), None), (u(n) - 1, u(n), None)]:
        rec("rsolve", f, y_, init)
    return out


def combsimp_vectors():
    rnd = random.Random(7)
    comb = sys.modules["sympy.simplify.combsimp"]
    simp = sys.modules["sympy.simplify.simplify"]
    out = []

    def add(name, *args):
        out.append(call(comb if name == "combsimp" else simp, name, *args))

    i, j = symbols("i j")
    p = Symbol("p", positive=True)

    def term(v):
        """A factor of a hypergeometric term in v."""
        o = rnd.randint(-2, 3)
        return rnd.choice([
            factorial(v + o), factorial(2*v + o), binomial(v + o, rnd.randint(0, 3)),
            binomial(2*v, v), binomial(n + 1, v), binomial(v, k + o), gamma(v + o),
            gamma(v + S.Half), rf(v, rnd.randint(1, 3)), rf(a, v), ff(v, 2), ff(a, v),
            Integer(rnd.randint(2, 4))**v, v + o, 1/(v + o + 4), a**v, (-1)**v,
            Rational(1, rnd.randint(2, 5))**(v + 1), v**2 + 1, catalan(v)])

    for e in [x, S(3), factorial(n), factorial(n)/factorial(n - 3),
              binomial(n + 1, k + 1)/binomial(n, k), binomial(n, k)*factorial(k),
              gamma(n)/gamma(n - 2), gamma(x)/gamma(x - 3), gamma(p + 1)/gamma(p),
              factorial(n)*n, factorial(n)*(n + 1), factorial(x)*(x + 1)*(x + 2),
              factorial(n)**2/(n*factorial(n - 1)), 3*factorial(2), rf(n, 3), ff(n, 3),
              binomial(n, k)*binomial(k, m), sqrt(factorial(n))*n,
              exp(factorial(n)/factorial(n - 1)), factorial(n)**a*n**a,
              factorial(n + 1)/factorial(n) + factorial(k)/factorial(k - 1),
              Piecewise((factorial(n)/factorial(n - 1), n > 1), (1, True)),
              sin(binomial(n, k)*k/n), gamma(n + S.Half)/gamma(n - S.Half),
              gamma(2*x)*gamma(1 - 2*x), 6*factorial(3*n)/factorial(n)]:
        add("combsimp", e)
    for _ in range(60):
        v = rnd.choice([n, k, x])
        e = Mul(*[term(v)**rnd.choice([1, 1, -1, 2]) for _ in range(rnd.randint(1, 3))])
        if rnd.random() < 0.3:
            e += term(v)
        add("combsimp", e)

    for f, v in [(n, n), (S(1), n), (S(0), n), (factorial(n), n), (sin(n), n), (n**n, n),
                 (factorial(n), k), (2**(n**2), n), (exp(n), n), (x**i, i), (1/i, i),
                 (binomial(n, k), k), (binomial(n, k), n), (factorial(2*n + 1), n),
                 (catalan(n), n), (gamma(x/2), x), (log(n), n), (sqrt(n), n), (oo, n),
                 (Piecewise((n, n > 0), (n**2, True)), n), (harmonic(n), n),
                 (rf(a, i)*rf(b, i)/rf(c, i)/factorial(i)*x**i, i)]:
        add("hypersimp", f, v)
    for _ in range(70):
        v = rnd.choice([n, k, i])
        e = Mul(*[term(v)**rnd.choice([1, 1, -1]) for _ in range(rnd.randint(1, 3))])
        add("hypersimp", e, v)
    for f, g, v in [(n, n**2, n), (factorial(n), factorial(n + 3), n), (sin(n), n, n),
                    (2**n, 3**n, n), (factorial(n), gamma(n), n), (n, S(0), n),
                    (binomial(n, k), binomial(n + 1, k), n), (j**i, j**(i + 1), i)]:
        add("hypersimilar", f, g, v)
    for _ in range(30):
        v = rnd.choice([n, i])
        add("hypersimilar", term(v), term(v), v)
    return out


if __name__ == "__main__":
    write("simplex", simplex_vectors(), "sympy.solvers.simplex")
    write("systems", systems_vectors(),
          "sympy.solvers' inequalities, polysys and recurr")
    write("combsimp", combsimp_vectors(),
          "combsimp, hypersimp and hypersimilar of sympy.simplify")
