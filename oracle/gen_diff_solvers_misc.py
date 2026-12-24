"""Differential vectors for problems SymPy's own tests don't contain:
diophantine equations, inequalities, linear programs, polynomial systems,
decompogen, bivariate, and solveset over inequalities and other domains.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_solvers_misc.py

Writes oracle/diff/core_solvers_misc.json, replayed by
crates/rsympy-solvers/tests/diff_solvers_misc.rs.

A problem is a line of Python, kept in the vector as `text`. Its call is
recorded with the full name of the function as `op` (`method:name` for a
method of the first argument), and the tuple of positional and the dict of
keyword arguments. An answer is text, with sets
sorted and the Dummies that the call made numbered as they appear.

`--screen` runs every problem under three hash seeds and writes
oracle/diff/skip_solvers_misc.json: the problems whose answer depends on the
hash seed, and those that take SymPy more than `LIMIT` seconds. Run it after a
change of the problems. `--times FILE` writes how long SymPy took for each.
"""

import collections
import importlib
import itertools
import json
import os
import random
import re
import signal
import subprocess
import sys
import tempfile
import time

import sympy as sp
from sympy.solvers import bivariate

from exprenc import DIFF, _Encoder, dec, enc, fresh_state, value, write

LIMIT = 3
ENCODER = _Encoder({"order": "none"})
SKIP = DIFF / "skip_solvers_misc.json"
MODULES = {
    "diophantine.diophantine": "diophantine classify_diop diop_solve diop_linear diop_quadratic",
    "inequalities": "reduce_inequalities solve_univariate_inequality solve_poly_inequality "
                    "solve_poly_inequalities solve_rational_inequalities "
                    "reduce_rational_inequalities reduce_abs_inequality "
                    "reduce_abs_inequalities _solve_inequality",
    "simplex": "lpmin lpmax linprog",
    "polysys": "solve_poly_system solve_triangulated factor_system factor_system_bool factor_system_cond",
    "decompogen": "decompogen compogen",
    "bivariate": "bivariate_type _solve_lambert _linab _mostfunc _filtered_gens",
    "solveset": "solveset solvify substitution nonlinsolve linsolve",
}


class Call:
    def __init__(self, op):
        self.op = op

    def __call__(self, *args, **kw):
        return self.op, args, kw


def namespace():
    ns = {}
    exec("from sympy import *", ns)
    for names, kw in (("x y z w a b c d", {}), ("xr yr zr", {"real": True}), ("n m k l", {"integer": True}),
                      ("p r", {"positive": True}), ("q", {"negative": True}), ("nn", {"nonnegative": True}),
                      ("i j", {"integer": True, "positive": True}), ("ev", {"even": True}), ("od", {"odd": True}),
                      ("X Y Z W V", {"integer": True})):
        for s in names.split():
            ns[s] = sp.Symbol(s, **kw)
    for name in "intersect union complement contains is_subset is_disjoint as_set".split():
        ns[name] = Call(f"method:{name}")
    ns["image"] = Call("sympy.sets.sets.imageset")
    ns["f"] = sp.Function("f")
    ns["gens"] = lambda e: sorted(bivariate._filtered_gens(sp.Poly(e), ns["x"]), key=sp.default_sort_key)
    for module, names in MODULES.items():
        for name in names.split():
            ns[name] = Call(f"sympy.solvers.{module}.{name}")
    return ns


# ---------------------------------------------------------------------------
# the problems

DIOPH = """
7*x + 11*y - 100
3*x - 5*y + 2*z - 8
12*x + 18*y - 30
12*x + 18*y - 31
6*x + 9*y + 15*z - 21
6*x + 9*y + 15*z - 22
2*x + 3*y + 5*z + 7*w - 1
x + y + z + w
3*X - 7
4*X - 28
17*X + 29*Y - 1000
Eq(5*X, 3*Y + 4)
Eq(X + Y, Z)
2*n + 3*m - 6
2*i + 3*j - 12
2*i + 3*j + 12
x/2 + y/3 - 1
x/4 + y/6 - Rational(1, 3)
0.5*x + 1.5*y - 2
2.0*x + 3.0*y - 7
sqrt(2)*x + y
pi*x - y
x**2 - 7*x + 12
2*x**2 + 5*x - 3
x**2 - 2
x**3 - 6*x**2 + 11*x - 6
x**3 - x**2 - x + 1
4*x**2 - 9
x**4 - 5*x**2 + 4
X**2 + X + 1
i**2 - 4
nn**2 - 3*nn
q**2 - 9
x**2 - 4*x + 4
x*y - 12
x*y - 7
x*y + 3*x - 2*y - 20
2*x*y - 3*x + 4*y - 10
6*x*y - 4*x - 9*y + 5
x*y - x - y
x*y + x + y - 99
i*j - 30
Eq(1/x + 1/y, Rational(1, 6))
Eq(1/X + 1/Y, Rational(1, 4))
Eq(1/x + 2/y, 1)
x**2 - y**2 - 21
x**2 - y**2 - 22
x**2 - y**2
4*x**2 - 9*y**2
x**2 - 4*y**2 - 5
x**2 + 4*x*y + 4*y**2 + 3*x + 6*y + 2
x**2 + 2*x*y + y**2 - 9
x**2 - 2*x*y + y**2 - 3*x + 5*y - 7
9*x**2 + 12*x*y + 4*y**2 - 5*x + 2*y - 1
x**2 + y**2 - 50
x**2 + y**2 - 85
x**2 + y**2 - 3
x**2 + y**2 + 4
3*x**2 + 5*y**2 - 32
2*x**2 + 7*y**2 - 71
x**2 + x*y + y**2 - 7
x**2 + x*y + y**2 - 49
x**2 - x*y + y**2 - 13
2*x**2 + 2*x*y + 3*y**2 - 27
x**2 + y**2 - 6*x + 4*y - 12
x**2 - 3*y**2 - 1
x**2 - 3*y**2 - 6
x**2 - 7*y**2 - 2
x**2 - 5*y**2 - 1
x**2 - 5*y**2 + 1
x**2 - 5*y**2 - 11
x**2 - 6*y**2 - 3
x**2 - 10*y**2 - 9
x**2 - 11*y**2 + 7
2*x**2 - 5*y**2 - 3
3*x**2 - 2*y**2 - 10
x**2 - 61*y**2 - 1
x**2 - 2*y**2 - 7
x**2 - 2*y**2 + 14
X**2 - 2*Y**2 - 1
i**2 - 2*j**2 - 1
x**2 + 3*x*y + y**2 - 1
x**2 + 3*x*y + y**2 + 1
x**2 - 4*x*y + y**2 - 6
2*x**2 + 5*x*y + y**2 - 8
x**2 + 6*x*y + 2*y**2 - 9*x + y - 3
x**2 - 3*x*y - y**2 + 2*x - 4
3*x**2 - 4*x*y + 7*x - 5*y - 2
y**2 - x - 3
2*y**2 + 3*y - 5*x + 1
x**2 - 4*y - 1
x**2 - 3*y + 1
x**2 + y**2 - z**2
x**2 + 2*y**2 - z**2
x**2 + 5*y**2 - z**2
x**2 + 5*y**2 - 6*z**2
2*x**2 + 3*y**2 - 5*z**2
3*x**2 + 4*y**2 - 7*z**2
7*x**2 + 2*y**2 - 3*z**2
x**2 + y**2 - 3*z**2
x**2 + y**2 - 2*z**2
x**2 + y**2 + z**2
i**2 + j**2 - X**2
X**2 + Y**2 - Z**2
x**2 - x*y + y**2 - z**2
x**2 + x*y - 2*z**2
x*y + 2*y*z - 3*x*z
x*y - z**2
x*y - 4*z**2
x**2 + 3*x*z - y**2
x**2 + 2*x*y - 3*y*z
2*x**2 + x*y - y**2 - z**2 + x*z
x**2 + y**2 + z**2 - 9
x**2 + y**2 + z**2 - 15
x**2 + y**2 + z**2 - 41
x**2 + y**2 + z**2 + w**2 - 30
x**2 + y**2 + z**2 + 1
x**2 + y**2 + z**2 + w**2
2*x**2 + 2*y**2 + 2*z**2 - 12
X**2 + Y**2 + Z**2 + W**2 + V**2 - 25
i**2 + j**2 + X**2 - 26
x**2 + y**2 + z**2 - w**2
4*x**2 + y**2 + 9*z**2 - w**2
x**2 + y**2 - z**2 + w**2
x**2 + y**2 + z**2 - 4*w**2
x**4 + y**4 - 17
x**4 + y**4 + z**4 - 33
x**4 + y**4 - 100
x**4 + y**4 + z**4 + 1
x**6 + y**6 - 65
x**3 + y**3 - 9
x**3 - y**3 - 7
x**3 + y**3
x**2*y - 4
x**2 + y**2 + x*z
x**2 + y + z*w
x**2 + 2*y**2 + 3*z**2 - 6
x**2 + y**2 + z
x**4 - y**2
x**4 - y**4 - 15
(x - 2)*(y + 5)
(x - 2)*(y + 5)*(z - 1)
(x + y)*(x - y - 3)
(x + 2*y - 1)*(x**2 - 2*y**2 - 1)
x*(x**2 + y**2 - 5)
x**2*y - x*y**2
x*y*z
x**3 - x*y**2
x*y*z - x*y
x**2*y**2 - 1
x**2*y**2 - 4*x*y
(x**2 + y**2 - 25)*(x - 3)
x/y - 3
(x - 1)/(y - 2)
x/(x + y)
(x**2 - y**2)/(x - y)
(x**2 - 4)/(x - 2)
(x + 2*y)/(z - 1)
1/(x + y) - 1
x + 1/x - 2
x**2 + 1/y
a*x + b*y - c
a*x + b
x**2 - a
a*b - c*d
sqrt(x) - 2
sin(x) + y
exp(x) - 1
2**x - 8
x + I*y
x + I
x - 5
x
2
0
true
x**2 + y**2 - xr
xr + yr - 3
ev + od - 5
ev - 3
od**2 - 4
od**2 - 9
2*ev + 3*od - 7
p**2 + r**2 - 25
q + p
q*p - 6
q*p + 6
Eq(x**2, y**2 + 45)
Eq(x*y, x + y)
Eq(x**2 + y**2, z**2)
Eq(x, x)
Abs(x) - 3
f(x) - 1
f(x) + 2*y - 1
x**1.0 + y
x**2.0 + y**2 - 5
""".strip().splitlines()

DIOPH_CALLS = """
diophantine(3*x + 4*y - 5, n)
diophantine(3*x + 4*y - 5, a)
diophantine(3*x + 4*y - 5, param=k)
diophantine(3*x + 4*y - 5, n, [y, x])
diophantine(3*x + 4*y - 5, syms=[y, x])
diophantine(3*x + 4*y - 5, syms=(x, y))
diophantine(x + 4*y - 5*z, syms=[z, x, y])
diophantine(x + 4*y - 5*z, n, [z, y, x])
diophantine(x**2 + y**2 - z**2, n, [z, y, x])
diophantine(x*(y - 3), syms=[y, x])
diophantine(x**2 - y**2 - 21, syms=[y, x])
diophantine(x**2 + y**2 + z**2 - 14, syms=[z, y, x])
diophantine(x**2 - 4, syms=[y])
diophantine(x - y, syms=[a, b])
diophantine(x - y, syms='xy')
diophantine(x - y, syms=x)
diophantine(x - y, None)
diophantine(x**2 + y**2 - z**2, a)
diophantine(x**2 + y**2 + z**2 - w**2, a)
diophantine(x**2 - 3*y**2 - 1, a)
diophantine(x**2 - 3*y**2 - 1, n, [y, x])
diophantine((x - 1)*(y - x), n)
diophantine(x*y*z, n)
diophantine(1/x - 1/y, n)
diop_solve(3*x + 4*y - 5, n)
diop_solve(3*x + 4*y - 5, None)
diop_solve(x**2 + y**2 - z**2, n)
diop_solve(x**2 - 2*y**2 - 1, n)
diop_solve(x**2 + y**2 + z**2 - 14, n)
diop_solve(x**2 + y**2 + z**2 - w**2, n)
diop_solve(Eq(x, 2*y))
classify_diop(x*(y + 1))
classify_diop(x**2 + y**2 - z**2, _dict=False)
classify_diop(a*x + b*y - c)
classify_diop(Eq(x, 2*y))
diop_linear(4*x + 6*y - 2, n)
diop_linear(x**2 - 1)
diop_quadratic(x**2 - 8*y**2 - 1, n)
diop_quadratic(x + y)
""".strip().splitlines()

UNIVARIATE = """
x < 3
2*x + 5 >= 11
-3*x <= 12
7 - 2*x > x/3
x**2 < 9
x**2 >= 2
x**2 + x + 1 > 0
x**2 + x + 1 <= 0
x**2 - 2*x + 1 <= 0
x**2 - 2*x + 1 > 0
x**2 - 5*x + 6 <= 0
2*x**2 - 3*x - 7 < 0
x**2 + 0.5*x - 1.5 < 0
0.1*x > 0.3
x**3 - 4*x >= 0
x**3 > 8
x**4 - 13*x**2 + 36 < 0
(x - 1)**2*(x + 3) >= 0
(x + 1)*(x - 2)**3 < 0
(x - 1)/(x + 2) >= 0
(x - 1)/(x + 2) < 3
(x**2 - 1)/(x - 3) <= 0
1/x < 2
1/x >= -1
1/x + 1/(x - 1) > 0
x/(x**2 - 4) >= 0
1/(x**2 + 1) > Rational(1, 2)
x + 1/x >= 2
Abs(x - 3) < 2
Abs(2*x + 1) >= 5
Abs(x) > -1
Abs(x) < -1
Abs(x) <= 0
Abs(x**2 - 4) < 3
Abs(x) + Abs(x - 2) <= 4
Abs(x - 1) < Abs(x + 3)
Abs(x)/x > 0
sqrt(x) < 3
sqrt(x - 2) > 1
sqrt(x + 5) < x - 1
sqrt(4 - x**2) >= 1
sqrt(x**2) > 2
exp(x) > 5
exp(-x) <= 2
exp(2*x) - 3*exp(x) + 2 < 0
2**x < 16
2**x >= 5
log(x) < 2
log(x) >= 0
log(x - 1) > 1
log(x)/x > 0
x*exp(x) > 0
sin(x) > 0
sin(x) >= Rational(1, 2)
cos(x) < 0
cos(2*x) > Rational(1, 2)
tan(x) > 1
sin(x) + cos(x) > 0
sin(x) > 2
sin(x) <= 1
x*sin(x) > 0
Ne(x, 4)
Ne(x**2, 4)
Eq(x**2, 4)
Eq(x, 1)
x < oo
x > -oo
x < x + 1
x > x + 1
x <= sqrt(2)
x**2 < pi
x < 2.5
Max(x, 2) > 3
Min(x, 2) > 1
floor(x) >= 2
sign(x) > 0
x**Rational(1, 3) < 2
x**Rational(2, 3) < 4
atan(x) > 0
sinh(x) > 1
cosh(x) < 2
Piecewise((x, x < 0), (x**2, True)) < 4
x**2 < a
a*x > 1
p*x > 1
x + a < b
x**2 + p > 0
I*x < 1
""".strip().splitlines()

OPTIONS = ["", "relational=False", "domain=Interval(0, 5)", "relational=False, domain=Interval.open(-2, 10)",
           "relational=False, domain=Interval(1, oo)", "relational=False, domain=Union(Interval(-4, -1), Interval(1, 4))",
           "relational=False, continuous=True", "domain=S.Integers", "relational=False, domain=S.Complexes",
           "relational=False, domain=S.Naturals", "domain=FiniteSet(0, 1, 2)", "relational=False, domain=S.EmptySet"]

INEQ_CALLS = """
reduce_inequalities(x < 3)
reduce_inequalities([x**2 < 4, x > 0])
reduce_inequalities([x**2 < 4, x > 0], x)
reduce_inequalities([2*x + 1 < 9, x >= -2], [x])
reduce_inequalities([x**2 - x - 6 <= 0, 1/x > 0], [x])
reduce_inequalities([x**2 - x - 6 <= 0, Ne(x, 1)], [x])
reduce_inequalities([Abs(x - 1) < 4, x**2 > 1], [x])
reduce_inequalities([Abs(x - 1) < 4, Abs(x + 1) >= 2], [x])
reduce_inequalities([Abs(xr - 1) < 4, Abs(xr + 1) >= 2], [xr])
reduce_inequalities([xr**2 <= 16, xr > 1.5])
reduce_inequalities([xr/(xr - 2) < 1])
reduce_inequalities([p**2 < 4])
reduce_inequalities([p > -1])
reduce_inequalities([q < 1, q > -3])
reduce_inequalities([n**2 < 9])
reduce_inequalities([i > 2, i <= 5], [i])
reduce_inequalities([x < 3, y < 2])
reduce_inequalities([x < 3, y < 2], [x])
reduce_inequalities([x < 3, y < 2], [x, y])
reduce_inequalities([x < y, y < 2], [x])
reduce_inequalities([x < y, y < 2])
reduce_inequalities(x + y > 1, x)
reduce_inequalities(x + y > 1, y)
reduce_inequalities(2*x - 3*y >= 6, y)
reduce_inequalities(a*x + b < c, x)
reduce_inequalities(p*x + r < c, x)
reduce_inequalities(q*x + 3 < c, x)
reduce_inequalities([x + y < 5, x > 1], x)
reduce_inequalities([x - a > 0, x - a < 3], x)
reduce_inequalities(x**2 + y**2 < 1, x)
reduce_inequalities(x*y < 1, x)
reduce_inequalities(x*y < 1)
reduce_inequalities([x > 5, x < 2])
reduce_inequalities([x >= 2, x <= 2])
reduce_inequalities([Eq(x**2, 4), x > 0])
reduce_inequalities([Eq(x, 2), x > 3])
reduce_inequalities([Eq(x, y), x > 3], x)
reduce_inequalities([x**2 - 4, x < 0], x)
reduce_inequalities(x**2 - 4)
reduce_inequalities(x)
reduce_inequalities([3 < 5, x > 1])
reduce_inequalities([true, x > 1])
reduce_inequalities([false, x > 1])
reduce_inequalities(true)
reduce_inequalities([])
reduce_inequalities({x < 3})
reduce_inequalities((x < 3, x > 1))
reduce_inequalities(sin(x) > 0)
reduce_inequalities([sin(x) > 0, x > 0])
reduce_inequalities([exp(x) > 1, x < 4])
reduce_inequalities([log(x) > 1, x < 4])
reduce_inequalities([sqrt(x) > 1, x < 4])
reduce_inequalities(sin(xr) > 0)
reduce_inequalities(exp(xr) > 1)
reduce_inequalities(f(x) > 1)
reduce_inequalities(f(x) > 1, f(x))
reduce_inequalities(f(x)**2 > 1, f(x))
reduce_inequalities(sin(x)**2 > 1, sin(x))
reduce_inequalities(x**2 > 1, x**2)
reduce_inequalities(x > 1, 3)
reduce_inequalities(x > 1, y)
reduce_inequalities(x*I > 1)
reduce_inequalities(xr*I > 1)
reduce_inequalities(x < 1.5)
reduce_inequalities([1.5*x < 3, x > 0.25])
reduce_inequalities(x**2 + 0.5*x < 1.5)
reduce_inequalities([x**3 - x < 0, x**2 > 0.01])
reduce_inequalities(x**5 - x - 1 > 0)
reduce_inequalities(x**2 < 2**Rational(1, 2))
reduce_inequalities((x - 1)*(x - pi) < 0)
reduce_inequalities((x - sqrt(2))*(x - 1) >= 0)
reduce_inequalities(x < oo)
reduce_inequalities([x > -oo, x < 3])
reduce_inequalities(Ne(x, 0))
reduce_inequalities([Ne(x, 0), Ne(x, 1)])
reduce_inequalities((x > 1) | (x < 0))
reduce_inequalities((x > 1) & (x < 3))
reduce_inequalities([(x > 1) & (x < 3)])
reduce_abs_inequality(Abs(xr - 5) - 3, '<', xr)
reduce_abs_inequality(Abs(2*xr - 5) - 3, '>=', xr)
reduce_abs_inequality(Abs(xr + 2)*3 - 13, '<', xr)
reduce_abs_inequality(Abs(Abs(xr) - 2) - 1, '<=', xr)
reduce_abs_inequality(Abs(xr - 1) + Abs(xr + 1) - 5, '<', xr)
reduce_abs_inequality(Abs(xr - 1) - Abs(xr + 1) - 1, '>', xr)
reduce_abs_inequality(Abs(xr - 1)*Abs(xr + 1) - 1, '<', xr)
reduce_abs_inequality(Abs(xr**2 - 4) - 3, '<=', xr)
reduce_abs_inequality(Abs(xr) - 0.5, '<', xr)
reduce_abs_inequality(Abs(xr) + 1, '<', xr)
reduce_abs_inequality(Abs(xr)**3 - 8, '<', xr)
reduce_abs_inequality(Abs(xr - 1)/2 - 3, '!=', xr)
reduce_abs_inequality(Abs(p - 5) - 3, '<', p)
reduce_abs_inequality(Abs(i - 5) - 3, '<', i)
reduce_abs_inequality(Abs(x - 5) - 3, '<', x)
reduce_abs_inequality(xr - 3, '<', xr)
reduce_abs_inequalities([(Abs(3*xr - 5) - 7, '<'), (Abs(xr + 25) - 13, '>')], xr)
reduce_abs_inequalities([(Abs(xr) - 7, '<='), (Abs(xr - 2) - 1, '>=')], xr)
reduce_abs_inequalities([(Abs(xr - 4) + Abs(3*xr - 5) - 7, '<')], xr)
reduce_abs_inequalities([(Abs(xr) - 7, '<='), (xr - 1, '>')], xr)
solve_poly_inequalities(((Poly(x**2 - 3), '>'), (Poly(-x**2 + 1), '>')))
solve_poly_inequalities([(Poly(x - 1), '<'), (Poly(x - 4), '>=')])
solve_rational_inequalities([[((Poly(-x + 1), Poly(1, x)), '>='), ((Poly(-x + 1), Poly(1, x)), '<=')]])
solve_rational_inequalities([[((Poly(x), Poly(1, x)), '!='), ((Poly(-x + 1), Poly(1, x)), '>=')]])
solve_rational_inequalities([[((Poly(x - 1), Poly(x + 2)), '>')]])
solve_rational_inequalities([[((Poly(x - 1), Poly(x + 2)), '<='), ((Poly(x**2 - 9), Poly(x)), '<')]])
solve_rational_inequalities([[((Poly(x - 1), Poly(x + 2)), '<')], [((Poly(x - 7), Poly(1, x)), '>')]])
solve_rational_inequalities([[((Poly(x**2 - 1), Poly(x - 1)), '==')]])
solve_rational_inequalities([[((Poly(x - 1), Poly(0, x)), '>')]])
solve_rational_inequalities([[]])
solve_rational_inequalities([])
reduce_rational_inequalities([[x**2 <= 0]], x)
reduce_rational_inequalities([[x + 2 > 0]], x)
reduce_rational_inequalities([[(x**2 - 9, '<')]], x)
reduce_rational_inequalities([[x**2 < 9, x > 1], [x > 7]], x)
reduce_rational_inequalities([[x**2 < 9, x > 1], [x > 7]], x, relational=False)
reduce_rational_inequalities([[x/(x + 1) > 2]], x)
reduce_rational_inequalities([[1/x < x]], x, relational=False)
reduce_rational_inequalities([[xr**2 >= 2.25]], xr)
reduce_rational_inequalities([[x**2 - 1]], x)
reduce_rational_inequalities([[x > y]], x)
reduce_rational_inequalities([[p**2 > 4]], p)
_solve_inequality(3*x + y < 6, x)
_solve_inequality(3 - 2*x >= y, x)
_solve_inequality(a*x < y, x)
_solve_inequality(p*x < y, x)
_solve_inequality(q*x <= y, x)
_solve_inequality(q*x <= y + x, x)
_solve_inequality(x**2 < p, x)
_solve_inequality(x**2 < 4, x, linear=True)
_solve_inequality(1/x < 4, x, linear=True)
_solve_inequality(x/y + 1 < 4, x, linear=True)
_solve_inequality(nn*x < 1, x)
_solve_inequality(Eq(a*x, 1), x)
_solve_inequality(Ne(p*x, r), x)
_solve_inequality(sqrt(2)*x > 1, x)
_solve_inequality((x + 1)*(y - 1) > 0, x)
_solve_inequality(0.3*x > 1, x)
""".strip().splitlines()

LP_CALLS = """
lpmin(x + y, [x >= 0, y >= 0, x + 2*y >= 4])
lpmax(3*x + 5*y, [x <= 4, 2*y <= 12, 3*x + 2*y <= 18, x >= 0, y >= 0])
lpmin(3*x + 5*y, [x <= 4, 2*y <= 12, 3*x + 2*y <= 18, x >= 0, y >= 0])
lpmax(5*x + 4*y + 3*z, [2*x + 3*y + z <= 5, 4*x + y + 2*z <= 11, 3*x + 4*y + 2*z <= 8, x >= 0, y >= 0, z >= 0])
lpmin(-2*x - 3*y, [x + y <= 4, x + 3*y <= 6, x >= 0, y >= 0])
lpmax(40*x + 30*y, [x + y <= 12, 2*x + y <= 16, x >= 0, y >= 0])
lpmin(2*x + 3*y, [x + y >= 10, x - y <= 2, x >= 0, y >= 0])
lpmax(x + 2*y, [x + y <= Rational(7, 2), x >= Rational(1, 3), y >= 0, y <= 2])
lpmax(x - y, [x <= 3, y >= -2])
lpmax(x, [x <= 3.5, x >= 0])
lpmin(0.5*x + 0.25*y, [x + y >= 2, x >= 0, y >= 0])
lpmax(1.5*x + y, [x + y <= 4.5, x <= 2.5, y >= 0])
lpmin(x, [x >= -5])
lpmin(x, [x <= 5])
lpmax(x, [x >= 5])
lpmin(x, [x >= 5, x <= 3])
lpmin(x + y, [Eq(x + y, 3), x >= 0, y >= 0])
lpmin(x + 2*y, [Eq(x + y, 3), x >= 0, y >= 0])
lpmax(x + 2*y, [Eq(x + y, 3), x >= 0, y >= 0])
lpmin(x + 2*y, [Eq(x - y, 1), x >= 0, y >= 0])
lpmin(x, [Eq(2*x, 7)])
lpmin(x, [Eq(x, 7), Eq(x, 8)])
lpmin(7, [x >= 1])
lpmax(7, [])
lpmin(x + 1, [x >= 1])
lpmax(2*x + 3, [x <= sqrt(2)])
lpmax(2*x + 3, [x <= pi, x >= 1])
lpmax(sqrt(3)*x + y, [x + y <= 2, x <= 1, y >= 0])
lpmin(x, [x > 1])
lpmin(x, [Ne(x, 1)])
lpmin(x, [x >= y, y >= 1])
lpmin(x, [x >= p])
lpmin(a*x, [x >= 1])
lpmin(x**2, [x >= 1])
lpmin(x, [x**2 >= 1])
lpmin(xr + yr, [xr >= 1, yr >= 2])
lpmin(i + j, [i >= 1, j >= 2])
lpmin(p, [p <= 3])
lpmin(p + r, [p + r >= 3, p <= 1])
lpmax(p, [p <= 3])
lpmin(x + y + z, [x + y >= 1, y + z >= 2, z + x >= 3])
lpmin(x, x >= 1)
lpmin(x, [x >= 1, true])
lpmin(x, [x >= 1, false])
lpmin(x, [])
lpmax(x, [x <= oo])
lpmin(x - y, [x >= 1, y <= 1, y >= -1])
lpmin(4*x + y, [3*x + y >= 3, 4*x + 3*y >= 6, x + 2*y <= 4, x >= 0, y >= 0])
lpmin(4*x + y, [Eq(3*x + y, 3), 4*x + 3*y >= 6, x + 2*y <= 4, x >= 0, y >= 0])
lpmax(x + y, [x >= -2, x <= 3, y >= -1, y <= 1])
linprog([1, 1], [[-1, -2]], [-4])
linprog([-3, -5], [[1, 0], [0, 2], [3, 2]], [4, 12, 18])
linprog([-3, -5], [[1, 0], [0, 2], [3, 2]], [4, 12, 18], bounds=(0, 3))
linprog([-3, -5], [[1, 0], [0, 2], [3, 2]], [4, 12, 18], bounds=[(1, 2), (None, 5)])
linprog([1, 2, 3], A_eq=[[1, 1, 1]], b_eq=[6])
linprog([1, 2, 3], A_eq=[[1, 1, 1]], b_eq=[6], bounds=[(0, 2), (0, 2), (0, 4)])
linprog([1, 2, 3], [[1, -1, 0]], [2], [[1, 1, 1]], [6])
linprog([1, 2, 3], [[1, -1, 0]], [2], [[1, 1, 1]], [6], bounds={0: (1, 3), 2: (None, 4)})
linprog([1, 1], [[1, 1]], [-1])
linprog([-1, -1], [[1, -1]], [1])
linprog([0.5, 1.5], [[-1, -1]], [-2.5])
linprog([Rational(1, 2), Rational(1, 3)], [[-1, -1], [1, -2]], [-2, Rational(1, 4)])
linprog([sqrt(2), 1], [[-1, -1]], [-2])
linprog([a, 1], [[-1, -1]], [-2])
linprog([1, 1], [[1, 1, 1]], [2])
linprog([1], bounds=(2, 5))
linprog([-1], bounds=(2, 5))
linprog([-1], bounds=(None, None))
linprog([1, 1], bounds=[(1, 2)])
linprog([], [], [])
""".strip().splitlines()

POLYSYS = """
[x + y - 3, x - y - 1], x, y
[x + y - 3, 2*x + 2*y - 6], x, y
[x + y - 3, x + y - 4], x, y
[x**2 + y**2 - 25, x + y - 7], x, y
[x**2 + y**2 - 25, x - y - 1], x, y
[x**2 + y**2 - 1, y - x**2], x, y
[x**2 + y**2 - 4, x**2 - y**2 - 1], x, y
[x*y - 6, x + y - 5], x, y
[x*y - 6, x + y - 5], y, x
[x**2 - y, y**2 - x], x, y
[x**2 + x*y + y**2 - 7, x + y - 3], x, y
[x**2 + 2*x*y + 2*y**2, 3*x**2 + x*y], x, y
[x**2 - 2*x*y + 3*y**2 - 9, 4*x**2 - 5*x*y + 6*y**2 - 30], x, y
[x**2/16 + y**2/9 - 1, x**2 + y**2 - 12], x, y
[x**2 + y**2 + 1, x - y], x, y
[(x - 1)*(y - 2), x + y - 4], x, y
[x*(y - 1), y*(x - 1)], x, y
[x**2 - 1, y**2 - 4], x, y
[x**2 - 1], x
[x**2 - 1, x - 1], x
[x**2 + y - 11, x + y**2 - 7], x, y
[x - 1.5, y - 2*x], x, y
[x**2 - 2.25, y - x], x, y
[0.5*x + y - 1, x*y - 0.5], x, y
[x**2 - 2, y - x], x, y
[x**2 - x - 1, y - x**2], x, y
[x + y + z - 6, x - y + z - 2, x + y - z], x, y, z
[x + y + z - 6, x*y + y*z + z*x - 11, x*y*z - 6], x, y, z
[x - 1, y - x, z - x*y], x, y, z
[x*y - 1, y*z - 1, z*x - 1], x, y, z
[x**2 + y**2 + z**2 - 1, x - y, y - z], x, y, z
[x**2 - y*z, y - 1, z - 4], x, y, z
[x + y - a, x - y - b], x, y
[x**2 + y - a, x - y], x, y
[a*x + y - 1, x + a*y - 1], x, y
[x + y - p, x*y - 1], x, y
[x*y, x + y], x, y
[x*y - y], x, y
[x + y], x, y
[xr**2 + yr**2 - 25, xr - yr - 1], xr, yr
[p**2 + r**2 - 25, p - r - 1], p, r
[x**2 - 3*x + 2, y*x - 2], x, y
[Eq(x + y, 3), Eq(x*y, 2)], x, y
[y - x, y - x - 1], x, y
[x**3 - y, y - x], x, y
[x**3 - 2, y - x], x, y
[I*x + y, x - I*y - 2], x, y
[x + y - 3, x*y - 2]
""".strip().splitlines()

POLYSYS_CALLS = """
solve_poly_system([x + y - 3, x*y - 2], x, y, strict=True)
solve_poly_system([x**5 - x + 1, y - x], x, y)
solve_poly_system([x**5 - x + 1, y - x], x, y, strict=True)
solve_poly_system([sin(x), y], x, y)
solve_poly_system([1/x - y, x - 2], x, y)
solve_poly_system([], x, y)
solve_poly_system([Poly(x + y - 1, x, y), Poly(x - y, x, y)], x, y)
solve_triangulated([x**2 + y + z - 1, x + y**2 + z - 1, x + y + z**2 - 1], x, y, z)
solve_triangulated([x**2 + y + z - 1, x + y**2 + z - 1, x + y + z**2 - 1], x, y, z, domain=QQ.algebraic_field(sqrt(2)))
solve_triangulated([Poly(x**2 - 1, x, y), Poly(y - x, x, y)], x, y)
factor_system([x**2 - 1, y*(x - 1)])
factor_system([x**2 - 1, y*(x - 1)], [x, y])
factor_system([x**2 + 2*x + 1])
factor_system([x**2 - 1, y - 1])
factor_system([a*x*(x - 1), b*y, c], [x, y])
factor_system([x, x + 1])
factor_system([x**2 - 2.25, y])
factor_system([x*y*z, x + y])
factor_system_cond([x**2 - 1, a*y - 1], [y])
factor_system_cond([a*x*(x - 1), b*y, c], [x, y])
factor_system_cond([x*(x + a), y*(y - 2)], [x, y])
factor_system_cond([a*(b - 1)*x], [x])
factor_system_bool([x**2 - 1])
factor_system_bool([x**2 - 1, y - 1])
factor_system_bool([a*(x - 1), b], [x])
factor_system_bool([a*(x - 1)*(y - 2), c*x], [x, y])
""".strip().splitlines()

DECOMPOGEN = """
sin(x)**2 + 3*sin(x) + 2
exp(2*x)
exp(x**2 + 1)
log(x**2 + 1)
sqrt(x**2 + x + 1)
(x**2 + 1)**3
x**4 + 2*x**2 + 1
x**4 + x**2 + 7
x**6 - 3*x**3 + 2
x**3 + x + 1
Abs(sin(x) + 1)
Abs(x**2 - 1)
cos(x)**4 - 1
sin(sin(sin(x)))
tan(x)/2 + 1
1/(x**2 + 1)
1/x
2**(x + 1)
exp(sin(x)) + 1
exp(x)*x
sin(x)*cos(x)
log(log(x) + 1)
a*x**2 + b*x + c
a*sin(x) + b
sqrt(a*x + b)
Max(x, 1)
Max(x**2, 1)
Min(sin(x), 0)
Max(x, y)
3
y
0.5*sin(x)**2 + 1.5
sinh(x)**2 + 1
atan(x**3)
x**Rational(3, 2)
f(x)**2
x**2 < 4
Eq(sin(x), 1)
""".strip().splitlines()

DECOMP_CALLS = """
compogen([sin(x), cos(x), x**2], x)
compogen([x**2 + 1, x - 1], x)
compogen([exp(x), log(x)], x)
compogen([x**2, sqrt(x)], x)
compogen([a*x + b, sin(x), x**2], x)
compogen([x], x)
compogen([3, x], x)
compogen([x + y, y], x)
compogen([Max(x, 1), x**2], x)
compogen([1.5*x, x + 2], x)
decompogen(xr**4 + 2*xr**2 + 1, xr)
decompogen(sin(p)**2, p)
decompogen(sin(x)*y, y)
decompogen(x**4 + y*x**2 + 1, x)
bivariate_type(x + y, x, y)
bivariate_type(x*y, x, y)
bivariate_type((x + y)**2 - 3, x, y)
bivariate_type((x + y)**2 - 3*(x + y) + 1, x, y)
bivariate_type(x*y + sin(x*y), x, y)
bivariate_type(x**2*y**2 + x*y - 1, x, y)
bivariate_type((x + 2*y)**3 + x + 2*y, x, y)
bivariate_type((2*x + 3*y)**2 + 4*x + 6*y + 1, x, y)
bivariate_type(x + y + x*y, x, y)
bivariate_type(x*y + x + 1, x, y)
bivariate_type(x*y + y + 1, x, y)
bivariate_type((x*y + x)**2 + x*y + x - 1, x, y)
bivariate_type(x**2 + y, x, y)
bivariate_type(exp(x + y) - 1, x, y)
bivariate_type(exp(x + y) - x - y, x, y)
bivariate_type((x - y)**2 + exp(x - y), x, y)
bivariate_type(3*x*y + exp(x*y), x, y)
bivariate_type(x*y + x + exp(x), x, y)
_linab(3*x*exp(x), x)
_linab(2*x + y, x)
_linab(a*(x + 1), x)
_linab(x**2, x)
_linab(-x, x)
_linab(x*y + y, x)
_mostfunc(exp(x)*exp(exp(x) + 2), exp)
_mostfunc(x**y + 2**x, Pow, x)
_mostfunc(log(x) + log(log(x) + 1), log)
_mostfunc(x + 1, log)
_filtered_gens(Poly(x + 1/x + sqrt(x), x, 1/x, sqrt(x)), x)
_filtered_gens(Poly(x + exp(x) + y), x)
""".strip().splitlines()

LAMBERT = """
x*exp(x) - 1
x*exp(x) - 3
2*x*exp(3*x) - 5
x + exp(x)
x + 2**x
3*x + 5 + 2**(-5*x + 3)
x**2 - 2**x
x*2**x - 7
log(x) + x - 1
log(x) - 3*x
x*log(x) - 2
x**x - 2
x**x - y
a*x + b + exp(c*x)
x**2 - 4*exp(x)
p*exp(x) - x
2**x + x - 3
exp(x) - x**3
x*exp(-x) - Rational(1, 5)
x*exp(-x) + 0.2
""".strip().splitlines()

NONLIN = """
nonlinsolve([x*y - 1, x - 2], [x, y])
nonlinsolve([x**2 + y**2 - 5, x*y - 2], [x, y])
nonlinsolve([x**2 + 1, y - x], [x, y])
nonlinsolve([x + y - 1, x - y], x, y)
nonlinsolve([x*(x - 1), y*x], [x, y])
nonlinsolve([exp(x) - y, y - 2], [x, y])
nonlinsolve([sin(x), y - 1], [x, y])
nonlinsolve([x**2 - y**2, x - 3], [x, y])
nonlinsolve([a*x - 1, y - x], [x, y])
nonlinsolve([x**2 - 2.25, y - x], [x, y])
nonlinsolve([sqrt(x) - y, y - 2], [x, y])
nonlinsolve([x + 1/y, y - 3], [x, y])
linsolve([x + y - 3, x - y - 1], x, y)
linsolve([x + y - 3, x - y - 1], [x, y])
linsolve([x + y - 3], x, y)
linsolve([x + y - 3, x + y - 4], x, y)
linsolve([a*x + y - 3, x - y - 1], x, y)
linsolve([0.5*x + y - 3, x - 1.5*y - 1], x, y)
linsolve([Eq(x, y), Eq(x, 2)], x, y)
linsolve([x + y + z - 1, x - z], x, y, z)
linsolve([x + y + z - 1, x - z], z, y, x)
linsolve([x*y - 1], x, y)
""".strip().splitlines()

SOLVESET = """
x**2 - 5*x + 6
2*x - 1
x**2 - 2
x**2 + 4
x**3 - x
x**4 - 16
(x - 1)*(x - 2)*(x - 3)
x**2 - 2.25
x/(x - 1)
1/x - 2
(x**2 - 1)/(x - 1)
Abs(x) - 3
Abs(x - 2) - 5
Abs(x + 1) - Abs(x - 3)
Abs(x**2 - 5) - 4
sqrt(x) - 3
sqrt(x + 7) - x - 1
sin(x)
sin(x) - 1
cos(x) - Rational(1, 2)
tan(x) - 1
sin(2*x) - cos(x)
sin(x)**2 - 1
exp(x) - 1
exp(x) - 7
2**x - 8
log(x) - 2
log(x) + log(x - 3) - log(4)
x*(exp(x) - 1)
floor(x) - 2
Eq(x, 4)
Eq(x**2, x)
""".strip().splitlines()

DOMAINS = ["S.Reals", "S.Complexes", "S.Integers", "S.Naturals", "S.Naturals0", "S.Rationals", "Interval(0, 5)",
           "Interval.open(-3, 3)", "Interval.Ropen(1, oo)", "Range(0, 10)", "Range(-10, 10, 3)", "FiniteSet(0, 1, 2, 3)",
           "Union(Interval(-5, 0), Interval(2, 7))", "Interval(-oo, 0)", "Interval(a, b)", "S.EmptySet",
           "Interval(0, 2*pi)", "ProductSet(S.Reals, S.Reals)", "Interval(0, 2.5)"]

SET_CALLS = """
solveset(x > 3)
solveset(x > 3, x)
solveset(xr**2 < 9, xr, S.Reals)
solveset(p**2 < 9, p, S.Reals)
solveset(p**2 - 9, p, S.Reals)
solveset(p**2 - 9, p)
solveset(q**2 - 9, q, S.Reals)
solveset(n**2 - 9, n, S.Integers)
solveset(n**2 < 9, n, S.Integers)
solveset(i**2 - 9, i, S.Integers)
solveset(x**2 - y, x, S.Reals)
solveset(x**2 - y, x, Interval(0, 5))
solveset(x - y, x, S.Integers)
solveset(x + y > 3, x, S.Reals)
solveset(a*x > 3, x, S.Reals)
solveset(a*x - 3, x, S.Reals)
solveset(p*x - 3, x, S.Reals)
solveset(a*x**2 + b*x + c, x, S.Reals)
solveset(a*x**2 + b*x + c, x)
solveset((x > 1) & (x < 4), x, S.Reals)
solveset((x > 1) | (x < -4), x, S.Reals)
solveset((x > 1) & (x < 4), x, S.Integers)
solveset(true, x, S.Reals)
solveset(false, x, S.Reals)
solveset(true, x, S.Integers)
solveset(x**2 < 4, y, S.Reals)
solveset(f(x) - 1, f(x), S.Reals)
solveset(f(x) > 1, f(x), S.Reals)
solveset(f(x)**2 - 1, f(x))
solveset(sin(x) > 0, x, Interval(0, 2*pi))
solveset(cos(x) >= Rational(1, 2), x, Interval(0, 2*pi))
solveset(cos(x) >= Rational(1, 2), x, Interval(-pi, pi))
solveset(tan(x) < 1, x, Interval(0, pi))
solveset(Piecewise((x, x < 1), (x**2 - 4, True)), x, S.Reals)
solveset(Piecewise((x, x < 1), (x**2 - 4, True)), x, S.Integers)
solveset(Piecewise((x + 5, x < 1), (x**2 - 4, x < 9)), x, S.Reals)
solvify(x**2 - 9, x, S.Reals)
solvify(sin(x) - 1, x, S.Reals)
solvify(sin(x), x, Interval(0, 10))
solvify(tan(x), x, S.Reals)
solvify(exp(x) + 1, x, S.Reals)
solvify(x**2 > 4, x, S.Reals)
solvify(sqrt(x) - 2, x, S.Reals)
""".strip().splitlines()


def random_problems():
    """More of the common sorts, with small random numbers."""
    rnd = random.Random(11)

    def c(lo=-9, hi=9):
        return rnd.choice([i for i in range(lo, hi + 1) if i])

    rels = ["<", "<=", ">", ">="]
    for _ in range(40):
        yield f"diophantine({c()}*x + {c()}*y + {c(-30, 30)})"
    for _ in range(20):
        yield f"diophantine({c()}*x + {c()}*y + {c()}*z + {c(-30, 30)})"
    for _ in range(60):
        yield (f"diophantine({c(-4, 6)}*x**2 + {rnd.choice([0, c()])}*x*y + {rnd.choice([0, c(-4, 4)])}*y**2 "
               f"+ {rnd.choice([0, c()])}*x + {rnd.choice([0, c()])}*y + {c(-40, 40)})")
    for _ in range(40):
        yield f"diophantine({c(1, 12)}*x**2 + {c(1, 12)}*y**2 - {c(1, 20)}*z**2)"
    for _ in range(30):
        yield (f"diophantine({rnd.choice([0, c()])}*x**2 + {rnd.choice([0, c()])}*y**2 + {c()}*z**2 "
               f"+ {rnd.choice([0, c()])}*x*y + {rnd.choice([0, c()])}*y*z + {rnd.choice([0, c()])}*x*z)")
    for i in range(12):
        yield f"diophantine(x**2 + y**2 + z**2 - {c(1, 90)}, permute={i % 2 == 0})"
        yield f"diophantine({c(1, 4)}*x**2 + {c(1, 4)}*y**2 - {c(1, 90)}, permute=True)"
    for i in range(30):
        yield (f"solve_univariate_inequality({c(-3, 3)}*x**2 + {c()}*x + {c()} {rnd.choice(rels)} {c()}, x, "
               f"relational={i % 2 == 0})")
        yield (f"solve_univariate_inequality(({c()}*x + {c()})/({c()}*x + {c()}) {rnd.choice(rels)} {c()}, x, "
               f"relational={i % 2 == 0})")
        yield f"reduce_inequalities([{c()}*x + {c()} {rnd.choice(rels)} {c()}, x**2 + {c()}*x {rnd.choice(rels)} {c(1, 9)}], x)"
        yield f"reduce_inequalities(Abs({c()}*x + {c()}) + {c()}*x {rnd.choice(rels)} {c()}, x)"
        yield f"solve_poly_inequality(Poly({c(-3, 3)}*x**3 + {c()}*x**2 + {c()}, x), '{rnd.choice(rels + ['==', '!='])}')"
        yield (f"solve_poly_inequality(Poly((x - {c()})*(x + {c()})**2*({c()}*x + {c()}), x), "
               f"'{rnd.choice(rels + ['==', '!='])}')")
    for i in range(60):
        k = rnd.choice([2, 3])
        v = ["x", "y", "z"][:k]
        cons = [" + ".join(f"{c(1, 7)}*{s}" for s in v) + f" <= {c(4, 40)}" for _ in range(rnd.choice([2, 3]))]
        cons += [f"{s} >= {rnd.choice([0, 0, 1, -2])}" for s in v]
        obj = " + ".join(f"{c(-3, 9)}*{s}" for s in v)
        yield f"{rnd.choice(['lpmax', 'lpmin'])}({obj}, [{', '.join(cons)}])"
        A = [[c(-5, 5) for _ in range(k)] for _ in range(3)]
        kind = i % 3
        b = [c(1, 20)/4 if kind == 2 else c(1, 20) for _ in range(3)]
        yield f"linprog({[c(-6, 9) for _ in range(k)]}, {A}, {b}{', bounds=(0, 6)' if i % 2 else ''})"
    for _ in range(25):
        yield (f"solve_poly_system([{c()}*x**2 + {c()}*y + {c()}, {c()}*x + {c()}*y + {c()}], x, y)")
        yield (f"solve_poly_system([x**2 + {c(1, 3)}*y**2 - {c(1, 9)}, {c()}*x*y + {c()}], x, y)")


def problems():
    out = [f"diophantine({e})" for e in DIOPH]
    out += [f"diophantine({e}, permute=True)" for e in DIOPH]
    for i, e in enumerate(DIOPH):
        out.append(f"classify_diop({e})")
        out.append(f"diop_solve({e})")
    out += DIOPH_CALLS
    for i, e in enumerate(UNIVARIATE):
        for j, o in enumerate(OPTIONS):
            if j < 2 or (i + j) % 4 == 0:
                out.append(f"solve_univariate_inequality({e}, x{', ' * bool(o)}{o})")
        out.append(f"solve_univariate_inequality({re.sub(r'\bx\b', 'xr', e)}, xr)")
        out.append(f"reduce_inequalities({e}, x)")
        out.append(f"reduce_inequalities([{e}, x > 0], x)")
        out.append(f"solveset({e}, x, S.Reals)")
        out.append(f"solveset({e}, x, {DOMAINS[i % len(DOMAINS)]})")
        out.append(f"solveset({e}, x, S.Integers)")
        if i % 5 == 0:
            out.append(f"solve_univariate_inequality({re.sub(r'\bx\b', 'p', e)}, p)")
            out.append(f"solveset({re.sub(r'\bx\b', 'n', e)}, n, S.Integers)")
            out.append(f"reduce_inequalities({re.sub(r'\bx\b', 'n', e)}, n)")
    out += INEQ_CALLS + LP_CALLS
    for s in POLYSYS:
        out.append(f"solve_poly_system({s})")
        out.append(f"solve_triangulated({s})")
        out.append(f"factor_system({s.partition(']')[0]}])")
    out += POLYSYS_CALLS
    out += [f"decompogen({e}, x)" for e in DECOMPOGEN] + DECOMP_CALLS
    out += [f"_solve_lambert({e}, x, gens({e}))" for e in LAMBERT]
    out += NONLIN
    for i, e in enumerate(SOLVESET):
        for j, dom in enumerate(DOMAINS):
            if j == 2 or (i + j) % 3 == 0:
                out.append(f"solveset({e}, x, {dom})")
    out += SET_CALLS
    out += random_problems()
    return list(dict.fromkeys(out))


# ---------------------------------------------------------------------------
# answers

def text(v):
    """The answer as text."""
    if isinstance(v, (tuple, list)) and not isinstance(v, sp.Basic):
        return "(" + ", ".join(map(text, v)) + ")"
    if type(v).__name__ == "DiophantineSolutionSet":
        return f"solutions({text(set(v))}, {text(v.symbols)}, {text(v.parameters)})"
    if isinstance(v, (set, frozenset)):
        return "{" + ", ".join(sorted(map(text, v))) + "}"
    if isinstance(v, dict):
        return "dict" + text(list(v.items()))
    if type(v).__name__ in ("int", "Integer"):
        return f"Integer({v})"  # (int or Integer: not compared)
    if isinstance(v, sp.Basic):
        # (`dec` can't build a CRootOf, with which `enc` checks its text)
        return ENCODER.doprint(v) if v.has(sp.CRootOf) else enc(v)
    return repr(v)


def numbered(t):
    seen = {}
    return re.sub(r"dummy_index=(\d+)",
                  lambda i: f"dummy_index={seen.setdefault(i[1], len(seen))}", t)


def fresh(o):
    """A copy with no cached facts."""
    if isinstance(o, sp.Poly):
        return sp.Poly(fresh(o.as_expr()), *o.gens)
    if isinstance(o, sp.Basic):
        return dec(enc(o))
    if isinstance(o, (list, tuple, set)):
        return type(o)(fresh(i) for i in o)
    if isinstance(o, dict):
        return {fresh(i): fresh(j) for i, j in o.items()}
    return o


def tagged(o):
    """What `exprenc.value` has no tag for: Poly(e, *gens) as the tuple
    ("Poly", e, *gens), a set as ("set", ...), a class as ("class", path),
    QQ.algebraic_field(e) as ("QQ<>", e)."""
    if isinstance(o, sp.Poly):
        return ("Poly", o.as_expr(), *o.gens)
    if isinstance(o, (set, frozenset)):
        return ("set", *o)
    if isinstance(o, (list, tuple)) and not isinstance(o, sp.Basic):
        return type(o)(map(tagged, o))
    if isinstance(o, dict):
        return {i: tagged(j) for i, j in o.items()}
    if isinstance(o, type):
        return ("class", f"{o.__module__}.{o.__name__}")
    if isinstance(o, sp.polys.domains.domain.Domain):
        return ("QQ<>", o.ext.as_expr())
    return o


class Slow(BaseException):
    pass


def stop(*_):
    raise Slow


def vector(problem, ns):
    op, args, kw = eval(problem, ns)
    vec = {"op": op, "params": {"text": problem}, "args": [value(tagged(args)), value(tagged(kw))]}
    if op.startswith("method:"):
        fn = lambda o, *args: getattr(o, op[7:])(*args)
    else:
        module, _, name = op.rpartition(".")
        fn = getattr(importlib.import_module(module), name)
    fresh_state()
    args, kw = fresh(args), {i: fresh(j) for i, j in kw.items()}
    try:
        out = fn(*args, **kw)
        if hasattr(out, "__next__"):
            out = list(out)
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    else:
        vec["out"] = {"str": numbered(text(out))}
    return vec


def run(skip, limit=0):
    ns = namespace()
    out, times = [], {}
    signal.signal(signal.SIGVTALRM, stop)  # (CPU time)
    for p in problems():
        if p in skip:
            continue
        t = time.process_time()
        try:
            signal.setitimer(signal.ITIMER_VIRTUAL, limit)
            out.append(vector(p, ns))
        except Slow:
            out.append({"params": {"text": p}, "slow": True})
        finally:
            signal.setitimer(signal.ITIMER_VIRTUAL, 0)
        times[p] = time.process_time() - t
    return out, times


def screen():
    files = []
    runs = []
    for seed in range(3):
        f = tempfile.NamedTemporaryFile(suffix=".json")
        files.append(f)
        env = {**os.environ, "PYTHONHASHSEED": str(seed)}
        runs.append(subprocess.Popen([sys.executable, __file__, "--worker", f.name], env=env))
    assert all(r.wait() == 0 for r in runs)
    results = [json.load(open(f.name)) for f in files]
    skip = collections.defaultdict(list)
    for vs in zip(*results):
        if any("slow" in v for v in vs):
            skip["slow"].append(vs[0]["params"]["text"])
        elif any(v["out"] != vs[0]["out"] for v in vs):
            skip["hash seed"].append(vs[0]["params"]["text"])
    SKIP.write_text(json.dumps(skip, indent=1) + "\n")
    print({k: len(v) for k, v in skip.items()})


def main():
    if sys.argv[1:2] == ["--screen"]:
        screen()
    elif sys.argv[1:2] == ["--worker"]:
        json.dump(run((), LIMIT)[0], open(sys.argv[2], "w"))
        return
    skip = set(itertools.chain(*json.loads(SKIP.read_text()).values()))
    vectors, times = run(skip)
    if "--times" in sys.argv:
        json.dump(times, open(sys.argv[sys.argv.index("--times") + 1], "w"))
    write("solvers_misc", vectors, "sympy.solvers on problems that SymPy's tests don't contain")


if __name__ == "__main__":
    main()
