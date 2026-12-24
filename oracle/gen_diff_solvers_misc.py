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

`--screen` runs every problem under five hash seeds and writes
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


# what the solvers rest on: as_set, and ImageSets with other sets
SETS = """
as_set(Not(1/(x**4 - 7*x**2 + 1) >= -oo))
as_set(((-4*x + 2.0)/(-0.75*x + 6) < -oo) | (Rational(8, 6)*x >= 3.25))
as_set((x - -7)*(x + -2)*(x - -5) <= -oo)
as_set((Ne(x, -oo)) | (x <= -oo))
as_set(sqrt(2)/((nn - -3)**3*(1*nn + -9)**1) > -oo)
as_set(Not(6*x < oo))
as_set((x**2 + -7 <= -7) & (Rational(4, 3)*x <= -oo))
as_set(xr + 0.1/xr > oo)
as_set(x**2 - 7 < oo)
as_set(x**2 - x < oo)
as_set(x**3 + x <= oo)
as_set(1/x < oo)
image(Lambda(x, Min(Rational(5, 9)*x, -0.75)), Interval.Lopen(-5, 0))
image(Lambda(x, Min((-9*x + -2), Rational(-5, 7))), S.Reals)
image(Lambda(x, Max(x, 2)), Interval.open(0, 1))
intersect(Interval(-oo, 0), ImageSet(Lambda(n, 2*n), S.Integers))
intersect(ImageSet(Lambda(n, 5 - 3*n), S.Integers), Interval.open(2, oo))
intersect(ImageSet(Lambda(x, 5 - 3*x), S.Integers), Interval.open(2, oo))
intersect(ImageSet(Lambda(n, pi*n), S.Integers), Interval(1, oo))
intersect(S.EmptySet, ImageSet(Lambda(n, -2*n**2 + sqrt(2)), Range(0, 10)))
image(Lambda(n, sqrt((-6*n + -2.5))), Interval.Lopen(-6, oo))
intersect(ImageSet(Lambda(x, 1/x), S.Integers), Interval(2, oo))
intersect(ImageSet(Lambda(x, 2*x**2 + Rational(-6, 2)), S.Integers), Interval(E, oo))
as_set((nn**2 >= nn) & (pi/3*nn <= nn))
is_disjoint(S.Complexes, S.EmptySet)
intersect(FiniteSet(x, 1), ImageSet(Lambda(n, -1*n + pi/3), S.Reals))
complement(S.Rationals, S.Reals)
complement(FiniteSet(0, 1, pi, 5), S.EmptySet)
image(Lambda(xr, 9*xr + -4), Union(Interval.Ropen(1, 8), FiniteSet(10)))
image(Lambda(n, 4*n + -3), Range(0, oo, 2))
union(ImageSet(Lambda(x, x**3), S.Naturals0), FiniteSet(x, 1))
intersect(Range(-4, 2), ImageSet(Lambda(i, 1/i), S.Integers))
intersect(ImageSet(Lambda(n, a*n + -6), Range(0, 10)), FiniteSet(x, 1))
complement(Union(Interval(-oo, -2), Interval(7, oo)), Interval.open(4, 5))
intersect(Interval(Rational(-9, 8), oo), ImageSet(Lambda(k, k**2 + -9*k + 9), Interval(0, 5)))
is_subset(Interval(Rational(1, 8), oo), S.Complexes)
intersect(ImageSet(Lambda(n, exp(n)), S.Integers), FiniteSet(0, 1, pi, 5))
as_set(Not(atan(nn) >= -6))
intersect(Range(2, 3), Interval(3, 6))
as_set(Not(Ne(n, oo)))
image(Lambda(n, -2/((n - 2)**3*(-4*n + 8)**2)), Interval(0, 2*pi))
intersect(ImageSet(Lambda(k, I*k), S.Integers), ImageSet(Lambda(k, 2*pi*k + pi/2), S.Integers))
intersect(FiniteSet(x, 1), ImageSet(Lambda(k, pi*k), S.Integers))
intersect(Interval(-4.5, -3.5), Interval(0, 2*pi))
complement(FiniteSet(0, 1, pi, 5), Interval.open(-oo, -6))
image(Lambda(n, -8*n + -7), S.Complexes)
image(Lambda(xr, (xr + -0.75)), S.Integers)
complement(Interval(-1.5, 7.5), Interval(-6, -5))
union(FiniteSet(x, 1), Interval(0, 2*pi))
intersect(ImageSet(Lambda(x, 1/x), S.Reals), FiniteSet(0, 1, pi, 5))
is_subset(FiniteSet(0, 1, pi, 5), FiniteSet(x, 1))
intersect(Interval(-oo, -3), ImageSet(Lambda(x, 2*pi*x + pi/6), S.Integers))
contains(ImageSet(Lambda(k, 2*pi*k + pi/3), S.Naturals0), I)
intersect(ImageSet(Lambda(n, I*n), S.Integers), S.EmptySet)
contains(Union(Interval.Lopen(4, 6), FiniteSet(8)), I)
intersect(Interval(-1.5, 5.5), S.Integers)
intersect(ImageSet(Lambda(i, p*i), Interval(0, 5)), Interval(1, oo))
union(S.EmptySet, Interval(-3, oo))
intersect(ImageSet(Lambda(i, I*i), S.Integers), Interval.open(-oo, 1))
intersect(ImageSet(Lambda(n, n**3), S.Naturals0), ImageSet(Lambda(i, 2*pi*i + pi/4), S.Integers))
intersect(ImageSet(Lambda(i, 1*i), Interval(0, 5)), Interval(0, sqrt(14)))
complement(S.Naturals, S.Naturals)
is_disjoint(FiniteSet(x, 1), Interval.open(-oo, -5))
intersect(FiniteSet(2, 4, Rational(1, 2)), S.Integers)
as_set(Not(Ne(7*nn + 6, nn)))
intersect(ImageSet(Lambda(n, n**2 + 5*n + 3), S.Reals), FiniteSet(x, 1))
intersect(ImageSet(Lambda(x, p*x), S.Integers), S.EmptySet)
image(Lambda(n, n**4 - 8*n**2 + 0), Interval(0, sqrt(4)))
intersect(ImageSet(Lambda(k, k + I*(k - -5)), S.Integers), Union(Interval(-5, -1), FiniteSet(1)))
intersect(Interval(1, oo), ImageSet(Lambda(k, pi*k), S.Naturals))
complement(Interval.open(-oo, 3.25), FiniteSet(x, 1))
intersect(FiniteSet(0, 1, pi, 5), ImageSet(Lambda(k, pi*k), S.Integers))
as_set(xr**2 >= -3)
contains(ImageSet(Lambda(n, -9*n + -7), S.Naturals), 36)
intersect(ImageSet(Lambda(k, exp(k)), Range(0, 10)), Interval(0, sqrt(19)))
as_set((2.0*x >= Rational(-4, 7)) | (-4*x > 7))
image(Lambda(n, 6*n + -3), S.Naturals)
complement(Interval.Ropen(-oo, -5), S.Naturals0)
contains(FiniteSet(0, 1, pi, 5), p)
intersect(S.Naturals0, Interval.open(3, oo))
intersect(ImageSet(Lambda(n, p*n), S.Reals), FiniteSet(x, 1))
complement(Interval(-oo, 0), S.Naturals)
intersect(S.Integers, S.Complexes)
contains(S.EmptySet, p)
complement(Complement(S.Reals, FiniteSet(0)), S.Complexes)
as_set(Not(nn**2 + -6 < -oo))
intersect(S.Reals, Range(1, 7))
image(Lambda(n, a*n), S.Reals)
as_set((Ne(-3*n + -3, oo)) & (n > -oo))
intersect(S.Reals, Interval(0, 2*pi))
is_disjoint(ImageSet(Lambda(k, 1/k), S.Naturals0), FiniteSet(x, 1))
contains(Interval.open(-oo, -5), p)
intersect(ImageSet(Lambda(x, -x), S.Integers), ImageSet(Lambda(k, p*k), Range(-5, 5, 2)))
as_set(Not(xr**2 > -4))
intersect(ImageSet(Lambda(x, I*x), S.Integers), FiniteSet(x, 1))
intersect(ImageSet(Lambda(i, pi*i), S.Naturals0), Range(-2, 6))
as_set(Not(xr < -oo))
complement(FiniteSet(0, 1, pi, 5), Interval(0.1, oo))
complement(S.Integers, S.Naturals0)
as_set((-5*xr < -oo) & (xr**2 >= 1.5))
is_disjoint(Interval(0, 8), FiniteSet(-5, 1, Rational(1, 2)))
image(Lambda(x, -1*x + GoldenRatio), S.Reals)
intersect(Union(Interval.Lopen(1, 10), FiniteSet(12)), ImageSet(Lambda(i, -i), S.Integers))
as_set((5*x > x) | (x < oo))
intersect(ImageSet(Lambda(x, -7*x + Rational(9, 9)), S.Reals), Interval.Lopen(-5, oo))
intersect(FiniteSet(0, 1, pi, 5), ImageSet(Lambda(x, x**2 + 4*x + 8), Range(-5, 5, 2)))
is_disjoint(S.Complexes, FiniteSet(x, 1))
contains(ImageSet(Lambda(k, a*k + -3), S.Integers), 28)
image(Lambda(xr, (xr - 4)**1*(-5*xr + -1)**1), S.Naturals0)
intersect(Interval(Rational(-8, 7), oo), ImageSet(Lambda(n, n**3), S.Integers))
intersect(ImageSet(Lambda(x, 4*x), Range(0, 10)), FiniteSet(x, 1))
image(Lambda(x, Min(5*x, pi)), Interval(1.5, 3.5))
intersect(S.Rationals, Interval.Lopen(4, oo))
intersect(ImageSet(Lambda(n, 9*n + -6), Interval(0, 5)), Interval.open(-oo, -2.5))
intersect(Interval.open(-oo, Rational(-9, 8)), ImageSet(Lambda(n, 5*n), S.Integers))
intersect(S.Rationals, Complement(S.Reals, FiniteSet(0)))
intersect(Interval(3, 8), ImageSet(Lambda(i, a*i + 6), S.Integers))
as_set(x < Rational(-5, 8))
contains(ImageSet(Lambda(n, exp(n)), S.Reals), n)
intersect(Interval.open(-oo, Rational(-5, 8)), ImageSet(Lambda(i, i + I*(i - -6)), S.Integers))
is_disjoint(Interval.open(-oo, -4), S.Rationals)
complement(Interval(3.5, 7.5), Complement(S.Reals, FiniteSet(0)))
intersect(ImageSet(Lambda(x, -x), S.Integers), FiniteSet(x, 1))
intersect(ImageSet(Lambda(n, 1/n), S.Naturals), S.EmptySet)
intersect(S.Naturals0, Interval(4, 13))
intersect(ImageSet(Lambda(i, p*i), S.Naturals0), FiniteSet(x, 1))
intersect(Interval(0, 2*pi), S.Reals)
intersect(Interval.Lopen(-oo, 3), S.Reals)
image(Lambda(x, a*x), FiniteSet(0, 2, Rational(1, 2)))
image(Lambda(xr, a*xr), S.Complexes)
is_disjoint(Interval(-oo, 4), FiniteSet(x, 1))
complement(S.Naturals0, S.Rationals)
intersect(ImageSet(Lambda(n, Rational(4, 3)*n**2 + -3), Interval(0, 5)), FiniteSet(x, 1))
image(Lambda(x, exp(pi/3*x)), Interval(0, sqrt(8)))
as_set(Ne(nn**2, nn))
contains(Interval(2, oo), q)
intersect(ImageSet(Lambda(i, I*i), Range(-5, 5, 2)), Interval(-6, oo))
contains(Interval.open(3, 9), I)
intersect(Interval.Lopen(1, 10), FiniteSet(2, 7, Rational(1, 2)))
intersect(ImageSet(Lambda(n, a*n + -4), S.Naturals0), Interval(8, oo))
intersect(ImageSet(Lambda(i, 3.25*i), S.Integers), Interval(1.5, oo))
intersect(Interval(1, oo), ImageSet(Lambda(i, p*i), S.Integers))
image(Lambda(xr, (xr - -3)*(xr + Rational(9, 2))*(xr - 4)), Complement(S.Reals, FiniteSet(0)))
as_set(n > 1)
intersect(S.Rationals, Range(0, oo, 2))
as_set(Not(x**4 - 4*x**2 + 0 >= 7))
contains(Interval.open(-oo, -3), I)
complement(FiniteSet(0, 2, Rational(1, 2)), Union(Interval.Lopen(-3, 6), FiniteSet(8)))
contains(S.Complexes, nn)
intersect(Interval(-4.5, 3.5), S.Integers)
intersect(ImageSet(Lambda(n, 2*pi*n + pi/5), S.Integers), S.EmptySet)
is_subset(Interval(2.0, oo), ImageSet(Lambda(x, sqrt(x)), S.Integers))
contains(Complement(S.Reals, FiniteSet(0)), oo)
intersect(ImageSet(Lambda(k, 1/k), S.Integers), Interval.open(-oo, 8))
intersect(ImageSet(Lambda(n, 0.1*n**2 + Rational(-3, 9)), Range(0, 10)), S.EmptySet)
as_set(Not(Ne(-4*p, 1.5)))
contains(ImageSet(Lambda(i, I*i), S.Integers), oo)
as_set(Not(x**2 + -6 > oo))
is_subset(S.EmptySet, Interval.open(-oo, 6))
image(Lambda(n, (n - 1)**3*(2*n + 2)**2), Interval(-2.5, -1.5))
contains(ImageSet(Lambda(n, -n), Range(-5, 5, 2)), x)
contains(ImageSet(Lambda(n, -n), Range(-5, 5, 2)), p)
union(Interval(0, sqrt(17)), Union(Interval.Ropen(3, 10), FiniteSet(12)))
intersect(ImageSet(Lambda(n, p*n), Interval(0, 5)), FiniteSet(0, 1, pi, 5))
union(Union(Interval.Ropen(-2, -2), FiniteSet(0)), S.Reals)
complement(Range(-1, 2), Interval(4, oo))
image(Lambda(x, Max((x + Rational(-7, 2)), sqrt(3)/2)), Complement(S.Reals, FiniteSet(0)))
complement(S.Reals, S.Complexes)
intersect(S.Naturals, Interval(-oo, -4))
as_set(Not(x**2 < -oo))
contains(ImageSet(Lambda(i, -1*i + Rational(4, 2)), S.Integers), n)
union(S.Rationals, Interval(1.5, 6.5))
contains(ImageSet(Lambda(i, 1/i), S.Integers), 2*pi)
intersect(FiniteSet(0, 1, pi, 5), ImageSet(Lambda(k, a*k + -4), S.Integers))
intersect(Interval.Ropen(-oo, 2), S.Integers)
intersect(Interval.Ropen(-oo, -5), Interval.open(0, 0))
contains(ImageSet(Lambda(n, 1/n), S.Integers), p)
intersect(ImageSet(Lambda(n, -n), S.Naturals), FiniteSet(0, 1, pi, 5))
intersect(S.Reals, S.Naturals)
""".strip().splitlines()

# periodic equations and inequalities over many domains
TRIG = """
solveset(exp(sin(pi*x)) - 1, x, Union(Interval(-oo, 0), Interval(3, oo)))
solve_univariate_inequality(atan(n) >= sqrt(3)/2, n, relational=False, domain=S.Naturals)
solveset(exp(sin(x)) >= 4, x, FiniteSet(-6, 1, Rational(1, 2)))
solve_univariate_inequality(nn*cos(nn) < 0, nn, relational=False, domain=Range(0, oo, 2))
solveset(tanh(9*n) - Rational(-4, 2), n, Interval(-2.5, -2.5))
solveset(tanh(pi*x) - 1, x, Interval.Ropen(-oo, -2))
solve_univariate_inequality(exp(I*pi*q) < 1, q, relational=True, domain=Complement(S.Reals, FiniteSet(0)))
solveset(2*sin(q + pi/5) < 0, q, Interval(3.5, 11.5))
solveset(Ne(sin(pi*x), -1), x, Interval(0, 2*pi))
solveset(exp(cot(x + pi/2)) - sqrt(3)/2, x, Interval(0, sqrt(10)))
solveset(Eq(cos(y/2)**2 - cos(y/2)**2, 0), y, Union(Interval(-oo, -3), Interval(5, oo)))
solvify(Mod(x + pi/5, 2) - sqrt(2)/2, x, Interval(-1.5, 3.5))
solvify(sin(pi*x) - sqrt(2)/2, x, S.Reals)
solve_univariate_inequality(sinh(nn/2) <= 6, nn, relational=False, domain=S.Naturals0)
solveset(csc(pi*x) + tan(x) - -1, x, Union(Interval(-oo, -4), Interval(-3, oo)))
solveset(-9*cos(3*nn + Rational(9, 7)) > 0, nn, Interval.Ropen(2, 6))
solveset(x*sin(x) - sqrt(3)/2, x, FiniteSet(-3, 0, Rational(1, 2)))
solveset(sec(9*q)**2 > -9, q, Complement(S.Reals, FiniteSet(0)))
solvify(exp(tan(-9*nn)) - sqrt(3)/2, nn, S.Naturals)
solveset(exp(I*x/2) - -1, x, Complement(S.Reals, FiniteSet(0)))
solveset(asin(3*q + Rational(7, 4)) - 0, q, Complement(S.Reals, FiniteSet(0)))
solveset(-sqrt(5)*cos(y + pi/5) - Rational(-3, 6), y, Interval.open(-2, oo))
solveset(-8*cos(x) >= 9, x, S.Reals)
solveset(exp(1*nn) + exp(-(1*nn)) < Rational(1, 2), nn, Range(0, oo, 2))
solveset(exp(pi*nn) + exp(-(pi*nn)) <= sqrt(2)/2, nn, S.Reals)
solveset(Abs(sin(3*x + 6)) >= -2.5, x, S.Integers)
solveset(2*cot(-7*x) - -1, x, Complement(S.Reals, FiniteSet(0)))
solveset(sin(2*xr)**2 - -1, xr, S.Reals)
solve_univariate_inequality(Ne(acos(xr/2), sqrt(3)/2), xr, relational=True, domain=Interval.Lopen(4, oo))
solveset(Abs(sec(3*i + pi/3)) - 1, i, S.Rationals)
solveset(tan(a*n) - sqrt(2)/2, n, S.Complexes)
solve_univariate_inequality(Ne(Mod(a*y, 7), -9), y, relational=False, domain=Interval(-4, 1))
solveset(exp(I*6*nn) - 1, nn, Interval.Lopen(-4, -1))
solveset(sec(nn + pi/4)**2 - -1, nn, S.Complexes)
solveset(Mod(3*xr + Rational(1, 8), 3) - 1, xr, S.Reals)
solveset(exp(cos(x/2)) > 0, x, Range(0, oo, 2))
solveset(Eq(tan(a*x) + sin(x), 1), x, Range(-2, 0))
solveset(sin(x + pi/2)**2 - sin(x + pi/2)**2 - sqrt(2)/2, x, S.Integers)
solve_univariate_inequality(Mod(xr, 3) <= sqrt(2)/2, xr, relational=True, domain=Interval(0, 2*pi))
solveset(8*sin(2*x) - -4, x, S.Reals)
solveset(Ne(cos(2*x)**2 - cos(2*x)**2, Rational(1, 2)), x, Range(-1, 6))
solveset(x*sin(x) - sqrt(3)/2, x, Interval.open(-oo, -2))
solveset(x*sec(x) < sqrt(2)/2, x, Range(-6, 1))
solve_univariate_inequality(csc(x + pi/2)*cos(x) < -1, x, relational=False, domain=Union(Interval(4, 4), FiniteSet(6)))
solve_univariate_inequality(cos(-1*x)**2 <= 0, x, relational=True, domain=Interval(0, 6))
solveset(sin(a*x) + sin(a*x) >= Rational(1, 2), x, S.Reals)
solve_univariate_inequality(csc(x)*tan(x) < 1, x, relational=False, domain=Interval.Ropen(-3, 6))
solveset(Abs(sin(pi*y)) - -1, y, S.Complexes)
solveset(cosh(3*xr + 1) >= Rational(1, 2), xr, Range(-3, 2))
solveset(sin(x)*cos(x) - sqrt(3)/2, x, Interval(0, sqrt(8)))
solvify(exp(x + pi/6) + exp(-(x + pi/6)) - 0, x, Interval.Lopen(0, oo))
solvify(exp(sin(pi*p)) - sqrt(2)/2, p, Interval(0, sqrt(17)))
solveset(Abs(csc(2*xr)) - 1, xr, S.Rationals)
solveset(exp(sec(a*nn)) - 0, nn, S.Rationals)
solve_univariate_inequality(sec(x)*cos(x) > sqrt(2)/2, x, relational=False, domain=FiniteSet(-2, 1, Rational(1, 2)))
solveset(cos(3*x + E) - -1, x, S.Integers)
solveset(sec(9*x)**2 - sqrt(3)/2, x, Range(0, oo, 2))
solveset(sin(x/2) - 0, x, Interval(0, 2*pi))
solveset(-5*csc(3*y) - sqrt(2)/2, y, FiniteSet(-1, 6, Rational(1, 2)))
solvify(exp(I*a*x) - 0.5, x, Interval.Ropen(4, 9))
solveset(tan(a*xr)**2 - 1, xr, Interval(2, 7))
solveset(Abs(tan(a*x)) - 3, x, Interval(-1.5, 2.5))
solvify(sec(2*x) + sec(2*x) - Rational(1, 2), x, Complement(S.Reals, FiniteSet(0)))
solveset(sinh(x + pi/5) - -1, x, Union(Interval(3, 8), FiniteSet(10)))
solveset(exp(2*x) + exp(-(2*x)) < sqrt(2)/2, x, Range(0, oo, 2))
solveset(Mod(3*i + 3, 6) - -1, i, Complement(S.Reals, FiniteSet(0)))
solve_univariate_inequality(Mod(2*xr, 2) >= -1, xr, relational=False, domain=Interval.Lopen(-oo, 2))
solveset(asin(-1*i) - 0, i, S.Naturals)
solve_univariate_inequality(Abs(cot(-7*x)) < -1, x, relational=False, domain=Interval.Lopen(0, 1))
solveset(q*cot(q) - Rational(1, 2), q, Interval.Ropen(-oo, 3))
solveset(-7*cos(3*p + Rational(9, 2)) - sqrt(3)/2, p, Interval(-5.5, -3.5))
""".strip().splitlines()

# parameters, functions as unknowns, unusual domains
ODD = """
solve_univariate_inequality(x + 0.5/x > Rational(5, 5), x, relational=False, domain=ImageSet(Lambda(n, 8*n + 7), S.Integers))
solve_univariate_inequality(-9/((xr - -5)**2*(4*xr + -7)**2) < 8, xr, relational=False, domain=ImageSet(Lambda(n, 6*n + 1), S.Integers))
solveset((2.0*i + -8)/((i - -8)**3*(6*i + -1)**1) < 9, i, ImageSet(Lambda(n, 3*n + -3), S.Integers))
solveset((7*x)/(6*x), x, Interval(a, 1))
reduce_inequalities(Xor(Abs(-8*x + sqrt(2)) + Abs(x - -3) <= 7, (x**4 - 4*x**2 + 8)/(GoldenRatio*x**2 + -1*x + 4) <= -2))
reduce_inequalities([Eq(Abs((x - -5)**1*(7*x + 6)**2), 9), Abs(-8*y + Rational(2, 4)) + Abs(y - 2.0) < 9])
lpmin(x*y, [a >= pi, (x >= 0) & (x <= 4), a >= 1])
solveset(Abs((nn - 8)**1*(-2*nn + -8)**2) > Rational(-6, 6), nn, ImageSet(Lambda(n, -7*n + 4), S.Integers))
lpmin(a*x, [f(x) <= -2, (x >= 0) & (x <= 4), y <= 8])
reduce_inequalities(And((x - -3)*(x + -1)*(x - -5) >= -7))
solve_univariate_inequality(y**2 <= -5, x, relational=False)
solveset(x + -9/x > 9, x, Complement(Union(Interval(-oo, -2), Interval(-2, oo)), Range(0, 6)))
solveset(Eq((5*x + -9)/(pi/3*x**2 + Rational(-2, 6)*x + -9), -7), x, Union(Interval.Lopen(4, 6), FiniteSet(8)))
solveset(atan(xr), xr, Intersection(Interval.Lopen(-2, oo), Interval.Lopen(1, 8)))
lpmin(x + y, [x > -5, Eq(x, y), true])
lpmin(2*n + m, [f(x) < -6, x >= y, y <= 8])
reduce_inequalities(Xor(Abs(-8*q + 0.1) + Abs(q - -8) >= 2))
solve_univariate_inequality(Eq(q*x, Rational(-5, 8)), x, relational=True)
reduce_inequalities([x + 6/x >= 9, y**4 - 3*y**2 + 8 >= -7])
reduce_inequalities([(6*x**2 + -5*x + -6)/(8*x + 3.25) <= 2, y + 2.0/y > 8])
solve_univariate_inequality(p*x**2 - 1 > Rational(4, 9), x, relational=True)
solveset(p*x**3 + p*x + c, x, S.Complexes)
solveset(x, x, ImageSet(Lambda(n, 8*n + 8), S.Integers))
solve_univariate_inequality(q*x > pi, x, relational=False)
solve_univariate_inequality(Abs(4*x + 9) + Abs(x - 6) <= Rational(-5, 2), x, relational=False, domain=Range(0, oo, 2))
solveset(Abs(-2.5*x + -3) < Rational(-3, 8), x, Union(Interval(-6, 1), FiniteSet(3)))
reduce_inequalities([(nn - 4)**1*(2*nn + 9)**2 >= -8, Abs(3.25*y**2 + 2.0*y + 5) > -3])
reduce_inequalities(Not(x + -9/x <= 1.5))
solveset(a*p**2 + Rational(4, 5)*p - p, p, Interval.open(-oo, 3))
solveset(exp(-4*xr), xr, Interval(-6, 1))
solveset(q*xr**2 + p*xr + r, xr, Interval.Ropen(-3, 1))
solveset(Abs(x), x, ImageSet(Lambda(n, 9*n + 5), S.Integers))
lpmin(x*y, [x + y < -4, f(x) >= 0, y >= 0])
reduce_inequalities(Xor(Abs(-4*x + 9) + Abs(x - -0.75) > 1.5, Eq(x + 3.25/x, -1)))
solveset((Derivative(f(x), x) - 1)**2*(-2*Derivative(f(x), x) + 2)**1 < -3, Derivative(f(x), x), S.Rationals)
solve_univariate_inequality(3.25*p + pi/3 >= -7, p, relational=False, domain=FiniteSet(a, 1, 2))
solveset(Abs(-3*n + -6) + Abs(n - Rational(3, 4)) - -2, n, Union(S.Reals, FiniteSet(3, 7, Rational(1, 2))))
solveset((x - -1)*(x + 8)*(x - 4), x, ImageSet(Lambda(n, 7*n + 5), S.Integers))
solveset(Piecewise((p, p < 9), (2*p, True)), p, Union(Interval(-oo, -2), Interval(2, oo)))
solveset((x - -1)*(x + Rational(5, 9))*(x - -6) - -1, x, FiniteSet(a))
solveset(floor(x), x, S.UniversalSet)
reduce_inequalities([Eq(-3*Abs(x) + 1, 3), Abs(x)**4 - 9*Abs(x)**2 + 8 < GoldenRatio], [Abs(x)])
solve_univariate_inequality(Ne(p*x**2 - 1, 7), x, relational=True)
solveset(floor(xr), xr, Interval(-1, oo))
solveset(Piecewise((0.5*nn, nn < -2), ((3.25*nn + 1), True)), nn, S.UniversalSet)
lpmax(f(x), [x + y < Rational(1, 2), n >= m, a >= 1])
solve_univariate_inequality(Abs(i**4 - 4*i**2 + 5) <= -7, i, relational=False, domain=S.UniversalSet)
solve_univariate_inequality(x + 8/x < Rational(-5, 4), x, relational=False, domain=Interval(p, oo))
solveset(a*nn**2 + p*nn + c, nn, Range(0, oo, 2))
solveset((exp(x) - 6)*(exp(x) + 4)*(exp(x) - 9), exp(x), S.Rationals)
solveset((-8*q**2 + 6*q + -7)/(-3*q + 9) >= 4, q, ImageSet(Lambda(n, -5*n + 1), S.Integers))
solve_univariate_inequality(a > Rational(-5, 5), x, relational=False)
solve_univariate_inequality(Ne(a, Rational(-1, 7)), x, relational=True)
solveset(Min((3*x + -5), -1), x, ImageSet(Lambda(n, 2*n*pi), S.Integers))
lpmax(x*y, [a < -0.75, x <= 5, true])
reduce_inequalities(Xor(Abs(Rational(5, 5)*n**2 + -4*n + -1) >= 6))
solveset(x + Rational(9, 7)/x - -9, x, FiniteSet(a, 1, 2))
solveset(a*q**2 + 0*q + c, q, Range(-6, 3))
solve_univariate_inequality(Eq(p*x + r, 5), x, relational=False)
lpmax(x, [x + y <= 4, x <= 5, a >= 1])
lpmin(f(x), [x >= -8, x >= 0, true])
reduce_inequalities([8*x**2 + -3*x + -9 < 1.5, (y - 2)*(y + -1)*(y - 4) >= 8])
solveset(r*p**2 + 7*p - p, p, S.Integers)
lpmax(x, [Eq(x, -3), x >= y, y >= 0])
solveset(Abs(9*x + 7) + Abs(x - 2) - Rational(-3, 7), x, ConditionSet(x, x > 3, S.Reals))
solveset(f(x)**4 - 5*f(x)**2 + 6, f(x), Range(-1, 2))
reduce_inequalities(Or(p + Rational(9, 2)/p >= -4))
solve_univariate_inequality(p + 0.5/p <= Rational(-5, 6), p, relational=False, domain=FiniteSet(a))
lpmin(x/2 - y, [n - m <= Rational(-2, 9), x >= y, m >= 1])
solveset((x**2 + Rational(7, 4)*x + 6), x, Intersection(Interval(0, 2*pi), S.Rationals))
solveset((1 - x), x, Union(S.Integers, S.Complexes))
solveset(-4*x + 6 - 3.25, x, S.UniversalSet)
solveset(xr + -0.75/xr - 5, xr, Union(Union(Interval(-oo, 2), Interval(7, oo)), S.Reals))
solveset((x - -7)*(x + 4)*(x - 3), x, ImageSet(Lambda(n, 5*n + 5), S.Integers))
solveset(a*x**1 + b*x - r, x, Interval(0, sqrt(7)))
solveset(Derivative(f(x), x)**4 - 9*Derivative(f(x), x)**2 + 2, Derivative(f(x), x), Interval(4, oo))
solveset(Eq(3*Derivative(f(x), x) + -2, 5), Derivative(f(x), x), Union(Interval.Lopen(-6, 2), FiniteSet(4)))
solveset(Ne(8/((x - 5)**3*(3*x + 8)**1), 6), x, Union(S.Reals, S.Complexes))
solveset((sin(x) - 2)*(sin(x) + -2)*(sin(x) - 3) >= 2.0, sin(x), Range(0, 2))
solve_univariate_inequality(-3*nn**2 + 9*nn + 9 <= -6, nn, relational=False, domain=Intersection(Interval(0, 2*pi), Range(2, 9)))
lpmax(f(x), [a < 6, f(x) >= 0, y >= 0])
solveset(log(x), x, ImageSet(Lambda(n, 6*n + 1), S.Integers))
""".strip().splitlines()

# more of all sorts, made with random numbers
MORE = """
solvify((1.5*i + -4) - -8, i, Range(0, oo, 2))
linprog([-5, 4, -1], [[8, -5, 6], [-5, 7, 4], [7, -9, 7]], [-3, -4, 7], bounds=(None, 7))
solve_poly_inequality(Poly((x - -7)*(x + pi)*(x - -4), x), '<')
solveset(Rational(-7, 8)*xr + 1 - -sqrt(5), xr, Interval.Lopen(-2, oo))
solveset((x**2 + pi*x + 7) >= -1, x, Interval.Ropen(-6, oo))
linprog([8, -4], [[-4, -1], [5, -1], [6, -1], [-8, -7]], [-1, -9, 5, 6])
lpmax(-8*x + -8*y + 8*z + 4, [2*z + 6*y <= 2, -8*y + 4*x <= 5, 6*z + 7*y + 5*x <= -3, 1*z + 3*y <= -6, z >= 0])
lpmin(-1*x + 9*y + -6*z, [8*z + Rational(-8, 6)*y <= -6, x >= 0, y >= 0, z >= 0])
solveset(Abs(Rational(-2, 7)*n + Rational(-2, 4)) < pi/3, n, Interval.open(-6, 1))
solveset((x)/(x) - -9, x, S.Naturals0)
solveset(Piecewise((exp(9*xr), xr < -1), (log(xr), True)) - -1, xr, S.Rationals)
linprog([4, -6, 2], [[-8, -9, -3]], [2], [[-6, 9, -6]], [8], bounds=[(0, None), (None, None), (None, 3)])
solveset(((Rational(-2, 9)*x + -3))*(-2.5*x) - Rational(-7, 6), x, Range(-5, 0))
reduce_inequalities([Eq(p + -2.5/p, 2.0), Ne((6*p)/((p + 5)), -2)], [p])
lpmax(0.1*x + 0.1*y, [-9*x + -5*y <= 0.1, 0.1*y + 0.1*x >= 3.25, -6*y + -3*x <= Rational(-8, 5), x >= 1])
reduce_abs_inequality(Abs(-4*xr + -8) - 4, '!=', xr)
solveset(Abs(8*x + -0.75) + Abs(x - 4) < -9, x, S.Complexes)
solve_univariate_inequality(1*x > Rational(3, 2), x)
solveset((q + sqrt(2)) <= GoldenRatio, q, Union(Interval.open(4, 7), FiniteSet(9)))
lpmax(1*x + -6*y + 4, [-8*y + 7*x >= -3, x >= 0, y >= -3])
solve_univariate_inequality(8*x >= 2.0, x, relational=False, continuous=True)
lpmin(3*x + -5*y + -3*z + 4, [-5*z + 3*y + -1*x <= 4, 5*z <= 4, x >= 0, y <= 5])
reduce_inequalities([0.1*x + 3 <= Rational(-2, 7), a*x + 0 >= 1, 8*x + -1*x > -2], x)
solve_univariate_inequality((n**2 + -4*n + E) <= Rational(-4, 4), n, relational=False)
lpmax(3*x + -8*y + 4, [Rational(7, 3)*x >= -sqrt(5), x >= 1, y >= 0, y <= 9])
solveset((p - -1)*(p + 2)*(p - 1) >= -2, p, Union(Interval(-oo, -3), Interval(2, oo)))
reduce_abs_inequalities([(Abs(3*xr + -7) - 5, '>'), (Abs(xr + -6) - 4, '<=')], xr)
solveset(((xr - sqrt(3)/2)*(xr + -4)*(xr - -8) > -8) | ((xr - 1)**2*(3*xr + -6)**1 < 8), xr, S.Naturals)
solve_univariate_inequality(Abs(Rational(5, 5)*xr + -9) >= 8, xr)
solveset(-4/((x - -3)*(x + 1)*(x - 9)) > Rational(1, 9), x, S.Complexes)
solveset(-4*x >= -9, x, S.Naturals)
reduce_inequalities([9*n + Rational(5, 3) <= 0.1, -0.75*n + 9 < Rational(8, 3)])
reduce_abs_inequalities([(Abs(-6*xr + 8) - 4, '<='), (Abs(xr + 3) - -3, '>')], xr)
solveset(exp((q + 9)) - -9, q, S.Reals)
solvify((sqrt(7*x))**3 - -1, x, Interval(0, 2*pi))
solve_univariate_inequality((x**2 + -1*x + Rational(-3, 6)) < 8, x, domain=S.Integers)
solveset(Ne(((-1*n + -7) - (Rational(6, 5)*n + 9)), 9), n, Union(Interval.Ropen(0, 1), FiniteSet(3)))
reduce_rational_inequalities([[(xr**4 - 7*xr**2 + 0, '>'), (-7*xr + sqrt(2), '<'), (-4*xr + -7, '<')]], xr, relational=False)
reduce_inequalities([log(x) < Rational(-1, 6), -5*x + Rational(9, 5)*y >= Rational(1, 3), x**4 - 4*x**2 + 7 > -2.5], [x])
solveset(2**((x + 3)) < -2, x, S.Naturals)
solveset((5 - xr) >= -4, xr, Interval.Ropen(-3, oo))
solveset((2 - x) <= pi, x, Interval.Ropen(4, 9))
reduce_inequalities([7*i + 9 > Rational(9, 4)], i)
reduce_abs_inequality(Abs(xr - -4)*2 - 3, '>=', xr)
reduce_inequalities([Eq(x**4 - 4*x**2 + 8, 0.5), Ne((x - 6)*(x + 6)*(x - -3), -8), x < -1], [x])
solveset(Eq((-4 - x), sqrt(3)/2), x, S.Integers)
solve_univariate_inequality(1/(q) >= 2, q, relational=False, domain=Range(-4, 4))
solve_univariate_inequality(Abs((n + 6)) >= GoldenRatio, n)
lpmax(-1*x + 9*y + 4, [2*x + 1*y <= -5, 5*y + -5*x <= -4, -4*x + 3*y <= -2, x >= 0])
lpmax(-6*x + -1*y + 6*z + 4, [2*x + 9*y + 5*z >= 1, x >= -3, y >= 1, z >= 0])
solve_poly_inequality(Poly(GoldenRatio*x + -0.75, x), '==')
solve_univariate_inequality(x > -0.75, x)
solve_univariate_inequality(Abs((xr - 7)**2*(7*xr + -9)**2) <= -9, xr, domain=Range(-5, -1))
reduce_inequalities([i < -2, Ne(i**4 - 7*i**2 + 6, 3.25), (3*i)/((i + Rational(5, 4))) >= -1], i)
solve_univariate_inequality(Abs(x) < -2.5, x, relational=False, domain=Interval(3.5, 10.5))
solve_univariate_inequality((-7 - q) < -7, q, domain=Union(Interval.Ropen(4, 11), FiniteSet(13)))
solve_univariate_inequality(((q + Rational(7, 8)) + 4*q) < 6, q, domain=Union(Interval(-oo, 1), Interval(8, oo)))
reduce_inequalities([(nn - -1)**2*(5*nn + 6)**1 < 1.5, q*nn + r > c], nn)
reduce_inequalities([x**4 - 5*x**2 + 3 >= 3.25])
solveset((i**2 + 3*i + -7) > GoldenRatio, i, S.Integers)
reduce_abs_inequalities([(Abs(-3*xr + 4) - 9, '>'), (Abs(xr + Rational(-5, 8)) - 3.25, '>')], xr)
reduce_inequalities([6*xr + 8*y < 0.5, Ne(sinh(xr), 7)], [xr])
reduce_abs_inequalities([(Abs(1*xr + -6) - 6, '<'), (Abs(xr + -6) - E, '<')], xr)
solveset(Eq(Abs(Rational(7, 8)*x), -9), x, S.Rationals)
diophantine((3*z**2 + 3*w**2 + 3*y**2 - 0)/3)
reduce_inequalities([Ne(2.0*x + 5*x, 4), Min((-2.5*x + -1), -7) <= 4], x)
solve_poly_system([2*x + 9*y + -4, x**2 + -7*x*y + -3*y**2 + Rational(1, 2)], y, x)
lpmax(5*x + 4*y + 8*z + 4, [6*y <= 4, Eq(-5*x + -7*y + 5*z, -9), x >= 1, y >= 0, y <= Rational(9, 2), z >= -3])
diophantine(0*y**2 + 0*y*z + 5*z**2 + 8*y + 0*z + -18, syms=[y, x])
linprog([-2, -3, 9], [[9, 1, 1], [-7, 8, -9], [-3, -5, 7]], [-5, -2, -4], bounds=[(-1, 4), (None, None), (None, 3)])
solve_univariate_inequality(Eq(-6/(3*x + -1), -0.75), x, domain=S.Reals)
solve_rational_inequalities([[((Poly((x - 5)*(x + Rational(-1, 6))*(x - -1), x), Poly(1, x)), '>')]])
decompogen((sqrt(x))**2 + 3*(sqrt(x)) + 1, x)
diophantine((1*w**2 + 1*y**2 + 1*z**2 + 1*x**2 - 18)*sqrt(2), n)
reduce_inequalities([y*x + 0 <= p, x <= -3])
diophantine(13*w + 38, n)
solveset(((x + 1.5))**3 - -8, x, S.Reals)
diophantine(0*nn**2 + 0*m**2 + 9*Y**2 + 0*nn*m + 0*m*Y + 0*nn*Y)
solveset((1/((-sqrt(5)*x + -9)))**Rational(1, 3) - 9, x, S.Reals)
diophantine(-1*Z**2 + 0*Z*x + -3*x**2 + 0*Z + 0*x + 35, syms=[y, x])
lpmin(7*x + -8*y + -3*z + 4*w + 4, [2*w + 3*z + 1*y <= -1, x >= 0, x <= Rational(9, 2), z >= 0, w >= -3])
solveset(n + 4/n - -2, n, Complement(S.Reals, FiniteSet(0)))
solve_univariate_inequality(xr + Rational(9, 6)/xr > -8, xr, relational=False, domain=FiniteSet(0, 8, Rational(1, 2)))
solve_univariate_inequality((n**2 + 9*n + -9) <= 3, n)
linprog([7, 2], [[7, 9]], [-1], [[6, -3]], [-1], bounds=(0, 9))
reduce_abs_inequality(Abs(xr - -2) + Abs(xr + 6) - 8, '!=', xr)
reduce_inequalities([-4*x + 3*x > -8, x > Rational(7, 3)])
solveset(sin(x/2) > -5, x, Interval.open(0, oo))
classify_diop(6*z**2 + 0*z*w + 1*w**2 + 2*z + -5*w + -17)
solveset(-3*x + Rational(-2, 4) > -5, x, Complement(S.Reals, FiniteSet(0)))
diophantine(-5*z**2 + -7*w**2 + -7*y**2 + -4*z*w + 0*w*y + 0*z*y, n)
diophantine(Eq(-2*x**2 + 2*x*w + 3*w**2 + 0*x + 4*w + -45, x*-4), n)
classify_diop(4*x**2 + 3*y**2 - 4*z**2)
classify_diop(0*z**2 + -7*z*y + -1*y**2 + -9*z + 0*y + 38)
diophantine(Eq(2*z**2 + 9*y**2 - 5*x**2, z*-5))
diophantine(Eq(w**4 + y**4 + z**4 + x**4 - 97, z*1))
diophantine((q**4 + ev**4 - 65)*(2*x**2 + 2*y**2 + 2*z**2 - 90), n)
diophantine(0*y**2 + 0*x**2 + 9*z**2 + -6*y*x + 0*x*z + 1*y*z)
classify_diop(3*y**2 + 3*w**2 + 3*x**2 + 3*z**2 - 66)
diop_solve(3*w**2 + 3*x**2 + 3*z**2 - 102)
diophantine(expand((5*x + 26)*(x + -1)), n)
diophantine(12*z + -10*y + -3*w + 3*x + -18, permute=True)
diophantine(0*x**2 + -3*x*z + 4*z**2 + 0*x + 0*z + -33, syms=[w, x, y, z], permute=True)
diophantine((9*w**2 + 4*x**2 + -4*y**2)*y, syms=[y, x])
diophantine(0*y**2 + 0*y*w + -5*w**2 + 0*y + 0*w + -26, nn)
diophantine(Eq(0*x**2 + 8*y**2 + -5*w**2 + 9*x*y + 0*y*w + -9*x*w, y*-1))
diop_solve(12*w + -14*x + -8*y + -13*z + 26)
diophantine((2*z**2 + 2*w**2 - 16*x**2)/3, a)
diophantine(0*x**2 + 0*y**2 + 7*w**2 + 0*x*y + 2*y*w + -1*x*w, syms=[y, x])
diophantine(0*z**2 + 0*z*y + -3*y**2 + 2*z + 0*y + -7)
diophantine(2*x**2 + 2*z**2 + 2*y**2 - 10, permute=True)
diophantine(1*z**2 + 4*w**2 - 16*y**2, n)
diop_solve(0*x**2 + 0*x*z + -5*z**2 + -1*x + 0*z + -28)
diophantine(0*y**2 + 4*x**2 + 9*z**2 + -5*y*x + -9*x*z + 0*y*z, nn)
diop_solve((1*i + 5)*(2*x**2 + 2*z**2 - 4*w**2))
diophantine(12*z + 2*w + -9*y + 31, permute=True)
diophantine(Eq(0*p**2 + 0*p*m + -6*m**2 + 0*p + 0*m + 54, x*-9), permute=True)
classify_diop(13*y + 3*w + 7*z + 0)
diophantine((16*y**2 + 1*x**2 + 16*z**2 + -1*w**2)*w)
diophantine((0*x**2 + -8*x*w + 1*w**2 + 0*x + -1*w + -23)/6)
decompogen(sin(exp(a*x + b)), x)
bivariate_type(expand((x*y + 8*x)**3) - -2, x, y)
decompogen(Abs(expand((x**2 + 1)**2 + 5*(x**2 + 1))), x)
nonlinsolve([(x - -5)*(y - -1), x*y - 2], [x, y])
decompogen(Max((f(1/x))**2 + 3*(f(1/x)) + 1, 5), x)
bivariate_type(sin(x*y + -2*y) - 8*(x*y + -2*y), x, y)
linsolve([6*x + 1*y + -9*z + a], (x, y, z))
linsolve([6*x + -9*y + 3*z + b], z, x, y)
decompogen(Max(sqrt(1/x), 8), x)
decompogen(log((exp(x**3))**-1), x)
decompogen(Abs(cos(log(sqrt(x)))), x)
linsolve([Eq(3*x + a*y + a*z + a, b)], x, y, z)
linsolve([Eq(pi/3*x + b*y + Rational(8, 6)*z + -0.75, 1)], (x, y, z))
linsolve([-1*x + a*y + b*z + 6, Eq(Rational(2, 7)*x + 9*y + -4*z + b, -9), 2*x + a*y + 7*z + -2], z, x, y)
linsolve([a*x + b*y + 2*z + -9], x, y, z)
linsolve([a*x + b*y + 9*z + -2], z, x, y)
linsolve([4*x + 0.5*y + -8*z + 2], x, y, z)
nonlinsolve([x**2 + y**2 - 14, (x - 8)*(y - -8)], [x, y])
linsolve([-2*x + Rational(-1, 6)*y + b*z + b], x, y, z)
nonlinsolve([y - log((x + 3)), x**2 + y**2 - 13], [x, y])
nonlinsolve([x**2 - -1, -6*x + -4*y + -2.5], [x, y])
nonlinsolve([y - Max((x + -0.75), -0.75), -4*x + -7*y + -4], [x, y])
nonlinsolve([a*x + y - 2, -7*x + 2*y + -7], [x, y])
""".strip().splitlines()


def random_problems():
    """More of the common sorts, with small random numbers."""
    rnd = random.Random(11)

    def c(lo=-9, hi=9):
        return rnd.choice([i for i in range(lo, hi + 1) if i])

    rels = ["<", "<=", ">", ">="]
    for _ in range(20):
        yield f"diophantine({c()}*x + {c()}*y + {c(-30, 30)})"
    for _ in range(20):
        yield f"diophantine({c()}*x + {c()}*y + {c()}*z + {c(-30, 30)})"
    for _ in range(40):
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
    for i in range(12):
        yield (f"solve_univariate_inequality({c(-3, 3)}*x**2 + {c()}*x + {c()} {rnd.choice(rels)} {c()}, x, "
               f"relational={i % 2 == 0})")
        yield (f"solve_univariate_inequality(({c()}*x + {c()})/({c()}*x + {c()}) {rnd.choice(rels)} {c()}, x, "
               f"relational={i % 2 == 0})")
        yield f"reduce_inequalities([{c()}*x + {c()} {rnd.choice(rels)} {c()}, x**2 + {c()}*x {rnd.choice(rels)} {c(1, 9)}], x)"
        yield f"reduce_inequalities(Abs({c()}*x + {c()}) + {c()}*x {rnd.choice(rels)} {c()}, x)"
        yield f"solve_poly_inequality(Poly({c(-3, 3)}*x**3 + {c()}*x**2 + {c()}, x), '{rnd.choice(rels + ['==', '!='])}')"
        yield (f"solve_poly_inequality(Poly((x - {c()})*(x + {c()})**2*({c()}*x + {c()}), x), "
               f"'{rnd.choice(rels + ['==', '!='])}')")
    for i in range(24):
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
    for _ in range(12):
        yield (f"solve_poly_system([{c()}*x**2 + {c()}*y + {c()}, {c()}*x + {c()}*y + {c()}], x, y)")
        yield (f"solve_poly_system([x**2 + {c(1, 3)}*y**2 - {c(1, 9)}, {c()}*x*y + {c()}], x, y)")


def problems():
    out = [f"diophantine({e})" for e in DIOPH]
    for i, e in enumerate(DIOPH):
        out.append(f"{'classify_diop' if i % 2 else 'diop_solve'}({e})")
        if i % 3 == 0:
            out.append(f"diophantine({e}, permute=True)")
    out += DIOPH_CALLS
    for i, e in enumerate(UNIVARIATE):
        for j, o in enumerate(OPTIONS):
            if (i + j) % 6 == 0:
                out.append(f"solve_univariate_inequality({e}, x{', ' * bool(o)}{o})")
        more = [f"solve_univariate_inequality({re.sub(r'\bx\b', 'xr', e)}, xr)",
                f"reduce_inequalities({e}, x)",
                f"reduce_inequalities([{e}, x > 0], x)",
                f"solveset({e}, x, S.Reals)",
                f"solveset({e}, x, S.Integers)"]
        out.append(more[i % 5])
        out.append(f"solveset({e}, x, {DOMAINS[i % len(DOMAINS)]})")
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
            if (i + j) % 9 == 0:
                out.append(f"solveset({e}, x, {dom})")
    out += SET_CALLS + SETS + TRIG + ODD + MORE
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
    for seed in range(5):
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
