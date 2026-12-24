"""Differential vectors for `solve`, `solveset` and their relatives on the
problems people type, with the options of each function.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_solve_more.py

Writes oracle/diff/solvers_solve_more.json, replayed by
crates/rsympy-solvers/tests/diff_solve_more.rs. A vector is a piece of Python
code with what it evaluates to (`srepr` of the SymPy objects in it, Dummies
numbered as they appear), or the class of the exception.

The problems are in `solve_more_problems.txt`. `--choose` makes that list
from the ones in this file: it runs SymPy under three hash seeds (SymPy walks
sets in places) and leaves out what is unstable or takes SymPy long.
"""

import json
import os
import pathlib
import random
import re
import signal
import subprocess
import sys
import time
import warnings

import sympy
from sympy import Basic, srepr
from sympy.parsing.sympy_parser import parse_expr

HERE = pathlib.Path(__file__).parent
OUT = HERE / "diff" / "solvers_solve_more.json"
PROBLEMS = HERE / "solve_more_problems.txt"
SEEDS = (0, 1, 2)
# seconds
LIMIT = 5
QUICK = 0.03

# must be the same as in the Rust test
SYMBOLS = {
    "p": "Symbol('p', positive=True)",
    "q": "Symbol('q', positive=True)",
    "r": "Symbol('r', real=True)",
    "s": "Symbol('s', real=True)",
    "k": "Symbol('k', integer=True)",
    "n": "Symbol('n', integer=True, positive=True)",
    "m": "Symbol('m', negative=True)",
    "nn": "Symbol('nn', nonnegative=True)",
    "f": "Function('f')",
}
PLAIN = ["x", "y", "z", "t", "u", "v", "w", "a", "b", "c", "d"]
PRIVATE = ["unrad"]

# One equation in x. Grouped by kind only to make gaps easy to see.
POLYNOMIAL = [
    "3*x - 7", "x/2 + S(1)/3", "a*x + b - c", "a*(x - b) - c*(x + d)", "(a - b)*x - a**2 + b**2",
    "5*(x - 2) - 3*(2*x + 1)", "x**2 - 5*x + 6", "2*x**2 + 3*x - 7", "x**2 + 4", "x**2 + 2*x + 5",
    "a*x**2 - b", "x**2 - 2*a*x + a**2 - b**2", "p*x**2 - q", "x**2 + p", "a*t**2/2 + v*t - d",
    "9*x**2 - 12*x + 4", "x**2 - x - 1", "x**3 - 6*x**2 + 11*x - 6", "x**3 - 2", "x**3 + 3*x**2 - 4",
    "x**3 - x - 1", "x**3 - 3*x + 1", "x**3 + 2*x - 3", "2*x**3 - 5*x**2 + x + 2", "x**3 - a",
    "x**3 - p", "x**3 - a*x", "x**4 - 5*x**2 + 4", "x**4 - 1", "x**4 + 4", "x**4 - 2*x**2 - 1",
    "x**4 + x + 1", "x**4 - 4*x**3 + 6*x**2 - 4*x + 1", "x**4 - 16*a**4", "x**4 + 2*x**3 - x - 2",
    "x**5 - 32", "x**5 - x", "x**5 - 5*x**3 + 4*x", "x**6 - 7*x**3 - 8", "x**6 - 1", "x**6 - x**2",
    "(x**2 - 2)*(x**2 + x + 1)", "(x - a)*(x - b)*(x - c)", "(x**2 - 1)**2 - 4", "(x + 1)**4 - 16",
    "(x**2 + x)**2 - 8*(x**2 + x) + 12", "x**8 - 17*x**4 + 16", "(2*x - 3)**3 + 1", "x**2*(x - y) + x*y",
    "x**2 + (a + b)*x + a*b", "k*x**2 - k", "sqrt(2)*x**2 - x - sqrt(2)", "x**2 - 2*sqrt(3)*x + 2",
    "x**2 - I", "x**2 + I*x + 1", "x**2 - 2*I*x - 5", "pi*x**2 - 10", "x**2 - E*x + 1",
    "x**12 - 1", "x**5 - 4*x**4 + x - 4", "x**7 + x", "x**3 + x**2 + x + 1",
]
RATIONAL = [
    "1/x - 4", "1/x + 1/(x + 1) - 1", "(x + 1)/(x - 1) - 2", "x/(x - 3) - 3/(x - 3)", "x + 1/x - 2",
    "x + 1/x - a", "(x**2 - 4)/(x - 2)", "(x**2 - 4)/(x**2 - 5*x + 6)", "1/(x - 1) - 1/(x + 1) - S(1)/4",
    "1/a + 1/x - 1/b", "a/(x + b) - c", "x/(x + a) - b/(b + c)", "2/(x**2 - 1) - 1/(x - 1)",
    "1/x**2 - 9", "x**-3 + 8", "(x - 1)*(x + 3)/(x**2 + 1)", "(3*x - 1)/(2*x + 5) - (x + 1)/(x - 4)",
    "1/(1 + 1/(1 + 1/x)) - S(3)/5", "x**2/(x + 1) - 1/(x + 1)", "p*q/(p + x) - q/2", "y - (a*x + b)/(c*x + d)",
    "x**2 + 1/x**2 - 3", "6/x + 6/(x - 5) - 5", "1/(x**2 - x) - 1/x",
]
RADICAL = [
    "sqrt(x) - 3", "sqrt(x) + 3", "sqrt(x + 5) - x + 1", "sqrt(2*x + 3) - x", "sqrt(x) + sqrt(x + 7) - 7",
    "sqrt(x + 1) + sqrt(x - 1) - 2", "sqrt(x) - x", "x - 3*sqrt(x) + 2", "cbrt(x) - 2", "cbrt(x + 1) + 1",
    "x**(S(2)/3) - x**(S(1)/3) - 6", "sqrt(x**2 + 1) - x - 1", "sqrt(x**2 - 9) - 4", "sqrt(x - a) - b",
    "sqrt(x**2 + a**2) - 2*a", "sqrt(3 - x) - sqrt(x + 2)", "sqrt(sqrt(x) + 1) - 2", "1/sqrt(x) - 5",
    "x**(S(3)/2) - 27", "x**(S(5)/2) + 1", "x**(S(1)/4) - 2", "sqrt(1 - x**2) - x", "sqrt(x) - 1/sqrt(x) - 1",
    "sqrt(x**2 + x) - x - 1", "2*pi*sqrt(x/a) - t", "sqrt(5*x - 1) - sqrt(x) - 1", "x - sqrt(x + 2)",
    "cbrt(x) - sqrt(x)", "sqrt(x + 4) - sqrt(x - 4) + 1", "y - sqrt(1 - v**2/x**2)", "sqrt(x) + 1/x",
    "cbrt(x - 1) - cbrt(2*x)", "sqrt(4*x + 5) - 2*sqrt(x) - 1", "x**0.5 - 2",
]
ABSOLUTE = [
    "Abs(x) - 3", "Abs(x) + 1", "Abs(2*x - 3) - 5", "Abs(x - 1) - Abs(x + 2)", "Abs(x) + Abs(x - 4) - 6",
    "Abs(x**2 - 4) - 3", "Abs(x)**2 - 3*Abs(x) + 2", "x*Abs(x) - 4", "Abs(x) - x", "Abs(x - 2) - 2*x",
    "Abs(Abs(x) - 2) - 1", "Abs(x + 1) - x**2 + 1", "Abs(3 - x)/2 - 1", "Abs(x - a) - 2", "sign(x) - 1",
    "Max(x, 2) - 5", "Min(x, 2*x - 3) - 1",
]
EXPLOG = [
    "exp(x) - 5", "exp(x) + 5", "exp(2*x) - 3*exp(x) + 2", "exp(-x/a) - b", "2**x - 32", "2**x - 5", "3**(x - 1) - 9",
    "2**(x + 1) - 3**x", "5**(2*x) - 5**x - 20", "4**x - 2**x - 6", "exp(x) + exp(-x) - 4", "exp(x)*(x - 2)",
    "exp(x**2) - 7", "exp(sqrt(x)) - 4", "exp(1/x) - 2", "a*exp(b*x) - c", "p*exp(-x/q) - p/2", "10**x - 1000",
    "10**x - 7", "(S(1)/2)**x - 8", "2**(x**2) - 16", "exp(x + 1) - exp(2*x)", "exp(3*x) - exp(x)", "e**x - 2",
    "log(x) - 3", "log(x) + 1", "log(2*x - 1) - 2", "log(x, 10) - 2", "log(x, 2) + log(x, 4) - 3",
    "log(x) + log(x - 3) - log(10)", "log(x + 1) - log(x) - 1", "log(x)**2 - 4", "log(x**2) - 2", "log(x)**2 + log(x) - 6",
    "log(log(x)) - 1", "x*log(x) - 2*x", "log(x**2 - 3) - log(2*x)", "log(x)/log(3) - 2", "log(sqrt(x)) - 1",
    "exp(exp(x)) - 3", "x**2*exp(x) - 4*exp(x)", "2**x*3**(x + 1) - 5", "exp(x) - exp(a)", "a - b*(1 - exp(-t*x))",
    "exp(log(x)) - 3", "x**log(x) - 4", "x**a - b", "a**x - b", "p**x - q", "(1 + x)**n - 2", "exp(I*x) - 1", "exp(I*x) + 1",
    "log(x - a) - b", "log(1 - x) - log(x)", "exp(x) - 1.5", "2**x - 0.3", "log(3*x) - 1.25", "x**2.5 - 8",
]
LAMBERT = [
    "x*exp(x) - 1", "x*exp(2*x) - 3", "x + exp(x)", "exp(x) - x - 2", "2**x - x**2", "2**x + x", "x + log(x) - 2", "x*log(x) - 5",
    "log(x) - x + 3", "x**x - 3", "x**2*exp(x) - 1", "3*x + 5 + 2**x", "exp(x) - a*x", "x*exp(-x) - S(1)/10",
    "x + 2*log(3*x) - 1", "exp(x)/x - 4", "(x + 1)*exp(x) - 2", "x*2**x - 8", "exp(-x) - x", "log(x)/x - S(1)/5", "a*x + b*log(x)",
]
TRIG = [
    "sin(x)", "sin(x) - S(1)/2", "sin(x) - 2", "cos(x) + 1", "cos(2*x) - 1", "tan(x) + 1", "sin(x) + cos(x) - 1", "sin(x)**2 - S(3)/4",
    "2*cos(x)**2 - 3*cos(x) + 1", "sin(2*x) - sin(x)", "cos(x) - sin(x)", "sin(x)*cos(x) - S(1)/4", "tan(x)**2 - 1", "cot(x) - 1",
    "sec(x) - 2", "csc(x) + 2", "sin(3*x)", "sin(x/2) - 1", "cos(x - pi/3) - S(1)/2", "a*sin(x) - b", "sin(x) - a", "2*sin(x) + 3*cos(x)",
    "3*sin(x) + 4*cos(x) - 5", "cos(2*x) + sin(x)", "tan(2*x) - tan(x)", "sin(x)**2 - cos(x)**2", "sin(x) - x", "asin(x) - pi/6",
    "acos(x) - 1", "atan(x) - pi/4", "asin(x) + acos(x) - x", "atan(2*x) - 1", "sin(x)/x", "sin(x**2)", "x*sin(x)", "sin(x) - 0.4",
    "cos(3*x) - cos(x)", "1 - cos(x) - sin(x)**2", "tan(x) - 2*sin(x)", "a*cos(x) + b*sin(x)", "sin(x + a) - 1", "acot(x) - 2", "sin(1/x)",
    "sin(exp(x))", "sin(pi*x)", "cos(x)*exp(x)", "asec(x) - 1",
]
HYPERBOLIC = [
    "sinh(x) - 2", "sinh(x)", "cosh(x) - 1", "cosh(x) - 3", "cosh(x) + 2", "tanh(x) - S(1)/2", "tanh(x) - 2", "sinh(x) + cosh(x) - 3",
    "cosh(x)**2 - 4", "sinh(2*x) - sinh(x)", "coth(x) - 2", "sech(x) - S(1)/2", "csch(x) - 1", "asinh(x) - 1", "acosh(x) - 2", "atanh(x) - S(1)/3",
    "tanh(x) - a", "cosh(x) - sinh(x) - 2", "sinh(x) - x",
]
SPECIAL = [
    "Piecewise((x - 1, x < 0), (x**2 - 4, True))", "Piecewise((x + 1, x < 0), (x - 3, x < 2), (x**2 - 9, True))", "Piecewise((x**2, x < 1), (2*x - 1, True)) - 1",
    "Piecewise((1, x > 0), (-1, True))", "Piecewise((0, x > 0), (x + 1, True))", "Piecewise((sin(x), x < 0), (x - 1, True))", "Heaviside(x) - 1",
    "x**2 - y", "x*y - x", "factorial(x) - 6", "gamma(x) - 1", "floor(x) - 2", "ceiling(x) - x", "erf(x) - 1", "conjugate(x) - I", "re(x) - 2", "besselj(0, x)",
    "f(x) - 1", "x*f(y) - 1", "diff(x**3 - 3*x, x)", "diff(x*exp(-x), x)", "integrate(t, (t, 0, x)) - 8", "Mod(x, 5) - 2",
    "x + y + z", "Matrix([[x, 1], [2, x]]).det()", "Mod(3*x + 1, 7) - 2", "x - x", "x - x + 1", "binomial(n, 2) - x",
]
FLOATS = [
    "2.5*x - 1.2", "0.1*x**2 - 0.3*x - 1.7", "x**2 + 1.0*x + 1", "1.2*x**3 - x + 0.5", "x**4 - 2.5", "exp(0.5*x) - 3.2", "sin(x) - 0.25",
    "0.5*log(x) - 1.1", "sqrt(x + 0.5) - 1.5", "x/0.3 - a", "1/(x + 0.1) - 2.0", "9.81*t**2/2 - 20", "x**3 - 0.001", "1.5**x - 4", "0.2*exp(-x) - x",
]
ASSUMED = [
    "r**2 - 4", "r**2 + 4", "r**3 - 8", "p**2 - 4", "p**2 - p - 6", "p**2 + p", "2*k - 1", "k**2 - 9", "2*k**2 - 3*k + 1", "n**2 - n - 12", "n**2 - 2", "m**2 - 4",
    "m + 3", "m - 3", "nn**2 - nn", "nn**2 - a", "exp(r) - 3", "exp(r) + 3", "log(p) - 2", "sin(r) - S(1)/2", "cos(k)", "Abs(r) - 2", "Abs(r - 1) - Abs(r)", "Abs(r)*r - 9",
    "sqrt(p) - 4", "sqrt(p**2 + 1) - 2*p", "p**4 - 13*p**2 + 36", "r**4 - 1", "p*exp(p) - 2", "r**2 - s", "p**2 - q", "p**r - 5", "sinh(r) - 3", "cosh(r) - 2", "r**3 - r - 1",
    "x**2 - p**2", "n*(n + 1)/2 - 55", "2**n - 64", "sign(r) + 1", "Max(r, 1) - 3", "(r - 1)*(r**2 + 1)", "k**2 - k - 1", "Abs(r**2 - 2*r) - 3", "p + 1/p - S(5)/2", "log(r) - 1",
    "log(p) + log(p + 1) - log(6)", "p**p - 4", "2*sin(p) - 1",
]
GROUPS = [POLYNOMIAL, RATIONAL, RADICAL, ABSOLUTE, EXPLOG, LAMBERT, TRIG, HYPERBOLIC, SPECIAL, FLOATS]
SOLVE_FLAGS = ["dict=True", "set=True", "check=False", "simplify=False", "rational=False", "rational=True", "rational=None", "manual=True",
               "force=True", "minimal=True", "numerical=False", "implicit=True", "warn=True", "cubics=False", "quartics=False", "check=False, simplify=False",
               "particular=True", "quick=True", "exclude=[a]"]
DOMAINS = ["S.Reals", "Interval(0, 5)", "Interval(-3, 3)", "S.Integers", "Interval.open(0, oo)", "S.Naturals", "Interval(-oo, 0)", "FiniteSet(1, 2, 3)", "S.Rationals",
           "Union(Interval(-2, -1), Interval(1, 2))", "Range(-5, 6)", "S.EmptySet", "S.Naturals0"]

INEQUALITIES = [
    "x > 3", "2*x - 1 <= 5", "x**2 < 4", "x**2 >= 4", "x**2 > -1", "x**2 < 0", "x**2 - 3*x + 2 > 0", "(x - 1)*(x + 2)*(x - 3) <= 0", "1/x < 1", "(x + 1)/(x - 2) >= 0",
    "Abs(x) < 2", "Abs(x - 3) >= 1", "Abs(2*x + 1) > 3", "exp(x) > 1", "exp(x) > 2", "log(x) < 1", "sqrt(x) < 3", "sqrt(x) > x", "sin(x) > 0", "x**3 > x", "x**4 - 5*x**2 + 4 < 0",
    "3 > x", "Ne(x, 2)", "Ne(x**2, 1)", "x + 1/x > 2", "x**2 + x + 1 > 0", "x**2 - 2 < 0", "1.5*x < 3", "x/(x**2 - 1) > 0", "a*x > b", "x > a", "p*x < 1", "2 - x > x - 4", "x**2 < x", "Abs(x) > x", "Abs(x**2 - 1) < 1",
    "x**3 - x - 1 > 0", "cos(x) < S(1)/2", "tan(x) > 1", "2**x < 8", "Max(x, 1) < 3", "x**2 <= 0", "x > oo", "x < oo",
]
INEQ_SYSTEMS = [
    "x > 0, x < 5", "x**2 < 9, x > 1", "x > 3, x < 1", "x >= 2, x <= 2", "x + 1 > 0, 2*x < 7, x**2 > 1", "x**2 - 4 > 0, x**2 < 25", "Eq(x**2, 4), x > 0", "x**2 - 1, x > 0", "Ne(x, 1), x > 0",
    "Abs(x) < 3, x >= 0", "1/x > 1, x < S(1)/2", "Eq(x**2 - x, 0), x < 1", "x**3 - x > 0, x < 2", "x > 1, y > 2", "x**2 - 2 >= 0, x < 3",
]
REAL_INEQUALITIES = ["r**2 < 4", "r > 1", "r**2 > 1", "Abs(r) < 2", "p**2 < 4", "p > 1", "k < 3", "k**2 < 10", "Abs(r - 1) + Abs(r + 1) < 4", "exp(r) < 3", "r/(r + 1) > 0", "p**2 > 1", "m**2 > 1"]

# (equations, unknowns)
LINEAR_SYSTEMS = [
    ("x + y - 5, x - y - 1", "x, y"), ("2*x + 3*y - 7, 4*x - y - 5", "x, y"), ("x + y - 1, 2*x + 2*y - 2", "x, y"), ("x + y - 1, x + y - 2", "x, y"), ("Eq(x + 2*y, 5), Eq(3*x - y, 1)", "x, y"),
    ("a*x + b*y - c, x - y", "x, y"), ("a*x + b*y - c, d*x + a*y - b", "x, y"), ("x + y + z - 6, x - y + z - 2, 2*x + y - z - 1", "x, y, z"), ("x + y + z - 1, x - y", "x, y, z"), ("x + y + z", "x, y, z"),
    ("x + 2*y - 3*z, 2*x + y - z", "x, y, z"), ("x + y + z - 1, 2*x + 2*y + 2*z - 2, x - z", "x, y, z"), ("0.5*x + y - 1.5, x - 0.25*y - 2", "x, y"), ("x + y - 1, x - 2*y, 3*x + y - 2", "x, y"),
    ("sqrt(2)*x + y - 1, x - sqrt(2)*y", "x, y"), ("I*x + y - 1, x - I*y - 2", "x, y"), ("x + a*y - 1, a*x + y - 1", "x, y"), ("x - 3, y - x - 1", "x, y"), ("x - 3, y - x - 1", "y, x"), ("a*x + y - 1, x + b*y - 2", "a, b"),
    ("a + b - 3, a - b - c", "a, b"), ("x + y - z, x - y + 2*z", "x, y"), ("pi*x + y - 1, x - pi*y", "x, y"), ("5*u - 2*v - 3*w - 10, -2*u + 7*v - w, -3*u - v + 8*w - 5", "u, v, w"), ("x/2 + y/3 - 1, x/4 - y/5 - 2", "x, y"),
    ("r + s - 1, r - s - 3", "r, s"), ("p + q - 1, p - q - 3", "p, q"), ("2*k - 1, k + n - 2", "k, n"), ("1.1*x + 2.2*y - 3.3, x - y", "x, y"), ("x*exp(a) + y - 1, x - y*sin(b)", "x, y"), ("x + y, x + y + z, y + z", "x, y, z"),
    ("x*y + z - 1, z - 2", "x, z"), ("x*y + z - 1, z - 2", "z, x"), ("a*x + a*y - a, x - y", "x, y"), ("x - y, y - z, z - x", "x, y, z"),
]
NONLINEAR_SYSTEMS = [
    ("x**2 + y**2 - 25, x + y - 7", "x, y"), ("x**2 + y**2 - 1, x - y", "x, y"), ("x*y - 6, x + y - 5", "x, y"), ("x**2 - y, y - 4", "x, y"), ("x**2 - y, y**2 - x", "x, y"), ("x**2 + y**2 - 4, x**2 - y**2 - 1", "x, y"),
    ("x**2 + y**2 - 4, x*y - 1", "x, y"), ("y - x**2, y - 2*x - 3", "x, y"), ("x**2 - 1, y**2 - 4", "x, y"), ("x*y, x + y - 1", "x, y"), ("x*y - 1, x - y", "x, y"), ("x**2 - a, x*y - b", "x, y"), ("x + y - a, x*y - b", "x, y"),
    ("x*y - x, y**2 - 1", "x, y"), ("x**2 + y**2 + z**2 - 14, x + y + z - 6, x - y + z - 2", "x, y, z"), ("x*y - z, y*z - x, x*z - y", "x, y, z"), ("x + y + z - 6, x*y + y*z + x*z - 11, x*y*z - 6", "x, y, z"), ("x**2 - y*z, y - 2, z - 8", "x, y, z"),
    ("exp(x) - y, y - 2", "x, y"), ("exp(x) + exp(y) - 3, exp(x) - exp(y) - 1", "x, y"), ("sin(x) - y, y - 1", "x, y"), ("sin(x) + y - 1, x - y", "x, y"), ("log(x) + log(y) - 1, x - y", "x, y"), ("sqrt(x) + y - 3, x - y - 3", "x, y"), ("sqrt(x) + sqrt(y) - 5, x - y - 5", "x, y"),
    ("1/x + 1/y - 1, x - y", "x, y"), ("x/y - 2, x + y - 3", "x, y"), ("(x - 1)*(y - 2), x*y - 2", "x, y"), ("x**2 + y - 11, x + y**2 - 7", "x, y"), ("x**3 - y, y - x", "x, y"), ("x**2 + 1, y - x", "x, y"), ("Abs(x) - y, y - 2", "x, y"),
    ("p**2 + q**2 - 25, p - q - 1", "p, q"), ("r**2 + s**2 - 2, r*s - 1", "r, s"), ("r**2 + 1, r + s", "r, s"), ("p*q - 6, p + q - 5", "p, q"), ("x**2 + 0.5*y - 1, x - y", "x, y"), ("x**2 - y**2, x - 3", "x, y"), ("x**2 + y**2, x*y", "x, y"), ("a*x**2 + y, x + y", "x, y"),
    ("x*y - 1, x*y - 2", "x, y"), ("x*y - 1, x**2*y**2 - 1", "x, y"), ("x**2 - 2*x*y, y**2 - y", "x, y"), ("x**2 + y**2 - 1, y - x - a", "x, y"), ("x*z - 1, y*z - 2, x + y - 3", "x, y, z"), ("2*x + 2*y*z, 2*y + x*z, x*y - 1", "x, y, z"), ("x + y - 3, x**2 + y**2 - 5, x - 1", "x, y"),
    ("x**2 - y - 1", "x, y"), ("x*y*z - 1, x - y", "x, y, z"), ("exp(x)*y - 1, x - y", "x, y"), ("2**x - y, x + y - 3", "x, y"), ("x**2 - 4, x - 2", "x"), ("x**2 - 4, x - 3", "x"), ("x**2 - 4, x**3 - 8", "x"), ("sin(x), cos(x) - 1", "x"), ("Abs(r) - 1, r - 1", "r"),
    ("y**2 - 4*x, x - y + 1", "x, y"), ("x**2/4 + y**2/9 - 1, y - x", "x, y"), ("u*v - 12, u/v - 3", "u, v"), ("x**2 + x*y - 6, y**2 + x*y - 3", "x, y"), ("k**2 - 4, k + n - 3", "k, n"),
    ("x - 2*y*t, y - 2*x*t, x**2 + y**2 - 8", "x, y, t"), ("y - 2*x*t, x - 2*y*t, x + y - 10", "x, y, t"),
]
OTHER = [
    # several unknowns, functions as unknowns, how unknowns are given
    "solve(x + y - 1)", "solve(x*y - 1)", "solve(x**2 - y**2)", "solve([x + y - 1, x - y])", "solve(x**2 - y, [x, y])", "solve(x**2 - y, x, y)", "solve(x**2 - y, x, y, set=True)", "solve(x**2 - y, {x, y})",
    "solve(a*x + b, a, b)", "solve(a*x + b*x - 3*x + 2, a, b)", "solve((a + b)*x - 3*x + (a - b) - 1, a, b)", "solve(Eq(a*x**2 + b*x + c, (x - 1)**2), [a, b, c])", "solve(a*x**2 + b*x - 2*x**2 - 3*x, a, b, dict=True)",
    "solve(x**2 - 4)", "solve(Eq(x, 3))", "solve(x**2 - 4, y)", "solve(5, x)", "solve(Eq(x**2, x**2), x)", "solve(Eq(2, 3), x)", "solve(True, x)", "solve(False, x)", "solve('x**2 - 1')", "solve('x**2 - 1', 'x')", "solve('x + y', 'x', 'y')",
    "solve(Matrix([x + y - 1, x - y]), [x, y])", "solve(Matrix([[x - 1, y], [z, x*y]]), x, y, z)", "solve(f(x)**2 - 1, f(x))", "solve(f(x).diff(x) + f(x) - 1, f(x).diff(x))", "solve(f(x) + x*f(y) - 1, f(y))", "solve([f(x) + y, f(x) - y - 1], [f(x), y])",
    "solve(sin(x)**2 - sin(x), sin(x))", "solve(exp(x)*y - exp(2*x), exp(x))", "solve(x**2 + x*y, x*y)", "solve([x**2 + y, x - 1], [y])", "solve([x + y - 1], [x, y], dict=True)", "solve([Eq(x, 1), Eq(y, 2)], x, y, dict=True)", "solve([x > 1], x)", "solve(x > 1, y)",
    "solve([x**2 - 1, y > 0], x, y)", "solve([], [x])", "solve([x - 1], [])", "solve(x - 1, 1)", "solve(x**2 - 1, x, domain=S.Reals)", "solve(E*x - pi, x)", "solve(oo*x, x)", "solve(1/x, x)", "solve(1/x - 1/x**2, x)", "solve(x/x - 1, x)",
    "solve(Eq(sin(x), cos(x)), x)", "solve(Eq(x**2, y**2), y, dict=True)", "solve(And(x > 0, x < 1), x)", "solve(Or(x > 2, x < 1), x)", "solve(Eq(F, 1), F)", "solve(x - y, x, y, z)", "solve(ln(x) - y, x)",
    # `solve_linear`
    "solve_linear(x*y - 1)", "solve_linear(Eq(x + y, 3))", "solve_linear(Eq(x**2, 4))", "solve_linear(x + y**2, 0, [y])", "solve_linear(x*(y + 1) - y*x)", "solve_linear(a*x + b, symbols=[x])", "solve_linear(a*x + b, exclude=[a, b])", "solve_linear(x, y)", "solve_linear(x/(x + 1), 2)",
    "solve_linear((x + y)/z - 1)", "solve_linear(cos(x)**2 + sin(x)**2 + 2*x)", "solve_linear(3, 0)", "solve_linear(3, 3)", "solve_linear(x**2/x - 2)", "solve_linear(exp(x) - 1)", "solve_linear(f(x) - 1, 0, [f(x)])", "solve_linear(2*x + 0.5)", "solve_linear(x*(x - 1) - x**2)", "solve_linear(sin(y)*x - y)",
    # `solve_linear_system`
    "solve_linear_system(Matrix([[1, 4, 2], [-2, 1, 14]]), x, y)", "solve_linear_system(Matrix([[1, 1, 3], [2, 2, 6]]), x, y)", "solve_linear_system(Matrix([[1, 1, 3], [2, 2, 7]]), x, y)", "solve_linear_system(Matrix([[a, b, c], [1, -1, 0]]), x, y)",
    "solve_linear_system(Matrix([[1, 1, 1, 6], [0, 2, 5, -4], [2, 5, -1, 27]]), x, y, z)", "solve_linear_system(Matrix([[0, 0, 0]]), x, y)", "solve_linear_system(Matrix([[1.5, 2, 3], [1, -1, 0.5]]), x, y)", "solve_linear_system(Matrix([[1, 1, 1, 0], [1, -1, 0, 1]]), x, y, z)",
    "solve_linear_system_LU(Matrix([[1, 2, 0, 1], [3, 2, 2, 1], [2, 0, 0, 1]]), [x, y, z])", "solve_linear_system_LU(Matrix([[1, 1, 3], [1, -1, 1]]), [x, y])",
    # `solve_undetermined_coeffs`
    "solve_undetermined_coeffs(Eq(a*x + b, 3*x - 2), [a, b], x)", "solve_undetermined_coeffs(a*x**2 + b*x + c - (x + 1)**2, [a, b, c], x)", "solve_undetermined_coeffs(Eq(a*x + a*b*x**2 + b, 2*x), [a, b], x)", "solve_undetermined_coeffs(Eq(2*a*x + a + b, x), [a, b], x)",
    "solve_undetermined_coeffs(a*x + b*x - x, [a, b], x)", "solve_undetermined_coeffs(a*(x - 1) + b*(x + 1) - 1, [a, b], x)", "solve_undetermined_coeffs(Eq(a/(x - 1) + b/(x + 1), 1/(x**2 - 1)), [a, b], x)", "solve_undetermined_coeffs(a*x - 1, [a], x)", "solve_undetermined_coeffs(a*x*y + b*y - x*y + 2*y, [a, b], [x, y])",
    "solve_undetermined_coeffs(a*sin(x) + b*cos(x) - 2*sin(x), [a, b], x)", "solve_undetermined_coeffs(a**2*x + b - 4*x - 1, [a, b], x)", "solve_undetermined_coeffs(a*x + b - x, a, b, x, dict=True)", "solve_undetermined_coeffs(a*x + b - x, [a, b], x, set=True)", "solve_undetermined_coeffs(a*exp(x) + b*x - exp(x), [a, b], x)",
    # `checksol`
    "checksol(x**2 - 2, x, sqrt(2))", "checksol(x**2 - 2, x, 1.41421356)", "checksol(x**2 - 2, x, 1.4142135623730951)", "checksol(x**3 - x - 1, x, 1)", "checksol(sin(x) - S(1)/2, x, pi/6)", "checksol(exp(x) - 2, x, log(2))", "checksol(x**2 + y**2 - 1, {x: cos(t), y: sin(t)})", "checksol([x + y - 3, x - y + 1], {x: 1, y: 2})",
    "checksol(Eq(x**2, 4), x, -2)", "checksol(x > 2, x, 3)", "checksol(x > 2, x, 1)", "checksol(sqrt(x) + 1, x, 1)", "checksol(1/x - 1/x, x, 0)", "checksol(1/(x - 1), x, 1)", "checksol(x - a, x, a)", "checksol(x - a, x, b)", "checksol(x**2 - a**2, x, -a)", "checksol(sqrt(x**2) - x, x, -1)", "checksol(sqrt(x**2) - x, x, a)",
    "checksol(x**4 - 5*x**2 + 5, x, sqrt(S(5)/2 - sqrt(5)/2))", "checksol(exp(x) - 1, x, 2*I*pi)", "checksol(log(x) - I*pi, x, -1)", "checksol(x - 1, x, 1.0)", "checksol(x**2 - y, x, sqrt(y))", "checksol(Abs(x) - x, x, p)", "checksol(tan(x), x, pi)", "checksol(1/tan(x), x, pi)", "checksol(Ne(x, 1), x, 1)", "checksol(x*(x - 1)/x, x, 0)",
    "checksol(sin(2*x) - 2*sin(x)*cos(x), x, y)", "checksol(x**2 + 1, x, I, minimal=True)", "checksol(x**3 - 2, x, cbrt(2)*exp(2*pi*I/3))", "checksol(x**2 - x - 1, x, GoldenRatio)", "checksol((x + 1)**2 - x**2 - 2*x - 1, x, y)",
    # `unrad`
    "unrad(sqrt(x) - 2)", "unrad(sqrt(x) + sqrt(x + 1) - 3)", "unrad(cbrt(x) - sqrt(x) + 1)", "unrad(sqrt(x) + cbrt(x) + 2)", "unrad(sqrt(x + 1) - x, x)", "unrad(sqrt(x*y) - y, x)", "unrad(sqrt(a)*x - 1, x)", "unrad(x - 1)", "unrad(sqrt(sqrt(x) + 1) - 2)", "unrad(1/sqrt(x) - x)",
    "unrad(sqrt(x) + sqrt(y) + sqrt(z))", "unrad(sqrt(x) + sqrt(x + 1) + sqrt(1 - x) - 2)", "unrad(x**(S(2)/5) - 3)", "unrad((x + 1)**(S(3)/2) - x)", "unrad(sqrt(x)*sqrt(x + 2) - 1)", "unrad(cbrt(x + 1) + cbrt(x) - 2)", "unrad(sqrt(x) + x**(S(1)/4) - 2)",
    # `nsolve`
    "nsolve(x**3 - 2*x - 5, 2)", "nsolve(cos(x) - x, x, 1)", "nsolve(exp(-x) - x, 0.5)", "nsolve(x*exp(x) - 5, x, 1)", "nsolve(tan(x) - x, x, 4.5)", "nsolve([x**2 + y**2 - 4, exp(x) + y - 1], [x, y], [1, -1.7])", "nsolve([x*y - 1, x - 2], [x, y], [1, 1])", "nsolve(x**2 - 5, x, 2, prec=30)", "nsolve(x**2 - 5, x, 2, dict=True)",
    "nsolve(log(x) + x - 2, 1)", "nsolve(sin(x) - 0.3, 0.2)", "nsolve(x**5 - x - 1, (1, 2), solver='bisect', verify=False)", "nsolve(x**2 + x + 1, x, 1 + I)", "nsolve(x**2 + x + 1, x, 1)", "nsolve(1/x - x, 0.5)", "nsolve(erf(x) - 0.5, 0.5)", "nsolve(x**2 - a, x, 1)", "nsolve([x + y + z - 6, x*y*z - 6, x - z + 2], [x, y, z], [1, 2, 2.5])", "nsolve(Eq(2**x, 3), x, 1)",
    "nsolve(sqrt(x) - cbrt(x) - 1, 3)", "nsolve(besselj(0, x), 2)", "nsolve(x**2 - 2*x + 1, 0.5)", "nsolve(diff(x**4 - 3*x**2 + x, x), 1)",
    # sets
    "solveset(Eq(x**2, 4), x)", "solveset(x**2 - 4)", "solveset(x*y - 1)", "solveset(True, x)", "solveset(False, x)", "solveset(Eq(x, x), x)", "solveset(Eq(x, x), x, S.Reals)", "solveset(5, x)", "solveset(x**2 - 1, 1)", "solveset(f(x) - 1, f(x))", "solveset(x**2 - y**2, x)", "solveset(x**2 - y**2, x, S.Reals)",
    "solveset(a*x + b, x)", "solveset(x**3 - x, x, Interval(0, 1))", "solveset(sin(x), x, Interval(0, 2*pi))", "solveset(cos(x) - S(1)/2, x, Interval(0, 2*pi))", "solveset(sin(2*x) - 1, x, Interval(0, 2*pi))", "solveset(tan(x) - 1, x, Interval(-pi, pi))", "solveset(sin(x)**2 - S(1)/4, x, Interval.Ropen(0, 2*pi))",
    "solveset(2*cos(x)**2 - cos(x) - 1, x, Interval(0, 2*pi))", "solveset(sin(x) > S(1)/2, x, Interval(0, 2*pi))", "solveset(x**2 - 2, x, S.Rationals)", "solveset(6*x**2 - x - 1, x, S.Integers)", "solveset(x**2 - 1, x, S.Complexes)", "solveset(exp(x) - 1, x, S.Integers)", "solveset(p**2 - 4, p)", "solveset(r**2 + 4, r)", "solveset(k**2 - 4, k)",
    "solveset(Abs(x) - 2, x)", "solveset(x + y, y, S.Reals)", "solveset(Abs(x) - a, x, S.Reals)", "solveset(exp(x) - a, x, S.Reals)", "solveset(sqrt(x) - a, x)", "solveset(log(x) - a, x, S.Reals)", "solveset(x**2 - a, x, S.Reals)", "solveset(a*x**2 + b*x + c, x)", "solveset(Mod(x, 4) - 1, x, S.Integers)", "solveset(Mod(5*x, 7) - 3, x, S.Integers)", "solveset(Mod(x**2, 8) - 1, x, S.Integers)",
    "solveset_real(x**4 - 1, x)", "solveset_complex(x**4 - 1, x)", "solveset_real(exp(x) + 1, x)", "solveset_complex(exp(x) + 1, x)", "solveset(x**x - 1, x, S.Reals)", "solveset(x - 1, x, 3)",
    # `linsolve` with matrices, and unusual input
    "linsolve((Matrix([[1, 2], [3, 4]]), Matrix([5, 6])), [x, y])", "linsolve(Matrix([[1, 2, 3], [4, 5, 6]]), x, y)", "linsolve([x + y - 1, x - y])", "linsolve([x*y - 1], [x])", "linsolve([x**2 - 1], [x])", "linsolve([], [x])", "linsolve([x + y], (x, y))", "linsolve([x + y, x + y - 1], (x, y))", "linsolve([0, x - 1], [x])", "linsolve([x - 1, x*y], [x, y])",
    "linsolve([Eq(a*x + b*y, c), Eq(x, y)], x, y)", "linsolve((Matrix([[1, 1], [1, 1]]), Matrix([1, 1])), x, y)", "linsolve(Matrix([[0, 0, 0]]), [x, y])", "linear_eq_to_matrix([x + 2*y - 3, 3*x - y], [x, y])", "linear_eq_to_matrix([a*x + b*y - c, Eq(x, y)], x, y)", "linear_eq_to_matrix([x**2 - 1], [x])",
    "nonlinsolve([x**2 - 1], [x])", "nonlinsolve([x**2 - y], [x, y])", "nonlinsolve([], [x])", "nonlinsolve([x - 1])", "nonlinsolve([x - 1], [1])", "nonlinsolve([x**2 - 1, x - 1], x)", "nonlinsolve([sin(x), y], [x, y])",
    "nonlinsolve([exp(x) - 1, y - x], [x, y])", "nonlinsolve([x*y - 1, 4*x**2 + y**2 - 5], x, y)", "nonlinsolve([Abs(x) - 1, y - x], [x, y])", "nonlinsolve([x**2 + 1, y**2 + 1], [x, y])",
    # inequalities by their own functions
    "reduce_inequalities([x**2 > 1, x < 3], [x])", "reduce_inequalities(x + 3 > 2*x)", "reduce_inequalities([x + 3 <= 0, y > 1], [x])", "solve_univariate_inequality(x**2 > 4, x)", "solve_univariate_inequality(x**2 > 4, x, relational=False)", "solve_univariate_inequality(sin(x) > 0, x, relational=False)",
    "solve_univariate_inequality(x**2 - x < 0, x, relational=False, domain=Interval(S(1)/2, 3))", "solve_poly_inequality(Poly(x**2 - 2, x), '<')", "solve_rational_inequalities([[((Poly(x + 1, x), Poly(x - 1, x)), '>=')]])",
]
# Problems that rsympy got wrong, or had no answer for, at first: always kept.
FOUND = [
    "checksol(And(x>0,x<2), x, a)",
    "checksol(Or(x<0,x>2), x, a)",
    "linsolve((ImmutableMatrix([[1,2],[3,5]]), [1,2]))",
    "linsolve((Matrix(0,0,[]), [1,2]))",
    "linsolve((Matrix([[1,1,1],[0,1,2]]), [1,2]))",
    "linsolve((Matrix([[1,2,3],[2,4,6]]), [1,2]))",
    "linsolve((Matrix([[1,2],[3,4],[5,6]]), [1,2]))",
    "linsolve((Matrix([[1.5,2],[1,-1]]), Matrix([0,0])))",
    "linsolve((Matrix([[1.5,2],[1,-1]]), Matrix([0,0])), [x, y])",
    "linsolve((Matrix([[1.5,2],[1,-1]]), [1,2]))",
    "linsolve((Matrix([[1],[2]]), [1,2]))",
    "linsolve((Matrix([[I,1],[1,I]]), Matrix([1.5,2])))",
    "linsolve((Matrix([[I,1],[1,I]]), Matrix([1.5,2])), x, y, z)",
    "linsolve((Matrix([[I,1],[1,I]]), [1,2]))",
    "linsolve((Matrix([[a,1],[1,a]]), Matrix([1.5,2])))",
    "linsolve((Matrix([[a,1],[1,a]]), Matrix([1.5,2])), [x, y])",
    "linsolve((Matrix([[a,1],[1,a]]), Matrix([1.5,2])), x, y, z)",
    "linsolve((Matrix([[sqrt(2),1],[1,sqrt(2)]]), [1,2]))",
    "linsolve((Matrix([[x,1],[1,x]]), Matrix([1.5,2])))",
    "linsolve((Matrix([[x,1],[1,x]]), [1,2]))",
    "linsolve((SparseMatrix([[1,2],[3,4]]), [1,2]))",
    "linsolve((eye(2), [1,2]))",
    "linsolve((zeros(2), [1,2]))",
    "linsolve([S(1)/2*x + 1.5*y - 10, p*x + -3*y - sqrt(2), S(3)/4*x + sqrt(2)*y - E], [x, y])",
    "nsolve(And(x>0,x<2), 1.2)",
    "nsolve(Eq(x,x), 1.2)",
    "nsolve(S(0), 1.2)",
    "nsolve(S(1), 1.2)",
    "nsolve([Abs(x - 1) - Abs(x - 3), y - x], [x, y], [1, 2])",
    "nsolve([And(x>0,x<2), y - x], [x, y], [1, 2])",
    "nsolve([Mod(x,3) - 1, y - x], [x, y], [1, 2])",
    "nsolve([Or(x<0,x>2), y - x], [x, y], [1, 2])",
    "nsolve([x - a, y - x], [x, y], [1, 2])",
    "nsolve(x - x, 1.2)",
    "reduce_inequalities([(3*m**1 + 2*m**0)/(3*m**2 + sqrt(2)*m**1 + S(1)/2*m**0) < 3, m > 2], [m])",
    "solve((p - c)*((sqrt(2)*p + 4)*(p/2)**2 - 3), p, set=True)",
    "solve(10*n**3 + E*n**1 < S(1)/2, n)",
    "solve(And(x>0,x<2), Symbol('x', real=True))",
    "solve(And(x>0,x<2), y)",
    "solve(E*nn**2 + 4*nn**1 + S(3)/4*nn**0, nn)",
    "solve(E*p**3 + 1*p**2 + 2*p**1 + 7*p**0 < 1, p)",
    "solve(E*x**3 + q*x**2 + q*x**1 + c*x**0, x)",
    "solve(Or(x<0,x>2), Symbol('x', real=True))",
    "solve(Or(x<0,x>2), y)",
    "solve([5*m**2 + E*m**1 >= 0.5, m < E], m)",
    "solve([[sin(x)]], x)",
    "solve([pi*p**3 + -3*p**0 >= E, p > 2], p)",
    "solve([pi*p**3 + pi*p**0 >= 3, p > pi], p)",
    "solve_linear(1/MatrixSymbol('M',2,2)[0,1] - 2)",
    "solve_linear(MatrixSymbol('M',2,2)[0,1]**2 + I*MatrixSymbol('M',2,2)[0,1])",
    "solve_linear_system(Matrix(0,0,[]), x, y)",
    "solve_linear_system(Matrix(0,0,[]), x, y, dict=True)",
    "solve_linear_system(Matrix(0,0,[]), x, y, z)",
    "solve_linear_system_LU(Matrix(0,0,[]), [x, y])",
    "solve_undetermined_coeffs(And(x>0,x<2), [a], x)",
    "solve_undetermined_coeffs(Or(x<0,x>2), [a], x)",
    "solve_univariate_inequality((E*m**1)/(-2*m**2 + -3*m**0) <= 1, m, relational=False)",
    "solveset(2*m**3 + 1*m**2 + E*m**1 < 1, m, S.Reals)",
    "solveset(Ne(x,1), x, ImageSet(Lambda(k,2*k),S.Integers))",
    "solveset(sign(x) - 1, x, ImageSet(Lambda(k,2*k),S.Integers))",
    "solveset(x > 1, x, ImageSet(Lambda(k,2*k),S.Integers))",
    # (Order._eval_subs finds the new point with solveset)
    "(1/(1-x-x**2)).series(x,1/((1+sqrt(5))/2),1)",
    "O(x).subs(x, (1/((1+sqrt(5))/2)) - x)",
    "O(x).subs(x, (1/(S(1)/3+E)) - x)",
    "O(x).subs(x, (sqrt(S(1)/2+sqrt(5)/2)) - x)",
    "O(x).subs(x, x - (1/((1+sqrt(5))/2)))",
    "O(x).subs(x, x - (1/(S(1)/3+E)))",
    "O(x).subs(x, x - (sqrt(S(1)/2+sqrt(5)/2)))",
    "O(x**2).subs(x, x + (1/((1+sqrt(5))/2)))",
    "O(x**2).subs(x, x + (1/(S(1)/3+E)))",
    "O(x**2).subs(x, x + (sqrt(S(1)/2+sqrt(5)/2)))",
    "O(x**2,x).subs(x, x + 2 - (1/((1+sqrt(5))/2)))",
    "O(x**2,x).subs(x, x + 2 - (1/(S(1)/3+E)))",
    "O(x**2,x).subs(x, x + 2 - (sqrt(S(1)/2+sqrt(5)/2)))",
    "log(x).series(x,1/(S(1)/2+sqrt(3)/2),2)",
]
# (function, start) for `nsolve`: what `lambdify` makes of special functions
NUMERIC = [
    ("erf(x) - S(1)/3", "0.5"), ("erfc(x) - 0.2", "1"), ("erfi(x) - 2", "0.5"), ("erfinv(x) - 1", "0.5"), ("LambertW(x) - 2", "10"), ("LambertW(x, -1) + 3", "-0.1"),
    ("besselj(0, x)", "2.5"), ("besselj(1, x)/x - 0.1", "2"), ("bessely(1, x)", "2"), ("besseli(0, x) - 3", "2"), ("besselk(0, x) - 1", "0.5"), ("airyai(x)", "-2"), ("airybi(x) - 1", "1"),
    ("digamma(x)", "1.5"), ("polygamma(1, x) - 1", "1"), ("zeta(x) - 2", "1.5"), ("zeta(x, 2) - 1", "1.5"), ("harmonic(x) - 2", "3"), ("polylog(2, x) - 1", "0.5"), ("Ei(x) - 1", "0.5"), ("Si(x) - 1", "1"),
    ("Ci(x)", "0.6"), ("Shi(x) - 2", "1"), ("Chi(x) - 1", "1"), ("li(x) - 1", "2"), ("expint(2, x) - S(1)/4", "0.5"), ("fresnels(x) - 0.3", "1"), ("fresnelc(x) - 0.5", "0.5"), ("beta(x, 2) - 1", "0.5"),
    ("elliptic_k(x) - 2", "0.5"), ("elliptic_e(x) - 1.2", "0.5"), ("elliptic_e(x, S(1)/2) - 1", "1"), ("elliptic_f(x, S(1)/2) - 1", "1"), ("re(x) - 2", "1"), ("conjugate(x) - 2*x + 3", "1"), ("x + arg(x) - 2", "1"),
    ("Max(x, 2*x - 1) - 3", "1"), ("Min(x, 1) - x/2", "1.5"), ("Mod(x, 3) - 1", "0.8"), ("frac(x) - S(1)/4", "0.2"), ("x - EulerGamma", "1"), ("x**2 - Catalan", "1"), ("binomial(x, 2) - 3", "3"), ("sinc(x) - 0.5", "1.5"),
    ("Heaviside(x)*x - 1", "0.5"), ("gamma(x) - 5", "4"), ("loggamma(x) - 3", "4"), ("factorial(x) - 10", "3"), ("im(x*I) - 1", "0.5"), ("exp(-x**2)*erf(x) - S(1)/10", "0.2"), ("uppergamma(2, x) - S(1)/2", "1"), ("sin(x)*besselj(2, x) - S(1)/5", "1.5"),
]


def codes():
    rng = random.Random(77)
    out = []
    singles = [e for g in GROUPS for e in g]
    for i, e in enumerate(singles):
        v = "t" if "t**2" in e else "x"
        out.append(f"solve({e}, {v})")
        out.append(f"solveset({e}, {v})")
        out.append(f"solveset({e}, {v}, S.Reals)")
        out.append(f"solve({e}, {v}, {SOLVE_FLAGS[i % len(SOLVE_FLAGS)]})")
        out.append(f"solveset({e}, {v}, {DOMAINS[1 + i % (len(DOMAINS) - 1)]})")
    for flag in SOLVE_FLAGS:
        for e in rng.sample(singles, 4):
            out.append(f"solve({e}, x, {flag})")
    for e in singles:
        others = [n for n in "abcdy" if re.search(rf"\b{n}\b", e)]
        for n in others[:1]:
            out.append(f"solve({e}, {n})")
            out.append(f"solve({e})")
    for i, e in enumerate(ASSUMED):
        name = next(n for n in ("nn", "p", "n", "r", "k", "m") if re.search(rf"\b{n}\b", e))
        out += [f"solve({e}, {name})", f"solve({e}, {name}, {SOLVE_FLAGS[i % 7]})", f"solveset({e}, {name}, S.Reals)",
                f"solveset({e}, {name})"]
    for i, e in enumerate(INEQUALITIES):
        out += [f"solve({e}, x)", f"solveset({e}, x, S.Reals)", f"solveset({e}, x, {DOMAINS[1 + i % 6]})", f"reduce_inequalities({e}, x)"]
        if i % 9 == 0:
            out.append(f"solveset({e}, x)")
    for e in REAL_INEQUALITIES:
        name = next(n for n in "prkm" if re.search(rf"\b{n}\b", e))
        out += [f"solve({e}, {name})", f"solveset({e}, {name}, S.Reals)"]
    for e in INEQ_SYSTEMS:
        out += [f"solve([{e}], x)", f"reduce_inequalities([{e}])"]
    for i, (e, v) in enumerate(LINEAR_SYSTEMS):
        out += [f"solve([{e}], [{v}])", f"linsolve([{e}], [{v}])", f"nonlinsolve([{e}], [{v}])", f"solve([{e}], {v}, {SOLVE_FLAGS[i % len(SOLVE_FLAGS)]})",
                f"solve([{e}], {v}, set=True)", f"solve([{e}], [{v}], particular=True)", f"solve([{e}], [{v}], particular=True, quick=True)", f"solve([{e}])"]
    for i, (e, v) in enumerate(NONLINEAR_SYSTEMS):
        out += [f"solve([{e}], [{v}])", f"nonlinsolve([{e}], [{v}])", f"solve([{e}], {v}, dict=True)", f"solve([{e}], {v}, set=True)",
                f"solve([{e}], {v}, {SOLVE_FLAGS[2 + i % (len(SOLVE_FLAGS) - 2)]})", f"solve([{e}], [{', '.join(reversed(v.split(', ')))}])"]
    out += OTHER
    for i, (e, v) in enumerate(NUMERIC):
        out += [f"nsolve({e}, {v})"] + [f"nsolve({e}, x, {v}, prec=30)"][:i % 3 == 0]
    out += random_codes(rng)
    out += FOUND
    return list(dict.fromkeys(out))


def random_codes(rng):
    """Combinations nobody picked."""
    def lin(v="x"):
        a = rng.choice([1, 1, 2, 3, -1, -2, 5])
        return f"({a}*{v} + {rng.randint(-5, 5)})"

    def poly(n):
        return " + ".join(f"{rng.randint(-4, 4) or 1}*x**{i}" for i in range(n, -1, -1))

    heads = ["exp({})", "log({})", "sqrt({})", "sin({})", "cos({})", "Abs({})", "tan({})", "2**({})", "sinh({})", "1/({})", "({})**2", "cbrt({})", "asin({})"]
    out = []
    for _ in range(60):
        g, h = rng.sample(heads, 2)
        inner = lin()
        e = rng.choice([
            f"{g.format(inner)} - {rng.randint(1, 4)}", f"{g.format('x')}**2 - {rng.randint(1, 5)}*{g.format('x')} + {rng.randint(1, 6)}",
            f"({g.format(inner)} - {rng.randint(1, 3)})*({h.format('x')} - 1)", f"{g.format(h.format('x'))} - {rng.randint(1, 3)}",
            f"x*{g.format('x')} - {rng.randint(1, 3)}*{g.format('x')}", f"{g.format('x')}/{h.format('x')} - 1"])
        out += [f"solve({e}, x)", f"solveset({e}, x, S.Reals)"]
    for n in (2, 2, 2, 3, 3, 3, 4, 4, 5, 6):
        e = poly(n)
        out += [f"solve({e}, x)", f"solveset({e}, x, S.Reals)", f"solve({e} > 0, x)"]
        out.append(f"solve(({poly(1)})/({e}) - {rng.randint(1, 3)}, x)")
        out.append(f"solveset(({poly(1)})/({e}) < {rng.randint(0, 2)}, x, S.Reals)")
    for _ in range(25):
        n = rng.choice([2, 2, 3])
        v = ["x", "y", "z"][:n]
        rows = [" + ".join([f"{rng.choice(['0', '1', '2', '-3', 'a', '5', '-1', 'S(1)/2'])}*{u}" for u in v] + [str(rng.randint(-6, 6))]) for _ in range(rng.choice([n, n, n - 1, n + 1]))]
        s = f"[{', '.join(rows)}], [{', '.join(v)}]"
        out += [f"solve({s})", f"linsolve({s})"]
    pieces = ["x**2 + y**2 - {}", "x*y - {}", "x + y - {}", "x**2 - y - {}", "x - y**2 + {}", "x - 2*y + {}", "x**2 - x*y - {}", "y**2 - x**2 + {}"]
    for _ in range(25):
        s = f"[{', '.join(e.format(rng.randint(0, 6)) for e in rng.sample(pieces, 2))}], [x, y]"
        out += [f"solve({s})", f"nonlinsolve({s})"]
    return out


def text(v):
    """What the Rust test makes of the same object."""
    if isinstance(v, Basic):
        return srepr(v)
    if v is None or isinstance(v, (bool, int)):
        return repr(v)
    if isinstance(v, str):
        return repr(v)
    if isinstance(v, sympy.MatrixBase):
        v = v.tolist()
    if isinstance(v, dict):
        return "{" + ", ".join(f"{text(k)}: {text(x)}" for k, x in v.items()) + "}"
    if isinstance(v, (set, frozenset)):
        return "{" + ", ".join(sorted(map(text, v))) + "}"
    if isinstance(v, (list, tuple)):
        body = ", ".join(map(text, v))
        return f"[{body}]" if isinstance(v, list) else f"({body})"
    raise TypeError(type(v))


def numbered(t):
    seen = {}
    return re.sub(r"dummy_index=(\d+)", lambda i: f"dummy_index={seen.setdefault(i[1], len(seen))}", t)


class Slow(BaseException):
    pass


def stop(*_):
    raise Slow


def compute(problems, limit):
    """[[code, answer, seconds]]"""
    from exprenc import fresh_state

    ns = {n: parse_expr(code) for n, code in SYMBOLS.items()}
    for n in PLAIN:
        ns[n] = sympy.Symbol(n)
    ns["unrad"] = sympy.solvers.solvers.unrad
    signal.signal(signal.SIGALRM, stop)
    out = []
    for code in problems:
        fresh_state()
        start = time.time()
        signal.alarm(limit)
        try:
            v = numbered(text(parse_expr(code, local_dict=dict(ns))))
        except RecursionError:
            v = "RECURSION"
        except Slow:
            v = "SLOW"
        except Exception as e:
            v = type(e).__name__
        finally:
            signal.alarm(0)
        out.append([code, v, round(time.time() - start, 3)])
    return out


def choose():
    """Rewrites PROBLEMS: those of `codes()` that take SymPy less than
    QUICK seconds and whose answer no hash seed changes, and all of
    FOUND."""
    procs = [
        subprocess.Popen([sys.executable, __file__, "run"], stdout=subprocess.PIPE,
                         env={**os.environ, "PYTHONHASHSEED": str(s), "SYMPY_GROUND_TYPES": "python"})
        for s in SEEDS]
    runs = [json.loads(p.communicate()[0]) for p in procs]
    kept = []
    for same in zip(*runs):
        code = same[0][0]
        if len({a[1] for a in same}) > 1:
            print("unstable:", code)
        elif same[0][1] in ("SLOW", "RECURSION"):
            print(f"{same[0][1]}:", code)
        elif code in FOUND or min(a[2] for a in same) < QUICK:
            kept.append(code)
    PROBLEMS.write_text("\n".join(kept) + "\n")
    print(f"{PROBLEMS}: {len(kept)} of {len(runs[0])}")


def main():
    warnings.simplefilter("ignore")
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "run":
        json.dump(compute(codes(), LIMIT), sys.stdout)
        return
    if mode == "--choose":
        choose()
    vectors = compute(PROBLEMS.read_text().splitlines(), 0)
    lines = ",\n".join(json.dumps(v[:2]) for v in vectors)
    OUT.write_text(f"[\n{lines}\n]\n")
    print(f"{OUT}: {len(vectors)} vectors")


if __name__ == "__main__":
    main()
