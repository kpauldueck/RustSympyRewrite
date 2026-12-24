"""Differential vectors for differential equations and recurrences that
SymPy's own tests don't contain: dsolve, classify_ode, checkodesol, pdsolve,
classify_pde, checkpdesol, rsolve, rsolve_poly, rsolve_ratio, rsolve_hyper.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_ode_more.py

Writes oracle/diff/core_ode_more.json, replayed by
crates/rsympy-solvers/tests/diff_ode_more.rs.

A problem is a line of Python. Each equation of `ODES` becomes a call of
classify_ode, of dsolve, and of checkodesol with SymPy's solution; `PDES`
likewise; `CALLS` are calls as they stand. A vector's `op` is the function's
full name, its arguments a tuple and a dict, and its answer text, with the
Dummies numbered as they appear.

`--screen` asks SymPy everything under three hash seeds, each problem with a
limit of `LIMIT` seconds, and writes the vectors that all three agree on.
Without it, only the vectors that took less than `QUICK` seconds then (`quick`) are asked again; the others are kept as they are. Run it after
a change of the problems.
"""

import json
import multiprocessing
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
import warnings
from pathlib import Path

import sympy as sp

from sympy.integrals.risch import NonElementaryIntegral

import exprenc
from exprenc import DIFF, dec, enc, fresh_state, value

exprenc._RAW_NS["NonElementaryIntegral"] = exprenc._raw_with_limits(NonElementaryIntegral)
exprenc._RAW_NS["sympy"] = sp  # (for the text with the module, below)
LIMIT = float(os.environ.get("ODE_LIMIT", 4))
QUICK = 0.04
OUT = DIFF / "core_ode_more.json"
MODULES = {
    "ode.ode": "dsolve classify_ode homogeneous_order constantsimp constant_renumber",
    "ode.subscheck": "checkodesol checksysodesol",
    "pde": "pdsolve classify_pde checkpdesol",
    "recurr": "rsolve rsolve_poly rsolve_ratio rsolve_hyper",
}


class Call:
    def __init__(self, op):
        self.op = op

    def __call__(self, *args, **kw):
        return self.op, args, kw


def namespace():
    ns = {}
    exec("from sympy import *", ns)
    for names, kw in (("x y z t a b c d r s u C1 C2", {}), ("n k m", {"integer": True}),
                      ("w p q tau L R", {"positive": True}), ("xr al be", {"real": True}),
                      ("nz", {"nonzero": True}), ("xp", {"positive": True})):
        for name in names.split():
            ns[name] = sp.Symbol(name, **kw)
    for name in "fghFGv":
        ns[name] = sp.Function(name)
    ns["fp"] = sp.Function("f", positive=True)
    ns["fr"] = sp.Function("f", real=True)
    ns.update(f0=ns["f"](ns["x"]), D=lambda e, *a: e.diff(*a))
    f0 = ns["f0"]
    ns.update(f1=f0.diff(ns["x"]), f2=f0.diff(ns["x"], 2), f3=f0.diff(ns["x"], 3), f4=f0.diff(ns["x"], 4))
    for module, names in MODULES.items():
        for name in names.split():
            ns[name] = Call(f"sympy.solvers.{module}.{name}")
    return ns


# ---------------------------------------------------------------------------
# the problems: `equation | func | more arguments of dsolve`

ODES = """
# separable
f1 - x*f0
f1 - x**2/f0
f1 - x*exp(-f0)
f1 - f0*cos(x)
f1 - (1 + f0**2)
f1 - (1 + f0**2)*x
f1 - (1 - f0**2)
f1 - f0*(1 - f0)
f1 - a*f0*(1 - f0/b)
f1 - w*f0*(1 - f0/p)
f1 - exp(x + f0)
f1 - exp(x - f0)
f1 - sqrt(f0)
f1 - x*sqrt(f0)
f1 - sqrt(1 - f0**2)
f1 - x/f0
Eq(f1, -x/f0)
Eq(f1, f0/x)
Eq(f1, f0**2/x**2)
Eq(f1, f0**2*sin(x))
Eq(f1, f0*log(x))
Eq(f1, (x + 1)/(f0 + 1))
Eq(f1, x**2*(1 + f0))
Eq(f1, tan(f0))
Eq(f1, cos(f0)**2)
Eq(f1, cos(x)*sec(f0))
Eq(x*f1, f0*log(f0))
Eq((1 + x**2)*f1, 1 + f0**2)
Eq((1 + x)*f1, f0)
Eq(f1, 2*x*f0**2)
Eq(f1, -2*f0 + f0**2)
Eq(f1, f0**3)
Eq(f1, f0**Rational(1, 3))
Eq(f1, (f0 - 1)*(f0 - 2))
Eq(sin(x)*f1, f0*cos(x))
Eq(f1, a + b*f0)
Eq(f1, a + b*f0**2)
Eq(f1, x*f0 + x + f0 + 1)
Eq(f1, exp(-f0)*(2*x - 4))
Eq(f1, 3*x**2/(2*f0 - 4))
Eq(tau*f1 + f0, 0)
Eq(f1, -w*(f0 - a))
Eq(f1, f0*x/(1 + x**2))
Eq(f1**2, f0)
Eq(f1**2, x)
Eq(f1**2, 1 - f0**2)
f1**2 - 4*f0**2
f1**2 - 3*f1 + 2
f1*(f1 - x)
f1**2 - x*f1 + f0
f0*f1 - x
f0 - x*f1 - f1**2
# first-order linear
f1 + f0 - 1
f1 + f0 - x
f1 + 2*f0 - x**2
f1 + f0/x - x
f1 + f0/x - x**2
f1 - f0/x - x*exp(x)
f1 + f0 - exp(x)
f1 + f0 - exp(-x)
f1 + 3*f0 - sin(x)
f1 + a*f0 - b
f1 + a*f0 - sin(w*x)
f1 + 2*x*f0 - x
f1 + 2*x*f0 - 1
f1 - 2*x*f0 - exp(x**2)
f1 + tan(x)*f0 - cos(x)
f1 + tan(x)*f0 - sec(x)
f1 + cot(x)*f0 - 2*cos(x)
x*f1 + 2*f0 - sin(x)
x*f1 - 3*f0 - x**5
x*f1 + f0 - log(x)
x**2*f1 + x*f0 - 1
(x**2 + 1)*f1 + 2*x*f0 - cos(x)
(x**2 + 1)*f1 + x*f0 - x
(x - 2)*f1 - f0 - 2*(x - 2)**3
(1 + x)*f1 + f0 - sqrt(x)
f1 + f0*cos(x) - cos(x)
f1 + exp(x)*f0 - exp(x)
f1 + f0/(x + 1) - 1
f1 - f0/x - x**2*cos(x)
f1 + f0*g(x) - g(x)
f1 + a*f0/x - x**b
f1 + f0 - Heaviside(x)
f1 + f0 - Heaviside(x - 1)
f1 + f0 - DiracDelta(x)
f1 + f0 - Piecewise((1, x < 1), (0, True))
f1 + f0 - 1/x
f1 + f0 - 1/(1 + exp(x))
f1 - f0 - x*exp(x)*sin(x)
Eq(L*f1 + R*f0, a)
Eq(L*f1 + R*f0, a*cos(w*x))
# exact
(2*x*f0 + 3) + (x**2 - 1)*f1
(3*x**2 + 4*x*f0) + (2*x**2 + 2*f0)*f1
(2*x + f0) + (x - 2*f0)*f1
(exp(f0) + 2*x) + x*exp(f0)*f1
sin(f0) + x*cos(f0)*f1
cos(x)*f0 + sin(x)*f1
(f0*cos(x) + 2*x*exp(f0)) + (sin(x) + x**2*exp(f0) - 1)*f1
(x**2 + f0**2) + 2*x*f0*f1
(f0**2 + 1) + 2*x*f0*f1
f0 + (x + f0**2)*f1
f0/x + 6*x + (log(x) - 2)*f1
f0 + (2*x - f0*exp(f0))*f1
(x + f0) + (x + 2*f0)*f1
2*x*f0**2 + 2*x**2*f0*f1
f0*exp(x*f0) + x*exp(x*f0)*f1
(3*x**2*f0 + 2*x*f0 + f0**3) + (x**2 + f0**2)*f1
# Bernoulli
f1 + f0 - f0**2
f1 + f0/x - x*f0**2
f1 - f0 - x*f0**3
f1 + 2*f0/x - x**2*f0**2
f1 + f0 - f0**3*exp(x)
f1 - f0 - sqrt(f0)
f1 + x*f0 - x*f0**3
x*f1 + f0 - f0**2*log(x)
f1 + a*f0 - b*f0**2
f1 + a*f0 - b*f0**3
f1 + f0/x - f0**2*sin(x)
f1 - 2*f0/x + x**2*f0**2
3*f1 + f0 - (1 - 2*x)*f0**4
f1 + f0*tan(x) - f0**2
f1 - f0 + f0**n
x*f1 - 2*f0 - x**3*f0**2
# Riccati
f1 - f0**2 - 1/x**2
f1 + f0**2 - 2/x**2
f1 - f0**2 + 2*f0/x - 2/x**2
f1 - 1 - x**2 + 2*x*f0 - f0**2
f1 + f0**2 - x**2 - 1
f1 - f0**2 - x
f1 - x*f0**2 - f0/x
f1 - f0**2 - f0 + 2
f1 - x**2 - f0**2
x**2*f1 - x**2*f0**2 - x*f0 - 1
f1 - f0**2/x**2 + f0/x - 1
f1 + f0**2 + f0/x - 4/x**2
f1 - 2*f0**2 - 3*f0/x - 1/x**2
f1 - (f0**2 - 2*x*f0 + x**2 + 1)
f1 - f0**2 - 1/x**2 | f(x) | hint='1st_rational_riccati'
f1 + f0**2 - 2/x**2 | f(x) | hint='1st_rational_riccati'
f1 - 1 - x**2 + 2*x*f0 - f0**2 | f(x) | hint='1st_rational_riccati'
# homogeneous coefficients
f1 - (x + f0)/x
f1 - (x - f0)/(x + f0)
f1 - (x**2 + f0**2)/(x*f0)
f1 - f0/x - sin(f0/x)
f1 - f0/x - exp(f0/x)
f1 - f0/x - tan(f0/x)
f1 - (f0**2 + x*f0)/x**2
f1 - (f0**2 - x**2)/(2*x*f0)
x*f1 - f0 - sqrt(x**2 + f0**2)
x*f1 - f0 - sqrt(x**2 - f0**2)
x*f1 - f0*(log(f0) - log(x))
x*f1 - f0*(1 + log(f0/x))
(x**2 + x*f0)*f1 - f0**2
(x - f0)*f1 - x - f0
(2*x + f0)*f1 - x - 2*f0
(x + 2*f0)*f1 - f0
(x**3 + f0**3) - x*f0**2*f1
x*f0*f1 - 2*x**2 - f0**2
f1 - (x + f0)/x | f(x) | hint='1st_homogeneous_coeff_best'
f1 - (x - f0)/(x + f0) | f(x) | hint='1st_homogeneous_coeff_subs_dep_div_indep'
f1 - (x - f0)/(x + f0) | f(x) | hint='1st_homogeneous_coeff_subs_indep_div_dep'
f1 - (x**2 + f0**2)/(x*f0) | f(x) | hint='1st_homogeneous_coeff_subs_dep_div_indep'
# almost linear
x*exp(f0)*f1 + exp(f0) - x
f0*f1 + f0**2 - x
2*x*f0*f1 + f0**2 - 1
cos(f0)*f1 + sin(f0) - x
f1/f0 + log(f0) - x
f0**2*f1 + f0**3 - 1
exp(f0)*f1 + exp(f0)/x - 1
f0*f1 + x*f0**2 - x | f(x) | hint='almost_linear'
# linear coefficients and functions of a linear combination
f1 - (x + f0 + 1)/(x - f0 + 3)
f1 - (x + f0 + 4)/(x - f0 - 6)
f1 - (2*x + 3*f0 + 1)/(3*x - 2*f0 - 5)
f1 - (x + f0 - 1)/(x + f0 + 1)
(x + f0 + 1)*f1 + (x - f0)
(2*x - f0 + 4)*f1 - x + 2*f0 - 5
f1 - (x + f0)**2
f1 - (x + f0 + 1)**2
f1 - (4*x + f0)**2
f1 - sqrt(x + f0)
f1 - sin(x + f0)
f1 - cos(x - f0)
f1 - 1/(x + f0)
f1 - (x + f0)/(x + f0 + 2)
f1 - exp(2*x + f0) + 2
f1 - tan(x + f0)**2
# constant coefficients, homogeneous
f2 + f0
f2 - f0
f2
f3
f2 + 4*f0
f2 - 3*f1 + 2*f0
f2 + 2*f1 + f0
f2 + 2*f1 + 5*f0
f2 + f1 + f0
f2 - 2*f1 + 2*f0
f2 + 6*f1 + 13*f0
f2 + 3*f1 + f0
2*f2 + 5*f1 - 3*f0
f2 - 2*f0
f2 + 2*f0
f2 + w**2*f0
f2 - w**2*f0
f2 + a**2*f0
f2 + a*f0
f2 + a*f1 + b*f0
f2 + 2*a*f1 + a**2*f0
f2 + p*f1
f2 + 2*p*f1 + w**2*f0
f2 - (a + b)*f1 + a*b*f0
f3 - f0
f3 + f0
f3 - 6*f2 + 11*f1 - 6*f0
f3 - 3*f2 + 3*f1 - f0
f3 + f2 - 2*f0
f3 - 2*f2 - f1 + 2*f0
f3 - f1
f3 + 4*f1
f3 - 3*f1 + 2*f0
f3 + 3*f1 + f0
f4 - f0
f4 + 2*f2 + f0
f4 + f0
f4 - 5*f2 + 4*f0
f4 + 4*f0
f4 - 2*f3 + f2
f4 - w**4*f0
f4 + 5*f2 + 4*f0
f4 + f3 + f2 + f1 + f0
f(x).diff(x, 5) - f0
f(x).diff(x, 5) + 2*f3 + f1
f(x).diff(x, 5) - f0 - f1
f(x).diff(x, 6) - f0
f2 + 0.5*f1 + 2.0*f0
f2 - 1.5*f1 + 0.5*f0
f1 + 0.1*f0
f2 + 0.25*f0
f2 + I*f1 + 2*f0
f2 + (1 + I)*f0
# undetermined coefficients
f2 + f0 - x
f2 + f0 - sin(x)
f2 + f0 - cos(2*x)
f2 + f0 - x*sin(x)
f2 - f0 - exp(x)
f2 - f0 - x*exp(x)
f2 + f0 - exp(x)*cos(x)
f2 - 3*f1 + 2*f0 - exp(x)
f2 - 3*f1 + 2*f0 - x**2
f2 - 3*f1 + 2*f0 - exp(x)*sin(x)
f2 + 2*f1 + f0 - exp(-x)
f2 + 2*f1 + f0 - x**2*exp(-x)
f2 + 2*f1 + 5*f0 - exp(-x)*sin(2*x)
f2 + f1 - x
f2 + f1 - 1
f2 - 1
f2 - x*exp(x)
f2 + 4*f0 - sin(x)**2
f2 + 4*f0 - cosh(x)
f2 - 4*f0 - sinh(2*x)
f2 + 4*f0 - 3*sin(2*x) - x
f2 + f1 - 6*f0 - 2*x + 1
f2 + 9*f0 - x**2 - exp(3*x)
f2 + w**2*f0 - a
f2 + w**2*f0 - sin(w*x)
f2 + w**2*f0 - cos(p*x)
f2 + a*f0 - x
f2 + 2*f1 + 2*f0 - x*exp(-x)*cos(x)
f3 - f0 - x
f3 - f1 - exp(x)
f3 - f2 - x**2
f3 - 3*f2 + 3*f1 - f0 - exp(x)
f3 + f1 - sin(x)
f4 - f0 - exp(x)
f4 + 2*f2 + f0 - cos(x)
f4 - f2 - 1
f1 - 2*f0 - x**2*exp(2*x)
f2 - f0 - 2**x
f2 + f0 - sin(x)*cos(x)
f2 + f0 - x*exp(x) - 3*sin(x) + 2
Eq(f2 + 4*f1 + 4*f0, 4*x**2 + 6*exp(x))
Eq(f2 + f0, a*sin(x) + b)
Eq(f2 + 0.2*f1 + f0, cos(2*x))
f2 + f0 - x**2*sin(2*x) | f(x) | hint='nth_linear_constant_coeff_undetermined_coefficients'
f2 - f0 - exp(x)*x**2 | f(x) | hint='nth_linear_constant_coeff_undetermined_coefficients'
# variation of parameters
f2 + f0 - tan(x)
f2 + f0 - sec(x)
f2 + f0 - csc(x)
f2 + f0 - 1/cos(x)
f2 + 4*f0 - 1/sin(2*x)
f2 - f0 - 1/x
f2 + f0 - 1/x
f2 - 2*f1 + f0 - exp(x)/x
f2 - 2*f1 + f0 - exp(x)/(1 + x**2)
f2 - 2*f1 + f0 - exp(x)*log(x)
f2 + 3*f1 + 2*f0 - 1/(1 + exp(x))
f2 + 2*f1 + f0 - exp(-x)*log(x)
f2 + f0 - sqrt(x)
f2 - f0 - 1/(1 + exp(x))
f2 + 4*f1 + 4*f0 - exp(-2*x)/x**2
f3 + f1 - tan(x)
f3 + f1 - sec(x)
f2 + f0 - g(x)
f2 - 3*f1 + 2*f0 - g(x)
f2 + f0 - x | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters'
f2 + f0 - sin(x) | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters'
f2 - f0 - exp(x) | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters'
f2 - 3*f1 + 2*f0 - exp(3*x) | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters'
f3 - f1 - x | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters'
f2 + f0 - tan(x) | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters_Integral'
f2 + f0 - x | f(x) | hint='nth_linear_constant_coeff_variation_of_parameters_Integral'
# Cauchy-Euler
x**2*f2 + x*f1 - f0
x**2*f2 + x*f1 + f0
x**2*f2 - 2*f0
x**2*f2 - x*f1 + f0
x**2*f2 + 3*x*f1 + f0
x**2*f2 - 3*x*f1 + 4*f0
x**2*f2 + x*f1 + 4*f0
x**2*f2 + 3*x*f1 + 5*f0
2*x**2*f2 + 3*x*f1 - f0
4*x**2*f2 + f0
x**2*f2 + 5*x*f1 + 4*f0
x**2*f2 + a*x*f1 + b*f0
x**2*f2 + x*f1 - n**2*f0
x**2*f2 + x*f1 - w**2*f0
x**2*f2 + x*f1 + w**2*f0
x**3*f3 + x*f1 - f0
x**3*f3 + 3*x**2*f2 + x*f1
x**3*f3 + 2*x**2*f2 - 2*f0
x**3*f3 - 6*f0
x**4*f4 + 6*x**3*f3 + 7*x**2*f2 + x*f1 - f0
x*f2 + f1
x*f2 - f1
f2 + f1/x
f2 + f1/x - f0/x**2
x**2*f2 + x*f1 - f0 - x
x**2*f2 + x*f1 - f0 - x**2
x**2*f2 - 2*x*f1 + 2*f0 - x**3
x**2*f2 - 2*x*f1 + 2*f0 - x**3*log(x)
x**2*f2 - 2*f0 - log(x)
x**2*f2 + x*f1 + f0 - log(x)
x**2*f2 + x*f1 + f0 - sin(log(x))
x**2*f2 - x*f1 + f0 - x
x**2*f2 + x*f1 + 4*f0 - 1
x**2*f2 + 4*x*f1 + 2*f0 - exp(x)
x**2*f2 + x*f1 - f0 - 1/x
x**2*f2 - 2*x*f1 + 2*f0 - x*log(x)
x**3*f3 + x*f1 - f0 - x*log(x)
x**2*f2 - 3*x*f1 + 3*f0 - 2*x**4*exp(x)
x**2*f2 - 2*x*f1 + 2*f0 - x**3 | f(x) | hint='nth_linear_euler_eq_nonhomogeneous_variation_of_parameters'
x**2*f2 - 2*x*f1 + 2*f0 - x**4 | f(x) | hint='nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients'
x**2*f2 + x*f1 - 1 | f(x) | hint='nth_linear_euler_eq_nonhomogeneous_variation_of_parameters'
# Liouville and reducible order
f2 + f1**2
f2 + f1**2/f0
f2 - f1**2/f0
f2 + f1**2/f0 + f1/x
f2 - 2*f1**2/f0
f0*f2 + f1**2
f0*f2 - f1**2
f0*f2 - 2*f1**2
f2 + x*f1**2
x*f2 + 2*f1 - x
x*f2 + f1 - x**2
f2 + 2*x*f1
f2 - x*f1
f2 - f1/x - x
f2 + tan(x)*f1
f2 - f1**2 - 1
f2 - f1**3
f2 + exp(x)*f1
x*f3 + f2
x*f3 - f2 - 1
f3 - x*f2
f4 + f3/x
(1 + x**2)*f2 + 2*x*f1
f2 + f1**2 + f1
f2*x - f1*log(f1)
f2 - 2*x*f1**2
f2 - 2*f0*f1
f2 + f0*f1
f2 - 2*f0**3
f2 - exp(f0)
f2 + sin(f0)
f2 - f0**2
f2 + 1/f0**2
f2 + w**2*sin(f0)
f2 - 6*f0**2
2*f0*f2 - f1**2
f2 - 3*f0**2/2
# Airy, Bessel, hypergeometric
f2 - x*f0
f2 + x*f0
f2 - (x + 1)*f0
f2 - 2*x*f0
f2 - (2*x + 3)*f0
f2 + (3*x - 1)*f0
f2 - a*x*f0
f2 - (p*x + q)*f0
x**2*f2 + x*f1 + (x**2 - 1)*f0
x**2*f2 + x*f1 + (x**2 - 4)*f0
x**2*f2 + x*f1 + x**2*f0
x*f2 + f1 + x*f0
x**2*f2 + x*f1 + (x**2 - Rational(1, 4))*f0
x**2*f2 + x*f1 + (x**2 - Rational(1, 9))*f0
x**2*f2 + x*f1 + (4*x**2 - 1)*f0
x**2*f2 + x*f1 + (9*x**2 - 4)*f0
x**2*f2 + x*f1 - (x**2 + 1)*f0
x**2*f2 + x*f1 + (x**2 - n**2)*f0
x**2*f2 + x*f1 + (x**2 - a**2)*f0
x**2*f2 + x*f1 + (w**2*x**2 - a**2)*f0
x**2*f2 + x*f1 + (x**4 - 4)*f0
x*f2 + f1 + f0
x*f2 + f0
x*f2 - f0
x*f2 + 2*f1 + x*f0
f2 + x**2*f0
f2 + 3*f1/x + f0
4*x**2*f2 + 4*x*f1 + (x - 1)*f0
x*(1 - x)*f2 + (1 - 2*x)*f1 - f0/4
x*(1 - x)*f2 + (2 - 4*x)*f1 - 2*f0
x*(x - 1)*f2 + (3*x - 1)*f1 + f0
2*x*(1 - x)*f2 + (1 - x)*f1 + 3*f0
(1 - x**2)*f2 - 2*x*f1 + 2*f0
(1 - x**2)*f2 - 2*x*f1 + 6*f0
(1 - x**2)*f2 - x*f1 + f0
(1 - x**2)*f2 - x*f1 + 4*f0
x*f2 + (1 - x)*f1 + f0
x*f2 + (1 - x)*f1 + 2*f0
x*f2 + (2 - x)*f1 - f0
f2 - 2*x*f1 + 2*f0
f2 - 2*x*f1 + 4*f0
f2 - x*f1 + f0
f2 + x*f1 + f0
(x + 1)*f2 - x*f1 - f0
x*f2 - (x + 1)*f1 + f0
(x - 1)*f2 - x*f1 + f0
# power series
f1 - x*f0 | f(x) | hint='1st_power_series'
f1 - f0**2 - x | f(x) | hint='1st_power_series'
f1 - sin(x)*f0 | f(x) | hint='1st_power_series', n=5
f1 - x**2 - f0**2 | f(x) | hint='1st_power_series', ics={f(0): 1}
f1 - exp(x)*f0 | f(x) | hint='1st_power_series', ics={f(0): 2}, n=4
f1 - x*f0 | f(x) | hint='1st_power_series', x0=1
f1 - f0/x | f(x) | hint='1st_power_series'
f1 - f0 - x | f(x) | hint='1st_power_series', ics={f(1): a}
f2 + x*f0 | f(x) | hint='2nd_power_series_ordinary'
f2 + x*f1 + f0 | f(x) | hint='2nd_power_series_ordinary'
f2 - x**2*f0 | f(x) | hint='2nd_power_series_ordinary', n=8
f2 + f0 | f(x) | hint='2nd_power_series_ordinary'
f2 - x*f1 - 2*f0 | f(x) | hint='2nd_power_series_ordinary', n=7
(1 - x**2)*f2 - 2*x*f1 + 2*f0 | f(x) | hint='2nd_power_series_ordinary'
(1 + x**2)*f2 + x*f1 - f0 | f(x) | hint='2nd_power_series_ordinary'
f2 + x*f0 | f(x) | hint='2nd_power_series_ordinary', x0=1
f2 - (x + 1)*f0 | f(x) | hint='2nd_power_series_ordinary', x0=-1
x**2*f2 + x*f1 + (x**2 - 1)*f0 | f(x) | hint='2nd_power_series_regular'
x*f2 + f1 + x*f0 | f(x) | hint='2nd_power_series_regular'
2*x*f2 + f1 + f0 | f(x) | hint='2nd_power_series_regular'
x**2*f2 + x*f1 + (x**2 - Rational(1, 4))*f0 | f(x) | hint='2nd_power_series_regular'
2*x**2*f2 - x*f1 + (1 + x)*f0 | f(x) | hint='2nd_power_series_regular', n=4
3*x*f2 + f1 - f0 | f(x) | hint='2nd_power_series_regular'
x*f2 + 2*f1 + x*f0 | f(x) | hint='2nd_power_series_regular', n=8
4*x**2*f2 - 4*x*f1 + (3 - 4*x)*f0 | f(x) | hint='2nd_power_series_regular'
# initial and boundary conditions
f1 - f0 | f(x) | ics={f(0): 1}
f1 - f0 | f(x) | ics={f(0): a}
f1 - x*f0 | f(x) | ics={f(0): 3}
f1 - x/f0 | f(x) | ics={f(0): 2}
f1 - x/f0 | f(x) | ics={f(0): -2}
f1 - f0**2 | f(x) | ics={f(0): 1}
f1 - f0*(1 - f0) | f(x) | ics={f(0): Rational(1, 2)}
f1 - w*f0*(1 - f0/p) | f(x) | ics={f(0): q}
f1 + 2*f0 - x | f(x) | ics={f(0): 1}
f1 + f0/x - x | f(x) | ics={f(1): 0}
f1 + f0/x - x | f(x) | ics={f(1): 2}
f1 + tan(x)*f0 - cos(x) | f(x) | ics={f(0): 1}
f1 - 1 - f0**2 | f(x) | ics={f(0): 0}
f1 - 1 - f0**2 | f(x) | ics={f(0): 1}
tau*f1 + f0 - a | f(x) | ics={f(0): 0}
L*f1 + R*f0 - a | f(x) | ics={f(0): 0}
L*f1 + R*f0 - a*sin(w*x) | f(x) | ics={f(0): 0}
f1 - sqrt(f0) | f(x) | ics={f(0): 1}
f1 - exp(x - f0) | f(x) | ics={f(0): 0}
f1 + f0 - f0**2 | f(x) | ics={f(0): 2}
f1 + f0/x - x*f0**2 | f(x) | ics={f(1): 1}
f1 + 0.5*f0 | f(x) | ics={f(0): 10}
f1 + 0.5*f0 | f(x) | ics={f(0): 2.5}
f2 + f0 | f(x) | ics={f(0): 0, f1.subs(x, 0): 1}
f2 + f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 0}
f2 + f0 | f(x) | ics={f(0): 0}
f2 + f0 | f(x) | ics={f(0): 0, f(pi/2): 2}
f2 + f0 | f(x) | ics={f(0): 0, f(pi): 0}
f2 + f0 | f(x) | ics={f(0): 0, f(pi): 1}
f2 - f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 0}
f2 - f0 | f(x) | ics={f(0): 0, f(1): 1}
f2 + 4*f0 | f(x) | ics={f(0): a, f1.subs(x, 0): b}
f2 + w**2*f0 | f(x) | ics={f(0): a, f1.subs(x, 0): 0}
f2 + w**2*f0 | f(x) | ics={f(0): a, f1.subs(x, 0): b}
f2 + 2*f1 + f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 1}
f2 + 2*f1 + 5*f0 | f(x) | ics={f(0): 0, f1.subs(x, 0): 2}
f2 + 3*f1 + 2*f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 0}
f2 + 3*f1 + 2*f0 - 1 | f(x) | ics={f(0): 0, f1.subs(x, 0): 0}
f2 + f0 - sin(x) | f(x) | ics={f(0): 0, f1.subs(x, 0): 0}
f2 + f0 - sin(2*x) | f(x) | ics={f(0): 2, f1.subs(x, 0): 1}
f2 + 4*f0 - x | f(x) | ics={f(0): 0, f1.subs(x, 0): 1}
f2 - f0 - x*exp(x) | f(x) | ics={f(0): 1, f1.subs(x, 0): 0}
f2 - 1 | f(x) | ics={f(0): 0, f(L): 0}
f2 + a | f(x) | ics={f(0): 0, f1.subs(x, 0): b}
f3 - f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 0, f2.subs(x, 0): 0}
f3 - f1 | f(x) | ics={f(0): 0, f1.subs(x, 0): 1, f2.subs(x, 0): 0}
f4 - f0 | f(x) | ics={f(0): 0, f1.subs(x, 0): 0, f2.subs(x, 0): 1, f3.subs(x, 0): 0}
f4 - 1 | f(x) | ics={f(0): 0, f(L): 0, f2.subs(x, 0): 0, f2.subs(x, L): 0}
x**2*f2 + x*f1 - f0 | f(x) | ics={f(1): 1, f1.subs(x, 1): 0}
x**2*f2 + x*f1 - 4*f0 | f(x) | ics={f(1): 0, f1.subs(x, 1): 4}
x**2*f2 - 2*x*f1 + 2*f0 | f(x) | ics={f(1): 3, f1.subs(x, 1): 1}
f2 + f1/x | f(x) | ics={f(1): 0, f(2): 1}
f2 + f1**2 | f(x) | ics={f(0): 0, f1.subs(x, 0): 1}
f2 + 0.5*f1 + 2.0*f0 | f(x) | ics={f(0): 1, f1.subs(x, 0): 0}
f2 + f0 | f(x) | ics={f(0): 1, g(0): 2}
f2 + f0 | f(x) | ics={f(x): 1}
f2 + f0 | f(x) | ics={x: 1}
f1 - f0 | f(x) | ics={f(0): 0}
f1 - f0/x | f(x) | ics={f(0): 0}
f1 - f0/x | f(x) | ics={f(0): 1}
# hints and options
f1 - x*f0 | f(x) | simplify=False
f1 - f0**2 | f(x) | simplify=False
f1 + f0/x - x | f(x) | simplify=False
f1 - x*f0 | f(x) | hint='separable'
f1 - x*f0 | f(x) | hint='separable_Integral'
f1 - x*f0 | f(x) | hint='1st_linear'
f1 - x*f0 | f(x) | hint='1st_linear_Integral'
f1 - x*f0 | f(x) | hint='1st_exact'
f1 - x*f0 | f(x) | hint='1st_exact_Integral'
f1 - x*f0 | f(x) | hint='lie_group'
f1 - x*f0 | f(x) | hint='Bernoulli'
f1 - x*f0 | f(x) | hint='nonexistent'
f1 - x*f0 | f(x) | hint='best'
f1 - x*f0 | f(x) | hint='all'
f1 - x*f0 | f(x) | hint='all_Integral'
f1 + f0/x - x | f(x) | hint='all_Integral'
f1 - f0 | f(x) | hint='all'
f1 + f0 - x | f(x) | hint='best'
f1 + 2*x*f0 - x | f(x) | hint='best'
f2 + f0 | f(x) | hint='all'
f2 + f0 - x | f(x) | hint='all'
f2 + f0 | f(x) | hint='best'
f2 - 3*f1 + 2*f0 - x | f(x) | hint='all_Integral'
x**2*f2 + x*f1 - f0 | f(x) | hint='all_Integral'
f1 - f0**2/x | f(x) | hint='lie_group'
f1 - (x + f0)/x | f(x) | hint='lie_group'
f1 - exp(x + f0) | f(x) | hint='lie_group'
f1 + f0/x - x*f0**2 | f(x) | hint='Bernoulli_Integral'
f1 + f0/x - x*f0**2 | f(x) | hint='all_Integral'
f1 - (x + f0)/x | f(x) | hint='1st_homogeneous_coeff_subs_dep_div_indep_Integral'
f2 + f1**2/f0 | f(x) | hint='Liouville'
f2 + f1**2/f0 + f1/x | f(x) | hint='Liouville_Integral'
f2 + 2*f1 + f0 - exp(-x) | f(x) | simplify=False
x**2*f2 - 2*x*f1 + 2*f0 - x**3 | f(x) | simplify=False
f2 - 3*f1 + 2*f0 - x | f(x) | hint='default', simplify=False
f1*x - 1 | f(x) | hint='nth_algebraic'
f2*f1 - x*f1 | f(x) | hint='nth_algebraic'
(f1 - f0)*(f1 - x) | f(x) | hint='factorable'
f1**2 - f0**2
f1**2 - x**2*f0**2
f2**2 - f0**2
(f2 + f0)*(f1 - 1)
f0*(f1 - f0)
f0**2 + f0*f1
x*f0 + f1*f0
f0**2 - x
f0 - x
# other names, assumptions, other forms
Eq(g(t).diff(t), -p*g(t))
Eq(g(t).diff(t), p*g(t)) | g(t) | ics={g(0): q}
Eq(g(t).diff(t, 2), -w**2*g(t))
Eq(g(t).diff(t, 2), -w**2*g(t)) | g(t) | ics={g(0): q, g(t).diff(t).subs(t, 0): 0}
Eq(L*g(t).diff(t, 2) + R*g(t).diff(t) + g(t)/p, 0)
Eq(fp(x).diff(x), fp(x)**2)
Eq(fp(x).diff(x)**2, fp(x)**2)
Eq(fp(x).diff(x), x/fp(x))
Eq(fp(x).diff(x), -p*fp(x))
Eq(fr(x).diff(x), 1 + fr(x)**2)
Eq(fr(x).diff(x)*fr(x), xr)
Eq(f(xr).diff(xr), f(xr)*xr)
Eq(f(xr).diff(xr), sqrt(xr**2)*f(xr))
Eq(f(xp).diff(xp), f(xp)/xp)
Eq(f(xp).diff(xp) + 2*f(xp)/xp, sqrt(xp))
Eq(xp**2*f(xp).diff(xp, 2) + xp*f(xp).diff(xp) + f(xp), 0)
Eq(xp*f(xp).diff(xp) - f(xp), sqrt(xp**2 + f(xp)**2))
Eq(f(xr).diff(xr, 2) + al**2*f(xr), 0)
Eq(f(xr).diff(xr, 2) - al**2*f(xr), 0)
Eq(f(xr).diff(xr, 2) + nz**2*f(xr), xr)
Eq(D(x*f0, x), x)
Eq(D(x*f1, x), 0)
Eq(D(x*f1, x), x)
Eq(D((1 - x**2)*f1, x) + 2*f0, 0)
Eq(D(x**2*f1, x) + x**2*f0, 0)
Eq(D(f0**2, x), x)
Derivative(x*f(x), x) - 1
Derivative(f(x)*exp(x), x) - x
Eq(f0, f1)
Eq(f2, f1)
Eq(1/f1, x)
Eq(1/f1, f0)
Eq(sqrt(f1), x)
Eq(sin(f1), x)
Eq(exp(f1), x)
Eq(log(f1), x + f0)
Eq(f1, 1.5*f0)
Eq(f1, 0.1*f0*(1 - f0/100))
Eq(f1, 0.1*(20.0 - f0)) | f(x) | ics={f(0): 90.0}
Eq(f1 + 0.3*f0, 1.2*x)
Eq(f1, 9.8 - 0.2*f0) | f(x) | ics={f(0): 0}
Eq(f2 + 9.8*f0, 0) | f(x) | ics={f(0): 0.1, f1.subs(x, 0): 0}
Eq(f1, f0*f(x + 1))
Eq(f1, f(2*x))
f(x, y).diff(x) - f(x, y)
f1 + g(x) - f0
f1 + g(x) - f0 | f(x)
f1 + g(x).diff(x)
f1 + g(x).diff(x) | f(x)
x**2 + 1
x**2 + 1 | f(x)
f2 + Integral(f0, x)
f1 - Integral(x, x)
f1 - Integral(exp(x**2), x)
f1 - Abs(x)
f1 - Abs(f0)
f1 - Max(x, 1)
f1 - sign(x)*f0
f1 - erf(x)
f1 - exp(-x**2)
f1 - sin(x)/x
f1 - log(x)**2
f1 - x**x
f1 - f0*exp(-x**2)
"""

PDES = """
fx + fy
fx - fy
2*fx + 3*fy
a*fx + b*fy
fx + fy + u0
fx + fy - u0
2*fx + 3*fy + 4*u0
fx - 4*fy + u0
a*fx + b*fy + c*u0
fx + a*fy + 1
w*fx + p*fy
u0 + 2*fx
fx/2 + fy/3 + u0
0.5*fx + fy
fx + fy - 1
fx + fy - x
fx + fy - x*y
fx + 2*fy - x**2
fx + fy + u0 - exp(x)
fx + fy + u0 - exp(x + y)
fx + fy + u0 - sin(x)
fx - fy + 2*u0 - x*y
2*fx + fy - 3*u0 - x
3*fx - 2*fy + u0 - y**2
fx + a*fy + u0 - x
a*fx + b*fy - 1
a*fx + b*fy + c*u0 - 1
fx + 3*fy - cos(x - y)
4*fx + fy + u0 - exp(2*x + 3*y)
fx - 2*fy + 5*u0 - exp(x)*sin(y)
fx + fy - log(x)
fx + fy + u0 - g(x)
fx + 2*fy - 1.5
fx + I*fy
x*fx + y*fy
x*fx - y*fy
x*fx + y*fy - u0
x*fx + y*fy + u0
x*fx - y*fy + u0
y*fx - x*fy
y*fx + x*fy
fx + y*fy
fx + x*fy
fx + x*fy + u0
x*fx + fy
fx + y*fy - x
x*fx + y*fy - 1
x*fx + y*fy - x*y
x*fx + 2*y*fy - u0
x**2*fx + y**2*fy
x**2*fx + y*fy + u0
fx + 2*x*fy - u0
fx + exp(x)*fy
fx + cos(x)*fy
fx + y*fy + u0 - 1
exp(x)*fx + fy
x*fx - y*fy - x**2
y*fx + fy
y*fx + y*fy + u0
x*fy - y*fx - u0
fx + 3*x**2*fy
x*fx + (x + y)*fy
(1 + x**2)*fx + fy
u0*fx + fy
fx**2 + fy**2 - 1
fx*fy - 1
fx + fy + u0**2
fx
fy
fx - u0
fx - x
u0
f(x, y).diff(x, 2) - f(x, y).diff(y, 2)
f(x, y).diff(x, y)
f(x, y).diff(x) - f(x, y).diff(y, 2)
Eq(fx + fy, u0)
Eq(fx, fy)
Eq(2*fx + 5*fy + u0, x)
Eq(u0 + 2*fx/u0 + 3*fy/u0, 0)
Eq(1 + 2*fx/u0 + 3*fy/u0, 0)
fx + fy + u0 | f(x, y) | hint='1st_linear_constant_coeff_homogeneous'
fx + fy + u0 - x | f(x, y) | hint='1st_linear_constant_coeff_Integral'
fx + 2*fy - x*y | f(x, y) | hint='1st_linear_constant_coeff_Integral'
fx + fy + u0 - x | f(x, y) | hint='all'
fx + fy + u0 | f(x, y) | hint='all'
fx + fy + u0 | f(x, y) | hint='all_Integral'
fx + 2*fy - x*y | f(x, y) | hint='all_Integral'
x*fx + y*fy | f(x, y) | hint='1st_linear_variable_coeff'
x*fx + y*fy | f(x, y) | hint='all'
x*fx + y*fy | f(x, y) | hint='nope'
fx + fy + u0 | f(x, y) | hint='1st_linear_variable_coeff'
g(t, z).diff(t) + p*g(t, z).diff(z)
g(t, z).diff(t) + p*g(t, z).diff(z) + q*g(t, z)
g(t, z).diff(t) + p*g(t, z).diff(z) - z
t*g(t, z).diff(t) + z*g(t, z).diff(z) - 2*g(t, z)
f(x, y, z).diff(x) + f(x, y, z).diff(y)
"""

CALLS = """
# recurrences, homogeneous with constant coefficients
rsolve(f(n + 1) - 2*f(n), f(n))
rsolve(f(n + 1) - 2*f(n), f(n), {f(0): 3})
rsolve(f(n) - 2*f(n - 1), f(n), {f(0): 1})
rsolve(f(n + 1) - a*f(n), f(n))
rsolve(f(n + 1) - a*f(n), f(n), {f(0): b})
rsolve(f(n + 2) - f(n + 1) - f(n), f(n), {f(0): 0, f(1): 1})
rsolve(f(n + 2) - f(n + 1) - f(n), f(n), {f(0): 2, f(1): 1})
rsolve(f(n) - f(n - 1) - f(n - 2), f(n))
rsolve(f(n + 2) - 5*f(n + 1) + 6*f(n), f(n))
rsolve(f(n + 2) - 5*f(n + 1) + 6*f(n), f(n), {f(0): 1, f(1): 4})
rsolve(f(n + 2) - 4*f(n + 1) + 4*f(n), f(n))
rsolve(f(n + 2) - 4*f(n + 1) + 4*f(n), f(n), {f(0): 1, f(1): 6})
rsolve(f(n + 2) + f(n), f(n))
rsolve(f(n + 2) + f(n), f(n), {f(0): 1, f(1): 0})
rsolve(f(n + 2) - f(n), f(n), {f(0): 1, f(1): 3})
rsolve(f(n + 2) + f(n + 1) + f(n), f(n))
rsolve(f(n + 2) - 2*f(n + 1) + 2*f(n), f(n), {f(0): 1, f(1): 2})
rsolve(f(n + 2) - 2*f(n + 1) - f(n), f(n), {f(0): 0, f(1): 1})
rsolve(f(n + 3) - 6*f(n + 2) + 11*f(n + 1) - 6*f(n), f(n))
rsolve(f(n + 3) - 6*f(n + 2) + 11*f(n + 1) - 6*f(n), f(n), {f(0): 2, f(1): 5, f(2): 15})
rsolve(f(n + 3) - 3*f(n + 2) + 3*f(n + 1) - f(n), f(n))
rsolve(f(n + 3) - f(n), f(n))
rsolve(f(n + 3) - 2*f(n + 2) - f(n + 1) + 2*f(n), f(n), {f(0): 3, f(1): 2, f(2): 6})
rsolve(f(n + 4) - f(n), f(n))
rsolve(f(n + 4) - 5*f(n + 2) + 4*f(n), f(n))
rsolve(2*f(n + 1) - f(n), f(n), {f(0): 8})
rsolve(3*f(n + 2) - 4*f(n + 1) + f(n), f(n), {f(0): 0, f(1): 1})
rsolve(f(n + 2) - (a + b)*f(n + 1) + a*b*f(n), f(n))
rsolve(f(n + 2) - 2*a*f(n + 1) + a**2*f(n), f(n))
rsolve(Eq(f(n + 1), 3*f(n)), f(n), {f(0): 5})
rsolve(Eq(f(n + 1), 3*f(n)), f(n), [5])
rsolve(Eq(f(n + 2), f(n + 1) + 2*f(n)), f(n), [0, 1])
rsolve(Eq(f(n + 2), f(n + 1) + 2*f(n)), f(n), [0, 1, 2])
rsolve(f(n + 2) - f(n + 1) - f(n), f(n), {f(3): 2, f(4): 3})
rsolve(f(n + 2) - f(n + 1) - f(n), f(n), {0: 0, 1: 1})
rsolve(f(n + 1) - 1.5*f(n), f(n), {f(0): 2})
rsolve(f(n + 1) - 0.5*f(n), f(n))
rsolve(g(k + 1) - 2*g(k), g(k), {g(0): 1})
rsolve(f(n) - 3*f(n - 1) + 2*f(n - 2), f(n), {f(1): 1, f(2): 3})
# inhomogeneous
rsolve(f(n + 1) - f(n) - 1, f(n), {f(0): 0})
rsolve(f(n + 1) - f(n) - n, f(n), {f(0): 0})
rsolve(f(n + 1) - f(n) - n**2, f(n), {f(0): 0})
rsolve(f(n + 1) - f(n) - n**3, f(n), {f(0): 1})
rsolve(f(n) - f(n - 1) - n, f(n), {f(0): 1})
rsolve(f(n + 1) - 2*f(n) - 1, f(n), {f(0): 0})
rsolve(f(n) - 2*f(n - 1) - 1, f(n), {f(1): 1})
rsolve(f(n + 1) - 2*f(n) - n, f(n))
rsolve(f(n + 1) - 2*f(n) - n, f(n), {f(0): 1})
rsolve(f(n + 1) - 3*f(n) - 2**n, f(n))
rsolve(f(n + 1) - 3*f(n) - 2**n, f(n), {f(0): 1})
rsolve(f(n + 1) - 2*f(n) - 2**n, f(n))
rsolve(f(n + 1) - 2*f(n) - 2**n, f(n), {f(0): 0})
rsolve(f(n + 1) - 2*f(n) - n*2**n, f(n))
rsolve(f(n + 2) - 3*f(n + 1) + 2*f(n) - 1, f(n))
rsolve(f(n + 2) - 3*f(n + 1) + 2*f(n) - n, f(n), {f(0): 0, f(1): 0})
rsolve(f(n + 2) - 5*f(n + 1) + 6*f(n) - n, f(n))
rsolve(f(n + 2) - 5*f(n + 1) + 6*f(n) - 4**n, f(n))
rsolve(f(n + 2) - f(n + 1) - f(n) - 1, f(n), {f(0): 0, f(1): 1})
rsolve(f(n + 2) - 2*f(n + 1) + f(n) - 2, f(n), {f(0): 0, f(1): 1})
rsolve(f(n + 1) + f(n) - n, f(n))
rsolve(f(n + 1) + f(n) - 1, f(n), {f(0): 1})
rsolve(f(n + 1) - a*f(n) - b, f(n))
rsolve(f(n + 1) - a*f(n) - b, f(n), {f(0): c})
rsolve(f(n + 1) - p*f(n) - 1, f(n), {f(0): 0})
rsolve(f(n + 1) - f(n) - a**n, f(n))
rsolve(f(n + 1) - f(n) - 1/(n*(n + 1)), f(n))
rsolve(f(n + 1) - f(n) - factorial(n), f(n))
rsolve(f(n + 1) - f(n) - sin(n), f(n))
rsolve(f(n + 1) - 1.05*f(n) - 100, f(n), {f(0): 1000})
# polynomial and rational coefficients
rsolve(f(n + 1) - (n + 1)*f(n), f(n))
rsolve(f(n + 1) - (n + 1)*f(n), f(n), {f(0): 1})
rsolve(f(n) - n*f(n - 1), f(n), {f(0): 1})
rsolve(f(n) - n*f(n - 1) - 1, f(n))
rsolve(f(n + 1) - n*f(n), f(n), {f(1): 1})
rsolve((n + 1)*f(n + 1) - f(n), f(n))
rsolve((n + 1)*f(n + 1) - n*f(n), f(n))
rsolve((n + 1)*f(n + 1) - n*f(n), f(n), {f(1): 1})
rsolve((n + 1)*f(n + 1) - (n + 2)*f(n), f(n))
rsolve((n + 2)*f(n + 1) - n*f(n), f(n))
rsolve(n*f(n + 1) - (n + 1)*f(n) - 1, f(n))
rsolve(n*f(n + 1) - (n + 1)*f(n) - n*(n + 1), f(n))
rsolve((n + 1)*f(n + 1) - 2*(2*n + 1)*f(n), f(n), {f(0): 1})
rsolve((n + 2)*f(n + 1) - 2*(2*n + 1)*f(n), f(n), {f(0): 1})
rsolve(f(n + 1) - (2*n + 1)*f(n), f(n))
rsolve(f(n + 1) - (n + a)*f(n), f(n))
rsolve(f(n + 1) - 2*(n + 1)*f(n), f(n), {f(0): 1})
rsolve(f(n + 1) - f(n)/(n + 1), f(n), {f(0): 1})
rsolve(f(n + 2) - (n + 2)*(n + 1)*f(n), f(n))
rsolve((n + 2)*f(n + 2) - (n + 1)*f(n + 1) - f(n), f(n))
rsolve(f(n + 2) - (n + 1)*(f(n + 1) + f(n)), f(n))
rsolve((n - 1)*f(n + 2) - (n**2 + 3*n - 2)*f(n + 1) + 2*n*(n + 1)*f(n), f(n))
rsolve((n + 4)*f(n + 2) + f(n + 1) - (n + 1)*f(n), f(n))
rsolve(n*(n + 1)*f(n + 2) - 2*n*(n + 2)*f(n + 1) + (n + 1)*(n + 2)*f(n), f(n))
rsolve((n + 1)*f(n + 2) - (3*n + 2)*f(n + 1) + (2*n - 1)*f(n), f(n))
rsolve(f(n + 1) - n**2*f(n), f(n))
rsolve(f(n + 1)*f(n) - 1, f(n))
rsolve(f(n)**2 - n, f(n))
rsolve(f(n + 1) - f(n) - g(n), f(n))
rsolve(f(n + 1) - f(2*n), f(n))
rsolve(f(n + 1) - f(n/2), f(n))
rsolve(n, f(n))
rsolve(f(n) - n, f(n))
rsolve(f(n + 1) - 2*f(n), f(n), {f(0): 1, f(1): 3})
rsolve(f(n + 1) - 2*f(n), f(n), {g(0): 1})
rsolve(f(n + 1) - 2*f(n), f(n + 1))
rsolve(f(x + 1) - 2*f(x), f(x))
rsolve(f(x + 1) - x*f(x), f(x))
rsolve(f(x + 2) - f(x + 1) - f(x), f(x))
rsolve(f(x + 1) - f(x) - x, f(x), {f(0): 1})
# rsolve_poly
rsolve_poly([-1, 1], n, n)
rsolve_poly([-1, 1], n**2, n)
rsolve_poly([-1, 1], n**5 - 2*n, n)
rsolve_poly([-1, 1], 0, n)
rsolve_poly([-1, 1], x, n)
rsolve_poly([-2, 1], n**2, n)
rsolve_poly([1, 1], n, n)
rsolve_poly([1, -2, 1], n, n)
rsolve_poly([1, -2, 1], 0, n)
rsolve_poly([-n, n - 1], 0, n)
rsolve_poly([-n - 1, n], 1, n)
rsolve_poly([-n - 1, n], n**2, n)
rsolve_poly([-1, n + 1], n**3 + 2*n, n)
rsolve_poly([-n**2, n**2 + 1], n**4, n)
rsolve_poly([-1, 1], 1/n, n)
rsolve_poly([-1, 1], 2**n, n)
rsolve_poly([a, 1], n, n)
rsolve_poly([-1, 1], a*n + b, n)
rsolve_poly([-1, 1], n, n, symbols=True)
rsolve_poly([1, -2, 1], n**2, n, symbols=True)
rsolve_poly([-1, 1], n**12, n)
rsolve_poly([6, -5, 1], n**11 + n, n)
rsolve_poly([-1, 1], x**2, x)
rsolve_poly([2, 1], 1.5*n, n)
# rsolve_ratio
rsolve_ratio([-n, n + 1], 0, n)
rsolve_ratio([-n, n + 2], 0, n)
rsolve_ratio([-1, 1], 1/(n*(n + 1)), n)
rsolve_ratio([-1, 1], 1/(n + 1), n)
rsolve_ratio([-1, 1], -1/(n*(n + 2)), n)
rsolve_ratio([-n, n + 1], 1, n)
rsolve_ratio([-n - 1, n + 3], 0, n)
rsolve_ratio([-n, n + 1], n, n, symbols=True)
rsolve_ratio([-2*n, n + 1], 0, n)
rsolve_ratio([n*(n + 1), -2*n*(n + 2), (n + 1)*(n + 2)], 0, n)
rsolve_ratio([-1, 1], n, n)
rsolve_ratio([-(2*n - 1), 2*n + 3], 0, n)
rsolve_ratio([-n - a, n + a + 1], 0, n)
rsolve_ratio([-1, 1], sin(n), n)
# rsolve_hyper
rsolve_hyper([-2, 1], 0, n)
rsolve_hyper([-2, 1], 1, n)
rsolve_hyper([-2, 1], n*3**n, n)
rsolve_hyper([-2, 1], 2**n, n)
rsolve_hyper([-1, -1, 1], 0, n)
rsolve_hyper([-1, 1], factorial(n)*n, n)
rsolve_hyper([-1, 1], 1 + n, n)
rsolve_hyper([-n - 1, 1], 0, n)
rsolve_hyper([-n - 1, 1], n, n)
rsolve_hyper([-n, n + 1], 0, n)
rsolve_hyper([-1, 1], 3*(n + n**2), n)
rsolve_hyper([6, -5, 1], 0, n)
rsolve_hyper([6, -5, 1], 5**n + n, n)
rsolve_hyper([4, -4, 1], 0, n)
rsolve_hyper([4, -4, 1], 0, n, symbols=True)
rsolve_hyper([1, 1, 1], 0, n)
rsolve_hyper([-a, 1], 0, n)
rsolve_hyper([-a, 1], 1, n)
rsolve_hyper([n**2 + n, -n - 2, 1], 0, n)
rsolve_hyper([-1, 1], binomial(n, 2), n)
rsolve_hyper([-1, 1], sin(n), n)
rsolve_hyper([-2*n - 1, n + 1], 0, n)
rsolve_hyper([-1, 0, 1], 0, n)
rsolve_hyper([-1, 0, 0, 1], 0, n)
rsolve_hyper([-1, 1], 1/(n*(n + 1)), n)
rsolve_hyper([-1, 1], 2**n + 3**n + n, n)
# systems of equations
dsolve([Eq(f(t).diff(t), g(t)), Eq(g(t).diff(t), t)])
dsolve([Eq(f(t).diff(t), f(t)), Eq(g(t).diff(t), 2*g(t))])
dsolve([Eq(f(t).diff(t), f(t)), Eq(g(t).diff(t), 2*g(t))], ics={f(0): 1, g(0): 3})
dsolve([Eq(f(t).diff(t), g(t)), Eq(g(t).diff(t), -f(t))])
dsolve([Eq(f(t).diff(t), g(t)), Eq(g(t).diff(t), f(t))])
dsolve([Eq(f(t).diff(t), g(t)), Eq(g(t).diff(t), -f(t))], ics={f(0): 1, g(0): 0})
dsolve([Eq(f(t).diff(t), 2*f(t) + g(t)), Eq(g(t).diff(t), f(t) + 2*g(t))])
dsolve([Eq(f(t).diff(t), f(t) + 2*g(t)), Eq(g(t).diff(t), 3*f(t) + 2*g(t))])
dsolve([Eq(f(t).diff(t), f(t) + 2*g(t)), Eq(g(t).diff(t), 3*f(t) + 2*g(t))], [f(t), g(t)], ics={f(0): 0, g(0): -4})
dsolve([Eq(f(t).diff(t), f(t) + g(t)), Eq(g(t).diff(t), g(t))])
dsolve([Eq(f(t).diff(t), 3*f(t) - 2*g(t)), Eq(g(t).diff(t), 2*f(t) - 2*g(t))])
dsolve([Eq(f(t).diff(t), g(t) + 1), Eq(g(t).diff(t), f(t))])
dsolve([Eq(f(t).diff(t), f(t) + t), Eq(g(t).diff(t), 2*g(t) + 1)])
dsolve([Eq(f(t).diff(t), 2*f(t) + exp(t)), Eq(g(t).diff(t), f(t))])
dsolve([Eq(f(t).diff(t), t*f(t)), Eq(g(t).diff(t), t*g(t))])
dsolve([Eq(f(t).diff(t), t*g(t)), Eq(g(t).diff(t), t*f(t))])
dsolve([Eq(f(t).diff(t), -p*f(t)), Eq(g(t).diff(t), p*f(t))])
dsolve([Eq(f(t).diff(t), -p*f(t)), Eq(g(t).diff(t), p*f(t))], ics={f(0): q, g(0): 0})
dsolve([Eq(f(t).diff(t), f(t)), Eq(g(t).diff(t), f(t) + g(t)), Eq(h(t).diff(t), g(t) + h(t))])
dsolve([Eq(f(t).diff(t), f(t)), Eq(g(t).diff(t), 2*g(t)), Eq(h(t).diff(t), 3*h(t))])
dsolve([Eq(f(t).diff(t), g(t)), Eq(g(t).diff(t), h(t)), Eq(h(t).diff(t), 0)])
dsolve([Eq(f(t).diff(t), g(t) + h(t)), Eq(g(t).diff(t), f(t) + h(t)), Eq(h(t).diff(t), f(t) + g(t))])
dsolve([Eq(f(t).diff(t, 2), -f(t)), Eq(g(t).diff(t, 2), -4*g(t))])
dsolve([Eq(f(t).diff(t, 2), g(t)), Eq(g(t).diff(t, 2), f(t))])
dsolve([Eq(f(t).diff(t), f(t)*g(t)), Eq(g(t).diff(t), g(t))])
dsolve([Eq(f(t).diff(t), f(t)**2), Eq(g(t).diff(t), g(t))])
dsolve([Eq(f(t).diff(t), 0), Eq(g(t).diff(t), 0)])
dsolve([Eq(f(t).diff(t), 1), Eq(g(t).diff(t), t)])
dsolve([Eq(f(t).diff(t), sin(t)), Eq(g(t).diff(t), f(t))])
# checks of solutions typed by hand
checkodesol(f1 - f0, Eq(f0, exp(x)))
checkodesol(f1 - f0, exp(x))
checkodesol(f1 - f0, Eq(f0, 2*exp(x) + 1))
checkodesol(f1 - f0, [Eq(f0, exp(x)), Eq(f0, x)])
checkodesol(f1 + x/f0, Eq(f0**2 + x**2, C1))
checkodesol(f1 + x/f0, Eq(f0, sqrt(C1 - x**2)))
checkodesol(f2 + f0, Eq(f0, C1*sin(x) + C2*cos(x)))
checkodesol(f2 + f0, Eq(f0, C1*sin(x + C2)))
checkodesol(f2 + f0, sin(2*x))
checkodesol(f2 - f0, Eq(f0, C1*cosh(x) + C2*sinh(x)))
checkodesol(f2 + 4*f0, Eq(f0, sin(x)*cos(x)))
checkodesol(f2 + 2*f1 + f0, Eq(f0, x*exp(-x)))
checkodesol(x*f1 - 2*f0, Eq(f0, C1*x**2))
checkodesol(x**2*f2 + x*f1 - f0, Eq(f0, C1*x + C2/x))
checkodesol(f1 - f0**2, Eq(f0, 1/(C1 - x)))
checkodesol(f1 - f0**2, Eq(1/f0, C1 - x))
checkodesol(f1 - exp(x - f0), Eq(exp(f0), exp(x) + C1))
checkodesol(f1 - exp(x - f0), Eq(f0, log(exp(x) + C1)))
checkodesol(f1 - x*f0, Eq(f0, x))
checkodesol(f1 - x*f0, Eq(f0, C1*exp(x**2/2)), solve_for_func=False)
checkodesol(f1 - x*f0, Eq(f0, C1*exp(x**2/2)), order=1)
checkodesol(f1 - x*f0, Eq(x, y))
checkodesol(f3 - f1, Eq(f0, C1 + C2*exp(x)))
checkodesol(f1 - 1/(2*f0), Eq(f0, sqrt(x)))
checkodesol(f1 - g(x), Eq(f0, Integral(g(x), x)))
checkpdesol(fx + fy, Eq(u0, F(x - y)))
checkpdesol(fx + fy, F(x - y))
checkpdesol(fx + fy, F(x + y))
checkpdesol(fx + fy + u0, Eq(u0, exp(-x)*F(x - y)))
checkpdesol(x*fx + y*fy, Eq(u0, F(y/x)))
checkpdesol(x*fx + y*fy, Eq(u0, x*y))
checkpdesol(y*fx - x*fy, Eq(u0, F(x**2 + y**2)))
checkpdesol(f(x, y).diff(x, 2) - f(x, y).diff(y, 2), Eq(u0, F(x - y) + G(x + y)))
checkpdesol(f(x, y).diff(x) - f(x, y).diff(y, 2), Eq(u0, exp(x)*exp(y)))
checkpdesol(f(x, y).diff(x) - f(x, y).diff(y, 2), Eq(u0, exp(-x)*sin(y)))
checkpdesol(fx + fy, [Eq(u0, F(x - y)), Eq(u0, x)])
classify_ode(f1 - f0)
classify_ode(f1 + g(x), f(x))
classify_ode(f1 - x*f0, f(x), ics={f(0): 1})
classify_ode(f1 - x*f0, f(x), ics={f(1): 1})
classify_ode(f1 - x*f0, g(x))
classify_ode(f1 - x*f0, f(x), prep=False)
homogeneous_order(x**2 + x*y, x, y)
homogeneous_order(x**2 + f0**2, x, f0)
homogeneous_order(x*sin(f0/x), x, f0)
homogeneous_order(log(x) - log(f0), x, f0)
homogeneous_order(sqrt(x**2 + f0*x), x, f0)
homogeneous_order(x + 1, x, f0)
homogeneous_order(f(x, y)*x, f(x, y), x, y)
"""


def lines(text):
    for line in text.strip().split("\n"):
        if line and not line.startswith("#"):
            yield line


def problems():
    """(text, the names of the calls to derive from it)"""
    for line in lines(ODES):
        yield "ode", line
    for line in lines(PDES):
        yield "pde", line
    for line in lines(CALLS):
        yield "call", line


NS = namespace()
_u0 = NS["f"](NS["x"], NS["y"])
NS.update(u0=_u0, fx=_u0.diff(NS["x"]), fy=_u0.diff(NS["y"]))


# ---------------------------------------------------------------------------
# answers

class Slow(BaseException):
    pass


def alarm(*_):
    raise Slow


def text_of(v):
    """The answer as text, containers included; the Rust side writes the same."""
    if v is None or isinstance(v, (bool, int, str)):
        return repr(v) if not isinstance(v, str) else f"'{v}'"
    if isinstance(v, list):
        return "[" + ", ".join(map(text_of, v)) + "]"
    if isinstance(v, tuple):
        return "(" + "".join(text_of(x) + ", " for x in v) + ")"
    if isinstance(v, dict):
        if all(isinstance(k, str) for k in v):  # (dsolve(hint="all") goes through a set)
            v = dict(sorted(v.items()))
        return "{" + ", ".join(f"{text_of(k)}: {text_of(x)}" for k, x in v.items()) + "}"
    if isinstance(v, sp.Basic):
        return enc(v)
    raise TypeError(f"no text for {type(v)}")


def numbered(text):
    """Dummies numbered as they appear, and rsympy's text for a class outside
    `from sympy import *`"""
    text = text.replace("NonElementaryIntegral(", "sympy.integrals.risch.NonElementaryIntegral(")
    seen = {}
    return re.sub(r"dummy_index=(-?\d+)",
                  lambda m: f"dummy_index={seen.setdefault(m[1], len(seen))}", text)


def fresh(v):
    """The value as the Rust side reads it: rebuilt, with no cached facts."""
    if isinstance(v, (list, tuple)):
        return type(v)(map(fresh, v))
    if isinstance(v, dict):
        return {fresh(k): fresh(x) for k, x in v.items()}
    if isinstance(v, (sp.Basic, sp.core.function.UndefinedFunction)):
        return dec(enc(v))
    return v


def resolve(op):
    module, name = op.rsplit(".", 1)
    __import__(module)
    return getattr(sys.modules[module], name)


def ask(op, args, kw):
    """(the vector, the answer, whether there is one)"""
    vec = {"op": op, "args": [value(tuple(args)), value(kw)]}
    fresh_state()
    args, kw = fresh(tuple(args)), fresh(kw)
    signal.signal(signal.SIGVTALRM, alarm)
    signal.setitimer(signal.ITIMER_VIRTUAL, LIMIT)
    start = time.process_time()
    out = None
    try:
        out = resolve(op)(*args, **kw)
        vec["out"] = {"str": numbered(text_of(out))}
    except Slow:
        vec["out"] = {"slow": True}
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    vec["seconds"] = time.process_time() - start
    return vec, out


def vectors_of(problem):
    warnings.simplefilter("ignore")
    kind, line = problem
    if kind == "call":
        out = [ask(*eval(line, NS))[0]]
    else:
        ode = kind == "ode"
        eq, func, more = ([p.strip() for p in line.split("|")] + ["", ""])[:3]
        name = "ode.ode" if ode else "pde"
        args = eval(f"({eq}, {func})" if func else f"({eq},)", NS)
        kw = eval(f"dict({more})", NS)
        out = []
        if not kw:
            out.append(ask(f"sympy.solvers.{name}.classify_{kind}", args, {})[0])
        vec, sol = ask(f"sympy.solvers.{name}.{'dsolve' if ode else 'pdsolve'}", args, kw)
        out.append(vec)
        if isinstance(sol, (sp.Basic, list)) and not any(
                e.has(sp.Order) or e.has(sp.Dummy) for e in (sol if isinstance(sol, list) else [sol])):
            check = "ode.subscheck.checkodesol" if ode else "pde.checkpdesol"
            out.append(ask(f"sympy.solvers.{check}", (args[0], sol), {})[0])
    for vec in out:
        vec["text"] = line
    return out


def everything(path):
    part = Path(f"{path}.part")  # (what a stopped run did is kept)
    done = {json.loads(line)["text"] for line in part.open()} if part.exists() else set()
    with multiprocessing.Pool(int(os.environ.get("JOBS", 3)), maxtasksperchild=20) as pool, \
            part.open("a") as out:
        for vectors in pool.imap(vectors_of, [p for p in problems() if p[1] not in done]):
            for vec in vectors:
                out.write(json.dumps(vec) + "\n")
            out.flush()
    part.rename(path)


def key(vec):
    return vec["op"], json.dumps(vec["args"])


def save(vectors):
    body = {"doc": __doc__.split("\n\n")[0], "sympy": sp.__version__, "vectors": vectors}
    OUT.write_text(json.dumps(body, indent=1, ensure_ascii=False) + "\n")
    print(f"wrote {OUT} ({len(vectors)} vectors)")


def screen():
    # RUNS=directory keeps the answers for each seed (and uses those it has)
    with tempfile.TemporaryDirectory() as tmp:
        runs = []
        for seed in "012":
            path = Path(os.environ.get("RUNS", tmp)) / f"ode_more_{seed}.jsonl"
            if not path.exists():
                subprocess.run([sys.executable, __file__, "--run", str(path)], check=True,
                               env={**os.environ, "PYTHONHASHSEED": seed})
            runs.append([json.loads(line) for line in path.open()])
    found = [{key(v): v for v in run} for run in runs]
    keep, seen = [], set()
    for vec in runs[0]:
        k = key(vec)
        if k in seen:
            continue
        seen.add(k)
        outs = [run[k]["out"] if k in run else None for run in found]
        if any(o == {"slow": True} for o in outs):
            print("slow:    ", vec["op"].rsplit(".")[-1], vec["text"])
        elif outs != [vec["out"]]*3:
            print("unstable:", vec["op"].rsplit(".")[-1], vec["text"])
        else:
            seconds = max(run[k]["seconds"] for run in found)
            keep.append({"op": vec["op"], "params": {"text": vec["text"], "quick": seconds < QUICK},
                         "args": vec["args"], "out": vec["out"]})
            if "TIMES" in os.environ:
                keep[-1]["params"]["seconds"] = round(seconds, 3)
    save(keep)


def again():
    vectors = json.loads(OUT.read_text())["vectors"]
    known = {key(v): v for v in vectors}
    warnings.simplefilter("ignore")
    for vec in known.values():
        if vec["params"]["quick"]:
            args, kw = read(vec["args"][0]), read(vec["args"][1])
            vec["out"] = ask(vec["op"], args, kw)[0]["out"]
    save(vectors)


def read(v):
    """The inverse of exprenc.value"""
    (tag, x), = v.items()
    if tag == "expr":
        return dec(x)
    if tag in ("tuple", "list"):
        return {"tuple": tuple, "list": list}[tag](map(read, x))
    if tag == "dict":
        return {read(k): read(y) for k, y in x}
    return int(x) if tag == "int" else x


if __name__ == "__main__":
    if "--screen" in sys.argv:
        screen()
    elif "--run" in sys.argv:
        everything(sys.argv[2])
    else:
        again()
