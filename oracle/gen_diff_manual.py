"""Differential vectors for `sympy.integrals.manualintegrate`: the rule trees
of `integral_steps` (as text, see `oracle/suite/codec.py`), what they evaluate
to, `find_substitutions` and `manual_diff`.

Writes `oracle/diff/core_manual.json`.
"""

import pathlib
import sys

import sympy as sp

import exprenc
from exprenc import vector, write

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402
from sympy.integrals import manualintegrate as M  # noqa: E402

NS = dict(exprenc._NS)
NS.update({n: sp.Symbol(n) for n in "a b c d k x y z u n m t".split()})
NS.update(p=sp.Symbol("p", positive=True), q=sp.Symbol("q", positive=True),
          r=sp.Symbol("r", real=True), w=sp.Symbol("w", real=True),
          v=sp.Symbol("v", negative=True), i=sp.Symbol("i", integer=True),
          nz=sp.Symbol("nz", nonzero=True), f=sp.Function("f"))

# Grouped by the rule they are meant for.
INTEGRANDS = """
y; 0; 3; x; exp(y); Float('1.5'); oo; sin(y)*pi; f(y); Derivative(f(y), y)
x**2; x**n; x**-1; x**-2; x**pi; x**p; 2**x; y**x; p**x; pi**x; 1/x**n; sqrt(x); x**(n - 1); x**(y + 1); (1/2)**x
3*x; x/y; a*x**2 + b*x + c; x + y; x**3 - 2*x + 1; 5*x**4/3 - x**-3; x*(x + 1); x**2*(x + y)**2
exp(x); exp(2*x); exp(a*x); exp(a*x + b); exp(x)**2; 2*exp(-x); exp(p*x); x*exp(x); x**2*exp(x); x**3*exp(-x); exp(sqrt(x))
exp(x)*exp(y); exp(-x)*sin(x); exp(2*x)*cos(3*x); exp(a*x)*sin(b*x); exp(x)*cos(x); x*exp(x)*sin(x); exp(x)*sinh(x); exp(3*x + 1)
sin(x); cos(x); tan(x); cot(x); sec(x); csc(x); sin(2*x); cos(a*x); tan(3*x); sec(2*x + 1); csc(x/2); cot(p*x); sin(a*x + b)
sec(x)**2; csc(x)**2; sec(x)*tan(x); csc(x)*cot(x); sec(2*x)**2; csc(3*x)**2; sec(2*x)*tan(2*x); 3*sec(x)*tan(x)
sinh(x); cosh(x); tanh(x); coth(x); sech(x); csch(x); sinh(2*x); tanh(3*x); x*sinh(x); cosh(x)**2; sinh(x)*cosh(x); sech(x)**2
asin(x); acos(x); atan(x); acot(x); asec(x); acsc(x); asin(2*x); atan(x/3); x*atan(x); x*asin(x); atan(a*x); acos(p*x); x**2*atan(x)
log(x); log(2*x); log(x)**2; x*log(x); log(x)/x; 1/(x*log(x)); log(x + 1); log(a*x + b); x**2*log(x); log(x)/x**2; log(log(x))/x; x**n*log(x); log(x)**3/x; log(x**2 + 1)
sin(log(x)); cos(log(x))/x; sqrt(log(x))/x
sin(x)**2; cos(x)**2; sin(x)**3; cos(x)**3; sin(x)**4; sin(x)**2*cos(x)**2; sin(x)**3*cos(x)**2; sin(x)**2*cos(x)**3; sin(x)*cos(x); sin(x)*cos(x)**3; sin(x)**5; sin(2*x)*cos(3*x); sin(3*x)*cos(x)
tan(x)**2; tan(x)**3; tan(x)**2*sec(x)**2; tan(x)**2*sec(x)**4; tan(x)*sec(x)**3; tan(x)**3*sec(x)**3; sec(x)**3; sec(x)**4; tan(x)*sec(x)**2
cot(x)**2; cot(x)**3; cot(x)**2*csc(x)**2; cot(x)**2*csc(x)**4; cot(x)*csc(x)**3; cot(x)**3*csc(x); csc(x)**4; csc(x)**3; cot(x)/csc(x)
1/cos(x); 1/sin(x); 1/tan(x); 1/cos(x)**2; 1/sin(x)**2; tan(x)/cos(x); cos(x)/tan(x); cos(x)/sin(x)**2; sin(x)/cos(x)**3
sin(2*x)/sin(x); sin(2*x)*sin(x); sin(2*x)*cos(x); sin(x + y)*cos(x); cos(2*x)*sec(x); sin(x)*cos(2*x); x*sin(x); x*cos(2*x); x**2*sin(x); x*sin(x)**2; x*sec(x)**2; x*tan(x)**2; x*sin(x)*cos(x)
1/(1 + sin(x)); 1/(1 + cos(x)); sin(x)/(1 + cos(x)); cos(x)/(1 + sin(x)**2); 1/(sin(x)*cos(x)); cos(x)*sqrt(sin(x)); sin(x)/sqrt(cos(x)); (sin(x) + cos(x))**2
1/(x**2 + 1); 1/(x**2 + 4); 1/(4*x**2 + 9); 1/(x**2 - 1); 1/(x**2 - 4); 1/(1 - x**2); 3/(2*x**2 + 5); 1/(a*x**2 + b); 1/(a*x**2 + 1); 1/(x**2 + a); 1/(p*x**2 + q); 1/(x**2 + p); 1/(x**2 - p); 1/(r*x**2 + 1); 1/(r + x**2); 1/(r + w*x**2); 1/(v*x**2 + p); y/(x**2 + 1); 1/(y*(x**2 + 1))
1/(x**2 + x + 1); 1/(x**2 + 2*x + 1); 1/(x**2 + 2*x); 1/(2*x**2 + 3*x + 5); 1/(x**2 + b*x + c); 1/(a*x**2 + b*x + c); (x + 1)/(x**2 + x + 1); (2*x + 1)/(x**2 + x + 1); (3*x - 2)/(x**2 + 4); (a*x + b)/(x**2 + 1); x/(x**2 + 1); x/(x**2 + p); (x + 2)/(p*x**2 + q); x/(x**2 - 1); (x + 1)/(2*x**2 + 3)
1/(x + 1); 1/(2*x + 3); 1/(a*x + b); 1/(x + 1)**2; 1/(a*x + b)**2; x/(x + 1); x**2/(x + 1); 1/(x*(x + 1)); 1/(x**3 + x); x**3/(x**2 + 1); (x**2 + 1)/x; (x + 1)**5; (a*x + b)**3; (a*x + b)**n; (2*x + 1)**n; 1/(x**4 - 1); (x**2 + 2*x + 1)/(x + 1); x**5/(x**2 - 1)
(x**2 + 1)**2; x*(x**2 + 1)**5; x**2*(x**3 + 1)**4; x*(x**2 + 1)**n; x**3*(x**4 + 2)**7; x/(x**2 + 1)**2; x**2/(x**3 - 1); x**n/x; x**5*(x**3 + 1)**2
sqrt(x + 1); sqrt(2*x + 3); sqrt(a*x + b); 1/sqrt(x + 1); 1/sqrt(a*x + b); x*sqrt(x + 1); x/sqrt(x + 1); x**2*sqrt(2*x - 1); 1/(x*sqrt(x + 1)); sqrt(x)*sqrt(2*x); sqrt(x) + x**(1/3); 1/(sqrt(x) + x**(Rational(1, 3))); 1/(1 + sqrt(x)); sqrt(x)/(x + 1); x*(x + 1)**Rational(1, 3); sqrt(x + sqrt(x)); sqrt(x)*sqrt(x + 1); sqrt(x)*sqrt(-x); (x + 1)**Rational(2, 3)*(2*x + 2)**Rational(1, 2); sqrt(p*x)*x; 1/(x + sqrt(x)); sqrt(a*x + b)/x
1/sqrt(1 - x**2); 1/sqrt(x**2 + 1); 1/sqrt(x**2 - 1); 1/sqrt(4 - 9*x**2); 1/sqrt(9 + 4*x**2); 2/sqrt(x**2 - 4); 1/sqrt(p - x**2); 1/sqrt(p + x**2); 1/sqrt(p - q*x**2); 1/sqrt(r - x**2); 1/sqrt(r + x**2); 1/sqrt(1 + r*x**2); 1/sqrt(r + w*x**2); 1/sqrt(a + x**2); 1/sqrt(a + b*x**2); 1/sqrt(1 + a*x**2)
1/sqrt(x**2 + 2*x + 5); 1/sqrt(3 - 2*x - x**2); 1/sqrt(x**2 + 2*x + 1); 1/sqrt(x**2 + x); 1/sqrt(x**2 + b*x + c); 1/sqrt(a*x**2 + b*x + c); 1/sqrt(c*x**2); 1/sqrt(4*x**2 + 4*x + 1); 1/sqrt(p*x**2 + x + 1)
sqrt(1 - x**2); sqrt(x**2 + 1); sqrt(x**2 - 1); sqrt(4 - x**2); sqrt(a + b*x**2); sqrt(a + b*x + c*x**2); sqrt(x**2 + x + 1); sqrt(r + x**2); sqrt(a*x**2 + 1); sqrt(p*x**2 + b*x)
x*sqrt(x**2 + 1); x*sqrt(x**2 + x + 1); x**2*sqrt(1 - x**2); (x + 1)*sqrt(x**2 + 1); x/sqrt(x**2 + x + 1); (2*x + 3)/sqrt(x**2 + 1); x**2/sqrt(x**2 + 1); x**3/sqrt(x**2 + x + 1); x/sqrt(1 - x**2); (x**2 + 1)/sqrt(a + b*x + c*x**2); x/sqrt(a + b*x + c*x**2); (x**2 + 1)**Rational(3, 2); (1 - x**2)**Rational(3, 2); 1/(x**2 + 1)**Rational(3, 2); (x**2 + 1)**Rational(-5, 2); y*x/sqrt(x**2 + 1); x*(a*x**2 + b)**Rational(3, 2); x**2*sqrt(a + c*x**2); x*sqrt(x**2 + 2*x + 1)
1/(x**2*sqrt(x**2 + 1)); 1/(x*sqrt(x**2 - 1)); sqrt(1 - x**2)/x**2; 1/(x**2 + 4)**2; 1/(x**2*sqrt(4 - x**2)); x**2/(1 - x**2)**Rational(3, 2); 1/(1 - x**2)**Rational(3, 2); sqrt(x**2 - 9)/x; 1/(p + x**2)**Rational(3, 2); x**3*sqrt(1 - x**2)
(x**2)**n; (x**3)**Rational(1, 2); (a*x)**n; sqrt(x**2); ((a*x + b)**2)**n; (2*(x + 1)**3)**n; ((x**2)**a)**b; x*sqrt(x**2); (x + 1)*sqrt((x + 1)**2); (a*(b*x + c)**d)**k; (x**a)**b*x; x**a*x**b*(x**c)**d
Heaviside(x); Heaviside(x - 1); Heaviside(2*x + 3)*x; Heaviside(x)*sin(x); Heaviside(a*x + b); Heaviside(y); Heaviside(1 - x)*exp(x); Heaviside(x - y)*x**2; Heaviside(x)*f(x)
DiracDelta(x); DiracDelta(x - 1); DiracDelta(2*x + 3); DiracDelta(a*x + b); DiracDelta(x, 1); DiracDelta(3*x - 1, 2); DiracDelta(p*x); DiracDelta(x**2 - 1); DiracDelta(a*x + b, 3); DiracDelta(x)*x; DiracDelta(y - x)
Derivative(f(x), x); Derivative(f(x), x, x); Derivative(f(x), y); Derivative(f(x, y), x, y); Derivative(f(x, y), y); Derivative(f(x), (x, 3)); f(x); x*f(x); f(x) + x; 2*Derivative(f(x), x); x*Derivative(f(x), x); f(x)*Derivative(f(x), x); Derivative(f(x), x)*exp(f(x)); Derivative(f(x), x, x)*x; Derivative(f(x), x)*cos(f(x)); f(x)*x + x**2
chebyshevt(n, x); chebyshevu(n, x); chebyshevt(n, y); chebyshevt(3, x); chebyshevt(2, 2*x); chebyshevt(x, x); chebyshevu(n, 2*x + 1); x*chebyshevt(n, x**2); x*chebyshevu(n, x); chebyshevt(i, x)
exp(x)/(1 + exp(x)); exp(x)/(1 + exp(2*x)); 1/(1 + exp(x)); exp(x)*cos(exp(x)); exp(2*x)/(1 + exp(x)); 1/(exp(x) + exp(-x)); x*exp(x**2); x**3*exp(x**2); exp(1/x)/x**2; exp(sqrt(x))/sqrt(x); exp(sin(x))*cos(x); 2**x*x; 2**x*exp(x); a**x*x; exp(3*x)*exp(x**2 + 1); exp(6*x)/(1 + exp(4*x)); exp(x)*sqrt(1 + exp(x))
x*sin(x**2); x*cos(a*x**2); x**2*cos(x**3 + 1); sin(1/x)/x**2; sin(sqrt(x))/sqrt(x); sin(sqrt(x)); atan(x)/(1 + x**2); asin(x)/sqrt(1 - x**2); tan(x)*log(cos(x)); sec(x)**2*exp(tan(x)); 1/(x*(1 + log(x)**2)); cos(x)/sin(x); atan(sqrt(x)); atan(1/x); log(x)/sqrt(x); (x + sin(x))**2; (x + 1)*exp(x); (x + 1)*log(x); (x**2 + 1)*cos(x); x*atan(x)**2
Abs(x); sign(x); floor(x); Piecewise((x, x > 0), (0, True)); gamma(x); x**x; x**x*(log(x) + 1); sin(x)*log(x); sin(f(x)); re(x); Max(x, 1); factorial(x); sinc(x)
I*x; I/(x**2 + 1); exp(I*x); 1/(x**2 + I); sqrt(I*x + 1); x**I; 1/sqrt(I - x**2); Float('0.5')*x**2; 1/(Float('2.0')*x**2 + 1); x**Float('0.5'); x**Float('2.0'); exp(Float('0.5')*x)
exp(x)/x; exp(a*x + b)/x; cos(2*x + 1)/x; cosh(x)/x; sin(3*x)/x; sinh(a*x + b)/x; 1/log(x); 1/log(2*x + 3); exp(-x**2); exp(x**2 + x); exp(a*x**2 + b*x + c); exp(p*x**2); exp(r*x**2 + 1); exp(I*x**2)
sin(x**2); sin(a*x**2 + b*x + c); cos(x**2 + x); cos(p*x**2); x**n*exp(x); sqrt(x)*exp(-x); x**y*exp(a*x); x**-3*exp(2*x); x**pi*exp(-p*x); x**i*exp(x); exp(x)/sqrt(x)
polylog(2, x)/x; polylog(n, a*x)/x; 1/sqrt(1 - 2*sin(x)**2); 1/sqrt(a - b*sin(x)**2); sqrt(2 - 3*sin(x)**2); sqrt(a - a*sin(x)**2); sqrt(p + q*sin(x)**2)
jacobi(n, a, b, x); gegenbauer(n, a, x); legendre(n, x); hermite(n, x); laguerre(n, x); assoc_laguerre(n, a, x); jacobi(n, a, b, 2*x); gegenbauer(n, a, x + 1); assoc_laguerre(n, a, x**2)*x; hermite(n, 3*x); x*legendre(n, x); legendre(3, x)*x; laguerre(x, y); erf(x); Ei(2*x); Si(x)*x; li(x)
"""

SUBSTITUTIONS = """
x*exp(x**2); (cot(x)**2 + 1)**2*csc(x)**2*cot(x)**2; sin(x)*cos(x); x**5*(x**3 + 1)**2; (x**2 + 1)**4*x; (x**6 + 1)*x**5; 1/(x*log(x)); exp(x)/(1 + exp(2*x)); exp(4*x) + exp(6*x); exp(-2*x)*x; x/(x**4 + 1); x*sqrt(x**2 + 1); (x**3 + x)**6*(3*x**2 + 1); f(x); Heaviside(x**2)*x; tan(x)**3; x**7*sqrt(x**4 + a); x*y*cos(x**2*y); (x**2 + 1)/(x**3 + 3*x); log(x)**2/x + 1; x**x*(log(x) + 1)
"""

DIFFS = """
tan(x); cot(x); sec(x); csc(x); tan(x**2); cot(2*x) + sec(x); 3*csc(x**2); y*tan(x); sin(x); x**2; tan(x) + cot(x) + x; f(x); -2*(tan(x) + 1); sec(x)*tan(x); y
"""


def exprs(text):
    return [(t.strip(), sp.sympify(eval(sp.parsing.sympy_parser.stringify_expr(  # noqa: S307
        t, {}, NS, ()), dict(NS)))) for line in text.strip().splitlines()
        for t in line.split(";")]


def fresh():
    codec.reset_counts()
    M._parts_u_cache.clear()
    M._integral_cache.clear()


LAST = {}  # the rule of the last integrand, to evaluate it


def steps(f, x):
    fresh()
    LAST.clear()
    LAST[f] = rule = M.integral_steps(f, x)
    return codec.number_dummies("", codec.Codec().text(rule))[1]


def integrate(f, x):
    if f not in LAST:
        fresh()
        return M.manualintegrate(f, x)
    integral_steps = M.integral_steps
    M.integral_steps = lambda f, x: LAST[f]
    try:
        return M.manualintegrate(f, x)
    finally:
        M.integral_steps = integral_steps


def substitutions(f, x, u):
    fresh()
    return M.find_substitutions(f, x, u)


def main():
    x = NS["x"]
    vectors = []
    for _, e in exprs(INTEGRANDS):
        vectors.append(vector("steps", [e, x], steps))
        vectors.append(vector("manualintegrate", [e, x], integrate))
    for _, e in exprs(SUBSTITUTIONS):
        vectors.append(vector("find_substitutions", [e, x, NS["u"]], substitutions))
    for _, e in exprs(DIFFS):
        vectors.append(vector("manual_diff", [e, x], M.manual_diff))
    write("manual", vectors, "sympy.integrals.manualintegrate")


if __name__ == "__main__":
    main()
