"""Differential vectors for `ask` with the handlers of `sympy.assumptions`, and for powers of E under `exp_is_pow`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_assumptions.py

Writes oracle/diff/core_assumptions.json, replayed by
crates/rsympy-core/tests/diff_assumptions.rs. Expressions are Python source
over `LOCALS`, evaluated on both sides. Ops:

- `ask`: `ask(proposition, assumptions)`;
- `exp_is_pow`: `Pow(E, arg)` under `_exp_is_pow(True)`.
"""

import functools
import random
import sys

import sympy as sp
import sympy.assumptions.satask
from sympy.core.parameters import _exp_is_pow

from exprenc import vector, write

# These tables do not change, and vector() clears SymPy's caches each time.
for module, names in [(sys.modules["sympy.assumptions.ask"], ["get_all_known_facts", "get_known_facts_dict"]),
                      (sys.modules["sympy.assumptions.satask"],
                       ["get_all_known_matrix_facts", "get_all_known_number_facts"])]:
    for name in names:
        setattr(module, name, functools.cache(getattr(module, name)))

LOCALS = {"x": {}, "y": {}, "z": {}, "r": {"real": True}, "p": {"positive": True}, "k": {"integer": True}}
NS = {}
exec("from sympy import *", NS)

PREDICATES = """algebraic antihermitian commutative complex composite even
extended_negative extended_nonnegative extended_nonpositive extended_nonzero
extended_positive extended_real finite hermitian imaginary infinite integer
irrational negative negative_infinite nonnegative nonpositive nonzero odd
positive positive_infinite prime rational real transcendental zero""".split()

EXPRS = """x|x+1|x+y|x+y+z|x-y|2*x|-x|x*y|x*y*z|I*x|I*x*y|I*x+y|x/2|x**2|x**y
x**3|2**x|(-1)**x|(-2)**x|I**x|1/x|x**Rational(1,2)|x**(y+z)|E**x|exp(x)
exp(I*x)|exp(pi*I*x)|log(x)|log(x+1)|sin(x)|cos(x)|tan(x)|cot(x)|asin(x)
acos(x)|atan(x)|acot(x)|Abs(x)|re(x)|im(x)|conjugate(x)|sign(x)|factorial(x)
x*(y+1)|(x+y)**2|(x*y)**2|x+I|x+pi|x*pi|sqrt(2)*x|x+oo|r+x|p*x|k+x|k*x
(x+1)**y|x*y+1|I*pi*x|log(x)*I|x*exp(y)|r*x|p**x|x**k|x**p""".replace("\n", "|").split("|")

CONSTANTS = """Integer(0)|Integer(1)|Integer(2)|Integer(-3)|Integer(9)|Rational(1,2)
Rational(-7,3)|Float('1.5')|pi|E|I|2*I|1+I|oo|-oo|zoo|nan|sqrt(2)|sqrt(-3)
GoldenRatio|EulerGamma|TribonacciConstant|pi*I|2**pi|I**I|sqrt(2)+I|pi+E
sqrt(2)*sqrt(3)|(-1)**Rational(1,3)|exp(2)|exp(I*pi/3)|log(2)|log(-1)|sin(1)
cos(I)|r|p|k|r*I|k/2|p+1|-p|2*k|2*k+1|r**2|k**2""".replace("\n", "|").split("|")

RELATIONS = ["Q.eq(x,y)", "Q.ne(x,y)", "Q.gt(x,y)", "Q.ge(x,y)", "Q.lt(x,y)", "Q.le(x,y)",
             "Q.gt(x,0)", "Q.lt(x,0)", "Q.eq(x,0)", "Q.ge(p,0)", "Q.gt(p,0)", "Q.gt(2,1)",
             "Q.eq(1,2)", "Q.ne(1,2)", "Q.lt(r,r+1)", "Eq(x,y)", "Ne(x,0)", "x>0", "p>-1", "x<=y",
             "Q.eq(x,x)", "Q.le(x,x)", "Q.gt(x,x)"]

COMPOUND = ["Q.positive(x)|Q.negative(x)", "Q.positive(x)&Q.real(y)", "~Q.zero(x)", "~Q.positive(x)",
            "Q.even(x)>>Q.integer(x)", "Equivalent(Q.zero(x),Q.positive(y))", "Q.real(x)^Q.zero(x)",
            "true", "false", "Q.is_true(Q.positive(x))", "Q.is_true(true)", "Q.is_true(x>1)",
            "Q.is_true(~Q.zero(x))", "Q.is_true(Q.even(x)|Q.odd(x))"]

FACTS = ["positive", "negative", "zero", "nonzero", "real", "integer", "even", "odd", "imaginary", "rational",
         "irrational", "prime", "complex", "infinite", "finite", "extended_real", "nonnegative", "algebraic",
         "hermitian", "antihermitian", "positive_infinite", "composite", "transcendental", "extended_positive"]

BAD = [("x", "true"), ("Q.real", "true"), ("Q.real(x)", "x"), ("Q.real(x)", "Q.real"), ("x+1", "Q.real(x)"),
       ("Integer(2)", "true"), ("Q.integer(x)", "Q.even(x)&Q.odd(x)"), ("Q.integer(y)", "Q.even(x)&Q.odd(x)"),
       ("Q.real(x)", "Q.zero(x)&Q.positive(x)"), ("Q.positive(x*y)", "false"), ("Q.positive(x)", "false"),
       ("Q.zero(x)", "~Q.even(x)"), ("Q.even(x)", "~Q.zero(x)"), ("Q.zero(x)", "~Q.zero(x)")]

EXPONENTS = """Integer(0)|Integer(1)|Integer(2)|oo|-oo|zoo|I*oo|-I*oo|I*pi|2*I*pi|3*I*pi|I*pi/2|3*I*pi/2
5*I*pi/2|-I*pi/2|7*I*pi/3|-7*I*pi/3|I*pi/3|k*I*pi|2*k*I*pi|(2*k+1)*I*pi|log(x)|2*log(x)|x*log(y)|p*log(x)
I*log(x)|pi*log(x)|r*log(p)|log(x)*log(y)|2*log(x)*log(y)|x|2*x|x+1|x+log(y)|Integer(3)|log(x)+log(y)|x+log(y)+1
I*pi+x|I*pi/2+x+log(y)|x+2*log(y)+I*pi|oo*x|x*y|Rational(1,2)|Float('1.5')|sqrt(2)*log(3)|I|2*I+log(2)
log(0+x)/2|pi|-log(x)|I*pi*x|I*x""".replace("\n", "|").split("|")


def ev(text):
    return eval(text, dict(NS), {n: sp.Symbol(n, **a) for n, a in LOCALS.items()})


def assumptions(rng):
    names = rng.choice([["x"], ["x", "y"], ["x", "y"], ["x", "y", "z"]])
    out = []
    for n in names:
        t = f"Q.{rng.choice(FACTS)}({n})"
        out.append(rng.choice([t] * 5 + ["~" + t, f"({t}|Q.{rng.choice(FACTS)}({n}))"]))
    if rng.random() < 0.1:
        out.append("Q.positive(x+y)")
    return " & ".join(out)


def power(text):
    arg = ev(text)
    with _exp_is_pow(True):
        return sp.Pow(sp.E, arg)


def main():
    rng = random.Random(11)
    vectors = []

    def ask(prop, assumed):
        vectors.append(vector("ask", [prop, assumed], lambda p, a: sp.ask(ev(p), ev(a))))

    for e in CONSTANTS:
        for p in rng.sample(PREDICATES, 14):
            ask(f"Q.{p}({e})", "true")
    for e in EXPRS:
        for _ in range(9):
            ask(f"Q.{rng.choice(PREDICATES)}({e})", assumptions(rng))
    for t in RELATIONS + COMPOUND:
        ask(t, "true")
        for _ in range(2):
            ask(t, assumptions(rng))
    for p, a in BAD:
        ask(p, a)
    for e in EXPONENTS:
        vectors.append(vector("exp_is_pow", [e], power))
    write("assumptions", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
