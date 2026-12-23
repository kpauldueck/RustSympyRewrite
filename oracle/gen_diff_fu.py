"""Differential vectors for rsympy-core's `sympy.simplify.fu`,
`sympy.simplify.epathtools`, `sympy.core.traversal.use` and
`sympy.core.numbers.comp`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_fu.py

Writes oracle/diff/core_fu.json, replayed by
crates/rsympy-core/tests/diff_fu.rs. Every rule runs over expressions made
for it and over a shared pool of random sums, products and powers of
trigonometric functions. Left out: calls whose answer needs `factor` (they
would only wait for sympy.polys), and calls whose answer hangs on the order
of a set.
"""

import importlib
import random

from sympy import (Add, I, Mul, Pow, Rational, S, Symbol, Tuple, cos, cosh,
                   cot, coth, csc, csch, exp, pi, sec, sech, sin, sinc, sinh,
                   sqrt, symbols, tan, tanh)
from sympy.core.numbers import comp
from sympy.core.traversal import use
from sympy.simplify.epathtools import EPath

from exprenc import vector, write

# (`sympy.simplify.fu` as an attribute is the function)
fu = importlib.import_module("sympy.simplify.fu")

a, b, x, y, z = symbols("a b x y z")
p = Symbol("p", positive=True)
r = Symbol("r", real=True)
i = Symbol("i", integer=True)
even = Symbol("e", even=True, positive=True)
odd = Symbol("o", odd=True, positive=True)
A, B = symbols("A B", commutative=False)
half, third = Rational(1, 2), Rational(1, 3)

ANGLES = [x, y, 2*x, 3*x, x/2, x + y, x - y, x*y, S(1), S(2), S(3), pi/7,
          2*pi/7, 3*pi/7, pi/18, x + pi/6, p, r, a + b + x, 4*x/3]
FUNCS = [sin, cos, tan, cot, sec, csc]
rng = random.Random(11)


def raw(f, arg):
    return f(arg, evaluate=False)


def atom(funcs):
    return rng.choice(funcs)(rng.choice(ANGLES))


def term(funcs, size):
    """A coefficient times a few powers of functions."""
    coeff = rng.choice([1, 1, 1, -1, 2, -2, 3, half, sqrt(2), sqrt(3),
                        -sqrt(3), sqrt(6), x, a])
    powers = [atom(funcs)**rng.choice([1, 1, 1, 2, 2, 3, 4, -1, -2, i, a])
              for _ in range(rng.randint(1, size))]
    return Mul(coeff, *powers)


def pool(funcs, count):
    out = []
    for _ in range(count):
        e = Add(*[term(funcs, 3) for _ in range(rng.randint(1, 3))])
        out.append(rng.choice([e, e, e*term(funcs, 2), e**2, 1/e, exp(e)]))
    return out


SINCOS = pool([sin, cos], 70)
ALL = pool(FUNCS, 50)
TANS = pool([tan, cot], 30)

SPECIAL = {
    "TR2i": [
        sin(x)/cos(x), cos(x)/sin(x), sin(x)**2/cos(x)**2, sin(x)**a/cos(x)**a,
        sin(p)**i/cos(p)**i, sin(x)*sin(y)/cos(x)/cos(y), x*sin(x)/(2*cos(x)),
        (sin(x) + 1)*sin(x)/cos(x), sin(x)**2/cos(x), sin(x)*A/cos(x),
        (2*sin(x) + 2*sin(y))*sin(x)/cos(x), sin(x)**i*cos(x)**(-i),
        sin(x)*cos(y)/(cos(x)*sin(y)), sin(x)**2*cos(y)/(cos(x)**2*(x + 1)),
    ],
    "TR3": [
        raw(cos, 9*pi/22), sin(3*pi/7), cos(3*pi/7), tan(3*pi/7), cot(3*pi/7),
        sec(3*pi/7), csc(3*pi/7), cos(y - x*(y - x)), sin(-x - y),
        raw(sin, -x), raw(sin, pi/2 + x), raw(tan, Mul(2, pi, evaluate=False)),
        sinc(x - y), raw(sin, Mul(2, 3, x, evaluate=False)),
    ],
    "TR4": [raw(f, q) for f in FUNCS
            for q in (S(0), pi/6, pi/4, pi/3, pi/2, pi, 2*pi/3, pi/5)],
    "TR7": [cos(x)**2, cos(x)**2 + 1, cos(x)**3, x*cos(2*x)**2*sin(x)],
    "TR9": [
        cos(x) + cos(y), cos(x) - cos(y), -cos(x) + cos(y), -cos(x) - cos(y),
        sin(x) + sin(y), sin(x) - sin(y), -sin(x) + sin(y), -sin(x) - sin(y),
        cos(1) + 2*sin(1) + 2*sin(2), cos(4) + cos(2) + 2*cos(1)*cos(3),
        cos(3) + cos(4) + cos(5) + cos(6), cos(3) + cos(3)*cos(2),
        2*x*sin(x) - 2*x*sin(3*x), (cos(4) + cos(2))/cos(3)/2 + cos(3),
        A*cos(x) + A*cos(y), cos(x) + cos(y) + x, sin(1) - sin(2) + sin(3),
    ],
    "TR10i": [
        s1*c1 + s2*c2
        for s1, s2 in ((1, 1), (1, -1), (-1, 1), (-1, -1))
        for c1, c2 in ((cos(x)*cos(y), sin(x)*sin(y)),
                       (cos(x)*sin(y), sin(x)*cos(y)),
                       (cos(x), sin(x)), (cos(x), sqrt(3)*sin(x)),
                       (sqrt(3)*cos(x), sin(x)))
    ] + [
        sqrt(2)*cos(x)*x + sqrt(6)*sin(x)*x,
        cos(x)/sqrt(6) + sin(x)/sqrt(2) + cos(x)/sqrt(6)/3 + sin(x)/sqrt(2)/3,
        cos(x)/sqrt(6) + sin(x)/sqrt(2) + cos(y)/sqrt(6)/3 + sin(y)/sqrt(2)/3,
        cos(x) + sqrt(3)*sin(x) + 2*sqrt(3)*cos(x + pi/6),
        cos(x) + sqrt(3)*sin(x) + 2*sqrt(3)*cos(x + pi/6) + 4*sin(x),
        cos(2)*sin(3) + sin(2)*cos(4), cos(1)*sin(3) + sin(1)*cos(3) + cos(3),
        sqrt(2)*cos(x)*A + sqrt(6)*sin(x)*A, sqrt(5)*cos(x) + sqrt(15)*sin(x),
    ],
    "TR11": [sin(2*x), cos(2*x), sin(4*x), cos(4*x), sin(4*x/3), cos(2),
             sin(6*x*y/5), cos(2*x + 2*y), sin(2*x + 1), cos(8*pi/7)],
    "TR12": [tan(x + y), tan(x + y + z), tan(x*y), tan(x + 1),
             1/tan(x - y)**2, tan(tan(x + y) + z)],
    "TR13": [tan(3)*tan(2), cot(3)*cot(2), tan(1)*tan(2)*tan(3),
             tan(1)*tan(2)*cot(3), tan(x)*cot(y), x*tan(x)*tan(y)*cot(x)*cot(y),
             tan(x)*tan(y)**2, tan(1)*tan(2)*tan(3)*tan(4) + cot(x)],
    "TRmorrie": [
        Mul(*[cos(k) for k in range(10)]), cos(x)*cos(2*x), cos(x)**2*cos(2*x),
        cos(x)**3*cos(2*x)**2*cos(4*x), cos(x)/cos(x/2), 1/(cos(x)*cos(2*x)),
        cos(pi/7)*cos(2*pi/7)*cos(4*pi/7), cos(x)*cos(2*x)*cos(y)*cos(2*y),
        cos(x/2)*sin(x/2)*cos(x)**3, cos(x)*cos(3*x)*x, cos(x)**a*cos(2*x),
        cos(x)*cos(2*x)*cos(8*x)*cos(16*x), cos(x)*cos(2*x)*A,
    ],
    "TR14": [
        (cos(x) - 1)*(cos(x) + 1), (sin(x) - 1)*(sin(x) + 1),
        1/((cos(x) - 1)*(cos(x) + 1)), (cos(x) - 1)**2*(cos(x) + 1)**3,
        (cos(x) - 1)**3*(cos(x) + 1)**2, (cos(x) - 1)**y*(cos(x) + 1)**y,
        (cos(x) - 1)**i*(cos(x) + 1)**i, (tan(x) - 2)**2*(cos(x) + 1),
        (sin(x) - 1)**i*(sin(x) + 1)**i, (cos(x) - 1)**(i + 1)*(cos(x) + 1)**i,
        (cos(x) + 1)*(cos(x) - 1)*(cos(y) - 1)*18*(cos(y) + 1)*(x - 1),
        (1 - cos(x))*(1 + cos(x)), (2*cos(x) - 2)*(3*cos(x) + 3)*x**a,
        (x*sin(x) - x)*(sin(x) + 1), (sin(x) + 1)*(sin(x) - 1)/(cos(x) + 1),
        (p*cos(x) - p)**2*(cos(x) + 1)**2*(sin(x) + 1), 2*(cos(x) + 1)/x,
    ],
    "TR111": [1/tan(x)**2, 1/sin(x), cos(x)**-3, tan(x)**2, sin(p)**-a,
              tan(x)**-even, 1 - 1/tan(x)**2, 1/cot(x)],
    "TRpower": [f(q)**k for f in (sin, cos) for q in (x, 2*x) for k in
                range(-2, 8)] + [cos(x)**3*sin(x/2)**4, sin(x)**i, cos(x)**half],
    "sincos_to_sum": [16*sin(x)**3*cos(2*x)**2, x, tan(x), sin(x)*cos(x),
                      sin(x)**2*cos(y)],
    "_TR11": [
        sin(x/3)/cos(x/6), cos(x/6)/sin(x/3), sin(2*x)*cos(x/8)/sin(x/4),
        sin(x)/sin(x/2), sin(x/3)*sin(2*x)*sin(x/4)/(cos(x/6)*cos(x/8)),
        sin(x)*cos(y), sin(x)**2/cos(x/2)**2, sin(x)**a/cos(x/2), x,
    ],
    "TR12i": [
        (tan(a) + tan(b))/(-tan(a)*tan(b) + 1), tan(x)/sin(x),
        (tan(a) + tan(b))/(tan(a)*tan(b) - 1),
        (-tan(a) - tan(b))/(tan(a)*tan(b) - 1),
        (tan(a) + tan(b))**2/(tan(a)*tan(b) - 1),
        (tan(a) + tan(b))/(tan(a)*tan(b) - 1)**2, x + y,
    ],
}

# (rule, expressions of the pools)
RULES = [
    ("TR1", ALL), ("TR2", ALL), ("TR2i", SINCOS + ALL[:20]),
    ("TR3", SINCOS[:30] + ALL[:20]), ("TR4", ALL[:10]),
    ("TR7", SINCOS[:30]), ("TR8", SINCOS), ("TR9", SINCOS),
    ("TR10", SINCOS[:40]), ("TR10i", SINCOS), ("TR11", SINCOS[:40]),
    ("TR12", TANS), ("TR12i", TANS), ("TR13", TANS),
    ("TRmorrie", SINCOS), ("TR14", SINCOS[:20]), ("TR111", ALL[:30]),
    ("TRpower", SINCOS[:40]), ("L", ALL[:15]), ("_TR11", SINCOS[:30]),
    ("sincos_to_sum", SINCOS[:20]),
]
# the rules with `max` and `pow`, and the function they look for
POWERS = {"TR5": sin, "TR6": cos, "TR15": sin, "TR16": cos, "TR22": tan}
EXPONENTS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, -1, -2, -3, -4, -5, -8, half,
             Rational(5, 2), Rational(9, 4), S(2.0), S(3.0), i, even, odd, 2*even,
             r, a, I, 2*I + 1]
PATHS = ["/*", "/*/*", "/[0]", "/[-1]/[0]", "/[5]", "/[:2]", "/[::-1]/*",
         "/[1:5:2]", "/[-2:]", "/*/Symbol", "/*/*/Symbol", "/Pow|Mul/[1]",
         "/*/Integer|Symbol", "/args?", "/*/is_Add?|Pow", "/Function", "/sin",
         "/ * ", "/Expr[1:]", "/object/Rational"]
BAD_PATHS = ["", "x", "/", "//", "/[", "/[0]%", "/|x", "/x|", "/*x", "/[x]",
             "/[]", "/[1:2:3:4]", "/[::0]", "/x*[0]", "/x[0]*"]


def needs_factor(call):
    """Whether `call` gets to `factor`."""
    class Reached(BaseException):
        pass

    def stop(*args, **kwargs):
        raise Reached

    original, fu.factor = fu.factor, stop
    try:
        call()
    except Reached:
        return True
    except Exception:
        return False
    finally:
        fu.factor = original
    return False


def main():
    vectors = []

    def add(op, f, *args, **params):
        # nothing here mutates its arguments, so a trial run is harmless
        if not needs_factor(lambda: f(*args)):
            vectors.append(vector(op, args, f, **params))

    for name, exprs in RULES:
        rule = getattr(fu, name)
        for e in SPECIAL.get(name, []) + exprs:
            add(name, rule, e)
    for e in SPECIAL["TR2i"] + SINCOS[:20] + [
            Mul(c, f(q)**k, (cos(q) + 1)**-k)
            for f in (sin, cos) for q in (x, S(2), p) for k in (1, -1, 2, i, a)
            for c in (1, 3)]:
        add("TR2i_half", lambda e: fu.TR2i(e, half=True), e)
    for name, f in POWERS.items():
        rule = getattr(fu, name)
        for limit, only in ((4, False), (10, False), (10, True)):
            for k in EXPONENTS:
                add(name, lambda e: rule(e, max=limit, pow=only), f(x)**k,
                    max=limit, pow=only)
        for e in ALL[:25]:
            add(name, rule, e, max=4, pow=False)
    for e, base in [(cos(4), S(2)), (cos(6), S(2)), (sin(6*x), 3*x),
                    (cos(3*pi/7), 2*pi/7), (cos(pi/7) + cos(3*pi/7), 3*pi/7),
                    (sin(x)/cos(x/2), x/2), (cos(x + y), x/2 + y/2),
                    (sin(pi), pi/2), (sin(2*x), S(0)), (sin(pi/7), 4*pi/7)]:
        add("TR11_base", fu.TR11, e, base)

    terms = [c*f for c in (1, -1, 2, sqrt(2), sqrt(3), sqrt(6), 1/sqrt(3), x)
             for f in (cos(x), sin(x), cos(y), sin(x)*cos(y), cos(x)*sin(y),
                       cos(x)*cos(y), sin(x)*sin(y), sqrt(x)*cos(x), x, A)]
    for _ in range(250):
        s, t = rng.sample(terms, 2)
        for two in (False, True):
            add("trig_split", lambda s, t: fu.trig_split(s, t, two), s, t,
                two=two)
    for e in [x + 1, x - 1, 1 - x, -x - 1, 2*x + 2, 2*x - 2, 2 - 2*x, x*y - y,
              y - x*y, x + 2, x, x + y + 1, 2*x + 3, x*y + x*z, cos(x)*x - x,
              sqrt(2)*x + sqrt(2), 3*x - 1, -3*x + 1, x**2 - x, A*x + x]:
        add("as_f_sign_1", fu.as_f_sign_1, e)

    q = Symbol("q")
    hyper = [sinh, cosh, tanh, coth, sech, csch]
    for f in hyper:
        for arg in (x, x + y, 2*x, x*q):
            add("_osborne", fu._osborne, f(arg)**2 + x, q)
    for f in FUNCS + [sinc]:
        for arg in (x*q, x*q + z, q + 1, x):
            add("_osbornei", fu._osbornei, 3*f(arg) + x, q)

    # there and back, through rules that need no factor
    def there_and_back(rule):
        def call(e):
            trig, back = fu.hyper_as_trig(e)
            return back(getattr(fu, rule)(trig) if rule else trig)
        return call

    for rule in ("", "TR8", "TR10", "TR10i", "TR11", "TR12", "TR2", "TR5"):
        for e in [sinh(x)**2 + cosh(x)**2, tanh(x + y), sinh(x)*cosh(y),
                  cosh(x + y)*sinh(2*x), sinh(x)*sinh(y) + cosh(x)*cosh(y),
                  coth(x) + sech(y)*csch(x), sin(x)*sinh(x) + x,
                  I*sinh(x) + tanh(2*x)**2, cos(x)*cosh(2*x + 1)]:
            add("hyper", there_and_back(rule), e, rule=rule)

    exprs = [x + sin(x + 1) + cos(x + y + 2), x*y**2*sin(x)/3, x**(y + 1), x,
             sin(x*y), S(3), Tuple(x, Tuple(y, 1), x + y), (x + y)*(x - 2)*A]
    for path in PATHS + BAD_PATHS:
        for e in exprs if path in PATHS else exprs[:1]:
            add("select", lambda e: EPath(path).select(e), e, path=path)
            add("apply", lambda e: EPath(path).apply(e, lambda v: v + 1), e,
                path=path)
    for e in exprs:
        for level in range(4):
            add("use", lambda e: use(e, lambda v: v + 1, level), e, level=level)
    numbers = [S(0), S(2), Rational(3, 5), S(0.6), S(2.0), S(0.0), 2 + I,
               2.0 + I, sqrt(2), 2.0 + sqrt(2), S(1.4142), pi, S(3.14159265),
               3.14 + 0.5*I, pi + I/2, S(1000), S(1000.001), x]
    for m in numbers:
        for n in numbers:
            add("comp", comp, m, n)
            add("comp_tol", lambda m, n: comp(m, n, S(1e-3)), m, n)
    write("fu", vectors,
          "The rules of simplify.fu, epathtools paths and traversal.use")


if __name__ == "__main__":
    main()
