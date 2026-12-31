"""Differential vectors for `simplify.powsimp`, `radsimp` and `sqrtdenest`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_powrad.py

Writes oracle/diff/core_powrad.json, replayed by
crates/rsympy-core/tests/diff_powrad.rs. Random products of powers for
`powsimp` and `powdenest` under every option; random sums, with Derivatives,
Wilds, Orders and non-commutative symbols, for `collect` and `rcollect`;
sums of surds for the rest of `radsimp` and for `sqrtdenest` and its
helpers, most of them squares of sums, so that there is something to denest.
"""

import random
import sys

import sympy.simplify.sqrtdenest  # noqa: F401  (a function hides the module)
from sympy import (Abs, Derivative, Float, Function, I, Mul, O, Pow, Rational,
                   Symbol, Wild, cos, exp, exp_polar, log, pi, powdenest,
                   powsimp, root, sin, sqrt, symbols)
from sympy.simplify.radsimp import (
    collect, collect_abs, collect_const, collect_sqrt, denom_expand,
    fraction_expand, numer_expand, rad_rationalize, radsimp, rcollect,
    split_surds)

from exprenc import vector, write

S = sys.modules["sympy.simplify.sqrtdenest"]

x, y, z, a, b, c = symbols("x y z a b c")
p, q = symbols("p q", positive=True)
n = Symbol("n", negative=True)
r = Symbol("r", real=True)
i, j = symbols("i j", integer=True)
P = Symbol("P", polar=True)
A, B = symbols("A B", commutative=False)
f = Function("f")
w = Wild("w")

rng = random.Random(5)
pick = rng.choice
out = []


def add(op, args, fn, **params):
    vec = vector(op, args, fn, **params)
    # (the index of a new Dummy is random)
    if "Dummy(" not in str(vec["out"]):
        out.append(vec)


# ---------------------------------------------------------------- powsimp

BASES = [x, y, x, p, q, n, r, i, x + 1, y - x, 2, 3, Rational(1, 2), -x, 6]
EXPONENTS = [a, b, i, j, 2, 3, -1, -2, Rational(1, 2), Rational(-3, 2),
             Rational(1, 3), 2 * a, a / 2, -b, a + b, 3 * i, i / 2, a + 1]


def power(bases, exponents):
    base = pick(bases)
    kind = rng.random()
    if kind < 0.15:
        base = base * pick(bases)
    elif kind < 0.3:
        base = Pow(base, pick(exponents))
    elif kind < 0.4:
        base = base * sqrt(pick(bases))
    return Pow(base, pick(exponents))


def product(extra=()):
    bases = BASES + list(extra)
    return Mul(*[power(bases, EXPONENTS) for _ in range(rng.randint(2, 4))])


special = [
    exp(x) * exp(y) * 2**x * 2**y, sin(exp(a) * exp(b)) * x**a * x**b,
    exp(-x + exp(-x) * exp(-x * log(x))), x**a / x**b + p**a * q**a,
    A**x * A**y * B**x, x**2 * y * sqrt(x * sqrt(y)), 2**x / 4, 8 * 2**a,
    sqrt(x)**a * f(2**x * 2**y), exp_polar(x) * exp_polar(y) * p**x,
    x * sqrt(x * y) * sqrt(x * sqrt(x * y)), 1.0**x * 1.0**y,
    (1 / p)**a * p**b, (-x)**i * x**i, (-p)**a * p**a, (x - y)**2 * (y - x)**i,
    log(exp(x) * exp(y)), exp_polar(0) + x, P**a * P**b * sqrt(P * x),
    sqrt(-2) * sqrt(-3) * sqrt(n), 5**a * 25**b, (p**a * q**a)**b,
    exp(3 * (log(a) + 2 * log(b))), exp(x * log(y)), ((x**(2 * i))**(3 * y))**x,
    sqrt(p**(2 * i) * q**(6 * i)), (x**(2 * i) * y**(4 * i))**z, 4**(a / 2),
    (P**a * x)**b, sqrt(x**2), sqrt((x * y)**2), (x**a)**2, 12**(x + 1) * 3**-x,
]
exprs = special + [product([P] if k % 8 == 0 else ()) for k in range(90)]
for k, e in enumerate(exprs):
    for deep in (False, True):
        for force in (False, True):
            combine = ("all", "exp", "base")[(k + deep + 2 * force) % 3]
            add("powsimp", [e],
                lambda e, d=deep, c=combine, g=force: powsimp(e, d, c, g),
                deep=deep, combine=combine, force=force)
    for force, polar in ((False, False), (True, False), (False, True)):
        add("powdenest", [e],
            lambda e, g=force, o=polar: powdenest(e, g, o),
            force=force, polar=polar)

# ---------------------------------------------------------------- collect

FACTORS = [x, y, x**2, x**a, sqrt(x), 1 / x, sin(x), sin(2 * x), exp(x),
           exp(2 * x), f(x), Derivative(f(x), x), Derivative(f(x), x, x), y**2,
           a, b, c, 2, -1, 3, x * y, (x * y)**a, log(x)]


def total(factors, terms, size=3):
    return sum(Mul(*[pick(factors) for _ in range(rng.randint(1, size))])
               for _ in range(rng.randint(*terms)))


SYMS = [[x], [x, y], [y, x], [x**2], [sin(x)], [exp(x)], [f(x)], [-x], [x * y],
        [f(x).diff(x)], [w**a], [a * w], [x**a], [1 / x, y], [sin(x), x],
        [f(x), f(x).diff(x)], [2 * x], [sqrt(x)], [f(x).diff(x, 2), x]]
for k in range(260):
    e = total(FACTORS, (3, 7))
    if k % 9 == 0:
        e = total([x, y, x**2, b, 2, x * y], (3, 6))
        e = e + O(x**3) if k % 2 else e.subs(x, y) + O(z**2)
    elif k % 7 == 0:
        e = (e + A * x + B * A * x) * pick([y, A, x + 1])
    elif k % 11 == 0:
        e = e**2 / (total(FACTORS, (2, 3)) + 1)
    syms = SYMS[k % len(SYMS)]
    exact = (False, True, None)[k % 3]
    evaluate = k % 5 != 0
    order = k % 4 != 0
    func = (lambda v: v**2) if k % 6 == 0 else None
    add("collect", [e, list(syms)],
        lambda e, s, g=func, v=evaluate, t=exact, o=order:
            collect(e, s, g, v, t, o),
        exact=exact, evaluate=evaluate, order=order, func=func is not None)
    if k % 3 == 0:
        add("rcollect", [e / (x + y), list(syms)],
            lambda e, s: rcollect(e, *s))
add("collect", [A * x + B * A, [A]], lambda e, s: collect(e, s), exact=False,
    evaluate=True, order=True, func=False)
g = Function("g")(x, y)
add("collect", [a * g.diff(x, y) + b * g.diff(x, y), [g]],
    lambda e, s: collect(e, s), exact=False, evaluate=True, order=True,
    func=False)

r2, r3, r5, r6, r7 = map(sqrt, (2, 3, 5, 6, 7))
NUMBERS = [r2, r3, r5, 1 + r2, I, 2, 3, -1, Rational(1, 2), Rational(-3, 2), x,
           y, x, a, pi, sqrt(x), sqrt(1 + r2), Float(1.5)]
for k in range(90):
    e = total(NUMBERS, (2, 6))
    numbers = k % 2 == 0
    variables = [[], [r2], [2], [r3, r2], [-1], [I]][k % 6]
    add("collect_const", [e, variables],
        lambda e, v, m=numbers: collect_const(e, *v, Numbers=m),
        numbers=numbers)
    add("collect_sqrt", [e], lambda e: collect_sqrt(e))
    add("collect_sqrt_terms", [e], lambda e: collect_sqrt(e, evaluate=False))
    m = Mul(*[Pow(Abs(pick([x, y, x + 1, r, A])), pick([1, 2, -1, -3, a, i]))
              for _ in range(3)]) * pick([1, x, A, Abs(p)])
    add("collect_abs", [m], collect_abs)
    add("collect_abs", [m + 1 / Abs(x)], collect_abs)

# ---------------------------------------------------------------- radsimp


def surds(count, roots=(2, 3, 5, 6, 7, 10), constant=True):
    terms = [rng.randint(-5, 5) or 1] if constant else []
    for m in rng.sample(roots, count):
        terms.append((rng.randint(-4, 4) or 2) * sqrt(m))
    return sum(terms)


rational = []
for k in range(26):
    rational += [surds(1 + k % 3), surds(2, constant=False),
                 surds(1) * x + surds(1) * y, a + b * sqrt(c),
                 a * sqrt(x) + b * sqrt(y) + surds(0),
                 sqrt(surds(1)), surds(1) + sqrt(3 + surds(1)),
                 surds(1) + I * rng.randint(1, 4), root(p, 4) + a,
                 (x + r2)**2, sqrt(x)**a + 1, 1 + x**(a / 2)]
for k, d in enumerate(rational):
    if k >= 24 and k % 3:
        continue
    num = pick([1, 1, r2, x, surds(1), x + r3, a * b])
    e = num / d + pick([0, 0, 1, x])
    symbolic, terms = k % 5 != 0, (4, 4, 2, 6)[k % 4]
    add("radsimp", [e], lambda e, s=symbolic, t=terms: radsimp(e, s, t),
        symbolic=symbolic, max_terms=terms)
for k in range(40):
    e = surds(2 + k % 3, constant=k % 2 == 0)
    add("split_surds", [e], split_surds)
    add("rad_rationalize", [surds(1), e], rad_rationalize)
for e in [(x + 1)**2 / (y * (y + 1)), x * (x + 1) / (y + 2)**2, x + 1 / y,
          Mul(2, x + 1, evaluate=False), exp(-x) * (x + 1)**2]:
    add("fraction_expand", [e], fraction_expand)
    add("numer_expand", [e], numer_expand)
    add("denom_expand", [e], denom_expand)

# ------------------------------------------------------------- sqrtdenest

nested = [
    sqrt(3 + 2 * r3), sqrt(5 + 2 * r6), sqrt(-r3 + 2), sqrt(1 + r2 + r3),
    sqrt(16 - 2 * sqrt(29) + 2 * sqrt(55 - 10 * sqrt(29))),
    sqrt(1 + sqrt(1 + r7)), sqrt(x**2 + 2 * x + 1), sqrt(1 + cos(2)) + I,
    sqrt(1 + r3) + sqrt(3 + 3 * r3) - sqrt(10 + 6 * r3), root(5 + 2 * r6, 4),
    sqrt(9 + 4 * r2) * x + y, 1 / sqrt(5 + 2 * r6), sin(sqrt(4 + 2 * r3)),
    sqrt(-5 - 2 * r6), sqrt(8 - r3 * sqrt(5) - sqrt(2) * sqrt(5 - r5) - r3),
]
for k in range(70):
    e = surds(1 + k % 4, constant=k % 5 != 0)
    if k % 4 == 3:
        e = surds(1) + pick([1, 2, r2]) * sqrt(surds(1, (2, 3, 5)))
    square = (e**2).expand()
    nested.append(sqrt(square))
    if k % 6 == 0:
        nested.append(sqrt(square + 1))
        nested.append(sqrt(square * 3 + 0) + sqrt(square))
    if k % 6 == 1:
        nested.append(sqrt((square * r3).expand()) / (1 + r2))
for e in nested:
    add("sqrtdenest", [e], S.sqrtdenest)
    add("sqrt_depth", [e], S.sqrt_depth)
    add("is_algebraic", [e], S.is_algebraic)
    inner = e.base if e.is_Pow else e
    add("_sqrt_match", [inner], S._sqrt_match)
for k in (1, 2, 3, 5):
    add("_subsets", [k], S._subsets)

write("powrad", out, __doc__)
