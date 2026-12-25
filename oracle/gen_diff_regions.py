"""Differential vectors for the regions of `sympy.vector` (parametricregion.py,
implicitregion.py) and `ParametricIntegral._bounds_case`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_regions.py

Writes oracle/diff/core_regions.json, replayed by
crates/rsympy-core/tests/diff_regions.rs.
"""

import random

from sympy import (Add, Eq, Float, Integer, Mul, Rational, S, Symbol, Tuple,
                   cos, pi, sin, symbols)
from sympy.vector.implicitregion import ImplicitRegion, conic_coeff
from sympy.vector.integrals import ParametricIntegral
from sympy.vector.parametricregion import ParametricRegion

from areaenc import vector, write

R = random.Random(20261223)
x, y, z, t, a, b = symbols("x y z t a b")
r = Symbol("r", real=True)
VECTORS = []


def add(op, args, fn):
    VECTORS.append(vector(op, args, fn))


def number():
    return R.choice([Integer(R.randint(-5, 5)), Rational(R.randint(-9, 9), R.randint(1, 6))])


# --------------------------------------------------------- ParametricRegion

BOUNDS = [x, y, t, r, Tuple(x, 0, 1), Tuple(y, 0, x), Tuple(z, x, y),
          Tuple(t, a, b), Tuple(r, 0, 2*pi), Tuple(x, 1, 2), Tuple(z, 0, 1 - x - y),
          Tuple(a, 0, b), Tuple(b, 1, 5), Tuple(y, -t, t), Tuple(t, 0, z)]
DEFINITIONS = [Tuple(x, y), Tuple(x*cos(t), x*sin(t), z), x + y, Tuple(t),
               Tuple(), Tuple(1, 2, 3), Integer(3)]
BAD = [Tuple(x, 1), Tuple(x), Tuple(), Tuple(x, 1, 2, 3)]


def region(definition, *bounds):
    return ParametricRegion(definition, *bounds)


def cases(op, reg):
    add("definition", [reg], lambda reg: reg.definition)
    add("parameters", [reg], lambda reg: reg.parameters)
    add("limits", [reg], lambda reg: reg.limits)
    add("dimensions", [reg], lambda reg: reg.dimensions)
    add("bounds_case", [reg], lambda reg: tuple(
        ParametricIntegral._bounds_case(reg.parameters, reg.limits)))


for i in range(120):
    bounds = [R.choice(BOUNDS) for _ in range(R.randint(0, 4))]
    if i % 10 == 0:
        bounds.insert(R.randint(0, len(bounds)), R.choice(BAD))
    definition = R.choice(DEFINITIONS)
    add("ParametricRegion", [definition, *bounds], region)
    if i % 10:
        cases("", region(definition, *bounds))

# ----------------------------------------------------------- ImplicitRegion


def conic(vs, f=number):
    u, v = vs
    monomials = [u**2, u*v, v**2, u, v, S.One]
    return Add(*[Mul(f() if R.random() < 0.7 else 0, m) for m in monomials])


def parabola():
    """b**2 == 4*a*c"""
    p, q = R.randint(-3, 3), R.randint(-3, 3)
    e = R.choice([1, 2, -1])*(p*x + q*y)**2 + number()*x + number()*y + number()
    return e.expand() if R.random() < 0.5 else e


def polynomial(depth=2):
    if depth == 0 or R.random() < 0.2:
        return R.choice([x, y, z, x**2, y**3, number(), S.Half*x])
    args = [polynomial(depth - 1) for _ in range(R.randint(2, 3))]
    e = R.choice([Add, Mul])(*args)
    return e**2 if R.random() < 0.15 else e


for i in range(200):
    e = polynomial() if i % 3 else conic((x, y))
    vs = Tuple(x, y, z) if i % 3 else Tuple(x, y)
    if i % 5 == 0:
        add("ImplicitRegion", [vs, Eq(e, polynomial(), evaluate=False)], ImplicitRegion)
    reg = ImplicitRegion(vs, e)
    add("degree", [reg], lambda reg: reg.degree)
    point = Tuple(*[number() for _ in vs])
    add("multiplicity", [reg, point], lambda reg, p: reg.multiplicity(p))
    add("multiplicity", [reg, Tuple(*[0]*len(vs))], lambda reg, p: reg.multiplicity(p))
    add("conic_coeff", [vs, e], conic_coeff)
for i in range(60):
    add("regular_point", [ImplicitRegion((x, y), parabola())],
        lambda reg: reg.regular_point())
    add("conic_coeff", [Tuple(x, y), conic((x, y), lambda: R.choice(
        [a, b, a + b, number(), Float(1.5)]))], lambda v, e: conic_coeff(v, e))
# linear in one variable, and conics without a real point
for e in [x, 2*x - 3, x/2]:
    add("rational_parametrization", [ImplicitRegion((x,), e)],
        lambda reg: reg.rational_parametrization())
for e in [x**2 + y**2 + 1, x**2 + 2*x*y + 3*y**2 + 5, 2*x**2 + x*y + y**2 + x + 4,
          x**2 + y**2, x*y, 2*x**2 + 2*x*y + y**2 + 9]:
    add("regular_point", [ImplicitRegion((x, y), e)], lambda reg: reg.regular_point())

write("regions", VECTORS,
      "sympy.vector's ParametricRegion and ImplicitRegion "
      "(oracle/gen_diff_regions.py)")
