from decimal import Decimal
from fractions import Fraction
from sympy import *
from sympy.abc import x, y
d = {y: 2, x: 1}
print(Integer(Fraction(-7, 2)), Integer(Decimal('-2.7')), Rational(Fraction(1, 2), 3))
print(list(ordered(d.keys())), list(ordered(d.items())), cse(d.values()))
print(Array(d.keys()), Array(d.items()), Array(d.values(), (2, 1)), dict(d.items()) == d)
def wrong(f):
    try:
        print(f())
    except TypeError as e:
        print('TypeError')
wrong(lambda: Float(Fraction(1, 3)))
wrong(lambda: Rational(Decimal('0.5')))
wrong(lambda: Array(i for i in d))
wrong(lambda: len(i for i in d))
wrong(lambda: len(zip([1], [2])))
wrong(lambda: Piecewise(('x', x > 0), (0, True)))
wrong(lambda: Piecewise((1, x > 0), (x, 'y > 0')))
wrong(lambda: dict(d.keys()))
