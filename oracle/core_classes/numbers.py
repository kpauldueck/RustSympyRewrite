"""AlgebraicNumber of sympy.core.numbers and the Integral of sympy.sandbox
(see oracle/gen_core_tables.py)."""

from sympy.core.numbers import AlgebraicNumber
from sympy.sandbox.indexed_integrals import IndexedIntegral

CLASSES = [
    ("AlgebraicNumber", AlgebraicNumber),
    ("IndexedIntegral", IndexedIntegral),
]

TAGS = []
