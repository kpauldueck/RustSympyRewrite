"""The classes of sympy.polys that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.core import numbers
from sympy.polys import polytools
from sympy.polys import rootoftools

CLASSES = [
    ("GroebnerBasis", polytools.GroebnerBasis),
    ("ComplexRootOf", rootoftools.ComplexRootOf),
    ("RootSum", rootoftools.RootSum),
    ("AlgebraicNumber", numbers.AlgebraicNumber),
]

TAGS = [
    ("RootOf", rootoftools.RootOf),
]
