"""The classes of sympy.polys that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.polys import polytools
from sympy.polys import rootoftools

CLASSES = [
    ("GroebnerBasis", polytools.GroebnerBasis),
    ("ComplexRootOf", rootoftools.ComplexRootOf),
    ("RootSum", rootoftools.RootSum),
]

TAGS = [
    ("RootOf", rootoftools.RootOf),
]
