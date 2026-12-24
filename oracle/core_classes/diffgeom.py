"""The classes of sympy.diffgeom that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.diffgeom import diffgeom

CLASSES = [
    ("Manifold", diffgeom.Manifold),
    ("Patch", diffgeom.Patch),
    ("CoordSystem", diffgeom.CoordSystem),
    ("CoordinateSymbol", diffgeom.CoordinateSymbol),
    ("DiffgeomPoint", diffgeom.Point),
    ("BaseScalarField", diffgeom.BaseScalarField),
    ("BaseVectorField", diffgeom.BaseVectorField),
    ("DiffgeomCommutator", diffgeom.Commutator),
    ("Differential", diffgeom.Differential),
    ("DiffgeomTensorProduct", diffgeom.TensorProduct),
    ("WedgeProduct", diffgeom.WedgeProduct),
    ("LieDerivative", diffgeom.LieDerivative),
    ("BaseCovarDerivativeOp", diffgeom.BaseCovarDerivativeOp),
    ("CovarDerivativeOp", diffgeom.CovarDerivativeOp),
]

TAGS = []
