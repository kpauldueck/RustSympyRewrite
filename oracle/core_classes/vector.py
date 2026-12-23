"""The classes of sympy.vector that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.matrices.immutable import ImmutableDenseMatrix
from sympy.vector import basisdependent
from sympy.vector import coordsysrect
from sympy.vector import deloperator
from sympy.vector import dyadic
from sympy.vector import implicitregion
from sympy.vector import integrals
from sympy.vector import operators
from sympy.vector import orienters
from sympy.vector import parametricregion
from sympy.vector import point
from sympy.vector import scalar
from sympy.vector import vector

CLASSES = [
    # TEMPORARY, for crates/rsympy-core/src/vector/tmp_matrix.rs: delete this
    # line when the matrices are ported.
    ("ImmutableDenseMatrix", ImmutableDenseMatrix),
    ("CoordSys3D", coordsysrect.CoordSys3D),
    ("Del", deloperator.Del),
    ("BaseDyadic", dyadic.BaseDyadic),
    ("DyadicMul", dyadic.DyadicMul),
    ("DyadicAdd", dyadic.DyadicAdd),
    ("DyadicZero", dyadic.DyadicZero),
    ("ImplicitRegion", implicitregion.ImplicitRegion),
    ("ParametricIntegral", integrals.ParametricIntegral),
    ("Gradient", operators.Gradient),
    ("Divergence", operators.Divergence),
    ("Curl", operators.Curl),
    ("Laplacian", operators.Laplacian),
    ("AxisOrienter", orienters.AxisOrienter),
    ("BodyOrienter", orienters.BodyOrienter),
    ("SpaceOrienter", orienters.SpaceOrienter),
    ("QuaternionOrienter", orienters.QuaternionOrienter),
    ("ParametricRegion", parametricregion.ParametricRegion),
    ("VectorPoint", point.Point),
    ("BaseScalar", scalar.BaseScalar),
    ("BaseVector", vector.BaseVector),
    ("VectorAdd", vector.VectorAdd),
    ("VectorMul", vector.VectorMul),
    ("VectorZero", vector.VectorZero),
    ("Cross", vector.Cross),
    ("Dot", vector.Dot),
]

TAGS = [
    ("BasisDependent", basisdependent.BasisDependent),
    ("BasisDependentAdd", basisdependent.BasisDependentAdd),
    ("BasisDependentMul", basisdependent.BasisDependentMul),
    ("BasisDependentZero", basisdependent.BasisDependentZero),
    ("Vector", vector.Vector),
    ("Dyadic", dyadic.Dyadic),
    ("Orienter", orienters.Orienter),
]
