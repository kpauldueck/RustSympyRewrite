//! `sympy.diffgeom`: manifolds, their coordinate systems and the fields and
//! forms on them.

pub mod coords;
pub mod fields;
pub mod metric;
pub mod rn;
pub(crate) mod routes;

pub use coords::*;
pub use fields::*;

/// How the path of the containers `_deprecated_list` and `_deprecated_dict`
/// starts.
pub(crate) const DEPRECATED: &str = "sympy.diffgeom.diffgeom._deprecated_";

/// Whether `cls` is a class of `sympy.diffgeom` whose objects are their args
/// (`CoordinateSymbol` is a Symbol).
pub(crate) fn is_own(cls: crate::generated::ClassId) -> bool {
    use crate::generated::ClassId as C;
    matches!(
        cls,
        C::Manifold
            | C::Patch
            | C::CoordSystem
            | C::DiffgeomPoint
            | C::BaseScalarField
            | C::BaseVectorField
            | C::DiffgeomCommutator
            | C::Differential
            | C::DiffgeomTensorProduct
            | C::WedgeProduct
            | C::LieDerivative
            | C::BaseCovarDerivativeOp
            | C::CovarDerivativeOp
    )
}
