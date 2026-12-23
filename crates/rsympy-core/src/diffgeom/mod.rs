//! `sympy.diffgeom`: manifolds, their coordinate systems and the fields and
//! forms on them.

pub mod coords;
pub mod fields;
pub mod metric;
pub mod rn;
pub(crate) mod routes;

pub use coords::*;
pub use fields::*;
