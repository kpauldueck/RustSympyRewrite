//! `sympy.geometry`.
//!
//! An entity is an [`Expr`](crate::expr::Expr) node of its class. Where SymPy
//! takes "a point or a sequence of coordinates", the functions here take a
//! node too: a `Point` or a `Tuple`. What a class inherits from
//! `GeometryEntity` or overrides goes through [`entity::Entity`].

pub(crate) mod conic;
pub mod curve;
pub(crate) mod deps;
pub mod ellipse;
pub mod entity;
pub(crate) mod helpers;
pub(crate) mod identify;
pub mod line;
pub mod parabola;
pub mod plane;
pub mod point;
pub mod polygon;
pub(crate) mod routes;
pub(crate) mod routes_a;
pub(crate) mod routes_b;
pub(crate) mod svg;
pub mod util;
