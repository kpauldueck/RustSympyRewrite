//! `sympy.polys`, the part that works with expressions: the domains of
//! coefficients ([`constructor`], [`domains`]), the options, [`Poly`] and
//! the functions of `polytools`. The algorithms are in the crate
//! `rsympy-poly`.

pub mod constructor;
pub mod dmp;
pub mod domains;
pub mod nroots;
pub mod numberfields;
pub mod options;
pub mod partfrac;
pub mod poly;
pub mod polyroots;
pub mod polytools;
pub mod polyutils;
mod quintic;
pub mod rational_coeffs;
pub mod rationaltools;
pub mod solvers;
pub mod specialpolys;

pub use dmp::DMP;
pub use poly::{Poly, PolyOr};
