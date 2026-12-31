//! `sympy.polys` below expressions: domains, dense and sparse polynomials,
//! gcds, resultants and factoring, ported from SymPy 1.14 with its Python
//! ground types.
//!
//! - [`Dom`] is a domain, [`El`] an element of one. Domains are values, so
//!   arithmetic is methods of the domain: `k.add(&a, &b)`.
//! - `densebasic` ... `factortools` work on dense polynomials
//!   ([`Dmp`]: lists of lists of elements) like SymPy's `dup_`/`dmp_`
//!   functions; level 0 of a `dmp_` function is its `dup_` form.
//! - `rings` and `fields` are the sparse polynomials ([`PolyElem`]) and
//!   fractions ([`FracElem`]).
//! - Exceptions unwind as in the expression core ([`error`]).

pub mod config;
mod coprime;
pub mod densearith;
pub mod densebasic;
pub mod densetools;
mod divide;
pub mod domain;
pub mod el;
pub mod error;
pub mod euclidtools;
pub mod extension;
pub mod factor_memo;
pub mod factortools;
pub mod fglmtools;
pub mod fields;
pub mod galoistools;
mod gauss_factor;
pub mod groebnertools;
mod hensel;
mod heugcd;
pub(crate) mod kernels;
pub mod matrices;
mod modgcd;
mod modmul;
pub mod modulargcd;
pub mod monomials;
pub mod orderings;
pub mod orthopolys;
mod packed;
mod resultant;
pub mod rings;
pub mod rootdiscs;
pub mod rootisolation;
pub mod specialpolys;
pub mod sqfreetools;
pub mod sturm;
mod wide;
pub(crate) mod zp;

pub use divide::invert;
pub use domain::{Dom, ExBin, ExOps, Sign};
pub use el::{Dmp, Dup, El, Obj, Outer};
pub use extension::ExtField;
pub use fields::FracElem;
pub use monomials::Monom;
pub use orderings::Order;
pub use rings::{PolyElem, PolyRing};
