//! `sympy.physics`.
//!
//! One submodule for each of SymPy's packages, with two tables of hooks:
//! `AREA` ([`crate::parsing::areas`]) for its `Basic` classes and functions,
//! and `OBJECTS` ([`crate::parsing::protocol`]) for the classes that are not
//! `Basic` (`ReferenceFrame`, `Point`, `RigidBody`, `UnitSystem`, ...).

pub(crate) mod biomechanics;
pub(crate) mod continuum_mechanics;
pub(crate) mod control;
pub(crate) mod hep;
pub(crate) mod mechanics;
pub(crate) mod optics;
pub(crate) mod paulialgebra;
pub(crate) mod py;
pub(crate) mod pyval;
pub(crate) mod quantum;
pub(crate) mod secondquant;
pub(crate) mod single;
pub mod units;
pub(crate) mod vector;
pub(crate) mod wigner;
