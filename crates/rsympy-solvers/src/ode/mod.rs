//! `sympy.solvers.ode`.

pub mod hypergeometric;
pub mod lie_group;
mod need_single;
pub mod nonhomogeneous;
#[allow(clippy::module_inception)] // (SymPy names them so)
pub mod ode;
pub mod riccati;
pub mod single;
pub mod subscheck;
pub mod systems;
