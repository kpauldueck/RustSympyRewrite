//! `sympy.logic`: Boolean algebra ([`boolalg`]), `satisfiable` and what
//! is built on it ([`inference`]), and its solvers ([`dpll`], [`dpll2`],
//! [`lra_theory`]).

pub mod boolalg;
pub mod boolmap;
pub mod dpll;
pub mod dpll2;
pub mod inference;
pub mod lra_theory;
pub mod simplify;
pub mod subs;
