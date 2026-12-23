//! `sympy.logic.algorithms`: the solvers behind
//! [`super::inference::satisfiable`]. (The wrappers of pycosat, pysat and z3
//! are not here: SymPy falls back to dpll2 when those are not installed.)

pub mod dpll;
pub mod dpll2;
pub mod lra_theory;
