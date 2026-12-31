//! `sympy.integrals.meijerint`: integrate functions by rewriting them as
//! Meijer G-functions.
//!
//! There are three user-visible functions that can be used by other parts
//! of the sympy library to solve various integration problems:
//! [`meijerint_indefinite`], [`meijerint_definite`] and
//! [`meijerint_inversion`]. They can be used to compute, respectively,
//! indefinite integrals, definite integrals over intervals of the real
//! line, and inverse laplace-type integrals (from c-I*oo to c+I*oo). See
//! the respective docstrings for details.
//!
//! The main references for this are:
//!
//! [L] Luke, Y. L. (1969), The Special Functions and Their Approximations,
//!     Volume 1
//!
//! [R] Kelly B. Roach.  Meijer G Function Representations.
//!     In: Proceedings of the 1997 International Symposium on Symbolic and
//!     Algebraic Computation, pages 205-211, New York, 1997. ACM.
//!
//! [P] A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev (1990).
//!     Integrals and Series: More Special Functions, Vol. 3,.
//!     Gordon and Breach Science Publisher

mod antecedents;
mod condsimp;
mod drive;
mod gfun;
mod helpers;
mod rewrite;
pub(crate) mod table;

use crate::expr::Expr;
pub(crate) use rewrite::clear as forget;

pub use antecedents::{check_antecedents, check_antecedents_1, check_antecedents_inversion};
pub use condsimp::{Cond, condsimp, condsimp_node, eval_cond, my_unpolarify};
pub use drive::{
    Definite, meijerint_definite as meijerint_definite_cond, meijerint_definite_2,
    meijerint_definite_3, meijerint_definite_4, meijerint_indefinite, meijerint_indefinite_1,
    meijerint_inversion,
};
pub use helpers::{
    exponents, find_splitting_points, flip_g, functions, get_coeff_exp, inflate_fox_h, inflate_g,
    is_analytic, mul_args, mul_as_two_parts, mytype, split_mul,
};
pub use rewrite::{
    Term, int_inversion, int0oo, int0oo_1, my_principal_branch, rewrite_inversion, rewrite_saxena,
    rewrite_saxena_1, rewrite_single, rewrite1, rewrite2,
};

/// `meijerint_definite(f, x, a, b)`: the value and its condition. (Where
/// SymPy's condition is Python's `True`, `S.true`:
/// [`meijerint_definite_cond`] tells them apart.)
pub fn meijerint_definite(f: &Expr, x: &Expr, a: &Expr, b: &Expr) -> Option<(Expr, Expr)> {
    meijerint_definite_cond(f, x, a, b).map(|(res, cond)| (res, cond.to_expr()))
}
