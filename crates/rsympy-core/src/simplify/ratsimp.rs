//! `sympy/simplify/ratsimp.py`.

use crate::add::add;
use crate::expr::Expr;
use crate::ops;
use crate::polyhooks;

use super::stages;

/// `ratsimp(expr)`: puts an expression over a common denominator, cancels
/// and reduces.
pub fn ratsimp(expr: &Expr) -> Expr {
    let (f, g) = stages::cancel(expr).as_numer_denom();
    let Some((q, r)) = polyhooks::reduced(&f, std::slice::from_ref(&g)) else {
        return ops::div(&f, &g); // ComputationFailed
    };
    ops::add(&add(q), &stages::cancel(&ops::div(&r, &g)))
}
