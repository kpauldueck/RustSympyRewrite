//! `sympy/simplify/ratsimp.py`.

use crate::add::add;
use crate::expr::Expr;
use crate::ops;
use crate::polyhooks::{cancel, reduced};

/// `ratsimp(expr)`: puts an expression over a common denominator, cancels
/// and reduces.
pub fn ratsimp(expr: &Expr) -> Expr {
    let (f, g) = cancel(expr).as_numer_denom();
    let Some((q, r)) = reduced(&f, &g) else {
        return ops::div(&f, &g); // ComputationFailed
    };
    ops::add(&add(q), &cancel(&ops::div(&r, &g)))
}
