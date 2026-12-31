//! `sympy.integrals.singularityfunctions`.

use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

use super::engine::{IntegrateHints, integrate_1};

/// `isinstance(e, SingularityFunction)`. (By name: the class is not in the
/// class table of every branch yet.)
fn is_singularity(e: &Expr) -> bool {
    e.class_name() == "SingularityFunction" && !e.is_a(crate::Tag::AppliedUndef)
}

/// `singularityintegrate(f, x)`: `None` without a SingularityFunction, or
/// when the integral cannot be done here.
pub fn singularityintegrate(f: &Expr, x: &Expr) -> Option<Expr> {
    if !f.preorder().iter().any(is_singularity) {
        return None;
    }
    if is_singularity(f) {
        let (x, a, n) = (f.arg(0), f.arg(1), f.arg(2));
        let up = ops::add(n, &s::one());
        let raised = || f.func(vec![x.clone(), a.clone(), up.clone()]);
        if n.is_positive() == Some(true) || n.is_zero() == Some(true) {
            return Some(ops::div(&raised(), &up));
        } else if (-4..=-1).any(|i| crate::numbers::py_eq(n, &Expr::integer(i))) {
            return Some(raised());
        }
    }
    if f.is_Mul() || f.is_Pow() {
        let expr = f.rewrite("DiracDelta");
        let expr = integrate_1(&expr, x, &IntegrateHints::default());
        return Some(expr.rewrite("SingularityFunction"));
    }
    None
}
