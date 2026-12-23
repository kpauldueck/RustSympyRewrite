//! `sympy.functions.elementary.integers`: the assumption handlers of
//! `floor` and `ceiling` (their comparison operators are in `relational`).
//!
//! (A port of the classes themselves replaces this file.)

use crate::expr::Expr;

/// The `_eval_is_<fact>` handler that `owner` names, if it is one of
/// `RoundFunction`'s, `floor`'s or `ceiling`'s: each asks `self.args[0]`.
pub(crate) fn eval_is(e: &Expr, owner: &str) -> Option<Option<bool>> {
    let arg = || e.arg(0);
    Some(match owner {
        "RoundFunction._eval_is_finite" => arg().is_finite(),
        "RoundFunction._eval_is_real" => arg().is_real(),
        "RoundFunction._eval_is_integer" => arg().is_real(),
        "floor._eval_is_negative" => arg().is_negative(),
        "floor._eval_is_nonnegative" => arg().is_nonnegative(),
        "ceiling._eval_is_positive" => arg().is_positive(),
        "ceiling._eval_is_nonpositive" => arg().is_nonpositive(),
        _ => return None,
    })
}
