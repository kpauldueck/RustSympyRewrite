//! `sympy.series.kauers`.

use crate::expr::Expr;
use crate::functions::Hints;
use crate::ops;

/// `finite_diff(expression, variable, increment)`: how much a polynomial
/// grows when the variable does by `increment`.
pub fn finite_diff(expression: &Expr, variable: &Expr, increment: &Expr) -> Expr {
    let expand = |e: &Expr| e.expand(true, &Hints::default());
    let expression = expand(expression);
    let expression2 = expression.subs(variable, &ops::add(variable, increment));
    ops::sub(&expand(&expression2), &expression)
}

/// `finite_diff_kauers(sum)`: how much a Sum grows when its upper limits
/// do by 1.
pub fn finite_diff_kauers(sum: &Expr) -> Expr {
    if !sum.is_a(crate::generated::Tag::ExprWithLimits) {
        crate::error::raise(
            crate::error::ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'function'", sum.class_name()),
        );
    }
    let mut function = sum.arg(0).clone();
    for l in crate::concrete::limits(sum) {
        let upper = l.args().last().expect("a limit has a variable");
        function = function.subs(l.arg(0), &(upper + 1));
    }
    function
}
