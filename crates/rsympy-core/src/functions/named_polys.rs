//! A dense polynomial over the rationals as an expression.

use rsympy_num::Rational;

use crate::add::add;
use crate::expr::Expr;
use crate::mul::mul;
use crate::ops;

/// `Poly.new(poly, x).as_expr()`: `expr_from_dict`, constant term first.
pub fn poly_expr(p: &[Rational], x: &Expr) -> Expr {
    let term = |(m, c): (usize, &Rational)| {
        let mut term = vec![Expr::from_rational(c)];
        if m > 0 {
            term.push(ops::pow(x, &Expr::integer(m as i64)));
        }
        mul(term)
    };
    add(p
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(term)
        .collect())
}
