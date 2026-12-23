//! `sympy.polys.rationaltools`.

use crate::expr::Expr;
use crate::exprtools::gcd_terms_seq;
use crate::generated::Tag;

/// `together(expr, deep, fraction)`.
pub fn together(e: &Expr, deep: bool, fraction: bool) -> Expr {
    let again = |a: &Expr| together(a, deep, fraction);
    if e.is_Atom() || e.is_a(Tag::Function) && !deep {
        e.clone()
    } else if e.is_Add() {
        let args: Vec<Expr> = e.args().iter().map(again).collect();
        gcd_terms_seq(&args, false, true, fraction)
    } else if e.is_Pow() {
        let exp = if deep {
            again(e.arg(1))
        } else {
            e.arg(1).clone()
        };
        e.func(vec![again(e.arg(0)), exp])
    } else {
        e.func(e.args().iter().map(again).collect())
    }
}
