//! What `manualintegrate` uses of `sympy.polys`, `simplify`, `solvers` and
//! the special functions.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::Tag;
use crate::numbers::{number_gcd, number_lcm, s};
use crate::parsing::Obj;
use crate::polys::partfrac::Apart;
use crate::polys::poly::{self, Poly};
use crate::polys::{polytools, rationaltools};

pub use super::super::needs::{as_poly, simplifies_to_zero, simplify, trigsimp};
pub use polytools::{cancel, degree};

/// `f.together()`.
pub fn together(f: &Expr) -> Expr {
    rationaltools::together(f, false, true)
}

/// `f.apart(x)`.
pub fn apart(f: &Expr, x: &Expr) -> Expr {
    let x = Some(Obj::Expr(x.clone()));
    Apart {
        x,
        full: false,
        options: vec![],
    }
    .apart(f)
}

/// `solve(f, x)`.
pub fn solve(f: &Expr, x: &Expr) -> Vec<Expr> {
    super::super::needs::solve(f, x, true)
}

/// `f.equals(g)`, for `f` and `g` that are not both constant.
pub fn equals(f: &Expr, g: &Expr) -> Option<bool> {
    if crate::numbers::py_eq(f, g) {
        return Some(true);
    }
    // (what differs at a point is not equal)
    let diff = f - g;
    let at = |v: Expr| {
        let rule = diff.free_symbols().into_iter().map(|x| (x, v.clone()));
        let d = diff.xreplace(&rule.collect());
        let d = crate::evalf::n_with(&crate::ops::abs(&d), 15, &Default::default());
        d.is_Float() && crate::ops::gt(&d, &Expr::rational(1, 1000)).truthy()
    };
    if at(Expr::rational(7, 19)) || at(Expr::rational(13, 9)) {
        return Some(false);
    }
    not_ported("Expr.equals")
}

/// `gcd_list(seq)` for Integers.
pub fn gcd_list(seq: &[Expr]) -> Expr {
    // the first number as it is, sign and all
    let mut result = seq[0].clone();
    for n in &seq[1..] {
        result = number_gcd(&result, n);
        if result == s::one() {
            break;
        }
    }
    result
}

/// `lcm_list(seq)` for positive ints.
pub fn lcm_list(seq: &[Expr]) -> Expr {
    let mut result = seq[0].clone();
    for n in &seq[1..] {
        result = number_lcm(&result, n);
    }
    result
}

/// `f_poly*g`, for a polynomial `g`.
pub fn poly_times(f_poly: &Poly, g: &Expr) -> Poly {
    let p = poly::binary('*', f_poly, g, false);
    let p = Poly::of(&p).cloned();
    p.unwrap_or_else(|| not_ported("sqrt_quadratic_rule: a product that is no Poly"))
}

/// `name(*args)` for a special function.
pub fn special(name: &str, args: Vec<Expr>) -> Expr {
    match crate::testing::class_by_name(name) {
        Some(c) => call(c, args),
        None => not_ported(name),
    }
}

/// `f.is_algebraic_expr(x)`.
pub fn is_algebraic_expr(f: &Expr, x: &Expr) -> Option<bool> {
    if !f.is_a(Tag::Expr) {
        raise(ErrorKind::AttributeError, "is_algebraic_expr");
    }
    f.eval_is_algebraic_expr(std::slice::from_ref(x))
}
