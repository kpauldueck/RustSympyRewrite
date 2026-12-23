//! What `manualintegrate` uses of `sympy.polys`, `simplify`, `solvers` and
//! the special functions: one function for each, with the inputs that need
//! none of these packages answered here, and `NotPortedYet` for the rest
//! until those packages are in the crate.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::Tag;
use crate::numbers::{number_gcd, number_lcm, s};

use super::missing::missing;

fn one(mut answers: Vec<Expr>) -> Expr {
    answers.pop().expect("one answer")
}

/// `f.cancel()`.
pub fn cancel(f: &Expr) -> Expr {
    if f.is_Number() {
        return f.clone();
    }
    one(missing("cancel", std::slice::from_ref(f)))
}

/// `f.together()`.
pub fn together(f: &Expr) -> Expr {
    if f.is_Atom() {
        return f.clone();
    }
    one(missing("together", std::slice::from_ref(f)))
}

/// `f.apart(x)`.
pub fn apart(f: &Expr, x: &Expr) -> Expr {
    one(missing("apart", &[f.clone(), x.clone()]))
}

/// `simplify(f)`.
pub fn simplify(f: &Expr) -> Expr {
    if f.is_Atom() || !f.is_a(Tag::Expr) || f.is_zero() == Some(true) {
        return crate::logic::simplify::simplify(f);
    }
    one(missing("simplify", std::slice::from_ref(f)))
}

/// `f.trigsimp()`.
pub fn trigsimp(f: &Expr) -> Expr {
    one(missing("trigsimp", std::slice::from_ref(f)))
}

/// `solve(f, x)`.
pub fn solve(f: &Expr, x: &Expr) -> Vec<Expr> {
    missing("solve", &[f.clone(), x.clone()])
}

/// `f.equals(g)`.
pub fn equals(f: &Expr, g: &Expr) -> Option<bool> {
    if f == g {
        return Some(true);
    }
    match missing("Expr.equals", &[f.clone(), g.clone()]).as_slice() {
        [v] => Some(v.truthy()),
        _ => None,
    }
}

/// `degree(f, x)`.
pub fn degree(f: &Expr, x: &Expr) -> Expr {
    if f.is_Number() {
        return if f.truthy() {
            s::zero()
        } else {
            s::negative_infinity()
        };
    }
    one(missing("degree", &[f.clone(), x.clone()]))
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

/// A univariate `Poly` as `sqrt_quadratic_rule` uses it: `all_coeffs()`,
/// highest degree first.
pub struct Poly(pub Vec<Expr>);

impl Poly {
    /// `poly.degree()`, for a polynomial that is not zero.
    pub fn degree(&self) -> usize {
        self.0.len() - 1
    }
}

/// `f.as_poly(x)`.
pub fn as_poly(f: &Expr, x: &Expr) -> Option<Poly> {
    let coeffs = missing("Expr.as_poly", &[f.clone(), x.clone()]);
    (!coeffs.is_empty()).then_some(Poly(coeffs))
}

/// `(f_poly*g).as_expr()` and `f_poly*g`, for `f_poly = f.as_poly(x)` and a
/// polynomial `g`.
pub fn poly_times(f: &Expr, g: &Expr, x: &Expr) -> (Expr, Poly) {
    let mut out = missing("Poly.__mul__", &[f.clone(), g.clone(), x.clone()]);
    let e = out.remove(0);
    (e, Poly(out))
}

/// `name(*args)` for a special function.
pub fn special(name: &str, args: Vec<Expr>) -> Expr {
    match crate::testing::class_by_name(name) {
        Some(c) => call(c, args),
        None => one(missing(name, &args)),
    }
}

/// `f.is_algebraic_expr(x)`.
pub fn is_algebraic_expr(f: &Expr, x: &Expr) -> Option<bool> {
    if !f.is_a(Tag::Expr) {
        raise(ErrorKind::AttributeError, "is_algebraic_expr");
    }
    f.eval_is_algebraic_expr(std::slice::from_ref(x))
}
