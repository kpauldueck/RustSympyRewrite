//! What this package calls in others that are not ported yet. Each function
//! is one SymPy function: connect it here when it lands.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::Tag;

/// `simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    // What SymPy's `simplify` gives back before it does anything:
    // numbers (`expr.is_zero`, `collect_abs(signsimp(expr))`) and atoms.
    if e.is_a(Tag::Expr) {
        if e.is_zero() == Some(true) {
            return if e.is_Number() {
                e.clone()
            } else {
                crate::numbers::s::zero()
            };
        }
        if e.args().is_empty() {
            return e.clone();
        }
    }
    not_ported("simplify")
}

/// `trigsimp(e)`.
pub fn trigsimp(e: &Expr) -> Expr {
    // `futrig` rewrites nothing without a trigonometric or hyperbolic
    // function anywhere in the tree (those of a coordinate system count).
    let trig = |x: &Expr| {
        x.is_a(Tag::TrigonometricFunction)
            || x.is_a(Tag::HyperbolicFunction)
            || x.is_a(Tag::InverseTrigonometricFunction)
            || x.is_cls(crate::generated::ClassId::Exp)
    };
    if crate::traversal::iterargs(e).any(|x| trig(&x)) && !rotated(e) {
        not_ported("trigsimp");
    }
    e.clone()
}

/// A sum of `±c*cos(q)`, `±c*sin(q)` and `±c`, each `c` a symbol of its own
/// (or a lone `±cos(q)` or `±sin(q)`), each function once and all of one symbol `q` that is no `c`:
/// what a rotation about a base vector makes of coordinates. No rule of
/// `futrig` applies: those for a term need a power or a product of
/// functions, those for a sum (`TR10i`, `TR12i`, `TRmorrie`, ...) a factor
/// that two terms share.
fn rotated(e: &Expr) -> bool {
    use crate::generated::ClassId as C;
    let mut angle: Option<Expr> = None;
    let mut coefficients: Vec<Expr> = Vec::new();
    let mut functions: Vec<C> = Vec::new();
    let terms = e.add_args();
    for t in &terms {
        let mut trig = 0;
        let mut symbols = 0;
        for f in t.mul_args() {
            match f.cls() {
                C::NegativeOne => {}
                C::Symbol | C::BaseScalar => {
                    symbols += 1;
                    if coefficients.contains(&f) {
                        return false;
                    }
                    coefficients.push(f);
                }
                C::Sin | C::Cos if f.arg(0).is_cls(C::Symbol) => {
                    trig += 1;
                    if functions.contains(&f.cls()) {
                        return false;
                    }
                    functions.push(f.cls());
                    if angle.get_or_insert_with(|| f.arg(0).clone()) != f.arg(0) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        if trig > 1 || symbols > 1 || symbols == 0 && terms.len() > 1 {
            return false;
        }
    }
    angle.is_none_or(|q| !coefficients.contains(&q))
}

/// `factor(e)`.
pub fn factor(_e: &Expr) -> Expr {
    not_ported("factor")
}

/// `gradient(field, doit=doit)` of `sympy.vector.operators`.
pub fn gradient(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.gradient")
}

/// `divergence(field, doit=doit)` of `sympy.vector.operators`.
pub fn divergence(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.divergence")
}

/// `curl(field, doit=doit)` of `sympy.vector.operators`.
pub fn curl(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.curl")
}
