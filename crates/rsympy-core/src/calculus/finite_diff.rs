//! `sympy.calculus.finite_diff`: finite difference approximations of
//! derivatives. (`as_finite_difference` is in [`crate::derivative`].)

use crate::derivative::{self, Points, as_finite_difference};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::parsing::ast::Kind;
use crate::parsing::eval;
use crate::parsing::pyobj::Obj;

/// What the weights are computed with: `Expr`, or a Python object, whose
/// `int`s stay `int`s where SymPy's do.
#[doc(hidden)]
pub trait Scalar: Clone {
    /// A Python `int`.
    fn int(i: i64) -> Self;
    /// `S.One`.
    fn one() -> Self;
    fn add(&self, other: &Self) -> Self;
    fn sub(&self, other: &Self) -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn div(&self, other: &Self) -> Self;
}

fn is_poly(e: &Expr) -> bool {
    e.is_cls(C::Poly) || e.is_cls(C::PurePoly)
}

/// `a op b` where one of them is a Poly, which has operators of its own.
fn with_poly(op: Kind, a: &Expr, b: &Expr) -> Expr {
    let v = eval::binop(op, &Obj::Expr(a.clone()), &Obj::Expr(b.clone()));
    eval::sympify_expr(&v)
}

impl Scalar for Expr {
    fn int(i: i64) -> Expr {
        Expr::integer(i)
    }
    fn one() -> Expr {
        s::one()
    }
    fn add(&self, other: &Expr) -> Expr {
        if is_poly(self) || is_poly(other) {
            return with_poly(Kind::Add, self, other);
        }
        ops::add(self, other)
    }
    fn sub(&self, other: &Expr) -> Expr {
        ops::sub(self, other)
    }
    fn mul(&self, other: &Expr) -> Expr {
        if is_poly(other) {
            return with_poly(Kind::Mult, self, other);
        }
        ops::mul(self, other)
    }
    fn div(&self, other: &Expr) -> Expr {
        ops::div(self, other)
    }
}

/// `finite_diff_weights(order, x_list, x0)`: `weights[m][n][nu]`.
pub fn finite_diff_weights<T: Scalar>(order: usize, x_list: &[T], x0: &T) -> Vec<Vec<Vec<T>>> {
    let len = x_list.len();
    if len == 0 {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let mut delta = vec![vec![vec![T::int(0); len]; len]; order + 1];
    delta[0][0][0] = T::one();
    let mut c1 = T::one();
    // m*delta[m - 1][n][nu], where delta[-1] is the last one
    let scaled = |delta: &[Vec<Vec<T>>], m: usize, n: usize, nu: usize| {
        let previous = if m == 0 { order } else { m - 1 };
        T::int(m as i64).mul(&delta[previous][n][nu])
    };
    for n in 1..len {
        let mut c2 = T::one();
        for nu in 0..n {
            let c3 = x_list[n].sub(&x_list[nu]);
            c2 = c2.mul(&c3);
            if n <= order {
                delta[n][n - 1][nu] = T::int(0);
            }
            for m in 0..=n.min(order) {
                let a = x_list[n].sub(x0).mul(&delta[m][n - 1][nu]);
                let b = scaled(&delta, m, n - 1, nu);
                delta[m][n][nu] = a.sub(&b).div(&c3);
            }
        }
        for m in 0..=n.min(order) {
            let a = scaled(&delta, m, n - 1, n - 1);
            let b = x_list[n - 1].sub(x0).mul(&delta[m][n - 1][n - 1]);
            delta[m][n][n] = c1.div(&c2).mul(&a.sub(&b));
        }
        c1 = c2;
    }
    delta
}

/// `apply_finite_diff(order, x_list, y_list, x0)`: the derivative of this
/// order at `x0` from the values `y_list` at `x_list`.
pub fn apply_finite_diff<T: Scalar>(order: usize, x_list: &[T], y_list: &[T], x0: &T) -> T {
    if x_list.len() != y_list.len() {
        raise(
            ErrorKind::ValueError,
            "x_list and y_list not equal in length.",
        );
    }
    let delta = finite_diff_weights(order, x_list, x0);
    delta[order][x_list.len() - 1]
        .iter()
        .zip(y_list)
        .fold(T::int(0), |sum, (d, y)| sum.add(&d.mul(y)))
}

/// `differentiate_finite(expr, *symbols, points, x0, wrt, evaluate)`.
pub fn differentiate_finite(
    expr: &Expr,
    symbols: &[Expr],
    points: &Points,
    x0: Option<&Expr>,
    wrt: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    let evaluate = evaluate && !expr.preorder().iter().any(Expr::is_Derivative);
    let options = derivative::Options {
        evaluate,
        ..derivative::UNEVALUATED
    };
    let dexpr = derivative::diff_with(expr, symbols, options);
    if evaluate {
        crate::ctx::warn_deprecated();
        return replace_where(&dexpr, &Expr::is_Derivative, &|arg| {
            as_finite_difference(arg, points, x0, wrt)
        });
    }
    if !dexpr.is_Derivative() {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_finite_difference'",
                dexpr.class_name()
            ),
        );
    }
    let dfexpr = as_finite_difference(&dexpr, points, x0, wrt);
    replace_where(&dfexpr, &|arg| arg.is_cls(C::Subs), &|arg| {
        let inner = arg.arg(0);
        debug_assert!(inner.is_a(Tag::Expr));
        as_finite_difference(
            inner,
            points,
            Some(arg.arg(2).arg(0)),
            Some(arg.arg(1).arg(0)),
        )
    })
}
