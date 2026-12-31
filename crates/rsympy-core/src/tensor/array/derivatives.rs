//! `sympy.tensor.array.array_derivatives`: `ArrayDerivative`, the
//! `Derivative` of an array or by an array. `derivative::construct` builds
//! both; here is what `ArrayDerivative` does its own way.

use crate::derivative::{self, is_scalar};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::pyobj::Obj;

use super::arrayop::as_node;
use super::expressions::derive::matrix_derivative;
use super::{NDimArray, applyfunc, is_array};
use crate::matrices::expressions as mat;

/// `_get_zero_with_shape_like(expr)`.
pub(crate) fn zero_with_shape_like(e: &Expr) -> Expr {
    if let Some(a) = as_node(e) {
        return NDimArray::zeros(a.class(), a.shape().to_vec()).to_expr();
    }
    if let Some(m) = e.as_mat() {
        let zero = |_: &Expr| s::zero();
        return m.applyfunc(&mut |x| zero(x)).to_expr();
    }
    if mat::is_matrix(e) {
        let (r, c) = mat::shape(e);
        return mat::special::zero_matrix(&r, &c);
    }
    if e.is_a(Tag::Expr) || e.is_a(Tag::BooleanFunction) {
        raise(
            ErrorKind::RuntimeError,
            "Unable to determine shape of array-derivative.",
        );
    }
    not_ported(format!("the zero with the shape of a {}", e.class_name()))
}

/// `ArrayDerivative._dispatch_eval_derivative_n_times(expr, v, count)`:
/// `None` leaves the derivative unevaluated.
pub(crate) fn eval_derivative_n_times(e: &Expr, v: &Expr, count: &Expr) -> Option<Expr> {
    if !count.is_Integer() || ops::le(count, &s::zero()) == s::true_() {
        return None;
    }
    if super::expressions::is_codegen(e) {
        super::expressions::attribute_error(e, "is_scalar");
    }
    let known = |x: &Expr| is_scalar(x) || is_array(x) || mat::is_matrix(x);
    if ![e, v].iter().all(|x| known(x)) {
        not_ported(format!(
            "the derivative of a {} by a {}",
            e.class_name(),
            v.class_name()
        ));
    }
    let result = match (is_scalar(e), is_scalar(v)) {
        // scalar by scalar has a special
        (true, true) => return derivative::eval_derivative_n_times(e, v, count),
        (true, false) => match v.as_mat() {
            Some(m) => m.applyfunc(&mut |x| e.diff(x)).to_expr(),
            None if !mat::is_matrix(v) => applyfunc(v, |x| e.diff(x)),
            None if e.has(v) => matrix_derivative(e, v),
            None => {
                let (r, c) = mat::shape(v);
                mat::special::zero_matrix(&r, &c)
            }
        },
        // `_matrix_derivative_old_algorithm`, whose one line for a matrix that
        // is written out has its derivative by a scalar
        (false, true) if e.as_mat().is_some() => {
            let m = e.as_mat().expect("checked");
            m.applyfunc(&mut |x| x.diff(v)).to_expr()
        }
        (false, true) if mat::is_matrix(e) => mat::derivatives::eval(e, v)?,
        (false, true) => applyfunc(e, |x| x.diff(v)),
        // Both `expr` and `v` are some array/matrix type:
        (false, false) => {
            let symbolic = |x: &Expr| mat::is_matrix(x) && x.as_mat().is_none();
            match (symbolic(e), symbolic(v)) {
                _ if e.as_mat().is_some() || v.as_mat().is_some() => super::derive_by_array(e, v),
                (true, true) if e.has(v) => matrix_derivative(e, v),
                (true, _) | (_, true) => return None,
                _ => super::derive_by_array(e, v),
            }
        }
    };
    if *count == s::one() {
        Some(result)
    } else {
        eval_derivative_n_times(&result, v, &ops::sub(count, &s::one()))
    }
}

/// `ArrayDerivative(...).shape`: the shapes of the variables, then that of
/// the expression.
pub(crate) fn shape(e: &Expr) -> Vec<Obj> {
    let of = |x: &Expr| -> Vec<Obj> {
        match as_node(x) {
            _ if x.as_mat().is_some() => {
                let m = x.as_mat().expect("one");
                vec![super::int(m.rows() as i64), super::int(m.cols() as i64)]
            }
            Some(a) => a
                .shape()
                .iter()
                .map(|n| Obj::Expr(sympify_expr(n)))
                .collect(),
            None => super::expressions::get_shape(x)
                .unwrap_or_else(|| not_ported("the shape None"))
                .into_iter()
                .map(Obj::Expr)
                .collect(),
        }
    };
    let mut out = Vec::new();
    for (v, n) in derivative::variable_count(e) {
        let sh = of(&v);
        if crate::parsing::has_attribute(&v, "shape") {
            let Some(n) = n.as_int().and_then(|n| n.as_i64()) else {
                raise(
                    ErrorKind::TypeError,
                    format!(
                        "'{}' object cannot be interpreted as an integer",
                        n.class_name()
                    ),
                );
            };
            for _ in 0..n {
                out.extend(sh.iter().cloned());
            }
        }
    }
    out.extend(of(e.arg(0)));
    out
}
