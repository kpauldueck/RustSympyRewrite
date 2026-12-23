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
use super::{NDimArray, applyfunc, is_array};

/// `_get_zero_with_shape_like(expr)`.
pub(crate) fn zero_with_shape_like(e: &Expr) -> Expr {
    if let Some(a) = as_node(e) {
        return NDimArray::zeros(a.class(), a.shape().to_vec()).to_expr();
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
    let known = |x: &Expr| is_scalar(x) || is_array(x);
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
        (true, false) => applyfunc(v, |x| e.diff(x)),
        (false, true) => applyfunc(e, |x| x.diff(v)),
        (false, false) => super::derive_by_array(e, v),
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
            Some(a) => a.shape().to_vec(),
            None if crate::parsing::has_attribute(x, "shape") => {
                not_ported(format!("the shape of a {}", x.class_name()))
            }
            None => vec![],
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
    out.iter().map(|o| Obj::Expr(sympify_expr(o))).collect()
}
