//! `sympy.stats.symbolic_multivariate_probability`: `ExpectationMatrix`,
//! `VarianceMatrix` and `CrossCovarianceMatrix`.
//!
//! `_condition` and `_shape` follow from the arguments.

use super::mx;
use super::rv::{is_random, is_random_symbol};
use super::symbolic_probability::{covariance, expanded, expectation, variance};
use crate::add::add;
use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;

fn node(cls: C, mut args: Vec<Expr>, condition: Option<&Expr>) -> Expr {
    args.extend(condition.cloned());
    raw(cls, args)
}

/// `isinstance(e, (Mul, MatMul))`.
fn is_product(e: &Expr) -> bool {
    e.is_Mul() || e.is_instance("sympy.matrices.expressions.matmul.MatMul")
}

/// `isinstance(e, Add)`: a MatAdd is none.
fn is_sum(e: &Expr) -> bool {
    e.is_instance("sympy.core.add.Add")
}

/// `1 in shape`.
fn is_vector(shape: &(Expr, Expr)) -> bool {
    shape.0 == s::one() || shape.1 == s::one()
}

fn shape_of(e: &Expr) -> (Expr, Expr) {
    if !mx::is_matrix(e) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", e.class_name()),
        );
    }
    mx::shape(e)
}

/// `ExpectationMatrix(expr, condition)`.
pub(crate) fn expectation_matrix(expr: &Expr, condition: Option<&Expr>) -> Expr {
    if condition.is_none() && !is_random(expr) {
        return expr.clone();
    }
    shape_of(expr);
    node(C::ExpectationMatrix, vec![expr.clone()], condition)
}

/// `VarianceMatrix(arg, condition)`.
pub(crate) fn variance_matrix(arg: &Expr, condition: Option<&Expr>) -> Expr {
    if !is_vector(&shape_of(arg)) {
        mx::shape_error();
    }
    let condition = condition.filter(|c| c.truthy());
    node(C::VarianceMatrix, vec![arg.clone()], condition)
}

/// `CrossCovarianceMatrix(arg1, arg2, condition)`.
pub(crate) fn cross_covariance_matrix(arg1: &Expr, arg2: &Expr, condition: Option<&Expr>) -> Expr {
    let (s1, s2) = (shape_of(arg1), shape_of(arg2));
    if !is_vector(&s1) || !is_vector(&s2) || s1.1 != s2.1 {
        mx::shape_error();
    }
    let condition = condition.filter(|c| c.truthy());
    node(
        C::CrossCovarianceMatrix,
        vec![arg1.clone(), arg2.clone()],
        condition,
    )
}

/// `cls(*args)` for the classes of this module; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::ExpectationMatrix, [e, c @ ..]) if c.len() < 2 => expectation_matrix(e, c.first()),
        (C::VarianceMatrix, [e, c @ ..]) if c.len() < 2 => variance_matrix(e, c.first()),
        (C::CrossCovarianceMatrix, [a, b, c @ ..]) if c.len() < 2 => {
            cross_covariance_matrix(a, b, c.first())
        }
        _ => return None,
    })
}

/// `e.shape`.
pub(crate) fn shape(e: &Expr) -> (Expr, Expr) {
    let a = shape_of(e.arg(0));
    match e.cls() {
        C::ExpectationMatrix => a,
        C::VarianceMatrix => {
            let n = if a.1 == s::one() { a.0 } else { a.1 };
            (n.clone(), n)
        }
        _ => {
            let b = shape_of(e.arg(1));
            if a.1 == s::one() && b.1 == s::one() {
                (a.0, b.0)
            } else {
                (s::one(), s::one())
            }
        }
    }
}

/// Whether the shape of the CrossCovarianceMatrix `e` is the `(1, 1)` that
/// its constructor writes itself.
pub(crate) fn is_scalar(e: &Expr) -> bool {
    shape_of(e.arg(0)).1 != s::one()
}

/// `e.expand()` for the classes of this module.
pub(crate) fn expand(e: &Expr) -> Option<Expr> {
    Some(match e.cls() {
        C::ExpectationMatrix => expectation_expand(e),
        C::VarianceMatrix => variance_expand(e),
        C::CrossCovarianceMatrix => covariance_expand(e),
        _ => return None,
    })
}

fn split_random(args: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    args.iter().cloned().partition(is_random)
}

fn zero(e: &Expr) -> Expr {
    let (n, m) = shape(e);
    mx::zero_matrix(&n, &m)
}

fn expectation_expand(e: &Expr) -> Expr {
    let (expr, condition) = (e.arg(0), e.args().get(1));
    if !is_random(expr) {
        return expr.clone();
    }
    let each = |sum: &Expr| {
        add(sum
            .args()
            .iter()
            .map(|a| expanded(&expectation(a, condition)))
            .collect())
    };
    if is_sum(expr) {
        return each(expr);
    }
    let expand_expr = expanded(expr);
    if is_sum(&expand_expr) {
        return each(&expand_expr);
    }
    if is_product(expr) {
        let (mut rv, mut nonrv, mut postnon) = (Vec::new(), Vec::new(), Vec::new());
        for a in expr.args() {
            if is_random(a) {
                if rv.is_empty() {
                    nonrv.append(&mut postnon);
                } else {
                    rv.append(&mut postnon);
                }
                rv.push(a.clone());
            } else if a.is_Matrix() {
                postnon.push(a.clone());
            } else {
                nonrv.push(a.clone());
            }
        }
        // In order to avoid infinite-looping (MatMul may call .doit() again),
        // do not rebuild
        if nonrv.is_empty() {
            return e.clone();
        }
        let inner = expectation(&mul(rv), condition);
        return mx::mul(&mx::mul(&mul(nonrv), &inner), &mul(postnon));
    }
    e.clone()
}

fn variance_expand(e: &Expr) -> Expr {
    let (arg, condition) = (e.arg(0), e.args().get(1));
    if !is_random(arg) {
        return zero(e);
    }
    if is_random_symbol(arg) {
        return e.clone();
    }
    if is_sum(arg) {
        let (rv, _) = split_random(arg.args());
        let variances = add(rv
            .iter()
            .map(|xv| expanded(&variance(xv, condition)))
            .collect());
        let mut covariances = Vec::new();
        for (i, a) in rv.iter().enumerate() {
            for b in &rv[i + 1..] {
                let c = expanded(&covariance(a, b, condition, None));
                covariances.push(mx::mul(&Expr::integer(2), &c));
            }
        }
        return mx::add(&variances, &add(covariances));
    }
    if is_product(arg) {
        let (rv, nonrv) = split_random(arg.args());
        if rv.is_empty() {
            return zero(e);
        }
        // Avoid possible infinite loops with MatMul; the variance of many
        // multiple matrix products is not implemented:
        if nonrv.is_empty() || rv.len() > 1 {
            return e.clone();
        }
        let a = mul(nonrv);
        let inner = variance(&mul(rv), condition);
        return mx::mul(&mx::mul(&a, &inner), &transposed(&a));
    }
    // this expression contains a RandomSymbol somehow:
    e.clone()
}

/// `a.transpose()`, of a scalar too.
fn transposed(a: &Expr) -> Expr {
    if mx::is_matrix(a) {
        mx::transpose(a)
    } else {
        crate::functions::transpose(a)
    }
}

fn covariance_expand(e: &Expr) -> Expr {
    let (arg1, arg2, condition) = (e.arg(0), e.arg(1), e.args().get(2));
    if arg1 == arg2 {
        return expanded(&variance_matrix(arg1, condition));
    }
    if !is_random(arg1) || !is_random(arg2) {
        return zero(e);
    }
    if is_random_symbol(arg1) && is_random_symbol(arg2) {
        return cross_covariance_matrix(arg1, arg2, condition);
    }
    let list1 = expand_single_argument(&expanded(arg1));
    let list2 = expand_single_argument(&expanded(arg2));
    let mut addends = Vec::new();
    for (a, r1) in &list1 {
        for (b, r2) in &list2 {
            let c = cross_covariance_matrix(r1, r2, condition);
            addends.push(mx::mul(&mx::mul(a, &c), &transposed(b)));
        }
    }
    add(addends)
}

/// `CrossCovarianceMatrix._expand_single_argument(expr)`: (coefficient,
/// random symbol) pairs.
fn expand_single_argument(expr: &Expr) -> Vec<(Expr, Expr)> {
    let split = |m: &Expr| {
        let (rv, nonrv) = split_random(m.args());
        (mul(nonrv), mul(rv))
    };
    if is_random_symbol(expr) {
        return vec![(s::one(), expr.clone())];
    }
    if is_sum(expr) {
        return expr
            .args()
            .iter()
            .filter_map(|a| {
                if is_product(a) {
                    Some(split(a))
                } else {
                    is_random(a).then(|| (s::one(), a.clone()))
                }
            })
            .collect();
    }
    if is_product(expr) {
        return vec![split(expr)];
    }
    if is_random(expr) {
        return vec![(s::one(), expr.clone())];
    }
    raise(ErrorKind::TypeError, "'NoneType' object is not iterable")
}
