//! `sympy.tensor.functions`: `TensorProduct(...)`, which multiplies arrays
//! and scalars out and stays as it is with matrix expressions, and
//! [`shape`].

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, sympify, sympify_expr, type_name};
use crate::parsing::has_attribute;
use crate::parsing::pyobj::Obj;

use super::array::arrayop::tensorproduct;
use super::array::{Class, NDimArray, is_iterable};

/// `TensorProduct(*args, evaluate=evaluate)`.
pub(crate) fn tensor_product(args: &[Obj], evaluate: bool) -> Expr {
    let args: Vec<Obj> = args.iter().map(sympify).collect();
    if !evaluate {
        return raw(C::TensorProduct, args.iter().map(sympify_expr).collect());
    }
    let mut arrays = Vec::new();
    let mut other = Vec::new();
    let mut scalar = Obj::Expr(s::one());
    for a in &args {
        match a {
            a if is_iterable(a) || crate::parsing::matobj::matrix(a).is_some() => {
                arrays.push(NDimArray::new(Class::DENSE, Some(a), None).into_obj());
            }
            Obj::Expr(e) if e.is_a(Tag::MatrixExpr) => other.push(e.clone()),
            Obj::Expr(e) if e.is_a(Tag::Expr) => {
                scalar = eval::binop(Kind::Mult, &scalar, a);
            }
            a => not_ported(format!("TensorProduct of a {}", type_name(a))),
        }
    }
    let coeff = sympify_expr(&eval::binop(Kind::Mult, &scalar, &tensorproduct(&arrays)));
    if other.is_empty() {
        return coeff;
    }
    // (a matrix expression stays unevaluated)
    let args = (coeff != s::one())
        .then_some(coeff)
        .into_iter()
        .chain(other);
    // flatten(obj)
    let args = args.flat_map(|a| match a.cls() {
        C::TensorProduct => a.args().to_vec(),
        _ => vec![a],
    });
    raw(C::TensorProduct, args.collect())
}

/// `a.shape if hasattr(a, 'shape') else Array(a).shape`.
fn arg_shape(a: &Expr) -> Vec<Expr> {
    let o = Obj::Expr(a.clone());
    if has_attribute(a, "shape") && NDimArray::of(&o).is_none() {
        return shape(a);
    }
    NDimArray::new(Class::DENSE, Some(&o), None)
        .shape()
        .iter()
        .map(sympify_expr)
        .collect()
}

/// `shape(e)`: the shape of an array or a `TensorProduct`.
pub fn shape(e: &Expr) -> Vec<Expr> {
    if !has_attribute(e, "shape") {
        raise(
            ErrorKind::NoShapeError,
            format!("{e} does not have shape, or its type is not registered to shape()."),
        );
    }
    match e.cls() {
        C::TensorProduct => e.args().iter().flat_map(arg_shape).collect(),
        C::ArrayComprehension | C::ArrayComprehensionMap => super::array::comprehension::shape(e),
        C::ArrayDerivative => super::array::derivatives::shape(e)
            .iter()
            .map(sympify_expr)
            .collect(),
        _ => super::shape_of(e).args().to_vec(),
    }
}

/// `t[index]` of a `TensorProduct`: the product of the args' items.
pub(crate) fn getitem(t: &Expr, index: &[Obj]) -> Expr {
    let mut index = index.iter().cloned();
    let mut factors = Vec::new();
    for a in t.args() {
        let part: Vec<Obj> = arg_shape(a)
            .iter()
            .map(|_| {
                index.next().unwrap_or_else(|| {
                    raise(ErrorKind::RuntimeError, "generator raised StopIteration")
                })
            })
            .collect();
        if !has_attribute(a, "__getitem__") {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '__getitem__'", a.class_name()),
            );
        }
        factors.push(sympify_expr(&eval::subscript(
            &Obj::Expr(a.clone()),
            &Obj::tuple(part),
        )));
    }
    crate::mul::mul(factors)
}
