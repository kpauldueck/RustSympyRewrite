//! `sympy.physics.quantum.transforms`: what multiplying states and
//! operators gives. `postprocess::MAPPING` has the three functions.

use super::innerproduct::inner;
use super::tensorproduct::tensor;
use super::{construct, is, is_bra, is_ket};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::kind::{Kind, kind};
use crate::ops;
use crate::parsing::eval::type_error;

fn is_tensor(e: &Expr) -> bool {
    is(e, "tensorproduct.TensorProduct")
}

fn is_outer(e: &Expr) -> bool {
    is(e, "operator.OuterProduct")
}

/// `OuterProduct(ket, bra)`.
pub(crate) fn outer(ket: &Expr, bra: &Expr) -> Expr {
    construct(C::OuterProduct, &[ket.clone(), bra.clone()])
}

/// `_transform_state_pair(a, b)`: the functions registered for the classes
/// of `a` and `b`, the most special first.
fn transform_state_pair(a: &Expr, b: &Expr) -> Option<Vec<Expr>> {
    let identity = |e: &Expr| is(e, "operator.IdentityOperator");
    if !(a.is_a(Tag::Expr) && b.is_a(Tag::Expr)) {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Could not find signature for _transform_state_pair: <{}, {}>",
                a.class_name(),
                b.class_name()
            ),
        );
    }
    let same = |x: &Expr, what: Kind, text: &str| {
        if kind(x) == what {
            type_error(format!("Multiplication of {text} is invalid."));
        }
    };
    match () {
        // (`S.One` is no tuple)
        _ if identity(a) && identity(b) => type_error("'One' object is not subscriptable"),
        _ if identity(a) => Some(vec![b.clone()]),
        _ if identity(b) => Some(vec![a.clone()]),
        _ if is_bra(a) && is_ket(b) => Some(vec![inner(a, b)]),
        _ if is_ket(a) && is_bra(b) => Some(vec![outer(a, b)]),
        _ if is_ket(a) && is_ket(b) => {
            type_error("Multiplication of two kets is not allowed. Use TensorProduct instead.")
        }
        _ if is_bra(a) && is_bra(b) => {
            type_error("Multiplication of two bras is not allowed. Use TensorProduct instead.")
        }
        _ if is_outer(a) && is_ket(b) => Some(vec![inner(a.arg(1), b), a.arg(0).clone()]),
        _ if is_bra(a) && is_outer(b) => Some(vec![inner(a, b.arg(0)), b.arg(1).clone()]),
        _ if is_tensor(a) && is_ket(b) => {
            same(a, Kind::Ket, "TensorProduct(*kets)*ket");
            None
        }
        _ if is_ket(a) && is_tensor(b) => {
            same(b, Kind::Ket, "ket*TensorProduct(*kets)");
            None
        }
        _ if is_tensor(a) && is_bra(b) => {
            same(a, Kind::Bra, "TensorProduct(*bras)*bra");
            None
        }
        _ if is_bra(a) && is_tensor(b) => {
            same(b, Kind::Bra, "bra*TensorProduct(*bras)");
            None
        }
        _ if is_tensor(a) && is_tensor(b) => {
            if a.args().len() != b.args().len() {
                return None;
            }
            let pairs = a.args().iter().zip(b.args());
            Some(if kind(a) == Kind::Bra && kind(b) == Kind::Ket {
                pairs.map(|(i, j)| inner(i, j)).collect()
            } else {
                let v: Vec<Expr> = pairs.map(|(i, j)| ops::mul(i, j)).collect();
                vec![tensor(&v)]
            })
        }
        _ if is_outer(a) && is_outer(b) => {
            Some(vec![inner(a.arg(1), b.arg(0)), outer(a.arg(0), b.arg(1))])
        }
        _ => None,
    }
}

/// `_postprocess_state_mul(expr)`: transforms neighbours from the left.
pub(crate) fn state_mul(e: &Expr) -> Option<Expr> {
    let mut args = e.args().iter().cloned();
    let mut result: Vec<Expr> = vec![];
    if let Some(mut first) = args.next() {
        for second in args {
            match transform_state_pair(&first, &second) {
                None => {
                    result.push(first);
                    first = second;
                }
                Some(mut v) => {
                    first = v.pop().expect("a transform gives something");
                    result.append(&mut v);
                }
            }
        }
        result.push(first);
    }
    Some(crate::mul::from_args(result, Some(Some(false))))
}

/// `_postprocess_state_pow(expr)`, which returns nothing.
pub(crate) fn state_pow(e: &Expr) -> Option<Expr> {
    let (base, _) = e.as_base_exp();
    if matches!(kind(&base), Kind::Ket | Kind::Bra) {
        type_error("A bra or ket to a power is invalid, use TensorProduct instead.");
    }
    None
}

/// `_postprocess_tp_pow(expr)`: nothing if it does not apply.
pub(crate) fn tensor_product_pow(e: &Expr) -> Option<Expr> {
    let (base, exp) = e.as_base_exp();
    let applies = is_tensor(&base)
        && exp.is_integer() == Some(true)
        && exp.is_positive() == Some(true)
        && kind(&base) == Kind::Operator;
    applies.then(|| {
        let v: Vec<Expr> = base.args().iter().map(|a| ops::pow(a, &exp)).collect();
        tensor(&v)
    })
}
