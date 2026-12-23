//! `sympy.vector.kind`: which expressions are of `VectorKind`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// The kinds of `sympy.core.kind` and `VectorKind` that a term of a sum of
/// vectors can have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Number,
    /// `VectorKind(NumberKind)`.
    Vector,
    Undefined,
}

/// `e.kind`.
pub fn kind(e: &Expr) -> Kind {
    if super::vector::is_vector(e) {
        return Kind::Vector;
    }
    if e.is_Number() || e.is_NumberSymbol() {
        return Kind::Number;
    }
    match e.cls() {
        C::ImaginaryUnit | C::ComplexInfinity | C::BaseScalar => Kind::Number,
        _ if e.is_Symbol() => {
            if e.is_commutative() == Some(true) {
                Kind::Number
            } else {
                Kind::Undefined
            }
        }
        // AssocOp's _kind_dispatcher, over the set of the args' kinds
        _ if e.is_Mul() || e.is_Add() => {
            let mut kinds: Vec<Kind> = Vec::new();
            for a in e.args() {
                let k = kind(a);
                if !kinds.contains(&k) {
                    kinds.push(k);
                }
            }
            match kinds.as_slice() {
                [k] => *k,
                // (Add: "kind must be same"; Mul: no relation is registered)
                _ if e.is_Add() || kinds.contains(&Kind::Undefined) => Kind::Undefined,
                // Mul._kind_dispatcher.register(VectorKind, NumberKind)
                _ => Kind::Vector,
            }
        }
        C::Pow if kind(e.arg(1)) != Kind::Number => Kind::Undefined,
        C::Pow | C::Derivative | C::Integral => kind(e.arg(0)),
        C::Dot | C::Gradient | C::Divergence | C::Curl | C::Laplacian => Kind::Undefined,
        _ if e.is_a(Tag::Application) || super::dyadic::is_dyadic(e) => Kind::Undefined,
        _ => not_ported(format!("the kind of a {}", e.class_name())),
    }
}

/// `isinstance(e.kind, VectorKind)`.
pub fn is_vector_kind(e: &Expr) -> bool {
    kind(e) == Kind::Vector
}
