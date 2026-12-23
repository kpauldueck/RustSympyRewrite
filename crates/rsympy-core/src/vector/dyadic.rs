//! `sympy.vector.dyadic`.

use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::ops;

use super::basisdependent::{self as bd, Family};
use super::{coordsys, tmp_matrix, vector};

/// `isinstance(e, Dyadic)`.
pub fn is_dyadic(e: &Expr) -> bool {
    Family::Dyadic.has(e)
}

/// `Dyadic.zero`.
pub fn zero() -> Expr {
    Family::Dyadic.zero()
}

/// `DyadicAdd(*args)`.
pub fn dyadic_add(args: Vec<Expr>) -> Expr {
    bd::add(Family::Dyadic, args)
}

/// `DyadicMul(*args)`.
pub fn dyadic_mul(args: Vec<Expr>) -> Expr {
    bd::mul(Family::Dyadic, args)
}

/// `BaseDyadic(vector1, vector2)`.
pub fn base_dyadic(vector1: &Expr, vector2: &Expr) -> Expr {
    // Verify arguments
    if [vector1, vector2]
        .iter()
        .any(|v| !matches!(v.cls(), C::BaseVector | C::VectorZero))
    {
        raise(
            ErrorKind::TypeError,
            "BaseDyadic cannot be composed of non-base vectors",
        );
    }
    // Handle special case of zero vector
    if vector1.is_cls(C::VectorZero) || vector2.is_cls(C::VectorZero) {
        return zero();
    }
    Expr::make(
        C::BaseDyadic,
        Data::None,
        vec![vector1.clone(), vector2.clone()],
    )
}

/// `Dyadic.dot(self, other)` (`self & other`), for a vector or a dyadic.
pub fn dot(this: &Expr, other: &Expr) -> Expr {
    if bd::is_zero(other) {
        return vector::zero();
    }
    if vector::is_vector(other) {
        let mut outvec = vector::zero();
        for (k, v) in bd::components(this).iter() {
            let vect_dot = vector::dot(k.arg(1), other);
            let term = ops::mul(&ops::mul(&vect_dot, v), k.arg(0));
            outvec = ops::add(&outvec, &term);
        }
        return outvec;
    }
    if !is_dyadic(other) {
        raise(
            ErrorKind::TypeError,
            format!(
                "Inner product is not defined for {} and Dyadics.",
                other.class_name()
            ),
        );
    }
    let mut outdyad = zero();
    for (k1, v1) in bd::components(this).iter() {
        for (k2, v2) in bd::components(other).iter() {
            let vect_dot = vector::dot(k1.arg(1), k2.arg(0));
            let outer_product = vector::outer(k1.arg(0), k2.arg(1));
            let scalar = ops::mul(&ops::mul(&vect_dot, v1), v2);
            outdyad = ops::add(&outdyad, &ops::mul(&scalar, &outer_product));
        }
    }
    outdyad
}

/// `Dyadic.cross(self, other)` (`self ^ other`).
pub fn cross(this: &Expr, other: &Expr) -> Expr {
    if other.is_cls(C::VectorZero) {
        return zero();
    }
    if !vector::is_vector(other) {
        raise(
            ErrorKind::TypeError,
            format!(
                "{} not supported for cross with dyadics",
                other.class_name()
            ),
        );
    }
    let mut outdyad = zero();
    for (k, v) in bd::components(this).iter() {
        let cross_product = vector::cross(k.arg(1), other);
        let outer = vector::outer(k.arg(0), &cross_product);
        outdyad = ops::add(&outdyad, &ops::mul(v, &outer));
    }
    outdyad
}

/// `Dyadic.to_matrix(self, system, second_system)`.
pub fn to_matrix(this: &Expr, system: &Expr, second_system: Option<&Expr>) -> Expr {
    let second = coordsys::base_vectors(second_system.unwrap_or(system));
    let mut flat = Vec::with_capacity(9);
    for i in &coordsys::base_vectors(system) {
        for j in &second {
            flat.push(vector::dot(&vector::dot(i, this), j));
        }
    }
    tmp_matrix::matrix(3, 3, flat)
}
