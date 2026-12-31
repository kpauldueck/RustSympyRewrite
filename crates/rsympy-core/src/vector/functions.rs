//! `sympy.vector.functions`, but for what is in [`express`](mod@super::express).

use crate::basic::{SubsArgs, subs};
use crate::derivative::diff;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;

use super::coordsys::{base_scalars, base_vectors, origin};
use super::express::{coord_systems, express};
use super::operators::{curl, divergence, doit, gradient, is_zero_vector, same};
use super::vector::{self, zero as vector_zero};
use super::{basisdependent, deps, point};

fn check_system(sys: &Expr, message: &str) {
    if !sys.is_cls(C::CoordSys3D) {
        raise(ErrorKind::TypeError, message);
    }
}

/// `simplify(e)` or `e.simplify()`, for a vector or a scalar.
pub(super) fn simplify(e: &Expr) -> Expr {
    if e.is_a(Tag::Vector) {
        basisdependent::simplify(e)
    } else {
        deps::simplify(e)
    }
}

/// `directional_derivative(field, direction_vector)`.
pub fn directional_derivative(field: &Expr, direction_vector: &Expr) -> Expr {
    let systems = coord_systems(field);
    if systems.is_empty() {
        return if field.is_a(Tag::Vector) {
            vector_zero()
        } else {
            s::zero()
        };
    }
    // coord_sys = next(iter(coord_sys)): any of them
    let along = |sys: &Expr| {
        let field = express(field, sys, None, true);
        let parts = base_vectors(sys).into_iter().zip(base_scalars(sys));
        let out = parts
            .map(|(i, x)| {
                let d = diff(&field, std::slice::from_ref(&x));
                ops::mul(&vector::dot(direction_vector, &i), &d)
            })
            .reduce(|a, b| ops::add(&a, &b))
            .expect("three parts");
        if py_eq(&out, &s::zero()) && field.is_a(Tag::Vector) {
            vector_zero()
        } else {
            out
        }
    };
    same(
        systems.iter().map(along).collect(),
        "directional_derivative",
    )
}

/// `laplacian(expr)`.
pub fn laplacian(expr: &Expr) -> Expr {
    if expr.is_a(Tag::Vector) {
        let a = gradient(&divergence(expr, true), true);
        return doit(&ops::sub(&a, &curl(&curl(expr, true), true)));
    }
    doit(&divergence(&gradient(expr, false), false))
}

fn check_field(field: &Expr) {
    if !field.is_a(Tag::Vector) {
        raise(ErrorKind::TypeError, "field should be a Vector");
    }
}

/// `is_conservative(field)`.
pub fn is_conservative(field: &Expr) -> bool {
    check_field(field);
    is_zero_vector(field) || is_zero_vector(&simplify(&curl(field, true)))
}

/// `is_solenoidal(field)`.
pub fn is_solenoidal(field: &Expr) -> bool {
    check_field(field);
    is_zero_vector(field) || simplify(&divergence(field, true)).is_cls(C::Zero)
}

/// `scalar_potential(field, coord_sys)`.
pub fn scalar_potential(field: &Expr, coord_sys: &Expr) -> Expr {
    // Check whether field is conservative
    if !is_conservative(field) {
        raise(ErrorKind::ValueError, "Field is not conservative");
    }
    if is_zero_vector(field) {
        return s::zero();
    }
    // Express the field exntirely in coord_sys
    // Substitute coordinate variables also
    check_system(coord_sys, "coord_sys must be a CoordSys3D");
    let field = express(field, coord_sys, None, true);
    let dimensions = base_vectors(coord_sys);
    let scalars = base_scalars(coord_sys);
    // Calculate scalar potential function
    let integrate = |f: &Expr, x: &Expr| deps::integrate(f, std::slice::from_ref(x));
    let mut temp_function = integrate(&vector::dot(&field, &dimensions[0]), &scalars[0]);
    for (dim, x) in dimensions.iter().zip(&scalars).skip(1) {
        let partial_diff = diff(&temp_function, std::slice::from_ref(x));
        let partial_diff = ops::sub(&vector::dot(&field, dim), &partial_diff);
        temp_function = ops::add(&temp_function, &integrate(&partial_diff, x));
    }
    temp_function
}

/// `scalar_potential_difference(field, coord_sys, point1, point2)`.
pub fn scalar_potential_difference(
    field: &Expr,
    coord_sys: &Expr,
    point1: &Expr,
    point2: &Expr,
) -> Expr {
    check_system(coord_sys, "coord_sys must be a CoordSys3D");
    let scalar_fn = if field.is_a(Tag::Vector) {
        // Get the scalar potential function
        scalar_potential(field, coord_sys)
    } else {
        // Field is a scalar
        field.clone()
    };
    // Express positions in required coordinate system
    let origin = origin(coord_sys);
    let position = |p: &Expr| express(&point::position_wrt(p, &origin), coord_sys, None, true);
    let positions = [position(point1), position(point2)];
    // Get the two positions as substitution dicts for coordinate variables
    let [at1, at2] = positions.map(|position| {
        let pairs = base_scalars(coord_sys)
            .into_iter()
            .zip(base_vectors(coord_sys))
            .map(|(s, x)| (s, vector::dot(&x, &position)))
            .collect();
        subs(&scalar_fn, SubsArgs::Unordered(pairs), false)
    });
    ops::sub(&at2, &at1)
}

/// `orthogonalize(*vlist, orthonormal=orthonormal)`.
pub fn orthogonalize(vlist: &[Expr], orthonormal: bool) -> Vec<Expr> {
    if !vlist.iter().all(|v| v.is_a(Tag::Vector)) {
        raise(ErrorKind::TypeError, "Each element must be of Type Vector");
    }
    let mut ortho_vlist: Vec<Expr> = vec![];
    for v in vlist {
        let mut term = v.clone();
        for o in &ortho_vlist {
            term = ops::sub(&term, &vector::projection(o, v, false));
        }
        if vector::equals(&term, &vector_zero()) == Some(true) {
            raise(ErrorKind::ValueError, "Vector set not linearly independent");
        }
        ortho_vlist.push(term);
    }
    if orthonormal {
        return ortho_vlist.iter().map(vector::normalize).collect();
    }
    ortho_vlist
}
