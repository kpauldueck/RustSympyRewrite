//! `sympy.vector.functions`.

use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::derivative::diff;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;

use super::api::{self, base_scalars, base_vectors, vector_zero};
use super::deps;
use super::operators::{coord_systems, curl, divergence, gradient, is_zero_vector, same};

fn check_system(sys: &Expr, message: &str) {
    if !sys.is_cls(C::CoordSys3D) {
        raise(ErrorKind::TypeError, message);
    }
}

fn no_system2(system2: Option<&Expr>) {
    if system2.is_some() {
        raise(
            ErrorKind::ValueError,
            "system2 should not be provided for Vectors",
        );
    }
}

/// `expr.subs(subs_dict)`, the dict of `f.scalar_map(system)` for each of
/// `systems` but `system`.
fn subs_scalars(expr: &Expr, systems: Vec<Expr>, system: &Expr) -> Expr {
    let mut subs_dict = PyDict::new();
    let mut seen: Vec<Expr> = vec![];
    for f in systems {
        if py_eq(&f, system) || seen.contains(&f) {
            continue;
        }
        for (k, v) in api::scalar_map(&f, system).iter() {
            subs_dict.insert(k.clone(), v.clone());
        }
        seen.push(f);
    }
    let pairs = subs_dict
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    subs(expr, SubsArgs::Unordered(pairs), false)
}

fn systems_of(e: &Expr, classes: &[C]) -> Vec<Expr> {
    let classes: Vec<Pattern> = classes.iter().map(|c| Pattern::Class(*c)).collect();
    atoms(e, &classes).iter().map(api::system_of).collect()
}

/// `express(expr, system, system2, variables)`.
pub fn express(expr: &Expr, system: &Expr, system2: Option<&Expr>, variables: bool) -> Expr {
    // expr in (0, Vector.zero)
    if py_eq(expr, &s::zero()) || is_zero_vector(expr) {
        return expr.clone();
    }
    check_system(system, "system should be a CoordSys3D instance");

    if expr.is_a(Tag::Vector) {
        no_system2(system2);
        let mut expr = expr.clone();
        if variables {
            // If variables attribute is True, substitute
            // the coordinate variables in the Vector
            let systems = systems_of(&expr, &[C::BaseScalar, C::BaseVector]);
            expr = subs_scalars(&expr, systems, system);
        }
        // Re-express in this coordinate system
        let mut outvec = vector_zero();
        for (x, part) in api::separate(&expr).iter() {
            let part = if py_eq(x, system) {
                part.clone()
            } else {
                let temp = api::rotate(system, x, &api::to_matrix(part, x));
                matrix_to_vector(&temp, system)
            };
            outvec = ops::add(&outvec, &part);
        }
        outvec
    } else if expr.is_a(Tag::Dyadic) {
        let system2 = system2.unwrap_or(system);
        check_system(system2, "system2 should be a CoordSys3D instance");
        let mut outdyad = api::dyadic_zero();
        for (k, v) in api::components(expr).iter() {
            let v = express(v, system, None, variables);
            let a = express(k.arg(0), system, None, variables);
            let b = express(k.arg(1), system2, None, variables);
            outdyad = ops::add(&outdyad, &ops::mul(&v, &api::outer(&a, &b)));
        }
        outdyad
    } else {
        no_system2(system2);
        if !variables {
            return expr.clone();
        }
        // Given expr is a scalar field
        // Substitute all the coordinate variables
        subs_scalars(expr, systems_of(expr, &[C::BaseScalar]), system)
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
                ops::mul(&api::dot(direction_vector, &i), &d)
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
        return api::doit(&ops::sub(&a, &curl(&curl(expr, true), true)));
    }
    api::doit(&divergence(&gradient(expr, false), false))
}

fn check_field(field: &Expr) {
    if !field.is_a(Tag::Vector) {
        raise(ErrorKind::TypeError, "field should be a Vector");
    }
}

/// `is_conservative(field)`.
pub fn is_conservative(field: &Expr) -> bool {
    check_field(field);
    is_zero_vector(field) || is_zero_vector(&api::simplify(&curl(field, true)))
}

/// `is_solenoidal(field)`.
pub fn is_solenoidal(field: &Expr) -> bool {
    check_field(field);
    is_zero_vector(field) || api::simplify(&divergence(field, true)).is_cls(C::Zero)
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
    let mut temp_function = integrate(&api::dot(&field, &dimensions[0]), &scalars[0]);
    for (dim, x) in dimensions.iter().zip(&scalars).skip(1) {
        let partial_diff = diff(&temp_function, std::slice::from_ref(x));
        let partial_diff = ops::sub(&api::dot(&field, dim), &partial_diff);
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
    let origin = api::origin(coord_sys);
    let position = |p: &Expr| express(&api::position_wrt(p, &origin), coord_sys, None, true);
    let positions = [position(point1), position(point2)];
    // Get the two positions as substitution dicts for coordinate variables
    let [at1, at2] = positions.map(|position| {
        let pairs = base_scalars(coord_sys)
            .into_iter()
            .zip(base_vectors(coord_sys))
            .map(|(s, x)| (s, api::dot(&x, &position)))
            .collect();
        subs(&scalar_fn, SubsArgs::Unordered(pairs), false)
    });
    ops::sub(&at2, &at1)
}

/// `matrix_to_vector(matrix, system)`, for the matrix's elements.
pub fn matrix_to_vector(matrix: &[Expr], system: &Expr) -> Expr {
    let vects = base_vectors(system);
    let mut outvec = vector_zero();
    for (i, x) in matrix.iter().enumerate() {
        let Some(v) = vects.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        outvec = ops::add(&outvec, &ops::mul(x, v));
    }
    outvec
}

/// `_path(from_object, to_object)`: `(index, path)`, for coordinate systems
/// or points.
pub fn path(from_object: &Expr, to_object: &Expr) -> (usize, Vec<Expr>) {
    // from_object._root != to_object._root
    let chain = |obj: &Expr| {
        let mut v = vec![obj.clone()];
        while let Some(p) = api::parent(v.last().expect("not empty")) {
            v.push(p);
        }
        v
    };
    let from = chain(from_object);
    let other_path = chain(to_object);
    if from.last() != other_path.last() {
        raise(
            ErrorKind::ValueError,
            format!("No connecting path found between {from_object} and {to_object}"),
        );
    }
    let index = from
        .iter()
        .position(|o| other_path.contains(o))
        .expect("the root");
    let common = other_path
        .iter()
        .position(|o| *o == from[index])
        .expect("found above");
    let mut from_path = from[..index].to_vec();
    from_path.extend(other_path[..=common].iter().rev().cloned());
    (index, from_path)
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
            term = ops::sub(&term, &api::projection(o, v));
        }
        if api::equals(&term, &vector_zero()) {
            raise(ErrorKind::ValueError, "Vector set not linearly independent");
        }
        ortho_vlist.push(term);
    }
    if orthonormal {
        return ortho_vlist.iter().map(api::normalize).collect();
    }
    ortho_vlist
}
