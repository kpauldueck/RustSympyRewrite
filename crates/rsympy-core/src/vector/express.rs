//! The functions of `sympy.vector.functions` that the classes themselves
//! call, and `sympy.vector.operators._get_coord_systems`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;
use crate::traversal::{Keys, preorder_traversal};

use super::basisdependent as bd;
use super::{coordsys, dyadic, matrix, point, vector};

/// `_get_coord_systems(expr)`: a frozenset in SymPy, here in the order of
/// the traversal. Where SymPy takes the first of several, its answer hangs
/// on the hash seed.
pub fn coord_systems(expr: &Expr) -> Vec<Expr> {
    let mut g = preorder_traversal(expr, Keys::None);
    let mut ret: Vec<Expr> = Vec::new();
    while let Some(i) = g.next() {
        if coordsys::is_system(&i) {
            if !ret.contains(&i) {
                ret.push(i);
            }
            crate::traversal::PreorderTraversal::skip(&mut g);
        }
    }
    ret
}

/// `expr.subs(subs_dict)`, with what `f.scalar_map(system)` gives for the
/// systems other than `system` of the coordinate variables in `expr`.
fn substitute_scalars(expr: &Expr, system: &Expr, vectors: bool) -> Expr {
    let mut systems: Vec<Expr> = Vec::new();
    for x in expr.atoms_where(|x| x.is_cls(C::BaseScalar) || vectors && x.is_cls(C::BaseVector)) {
        if x.arg(1) != system && !systems.contains(x.arg(1)) {
            systems.push(x.arg(1).clone());
        }
    }
    let mut subs_dict: PyDict<Expr, Expr> = PyDict::new();
    for f in &systems {
        for (k, v) in coordsys::scalar_map(f, system).iter() {
            subs_dict.insert(k.clone(), v.clone());
        }
    }
    let pairs = subs_dict
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    crate::basic::subs(expr, crate::basic::SubsArgs::Unordered(pairs), false)
}

/// `express(expr, system, system2, variables)`.
pub fn express(expr: &Expr, system: &Expr, system2: Option<&Expr>, variables: bool) -> Expr {
    if expr.is_cls(C::VectorZero) || expr.is_a(Tag::Expr) && py_eq(expr, &s::zero()) {
        return expr.clone();
    }
    if !coordsys::is_system(system) {
        raise(
            ErrorKind::TypeError,
            "system should be a CoordSys3D instance",
        );
    }
    let no_system2 = || {
        if system2.is_some() {
            raise(
                ErrorKind::ValueError,
                "system2 should not be provided for Vectors",
            );
        }
    };
    if vector::is_vector(expr) {
        no_system2();
        // If variables attribute is True, substitute
        // the coordinate variables in the Vector
        let expr = if variables {
            substitute_scalars(expr, system, true)
        } else {
            expr.clone()
        };
        // Re-express in this coordinate system
        let mut outvec = vector::zero();
        for (x, part) in vector::separate(&expr).iter() {
            let part = if x != system {
                let temp = matrix::mul(
                    &coordsys::rotation_matrix(system, x),
                    &vector::to_matrix(part, x),
                );
                matrix_to_vector(&temp, system)
            } else {
                part.clone()
            };
            outvec = ops::add(&outvec, &part);
        }
        return outvec;
    }
    if dyadic::is_dyadic(expr) {
        let system2 = system2.unwrap_or(system);
        if !coordsys::is_system(system2) {
            raise(
                ErrorKind::TypeError,
                "system2 should be a CoordSys3D instance",
            );
        }
        let mut outdyad = dyadic::zero();
        for (k, v) in bd::components(expr).iter() {
            let v = express(v, system, None, variables);
            let a = express(k.arg(0), system, None, variables);
            let b = express(k.arg(1), system2, None, variables);
            outdyad = ops::add(&outdyad, &ops::mul(&v, &vector::outer(&a, &b)));
        }
        return outdyad;
    }
    no_system2();
    if variables {
        // Given expr is a scalar field
        return substitute_scalars(expr, system, false);
    }
    expr.clone()
}

/// `matrix_to_vector(matrix, system)`.
pub fn matrix_to_vector(matrix: &Expr, system: &Expr) -> Expr {
    let mut outvec = vector::zero();
    let vects = coordsys::base_vectors(system);
    for (i, x) in matrix::flat(matrix).iter().enumerate() {
        let Some(v) = vects.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        outvec = ops::add(&outvec, &ops::mul(x, v));
    }
    outvec
}

/// `obj._parent`.
type Parent = fn(&Expr) -> Option<&Expr>;

/// `_path(from_object, to_object)`: the objects from the one to the other
/// in their tree, and the index of the first common ancestor.
pub fn path(from_object: &Expr, to_object: &Expr) -> (usize, Vec<Expr>) {
    let (root, parent): (fn(&Expr) -> Expr, Parent) = if point::is_point(from_object) {
        (point::root, point::parent)
    } else {
        (coordsys::root, coordsys::parent)
    };
    if root(from_object) != root(to_object) {
        raise(
            ErrorKind::ValueError,
            format!("No connecting path found between {from_object} and {to_object}"),
        );
    }
    let mut other_path = vec![to_object.clone()];
    while let Some(p) = parent(other_path.last().expect("not empty")) {
        let p = p.clone();
        other_path.push(p);
    }
    let mut from_path = Vec::new();
    let mut obj = from_object.clone();
    let common = loop {
        if let Some(i) = other_path.iter().position(|o| *o == obj) {
            break i;
        }
        let next = parent(&obj).expect("they have a root in common").clone();
        from_path.push(std::mem::replace(&mut obj, next));
    };
    let index = from_path.len();
    from_path.extend(other_path[..=common].iter().rev().cloned());
    (index, from_path)
}
