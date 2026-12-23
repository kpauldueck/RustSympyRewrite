//! `sympy.vector.point`: `Point` is `C::VectorPoint` here.

use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::ops;

use super::{coordsys, express, vector};

/// `isinstance(e, Point)`.
pub fn is_point(e: &Expr) -> bool {
    e.is_cls(C::VectorPoint)
}

/// `Str(name)`.
pub(crate) fn str_node(name: &str) -> Expr {
    Expr::make(C::Str, Data::Str(name.into()), vec![])
}

/// `str(name)` of a name given as a SymPy object.
pub(crate) fn name_of(name: &Expr) -> String {
    match name.name() {
        Some(n) => n.to_string(),
        None => name.to_string(),
    }
}

/// `Point(name, position, parent_point)`.
pub fn new(name: &str, position: &Expr, parent_point: Option<&Expr>) -> Expr {
    // Check the args first
    if !vector::is_vector(position) {
        raise(
            ErrorKind::TypeError,
            format!(
                "position should be an instance of Vector, not {}",
                position.class_name()
            ),
        );
    }
    let mut args = vec![str_node(name), position.clone()];
    if let Some(p) = parent_point {
        if !is_point(p) {
            raise(
                ErrorKind::TypeError,
                format!(
                    "parent_point should be an instance of Point, not {}",
                    p.class_name()
                ),
            );
        }
        args.push(p.clone());
    }
    Expr::make(C::VectorPoint, Data::None, args)
}

/// `p._name`.
pub fn name(p: &Expr) -> &str {
    p.arg(0).name().expect("a Str")
}

/// `p._pos`.
pub fn position(p: &Expr) -> &Expr {
    p.arg(1)
}

/// `p._parent`.
pub fn parent(p: &Expr) -> Option<&Expr> {
    p.args().get(2)
}

/// `p._root`.
pub fn root(p: &Expr) -> Expr {
    let mut p = p;
    while let Some(q) = parent(p) {
        p = q;
    }
    p.clone()
}

/// `Point.position_wrt(self, other)`, `other` a point or a system.
pub fn position_wrt(this: &Expr, other: &Expr) -> Expr {
    let other = if coordsys::is_system(other) {
        coordsys::origin(other)
    } else if is_point(other) {
        other.clone()
    } else {
        raise(
            ErrorKind::TypeError,
            format!("{}is not a Point or CoordSys3D", other.class_name()),
        )
    };
    // Handle special cases
    if other == *this {
        return vector::zero();
    } else if Some(&other) == parent(this) {
        return position(this).clone();
    } else if parent(&other) == Some(this) {
        return ops::mul(&crate::numbers::s::negative_one(), position(&other));
    }
    // Else, use point tree to calculate position
    let (rootindex, path) = express::path(this, &other);
    let mut result = vector::zero();
    for p in &path[..rootindex] {
        result = ops::add(&result, position(p));
    }
    for p in &path[rootindex + 1..] {
        result = ops::sub(&result, position(p));
    }
    result
}

/// `Point.locate_new(self, name, position)`.
pub fn locate_new(this: &Expr, name: &str, position: &Expr) -> Expr {
    new(name, position, Some(this))
}

/// `Point.express_coordinates(self, coordinate_system)`.
pub fn express_coordinates(this: &Expr, coordinate_system: &Expr) -> Vec<Expr> {
    // Determine the position vector
    let pos_vect = position_wrt(this, &coordsys::origin(coordinate_system));
    // Express it in the given coordinate system
    super::tmp_matrix::flat(&vector::to_matrix(&pos_vect, coordinate_system)).to_vec()
}
