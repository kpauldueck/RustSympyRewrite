//! `sympy.geometry.point`.

use super::entity::Entity;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::Tag;

/// The methods of `Point`, `Point2D` and `Point3D`.
pub(crate) struct PointClass;

impl Entity for PointClass {}

/// `isinstance(e, Point)`.
pub fn is_point(e: &Expr) -> bool {
    e.is_a(Tag::Point)
}

/// `Point(*coords)`.
pub fn point(coords: &[Expr]) -> Expr {
    new(&crate::containers::tuple(coords.to_vec()), None, None)
}

/// `Point(x, y)`.
pub fn point2(x: &Expr, y: &Expr) -> Expr {
    point(&[x.clone(), y.clone()])
}

/// `Point(x, y, z)`.
pub fn point3(x: &Expr, y: &Expr, z: &Expr) -> Expr {
    point(&[x.clone(), y.clone(), z.clone()])
}

/// `Point(coords, dim=dim, evaluate=evaluate)`: `coords` is a `Point`, or a
/// `Tuple` of coordinates. (`on_morph` is 'ignore'.)
pub fn new(_coords: &Expr, _dim: Option<usize>, _evaluate: Option<bool>) -> Expr {
    not_ported("Point")
}

/// `p.x`.
pub fn x(p: &Expr) -> Expr {
    p.arg(0).clone()
}

/// `p.y`.
pub fn y(p: &Expr) -> Expr {
    p.arg(1).clone()
}

/// `p.z`.
pub fn z(p: &Expr) -> Expr {
    p.arg(2).clone()
}

/// `p + other`: another point or its coordinates.
pub fn add(_p: &Expr, _other: &Expr) -> Expr {
    not_ported("Point.__add__")
}

/// `p - other`.
pub fn sub(_p: &Expr, _other: &Expr) -> Expr {
    not_ported("Point.__sub__")
}

/// `p * factor`.
pub fn mul(_p: &Expr, _factor: &Expr) -> Expr {
    not_ported("Point.__mul__")
}

/// `p / divisor`.
pub fn div(_p: &Expr, _divisor: &Expr) -> Expr {
    not_ported("Point.__truediv__")
}

/// `-p`.
pub fn neg(_p: &Expr) -> Expr {
    not_ported("Point.__neg__")
}

/// `abs(p)`.
pub fn abs(_p: &Expr) -> Expr {
    not_ported("Point.__abs__")
}

/// `Point._normalize_dimension(*points)`.
pub fn normalize_dimension(_points: &[Expr]) -> Vec<Expr> {
    not_ported("Point._normalize_dimension")
}

/// `Point.affine_rank(*points)`.
pub fn affine_rank(_points: &[Expr]) -> i64 {
    not_ported("Point.affine_rank")
}

/// `Point.are_coplanar(*points)`.
pub fn are_coplanar(_points: &[Expr]) -> bool {
    not_ported("Point.are_coplanar")
}

/// `p.distance(other)`: `other` any entity, or coordinates.
pub fn distance(_p: &Expr, _other: &Expr) -> Expr {
    not_ported("Point.distance")
}

/// `p.dot(q)`.
pub fn dot(_p: &Expr, _q: &Expr) -> Expr {
    not_ported("Point.dot")
}

/// `p.is_zero`.
pub fn is_zero(_p: &Expr) -> Option<bool> {
    not_ported("Point.is_zero")
}

/// `Point.is_collinear(*points)`.
pub fn is_collinear(_points: &[Expr]) -> bool {
    not_ported("Point.is_collinear")
}

/// `Point.is_concyclic(*points)`.
pub fn is_concyclic(_points: &[Expr]) -> bool {
    not_ported("Point.is_concyclic")
}

/// `p.is_scalar_multiple(q)`.
pub fn is_scalar_multiple(_p: &Expr, _q: &Expr) -> bool {
    not_ported("Point.is_scalar_multiple")
}

/// `p.midpoint(q)`.
pub fn midpoint(_p: &Expr, _q: &Expr) -> Expr {
    not_ported("Point.midpoint")
}

/// `p.origin`.
pub fn origin(_p: &Expr) -> Expr {
    not_ported("Point.origin")
}

/// `p.orthogonal_direction`.
pub fn orthogonal_direction(_p: &Expr) -> Expr {
    not_ported("Point.orthogonal_direction")
}

/// `Point.project(a, b)`.
pub fn project(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("Point.project")
}

/// `p.taxicab_distance(q)`.
pub fn taxicab_distance(_p: &Expr, _q: &Expr) -> Expr {
    not_ported("Point.taxicab_distance")
}

/// `p.canberra_distance(q)`.
pub fn canberra_distance(_p: &Expr, _q: &Expr) -> Expr {
    not_ported("Point.canberra_distance")
}

/// `p.unit`.
pub fn unit(_p: &Expr) -> Expr {
    not_ported("Point.unit")
}

/// `Point3D.translate(x, y, z)`. (In the plane: `entity::translate`.)
pub fn translate3(_p: &Expr, _x: &Expr, _y: &Expr, _z: &Expr) -> Expr {
    not_ported("Point3D.translate")
}

/// `Point3D.scale(x, y, z, pt)`. (In the plane: `entity::scale`.)
pub fn scale3(_p: &Expr, _x: &Expr, _y: &Expr, _z: &Expr, _pt: Option<&Expr>) -> Expr {
    not_ported("Point3D.scale")
}

/// `p.direction_ratio(q)`.
pub fn direction_ratio(_p: &Expr, _q: &Expr) -> [Expr; 3] {
    not_ported("Point3D.direction_ratio")
}
