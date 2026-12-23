//! `sympy.geometry.line`.

use super::entity::Entity;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::Tag;

/// The methods of the `LinearEntity` classes.
pub(crate) struct LinearClass;

impl Entity for LinearClass {}

/// `isinstance(e, LinearEntity)`.
pub fn is_linear(e: &Expr) -> bool {
    e.is_a(Tag::LinearEntity)
}

/// `isinstance(e, Line)`.
pub fn is_line(e: &Expr) -> bool {
    e.is_a(Tag::Line)
}

/// `isinstance(e, Ray)`.
pub fn is_ray(e: &Expr) -> bool {
    e.is_a(Tag::Ray)
}

/// `isinstance(e, Segment)`.
pub fn is_segment(e: &Expr) -> bool {
    e.is_a(Tag::Segment)
}

/// `Line(p1, p2)`.
pub fn line(_p1: &Expr, _p2: &Expr) -> Expr {
    not_ported("Line")
}

/// `Line(p1, slope=slope)`.
pub fn line_slope(_p1: &Expr, _slope: &Expr) -> Expr {
    not_ported("Line")
}

/// `Ray(p1, p2)`.
pub fn ray(_p1: &Expr, _p2: &Expr) -> Expr {
    not_ported("Ray")
}

/// `Ray(p1, angle=angle)`.
pub fn ray_angle(_p1: &Expr, _angle: &Expr) -> Expr {
    not_ported("Ray")
}

/// `Segment(p1, p2)`: a `Point` if they are equal.
pub fn segment(_p1: &Expr, _p2: &Expr) -> Expr {
    not_ported("Segment")
}

/// `l.p1`.
pub fn p1(l: &Expr) -> &Expr {
    l.arg(0)
}

/// `l.p2`.
pub fn p2(l: &Expr) -> &Expr {
    l.arg(1)
}

/// `l.contains(other)`.
pub fn contains(_l: &Expr, _other: &Expr) -> Option<bool> {
    not_ported("LinearEntity.contains")
}

/// `l.direction`.
pub fn direction(_l: &Expr) -> Expr {
    not_ported("LinearEntity.direction")
}

/// `l.length`.
pub fn length(_l: &Expr) -> Expr {
    not_ported("LinearEntity.length")
}

/// `l.slope`.
pub fn slope(_l: &Expr) -> Expr {
    not_ported("LinearEntity2D.slope")
}

/// `Line2D.coefficients`.
pub fn coefficients(_l: &Expr) -> [Expr; 3] {
    not_ported("Line2D.coefficients")
}

/// `Line2D.equation(x, y)`: Symbols, or `Str`s with their names.
pub fn equation(_l: &Expr, _x: &Expr, _y: &Expr) -> Expr {
    not_ported("Line2D.equation")
}

/// `l1.angle_between(l2)`.
pub fn angle_between(_l1: &Expr, _l2: &Expr) -> Expr {
    not_ported("LinearEntity.angle_between")
}

/// `l1.smallest_angle_between(l2)`.
pub fn smallest_angle_between(_l1: &Expr, _l2: &Expr) -> Expr {
    not_ported("LinearEntity.smallest_angle_between")
}

/// `Ray2D.closing_angle(r2)`.
pub fn closing_angle(_r1: &Expr, _r2: &Expr) -> Expr {
    not_ported("Ray2D.closing_angle")
}

/// `l1.is_parallel(l2)`.
pub fn is_parallel(_l1: &Expr, _l2: &Expr) -> bool {
    not_ported("LinearEntity.is_parallel")
}

/// `l1.is_perpendicular(l2)`.
pub fn is_perpendicular(_l1: &Expr, _l2: &Expr) -> Option<bool> {
    not_ported("LinearEntity.is_perpendicular")
}

/// `l.parallel_line(p)`.
pub fn parallel_line(_l: &Expr, _p: &Expr) -> Expr {
    not_ported("LinearEntity.parallel_line")
}

/// `l.perpendicular_line(p)`.
pub fn perpendicular_line(_l: &Expr, _p: &Expr) -> Expr {
    not_ported("LinearEntity.perpendicular_line")
}

/// `l.perpendicular_segment(p)`.
pub fn perpendicular_segment(_l: &Expr, _p: &Expr) -> Expr {
    not_ported("LinearEntity.perpendicular_segment")
}

/// `Segment.perpendicular_bisector(p)`.
pub fn perpendicular_bisector(_l: &Expr, _p: Option<&Expr>) -> Expr {
    not_ported("Segment.perpendicular_bisector")
}

/// `Segment.midpoint`.
pub fn midpoint(_l: &Expr) -> Expr {
    not_ported("Segment.midpoint")
}

/// `l.projection(other)`.
pub fn projection(_l: &Expr, _other: &Expr) -> Expr {
    not_ported("LinearEntity.projection")
}

/// `l.bisectors(other)`.
pub fn bisectors(_l: &Expr, _other: &Expr) -> Vec<Expr> {
    not_ported("LinearEntity.bisectors")
}
