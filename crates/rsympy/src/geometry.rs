//! Plane geometry (`sympy.geometry`): figures are expressions too, so
//! [`latex`](crate::latex), [`subs`](crate::subs) and
//! [`equivalent`](crate::equivalent) work with their measures.
//!
//! ```
//! use rsympy::geometry::{angle, distance, incenter, point, triangle};
//!
//! let [a, b, c] = [point(0, 0)?, point(3, 0)?, point(0, 4)?];
//! assert_eq!(distance(&b, &c)?, 5.into());
//! assert_eq!(angle(&b, &a, &c)?.to_string(), "pi/2");
//! assert_eq!(incenter(triangle(a, b, c)?)?, point(1, 1)?);
//! # Ok::<(), rsympy::Error>(())
//! ```
//!
//! [`call`] and [`call_method`] reach the
//! rest: `call("Ellipse", ...)`, `call_method(line, "perpendicular_line", ...)`.

use rsympy_core::Expr;

use crate::calc::{exprs, pairs};
use crate::error::Result;
use crate::value::{attribute, call, call_expr, call_method, values};

macro_rules! figures {
    ($($(#[$doc:meta])* $name:ident $class:literal ($($arg:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name($($arg: impl Into<Expr>),*) -> Result<Expr> {
            call_expr($class, vec![$($arg.into().into()),*], vec![])
        }
    )*};
}
figures! {
    /// The point (x, y).
    point "Point" (x, y);
    /// The line through two points.
    line "Line" (a, b);
    /// The half line from a point through another one.
    ray "Ray" (from, through);
    /// The part of a line between two points.
    segment "Segment" (a, b);
    /// From its center and radius.
    circle "Circle" (center, radius);
    /// A `Segment` or a `Point` if the three are on a line.
    triangle "Triangle" (a, b, c);
}

/// `Polygon(*corners)`.
pub fn polygon(corners: impl IntoIterator<Item = impl Into<Expr>>) -> Result<Expr> {
    call("Polygon", values(corners))?.into_expr()
}

macro_rules! measures {
    ($($(#[$doc:meta])* $name:ident $attribute:literal;)*) => {$(
        $(#[$doc])*
        pub fn $name(figure: impl Into<Expr>) -> Result<Expr> {
            attribute(figure.into(), $attribute)?.into_expr()
        }
    )*};
}
measures! {
    /// The area; negative for a polygon whose corners go clockwise.
    area "area";
    /// The length around a triangle or polygon.
    perimeter "perimeter";
    /// The length of a segment.
    length "length";
    /// The middle of a segment.
    midpoint "midpoint";
    /// The slope of a line; `oo` if it is vertical.
    slope "slope";
    /// The center of gravity of a polygon.
    centroid "centroid";
    /// The center of the circle through the corners of a triangle.
    circumcenter "circumcenter";
    /// The center of the circle that touches the sides of a triangle.
    incenter "incenter";
    /// Where the heights of a triangle meet.
    orthocenter "orthocenter";
}

/// From a point to another one or to a line.
pub fn distance(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
    call_method(a.into(), "distance", [b.into().into()])?.into_expr()
}

/// The angle at `vertex` between the ways to `a` and to `b`, from 0 to π.
pub fn angle(a: impl Into<Expr>, vertex: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
    let vertex = vertex.into();
    let (a, b) = (ray(&vertex, a)?, ray(vertex, b)?);
    call_method(a, "angle_between", [b.into()])?.into_expr()
}

/// The points, segments, ... that the two have in common.
pub fn intersection(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Vec<Expr>> {
    exprs(call_method(a.into(), "intersection", [b.into().into()])?)
}

/// The one or two lines through a point that touch the circle; none if the
/// point is inside.
pub fn tangent_lines(circle: impl Into<Expr>, through: impl Into<Expr>) -> Result<Vec<Expr>> {
    let through = through.into().into();
    exprs(call_method(circle.into(), "tangent_lines", [through])?)
}

/// `Eq(..., 0)` without the `Eq`: what is 0 in the points (x, y) of a line or
/// a circle.
///
/// ```
/// # use rsympy::geometry::{circle, equation, point};
/// let e = equation(circle(point(1, 0)?, 2)?)?;
/// assert_eq!(e.to_string(), "y**2 + (x - 1)**2 - 4");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn equation(figure: impl Into<Expr>) -> Result<Expr> {
    call_method(figure.into(), "equation", [])?.into_expr()
}

/// Every corner of a triangle with the segment from it to the middle of the
/// opposite side.
///
/// ```
/// # use rsympy::geometry::{medians, point, segment, triangle};
/// let (a, b, c) = (point(0, 0)?, point(4, 0)?, point(0, 2)?);
/// let all = medians(triangle(&a, b, c)?)?;
/// assert_eq!(all[0], (a.clone(), segment(a, point(2, 1)?)?));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn medians(triangle: impl Into<Expr>) -> Result<Vec<(Expr, Expr)>> {
    pairs(attribute(triangle.into(), "medians")?)
}

/// Every corner of a triangle with its height on the opposite side.
pub fn altitudes(triangle: impl Into<Expr>) -> Result<Vec<(Expr, Expr)>> {
    pairs(attribute(triangle.into(), "altitudes")?)
}

/// Every corner of a triangle with the segment that halves its angle.
pub fn bisectors(triangle: impl Into<Expr>) -> Result<Vec<(Expr, Expr)>> {
    pairs(call_method(triangle.into(), "bisectors", [])?)
}

macro_rules! tests {
    ($($(#[$doc:meta])* $name:ident;)*) => {$(
        $(#[$doc])*
        pub fn $name(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<bool> {
            call_method(a.into(), stringify!($name), [b.into().into()])?.into_bool()
        }
    )*};
}
tests! {
    /// Whether two lines, rays or segments are parallel.
    is_parallel;
    /// Whether two lines, rays or segments are at a right angle.
    is_perpendicular;
    /// Whether two figures have the same shape, in any size.
    is_similar;
}

macro_rules! moves {
    ($($(#[$doc:meta])* $name:ident ($($arg:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name(figure: impl Into<Expr>, $($arg: impl Into<Expr>),*) -> Result<Expr> {
            call_method(figure.into(), stringify!($name), [$($arg.into().into()),*])?.into_expr()
        }
    )*};
}
moves! {
    /// The mirror image in a line.
    reflect(line);
    /// Turned counterclockwise about a point.
    rotate(angle, about);
    /// Moved by `x` to the right and `y` up.
    translate(x, y);
    /// Stretched by `x` and `y`, away from a point.
    scale(x, y, from);
}
