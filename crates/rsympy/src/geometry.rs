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
//! [`call`](crate::call) and [`call_method`](crate::call_method) reach the
//! rest: `call("Polygon", points)`, `call_method(circle, "tangent_lines", ...)`.

use rsympy_core::Expr;

use crate::calc::exprs;
use crate::error::Result;
use crate::value::{Value, attribute, call, call_expr, call_method};

macro_rules! figures {
    ($($(#[$doc:meta])* $name:ident $class:literal ($($arg:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name($($arg: impl Into<Expr>),*) -> Result<Expr> {
            call_expr($class, vec![$($arg.into().into()),*], vec![])
        }
    )*};
}
figures! {
    point "Point" (x, y);
    /// The line through two points.
    line "Line" (a, b);
    ray "Ray" (from, through);
    segment "Segment" (a, b);
    circle "Circle" (center, radius);
    /// A `Segment` or a `Point` if the three are on a line.
    triangle "Triangle" (a, b, c);
}

/// `Polygon(*corners)`.
pub fn polygon(corners: &[Expr]) -> Result<Expr> {
    call("Polygon", corners.iter().map(Value::from))?.into_expr()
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
    perimeter "perimeter";
    /// The length of a segment.
    length "length";
    midpoint "midpoint";
    /// The slope of a line; `oo` if it is vertical.
    slope "slope";
    /// The center of gravity of a polygon.
    centroid "centroid";
    circumcenter "circumcenter";
    incenter "incenter";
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

macro_rules! tests {
    ($($(#[$doc:meta])* $name:ident;)*) => {$(
        $(#[$doc])*
        pub fn $name(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<bool> {
            call_method(a.into(), stringify!($name), [b.into().into()])?.into_bool()
        }
    )*};
}
tests! {
    is_parallel;
    is_perpendicular;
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
    translate(x, y);
    /// Stretched by `x` and `y`, away from a point.
    scale(x, y, from);
}
