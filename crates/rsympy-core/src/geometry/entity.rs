//! `sympy.geometry.entity`: what every entity has, dispatched on its class.

use super::{curve, ellipse, line, parabola, plane, point, polygon};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// The methods of `GeometryEntity`, with its bodies as defaults; each class
/// overrides what it does in SymPy. Call the functions of this module, which
/// dispatch.
///
/// Points among the arguments (`p`, `pt`) are `Point` nodes or `Tuple`s of
/// coordinates; `other`/`o` is an entity (or, where SymPy converts, a `Tuple`).
pub(crate) trait Entity: Sync {
    /// `self.func(*args)`.
    fn rebuild(&self, e: &Expr, _args: Vec<Expr>) -> Expr {
        not_ported(format!("{}.func(*args)", e.class_name()))
    }
    /// `o in self` (`__contains__`).
    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        default_contains(e, o)
    }
    /// `self.ambient_dimension`.
    fn ambient_dimension(&self, _e: &Expr) -> usize {
        not_implemented("ambient_dimension")
    }
    /// `self.bounds`: (xmin, ymin, xmax, ymax).
    fn bounds(&self, _e: &Expr) -> [Expr; 4] {
        not_implemented("bounds")
    }
    /// `self.encloses_point(p)`.
    fn encloses_point(&self, e: &Expr, _p: &Expr) -> Option<bool> {
        no_attribute(e, "encloses_point")
    }
    /// `self.encloses(o)`.
    fn encloses(&self, e: &Expr, o: &Expr) -> Option<bool> {
        default_encloses(e, o)
    }
    /// `self.equals(o)`.
    fn equals(&self, e: &Expr, o: &Expr) -> Option<bool> {
        Some(e == o)
    }
    /// `self.intersection(o)`.
    fn intersection(&self, _e: &Expr, _o: &Expr) -> Vec<Expr> {
        not_implemented("intersection")
    }
    /// `self.is_similar(other)`.
    fn is_similar(&self, _e: &Expr, _other: &Expr) -> bool {
        not_implemented("is_similar")
    }
    /// `self.distance(o)`.
    fn distance(&self, e: &Expr, _o: &Expr) -> Expr {
        no_attribute(e, "distance")
    }
    /// `self.arbitrary_point(parameter)`: `parameter` is a Symbol, or a `Str`.
    fn arbitrary_point(&self, e: &Expr, _parameter: &Expr) -> Expr {
        no_attribute(e, "arbitrary_point")
    }
    /// `self.parameter_value(other, t)`: `(t, value)` pairs.
    fn parameter_value(&self, e: &Expr, other: &Expr, t: &Expr) -> Vec<(Expr, Expr)> {
        default_parameter_value(e, other, t)
    }
    /// `self.reflect(line)`.
    fn reflect(&self, e: &Expr, line: &Expr) -> Expr {
        default_reflect(e, line)
    }
    /// `self.rotate(angle, pt)`.
    fn rotate(&self, e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
        default_rotate(e, angle, pt)
    }
    /// `self.scale(x, y, pt)`.
    fn scale(&self, e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
        default_scale(e, x, y, pt)
    }
    /// `self.translate(x, y)`.
    fn translate(&self, e: &Expr, x: &Expr, y: &Expr) -> Expr {
        default_translate(e, x, y)
    }
    /// `self.vertices` (polygons).
    fn vertices(&self, e: &Expr) -> Vec<Expr> {
        no_attribute(e, "vertices")
    }
    /// `self.area` (polygons, ellipses).
    fn area(&self, e: &Expr) -> Expr {
        no_attribute(e, "area")
    }
    /// `self.centroid` (polygons).
    fn centroid(&self, e: &Expr) -> Expr {
        no_attribute(e, "centroid")
    }
    /// `self.center` (ellipses, regular polygons).
    fn center(&self, e: &Expr) -> Expr {
        no_attribute(e, "center")
    }
    /// `self.hradius` (ellipses).
    fn hradius(&self, e: &Expr) -> Expr {
        no_attribute(e, "hradius")
    }
    /// `self.contains(o)`, the method (as a truth value): `Set.contains`
    /// but for the linear entities.
    fn contains_method(&self, e: &Expr, o: &Expr) -> bool {
        self.contains(e, o)
    }
    /// `self._eval_evalf(prec)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        default_eval_evalf(e, prec)
    }
    /// `self._eval_subs(old, new)`.
    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        default_eval_subs(e, old, new)
    }
    /// `self.free_symbols` (in any order, without repeats).
    fn free_symbols(&self, e: &Expr) -> Vec<Expr> {
        crate::sets::unique(e.args().iter().flat_map(Expr::free_symbols))
    }
    /// `StrPrinter`'s text for `self`: `None` for `GeometryEntity.__str__`.
    fn sstr(&self, _e: &Expr) -> Option<String> {
        None
    }
}

/// The methods of `type(e)`.
pub(crate) fn class(e: &Expr) -> &'static dyn Entity {
    match e.cls() {
        C::Point | C::Point2D | C::Point3D => &point::PointClass,
        C::Line2D | C::Ray2D | C::Segment2D | C::Line3D | C::Ray3D | C::Segment3D => {
            &line::LinearClass
        }
        C::Plane => &plane::PlaneClass,
        C::Ellipse | C::Circle => &ellipse::EllipseClass,
        C::Polygon | C::RegularPolygon | C::Triangle => &polygon::PolygonClass,
        C::Parabola => &parabola::ParabolaClass,
        C::Curve => &curve::CurveClass,
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object is no GeometryEntity", e.class_name()),
        ),
    }
}

/// `isinstance(e, GeometryEntity)`.
pub fn is_entity(e: &Expr) -> bool {
    e.is_a(Tag::GeometryEntity)
}

pub(crate) fn not_implemented(what: &str) -> ! {
    raise(ErrorKind::NotImplementedError, what.to_string())
}

pub(crate) fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

/// `o in e`.
pub fn contains(e: &Expr, o: &Expr) -> bool {
    class(e).contains(e, o)
}

/// `e.ambient_dimension`.
pub fn ambient_dimension(e: &Expr) -> usize {
    class(e).ambient_dimension(e)
}

/// `e.bounds`.
pub fn bounds(e: &Expr) -> [Expr; 4] {
    class(e).bounds(e)
}

/// `e.encloses_point(p)`.
pub fn encloses_point(e: &Expr, p: &Expr) -> Option<bool> {
    class(e).encloses_point(e, p)
}

/// `e.encloses(o)`.
pub fn encloses(e: &Expr, o: &Expr) -> Option<bool> {
    class(e).encloses(e, o)
}

/// `e.equals(o)`.
pub fn equals(e: &Expr, o: &Expr) -> Option<bool> {
    class(e).equals(e, o)
}

/// `e.intersection(o)`: the method (`util::intersection` is the function).
pub fn intersection(e: &Expr, o: &Expr) -> Vec<Expr> {
    class(e).intersection(e, o)
}

/// `e.is_similar(other)`.
pub fn is_similar(e: &Expr, other: &Expr) -> bool {
    class(e).is_similar(e, other)
}

/// `e.distance(o)`.
pub fn distance(e: &Expr, o: &Expr) -> Expr {
    class(e).distance(e, o)
}

/// `e.arbitrary_point(parameter)`: a Symbol, or a `Str` with its name.
pub fn arbitrary_point(e: &Expr, parameter: &Expr) -> Expr {
    class(e).arbitrary_point(e, parameter)
}

/// `e.parameter_value(other, t)`.
pub fn parameter_value(e: &Expr, other: &Expr, t: &Expr) -> Vec<(Expr, Expr)> {
    class(e).parameter_value(e, other, t)
}

/// `e.reflect(line)`.
pub fn reflect(e: &Expr, line: &Expr) -> Expr {
    class(e).reflect(e, line)
}

/// `e.rotate(angle, pt)`.
pub fn rotate(e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
    class(e).rotate(e, angle, pt)
}

/// `e.scale(x, y, pt)`.
pub fn scale(e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
    class(e).scale(e, x, y, pt)
}

/// `e.translate(x, y)`.
pub fn translate(e: &Expr, x: &Expr, y: &Expr) -> Expr {
    class(e).translate(e, x, y)
}

/// `GeometryEntity.__contains__`.
pub(crate) fn default_contains(e: &Expr, o: &Expr) -> bool {
    if e.cls() == o.cls() {
        return e == o;
    }
    not_implemented("__contains__")
}

/// `GeometryEntity.encloses`.
pub(crate) fn default_encloses(_e: &Expr, _o: &Expr) -> Option<bool> {
    not_ported("GeometryEntity.encloses")
}

/// `GeometryEntity.parameter_value`.
pub(crate) fn default_parameter_value(_e: &Expr, _other: &Expr, _t: &Expr) -> Vec<(Expr, Expr)> {
    not_ported("GeometryEntity.parameter_value")
}

/// `GeometryEntity.reflect`.
pub(crate) fn default_reflect(_e: &Expr, _line: &Expr) -> Expr {
    not_ported("GeometryEntity.reflect")
}

/// `GeometryEntity.rotate`.
pub(crate) fn default_rotate(e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
    map_entities(e, |a| rotate(a, angle, pt))
}

/// `GeometryEntity.scale`.
pub(crate) fn default_scale(_e: &Expr, _x: &Expr, _y: &Expr, _pt: Option<&Expr>) -> Expr {
    not_ported("GeometryEntity.scale")
}

/// `GeometryEntity.translate`.
pub(crate) fn default_translate(e: &Expr, x: &Expr, y: &Expr) -> Expr {
    map_entities(e, |a| translate(a, x, y))
}

/// `e.func(*[f(a) if isinstance(a, GeometryEntity) else a for a in e.args])`.
fn map_entities(e: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    e.func(
        e.args()
            .iter()
            .map(|a| if is_entity(a) { f(a) } else { a.clone() })
            .collect(),
    )
}

/// `EvalfMixin`'s `_eval_evalf` for an entity.
pub(crate) fn default_eval_evalf(_e: &Expr, _prec: i64) -> Expr {
    not_ported("GeometryEntity._eval_evalf")
}

/// `GeometryEntity._eval_subs`.
pub(crate) fn default_eval_subs(_e: &Expr, _old: &Expr, _new: &Expr) -> Option<Expr> {
    not_ported("GeometryEntity._eval_subs")
}
