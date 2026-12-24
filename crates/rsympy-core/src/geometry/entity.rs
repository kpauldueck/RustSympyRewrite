//! `sympy.geometry.entity`: what every entity has, dispatched on its class.

use super::{curve, deps, ellipse, line, parabola, plane, point, polygon};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use crate::{basic, functions, ops, symbol};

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

/// `GeometryEntity` itself.
struct BaseClass;

impl Entity for BaseClass {
    fn rebuild(&self, e: &Expr, args: Vec<Expr>) -> Expr {
        crate::construct::raw(e.cls(), args)
    }
}

/// The methods of `type(e)`.
pub(crate) fn class(e: &Expr) -> &'static dyn Entity {
    match e.cls() {
        C::Point | C::Point2D | C::Point3D => &point::PointClass,
        _ if line::is_linear(e) => &line::LinearClass,
        C::Plane => &plane::PlaneClass,
        C::Ellipse | C::Circle => &ellipse::EllipseClass,
        C::Polygon | C::RegularPolygon | C::Triangle => &polygon::PolygonClass,
        C::Parabola => &parabola::ParabolaClass,
        C::Curve => &curve::CurveClass,
        C::GeometryEntity => &BaseClass,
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
pub(crate) fn default_encloses(e: &Expr, o: &Expr) -> Option<bool> {
    // (`all`, `and` and `not` of what `encloses_point` gives)
    let inside = |p: &Expr| encloses_point(e, p);
    if point::is_point(o) {
        return inside(o);
    } else if line::is_segment(o) {
        return Some(o.args().iter().all(|x| inside(x) == Some(true)));
    } else if line::is_ray(o) || line::is_line(o) {
        return Some(false);
    } else if o.is_a(Tag::Ellipse) {
        let c = class(o).center(o);
        let right = point::point2(&ops::add(c.arg(0), &class(o).hradius(o)), c.arg(1));
        for p in [&c, &right] {
            let v = inside(p);
            if v != Some(true) {
                return v;
            }
        }
        return Some(intersection(e, o).is_empty());
    } else if o.is_a(Tag::Polygon) {
        if o.is_cls(C::RegularPolygon) && inside(&class(o).center(o)) != Some(true) {
            return Some(false);
        }
        let v = class(o).vertices(o);
        return Some(v.iter().all(|v| inside(v) == Some(true)));
    }
    not_implemented("encloses")
}

/// `GeometryEntity.parameter_value`.
pub(crate) fn default_parameter_value(e: &Expr, other: &Expr, t: &Expr) -> Vec<(Expr, Expr)> {
    let other = if is_entity(other) {
        other.clone()
    } else {
        point::new(other, Some(ambient_dimension(e)), None)
    };
    if !point::is_point(&other) {
        raise(ErrorKind::ValueError, "other must be a point");
    }
    let parameter = symbol::dummy(Some("entity_dummy"), &[(crate::Fact::Real, true)]);
    let eqs = point::sub(&arbitrary_point(e, &parameter), &other);
    let Some(sol) = deps::solve_linear(eqs.args(), &[parameter]) else {
        raise(
            ErrorKind::ValueError,
            format!("Given point is not on {}", e.class_name()),
        );
    };
    vec![(t.clone(), sol[0].clone())]
}

/// `g.atoms(Point)`, in any order.
fn points_of(g: &Expr) -> Vec<Expr> {
    basic::atoms(g, &[basic::Pattern::Tag(Tag::Point)])
}

/// `GeometryEntity.reflect`.
pub(crate) fn default_reflect(g: &Expr, l: &Expr) -> Expr {
    let slope = line::slope(l);
    let one = s::one();
    let p1 = l.arg(0);
    let two = Expr::integer(2);
    let zero = s::zero();
    let reps: PyDict<Expr, Expr> = if slope.is_zero() == Some(true) {
        let v = point::y(p1);
        if !v.truthy() {
            // x-axis
            return scale(g, &one, &ops::neg(&one), None);
        }
        let shift = |p: &Expr| ops::mul(&two, &ops::sub(&v, p.arg(1)));
        points_of(g)
            .into_iter()
            .map(|p| (p.clone(), translate(&p, &zero, &shift(&p))))
            .collect()
    } else if slope.is_cls(C::Infinity) {
        let v = point::x(p1);
        if !v.truthy() {
            // y-axis
            return scale(g, &ops::neg(&one), &one, None);
        }
        let shift = |p: &Expr| ops::mul(&two, &ops::sub(&v, p.arg(0)));
        points_of(g)
            .into_iter()
            .map(|p| (p.clone(), translate(&p, &shift(&p), &zero)))
            .collect()
    } else {
        // (every entity has a `reflect`)
        if let Some(reps) = reflect_rational(&points_of(g), l) {
            return g.xreplace(&reps);
        }
        let a = functions::call(C::Atan, vec![slope]);
        let c = line::coefficients(l);
        let d = ops::div(&ops::neg(&c[2]), &c[1]); // y-intercept
        let o = point::point(&[zero.clone(), zero.clone()]);
        // apply the transform to a single point
        let [x, y] = [0, 1].map(|_| symbol::dummy(Some("entity_dummy"), &[]));
        let xf = point::point2(&x, &y);
        let xf = translate(&xf, &zero, &ops::neg(&d));
        let xf = rotate(&xf, &ops::neg(&a), Some(&o));
        let xf = scale(&xf, &one, &ops::neg(&one), None);
        let xf = translate(&rotate(&xf, &a, Some(&o)), &zero, &d);
        // replace every point using that transform
        points_of(g)
            .into_iter()
            .map(|p| {
                let rule = [(x.clone(), point::x(&p)), (y.clone(), point::y(&p))];
                (p, xf.xreplace(&rule.into_iter().collect()))
            })
            .collect()
    };
    g.xreplace(&reps)
}

/// The images of `points` in the line `l`, if all their coordinates are
/// rational: the surds of the rotations cancel, whatever form `simplify` gives
/// the steps between.
fn reflect_rational(points: &[Expr], l: &Expr) -> Option<PyDict<Expr, Expr>> {
    let rational = |v: &[Expr]| v.iter().all(Expr::is_Rational);
    let [a, b, c] = line::coefficients(l);
    if !rational(&[a.clone(), b.clone(), c.clone()]) || !points.iter().all(|p| rational(p.args())) {
        return None;
    }
    let norm = a.powi(2) + b.powi(2);
    let image = |p: &Expr| {
        let (x, y) = (p.arg(0), p.arg(1));
        let t = Expr::integer(2) * (&a * x + &b * y + &c) / &norm;
        point::point2(&(x - &a * &t), &(y - &b * &t))
    };
    Some(points.iter().map(|p| (p.clone(), image(p))).collect())
}

/// `GeometryEntity.rotate`.
pub(crate) fn default_rotate(e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
    map_entities(e, |a| rotate(a, angle, pt))
}

/// `GeometryEntity.scale`.
pub(crate) fn default_scale(e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
    if let Some(pt) = pt.filter(|p| p.truthy()) {
        let pt = point::new(pt, Some(2), None);
        let m = point::neg(&pt);
        let e = scale(&translate(e, m.arg(0), m.arg(1)), x, y, None);
        return translate(&e, pt.arg(0), pt.arg(1));
    }
    // if this fails, override this class
    let one = |a: &Expr| {
        if !is_entity(a) {
            no_attribute(a, "scale");
        }
        scale(a, x, y, None)
    };
    e.func(e.args().iter().map(one).collect())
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

/// `Set._eval_evalf`, which the entities that are sets have.
pub(crate) fn default_eval_evalf(e: &Expr, prec: i64) -> Expr {
    crate::sets::eval_evalf(e, prec)
}

/// `GeometryEntity._eval_subs`.
pub(crate) fn default_eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    if !point::is_sequence(old) && !point::is_sequence(new) {
        return None;
    }
    let dim = e.is_cls(C::Point3D).then_some(3);
    let old = point::new(old, dim, None);
    let new = point::new(new, dim, None);
    if *e == old {
        return Some(new);
    }
    // `self._subs(old, new)` comes back here, for ever
    raise(
        ErrorKind::RecursionError,
        "maximum recursion depth exceeded",
    )
}

// ---------------------------------------------------------------------------
// GeometrySet: the rules for sets

/// `union_sets(self, o)`: `None`, or the union.
pub(crate) fn union_sets(e: &Expr, o: &Expr) -> Option<Expr> {
    // if its a FiniteSet, merge any points
    // we contain and return a union with the rest
    if crate::sets::is_finite_flag(o) {
        let rest: Vec<Expr> = o
            .args()
            .iter()
            .filter(|p| !set_contains(e, p))
            .cloned()
            .collect();
        if rest.len() == o.args().len() {
            return None;
        }
        return Some(crate::sets::union(vec![
            e.clone(),
            crate::sets::finite_set(rest),
        ]));
    }
    set_contains(e, o).then(|| e.clone())
}

/// `intersection_sets(self, o)`.
pub(crate) fn intersection_sets(e: &Expr, o: &Expr) -> Option<Expr> {
    let inter = catch_kind(ErrorKind::NotImplementedError, || {
        // if o is a FiniteSet, find the intersection directly
        // to avoid infinite recursion
        if crate::sets::is_finite_flag(o) {
            let v = o.args().iter().filter(|p| class(e).contains_method(e, p));
            crate::sets::finite_set(v.cloned().collect())
                .args()
                .to_vec()
        } else {
            intersection(e, o)
        }
    })?;
    // put the points in a FiniteSet
    let (points, mut rest): (Vec<Expr>, Vec<Expr>) = inter.into_iter().partition(point::is_point);
    rest.push(crate::sets::finite_set(points));
    Some(crate::sets::union(rest))
}

/// `GeometrySet._contains(other)`.
pub(crate) fn set_contains(e: &Expr, o: &Expr) -> bool {
    if crate::sets::is_finite_flag(o) {
        return o.args().iter().all(|i| contains(e, i));
    }
    contains(e, o)
}
