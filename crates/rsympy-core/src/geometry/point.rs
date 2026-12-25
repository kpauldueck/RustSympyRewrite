//! `sympy.geometry.point`.

use super::deps::{self, simplify, sqrt};
use super::entity::{self, Entity, is_entity};
use crate::add::add as add_n;
use crate::containers::tuple;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

/// The methods of `Point`, `Point2D` and `Point3D`.
pub(crate) struct PointClass;

impl Entity for PointClass {
    /// `Point.__new__`, `Point2D.__new__`, `Point3D.__new__` of the
    /// coordinates.
    fn rebuild(&self, e: &Expr, args: Vec<Expr>) -> Expr {
        construct(e.cls(), &coords_of(&args), None, None)
    }

    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        if e.is_cls(C::Point) {
            e.args().contains(o)
        } else {
            o == e
        }
    }

    fn ambient_dimension(&self, e: &Expr) -> usize {
        e.args().len()
    }

    fn bounds(&self, e: &Expr) -> [Expr; 4] {
        if !e.is_cls(C::Point2D) {
            entity::not_implemented("bounds");
        }
        [x(e), y(e), x(e), y(e)]
    }

    fn equals(&self, e: &Expr, o: &Expr) -> Option<bool> {
        if !is_point(o) || e.args().len() != o.args().len() {
            return Some(false);
        }
        Some(
            e.args()
                .iter()
                .zip(o.args())
                .all(|(a, b)| deps::expr_equals(a, b) == Some(true)),
        )
    }

    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        let three = e.is_cls(C::Point3D);
        let o = if is_entity(o) {
            o.clone()
        } else {
            new(o, three.then_some(3), None)
        };
        if three && o.is_cls(C::Point3D) {
            return if *e == o { vec![e.clone()] } else { vec![] };
        }
        if !three && is_point(&o) {
            return point_intersection(e, &o);
        }
        if three && is_point(&o) {
            // Point2D.intersection(Point3D), and back
            let v = normalize_dimension(&[o.clone(), e.clone()]);
            if v[0] == o && v[0] == v[1] {
                return vec![o];
            }
            return vec![];
        }
        entity::intersection(&o, e)
    }

    fn distance(&self, e: &Expr, o: &Expr) -> Expr {
        distance(e, o)
    }

    fn rotate(&self, e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
        if !e.is_cls(C::Point2D) {
            return entity::default_rotate(e, angle, pt);
        }
        let (c, sn) = (
            call(C::Cos, vec![angle.clone()]),
            call(C::Sin, vec![angle.clone()]),
        );
        let pt = pt.map(|p| new(p, Some(2), None));
        let mut rv = e.clone();
        if let Some(pt) = &pt {
            rv = sub(&rv, pt);
        }
        let (x, y) = (x(&rv), y(&rv));
        rv = point2(
            &ops::sub(&ops::mul(&c, &x), &ops::mul(&sn, &y)),
            &ops::add(&ops::mul(&sn, &x), &ops::mul(&c, &y)),
        );
        match &pt {
            Some(pt) => add(&rv, pt),
            None => rv,
        }
    }

    fn scale(&self, e: &Expr, sx: &Expr, sy: &Expr, pt: Option<&Expr>) -> Expr {
        match e.cls() {
            C::Point3D => scale3(e, sx, sy, &s::one(), pt),
            C::Point2D => match pt.filter(|p| p.truthy()) {
                Some(pt) => {
                    let pt = new(pt, Some(2), None);
                    let m = neg(&pt);
                    let e = entity::translate(e, m.arg(0), m.arg(1));
                    let e = entity::scale(&e, sx, sy, None);
                    entity::translate(&e, pt.arg(0), pt.arg(1))
                }
                None => point2(&ops::mul(&x(e), sx), &ops::mul(&y(e), sy)),
            },
            _ => entity::default_scale(e, sx, sy, pt),
        }
    }

    fn translate(&self, e: &Expr, dx: &Expr, dy: &Expr) -> Expr {
        match e.cls() {
            C::Point3D => translate3(e, dx, dy, &s::zero()),
            C::Point2D => point2(&ops::add(&x(e), dx), &ops::add(&y(e), dy)),
            _ => entity::default_translate(e, dx, dy),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        let dps = rsympy_mpf::prec_to_dps(prec);
        let coords = e.args().iter().map(|x| crate::evalf::evalf(x, dps));
        new(&tuple(coords.collect()), None, Some(false))
    }
}

/// `args[0] if len(args) == 1 else args`.
pub(crate) fn coords_of(args: &[Expr]) -> Expr {
    match args {
        [one] => one.clone(),
        _ => tuple(args.to_vec()),
    }
}

/// `isinstance(e, Point)`.
pub fn is_point(e: &Expr) -> bool {
    e.is_a(Tag::Point)
}

/// `Point(*coords)`.
pub fn point(coords: &[Expr]) -> Expr {
    new(&tuple(coords.to_vec()), None, None)
}

/// `Point(x, y)`.
pub fn point2(x: &Expr, y: &Expr) -> Expr {
    point(&[x.clone(), y.clone()])
}

/// `Point(x, y, z)`.
pub fn point3(x: &Expr, y: &Expr, z: &Expr) -> Expr {
    point(&[x.clone(), y.clone(), z.clone()])
}

/// `is_sequence(e)` for a SymPy object.
pub(crate) fn is_sequence(e: &Expr) -> bool {
    match e.cls() {
        C::Range | C::Dict => not_ported(format!("geometry: a {} as a sequence", e.class_name())),
        _ => e.is_cls(C::Tuple) || is_point(e),
    }
}

/// `on_morph` of `Point.__new__`: what to do when the dimension changes.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum OnMorph {
    Ignore,
    Warn,
    Error,
    Invalid,
}

/// `Point(coords, dim=dim, evaluate=evaluate)`: `coords` is a `Point`, or a
/// `Tuple` of coordinates. (`on_morph` is 'ignore'.)
pub fn new(coords: &Expr, dim: Option<usize>, evaluate: Option<bool>) -> Expr {
    new_morph(coords, dim, evaluate, OnMorph::Ignore)
}

/// `Point.__new__`.
pub(crate) fn new_morph(
    coords: &Expr,
    dim: Option<usize>,
    evaluate: Option<bool>,
    on_morph: OnMorph,
) -> Expr {
    let mut evaluate = evaluate.unwrap_or_else(crate::ctx::evaluate);
    if is_point(coords) {
        // even if we're mutating the dimension of a point, we
        // don't reevaluate its coordinates
        evaluate = false;
        if dim.is_none_or(|d| d == coords.args().len()) {
            return coords.clone();
        }
    }
    if !is_sequence(coords) {
        raise(
            ErrorKind::TypeError,
            format!(
                "Expecting sequence of coordinates, not `{}`",
                coords.class_name()
            ),
        );
    }
    let mut v = coords.args().to_vec();
    // A point where only `dim` is specified is initialized
    // to zeros.
    if v.is_empty()
        && let Some(d) = dim
    {
        v = vec![s::zero(); d];
    }
    let dim = dim.unwrap_or(v.len());
    if v.len() < 2 {
        raise(
            ErrorKind::ValueError,
            "Point requires 2 or more coordinates or keyword `dim` > 1.",
        );
    }
    if v.len() != dim {
        let message = || {
            let coords = crate::construct::raw(C::Tuple, v.clone());
            format!(
                "Dimension of {coords} needs to be changed from {} to {dim}.",
                v.len()
            )
        };
        match on_morph {
            OnMorph::Ignore => {}
            OnMorph::Warn => crate::warnings::warn(ErrorKind::UserWarning, message()),
            OnMorph::Error => raise(ErrorKind::ValueError, message()),
            OnMorph::Invalid => raise(
                ErrorKind::ValueError,
                "\non_morph value should be 'error', 'warn' or 'ignore'.",
            ),
        }
    }
    if v.iter().skip(dim).any(Expr::truthy) {
        raise(
            ErrorKind::ValueError,
            "Nonzero coordinates cannot be removed.",
        );
    }
    let imaginary = |a: &Expr| {
        if a.is_cls(C::Str) {
            // (None)
            entity::no_attribute(a, "is_number");
        }
        a.is_number() && !a.is_Rational() && call(C::Im, vec![a.clone()]).is_zero() == Some(false)
    };
    if v.iter().any(imaginary) {
        raise(
            ErrorKind::ValueError,
            "Imaginary coordinates are not permitted.",
        );
    }
    if !v.iter().all(|a| a.is_a(Tag::Expr)) {
        raise(
            ErrorKind::TypeError,
            "Coordinates must be valid SymPy expressions.",
        );
    }
    // pad with zeros appropriately
    v.resize(dim, s::zero());
    // Turn any Floats into rationals and simplify
    // any expressions before we instantiate
    if evaluate {
        v = v.iter().map(deps::rationalize).collect();
    }
    node(v)
}

/// The node of the class that has so many coordinates.
fn node(v: Vec<Expr>) -> Expr {
    let cls = match v.len() {
        2 => C::Point2D,
        3 => C::Point3D,
        _ => C::Point,
    };
    Expr::make(cls, Data::None, v)
}

/// `cls(coords, dim=dim, evaluate=evaluate)` for one of the three classes.
pub(crate) fn construct(cls: C, coords: &Expr, dim: Option<usize>, evaluate: Option<bool>) -> Expr {
    let dim = match cls {
        C::Point2D => Some(2),
        C::Point3D => Some(3),
        _ => dim,
    };
    new(coords, dim, evaluate)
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

/// `Point([f(a, b) for a, b in zip(p, q)], evaluate=False)` and the like.
fn unevaluated(v: Vec<Expr>) -> Expr {
    new(&tuple(v), None, Some(false))
}

/// `p + other`: another point or its coordinates.
pub fn add(p: &Expr, other: &Expr) -> Expr {
    if !is_point(p) {
        // (`Line.bisectors` adds a point to the common segment)
        raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for +: '{}' and '{}'",
                p.class_name(),
                other.class_name()
            ),
        );
    }
    let pair = catch_kind(ErrorKind::TypeError, || {
        normalize_dimension(&[p.clone(), new(other, None, Some(false))])
    });
    let Some(pair) = pair else {
        raise(
            ErrorKind::GeometryError,
            format!("Don't know how to add {other} and a Point object"),
        );
    };
    let sums = pair[0].args().iter().zip(pair[1].args());
    unevaluated(sums.map(|(a, b)| simplify(&ops::add(a, b))).collect())
}

/// `p - other`.
pub fn sub(p: &Expr, other: &Expr) -> Expr {
    // self + [-x for x in other]
    if !is_sequence(other) {
        if other.is_a(Tag::Set) && !is_entity(other) {
            not_ported("Point.__sub__ of a set");
        }
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", other.class_name()),
        );
    }
    add(p, &tuple(other.args().iter().map(ops::neg).collect()))
}

/// `p * factor`.
pub fn mul(p: &Expr, factor: &Expr) -> Expr {
    product_check(factor);
    unevaluated(
        p.args()
            .iter()
            .map(|x| simplify(&ops::mul(x, factor)))
            .collect(),
    )
}

/// `x*factor` for a factor that is a point: `Point.__rmul__` makes a point
/// of `x`'s product, which is no coordinate.
fn product_check(factor: &Expr) {
    if is_point(factor) {
        raise(
            ErrorKind::TypeError,
            "Coordinates must be valid SymPy expressions.",
        );
    }
}

/// `p / divisor`.
pub fn div(p: &Expr, divisor: &Expr) -> Expr {
    unevaluated(
        p.args()
            .iter()
            .map(|x| simplify(&ops::div(x, divisor)))
            .collect(),
    )
}

/// `-p`.
pub fn neg(p: &Expr) -> Expr {
    unevaluated(p.args().iter().map(ops::neg).collect())
}

/// `abs(p)`.
pub fn abs(p: &Expr) -> Expr {
    let origin = point(&vec![s::zero(); p.args().len()]);
    distance(&origin, p)
}

/// `Point._normalize_dimension(*points)`.
pub fn normalize_dimension(points: &[Expr]) -> Vec<Expr> {
    normalize_dimension_to(points, None)
}

/// `Point._normalize_dimension(*points, dim=dim)`.
pub(crate) fn normalize_dimension_to(points: &[Expr], dim: Option<usize>) -> Vec<Expr> {
    // if no dim was given, use the highest dimensional point
    let dim = dim.unwrap_or_else(|| {
        points
            .iter()
            .map(entity::ambient_dimension)
            .max()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "max() arg is an empty sequence"))
    });
    if points.iter().all(|i| entity::ambient_dimension(i) == dim) {
        return points.to_vec();
    }
    let morphed = |i| new_morph(i, Some(dim), None, OnMorph::Warn);
    points.iter().map(morphed).collect()
}

/// `[Point(i) for i in args]`, normalized.
fn normalized(args: &[Expr], dim: Option<usize>) -> Vec<Expr> {
    let points: Vec<Expr> = args.iter().map(|i| new(i, None, None)).collect();
    normalize_dimension_to(&points, dim)
}

/// `list(uniq(points))`.
fn uniq(points: Vec<Expr>) -> Vec<Expr> {
    crate::sets::unique(points)
}

/// `Point.affine_rank(*points)`.
pub fn affine_rank(args: &[Expr]) -> i64 {
    if args.is_empty() {
        return -1;
    }
    // make sure we're genuinely points
    // and translate every point to the origin
    let points = normalized(args, None);
    let rows = points[1..]
        .iter()
        .map(|i| sub(i, &points[0]).args().to_vec())
        .collect();
    deps::affine_rank(rows) as i64
}

/// `Point.are_coplanar(*points)`.
pub fn are_coplanar(points: &[Expr]) -> bool {
    are_coplanar_in(points, None)
}

/// `cls.are_coplanar(*points)`, for a class with that `_ambient_dimension`.
pub(crate) fn are_coplanar_in(points: &[Expr], dim: Option<usize>) -> bool {
    if points.len() <= 1 {
        return true;
    }
    let points = normalized(points, dim);
    // quick exit if we are in 2D
    if points[0].args().len() == 2 {
        return true;
    }
    affine_rank(&uniq(points)) <= 2
}

/// `p.distance(other)`: `other` any entity, or coordinates.
pub fn distance(p: &Expr, other: &Expr) -> Expr {
    let other = if is_entity(other) {
        other.clone()
    } else {
        new(other, Some(p.args().len()), None)
    };
    if is_point(&other) {
        let v = normalize_dimension(&[p.clone(), other]);
        let squares = v[0].args().iter().zip(v[1].args());
        return sqrt(&add_n(
            squares.map(|(a, b)| ops::sub(a, b).powi(2)).collect(),
        ));
    }
    // getattr(other, 'distance', None)
    catch_kind(ErrorKind::AttributeError, || entity::distance(&other, p)).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            format!(
                "distance between Point and {} is not defined",
                other.class_name()
            ),
        )
    })
}

/// `p.dot(q)`.
pub fn dot(p: &Expr, q: &Expr) -> Expr {
    let q = if is_sequence(q) {
        q.clone()
    } else {
        new(q, None, None) // raise the error via Point
    };
    add_n(
        p.args()
            .iter()
            .zip(q.args())
            .map(|(a, b)| ops::mul(a, b))
            .collect(),
    )
}

/// `p.is_zero`.
pub fn is_zero(p: &Expr) -> Option<bool> {
    let nonzero: Vec<Option<bool>> = p.args().iter().map(Expr::is_nonzero).collect();
    if nonzero.contains(&Some(true)) {
        Some(false)
    } else if nonzero.contains(&None) {
        None
    } else {
        Some(true)
    }
}

/// `Point.is_collinear(*points)`.
pub fn is_collinear(points: &[Expr]) -> bool {
    affine_rank(&uniq(normalized(points, None))) <= 1
}

/// `Point.is_concyclic(*points)`.
pub fn is_concyclic(points: &[Expr]) -> bool {
    let points = uniq(normalized(points, None));
    if affine_rank(&points) > 2 {
        return false;
    }
    let origin = &points[0];
    // points are concyclic if they are coplanar and
    // there is a point c so that ||p_i-c|| == ||p_j-c|| for all
    // i and j.  Rearranging this equation gives us the following
    // condition: the matrix `mat` must not a pivot in the last
    // column.
    let rows = points
        .iter()
        .map(|p| {
            let p = sub(p, origin);
            let mut row = p.args().to_vec();
            row.push(dot(&p, &p));
            row
        })
        .collect();
    let (_, pivots) = deps::rref(rows);
    !pivots.contains(&origin.args().len())
}

/// `p.is_scalar_multiple(q)`.
pub fn is_scalar_multiple(p: &Expr, q: &Expr) -> bool {
    let v = normalize_dimension(&[p.clone(), new(q, None, None)]);
    let (sa, o) = (v[0].args(), v[1].args());
    // 2d points happen a lot, so optimize this function call
    if sa.len() == 2 {
        let d = ops::sub(&ops::mul(&sa[0], &o[1]), &ops::mul(&o[0], &sa[1]));
        if deps::expr_equals(&d, &s::zero()).is_none() {
            raise(
                ErrorKind::Undecidable,
                format!(
                    "Cannot determine if {} is a scalar multiple of {}",
                    v[0], v[1]
                ),
            );
        }
    }
    // if the vectors p1 and p2 are linearly dependent, then they must
    // be scalar multiples of each other
    deps::rank(vec![sa.to_vec(), o.to_vec()]) < 2
}

/// `p.midpoint(q)`.
pub fn midpoint(p: &Expr, q: &Expr) -> Expr {
    let v = normalize_dimension(&[p.clone(), new(q, None, None)]);
    let half = |(a, b): (&Expr, &Expr)| simplify(&ops::mul(&ops::add(a, b), &s::half()));
    point(
        &v[0]
            .args()
            .iter()
            .zip(v[1].args())
            .map(half)
            .collect::<Vec<_>>(),
    )
}

/// `p.origin`.
pub fn origin(p: &Expr) -> Expr {
    unevaluated(vec![s::zero(); p.args().len()])
}

/// `p.orthogonal_direction`.
pub fn orthogonal_direction(p: &Expr) -> Expr {
    let dim = p.args().len();
    let mut v = vec![s::zero(); dim];
    // if a coordinate is zero, we can put a 1 there and zeros elsewhere
    if p.arg(0).is_zero() == Some(true) {
        v[0] = s::one();
    } else if p.arg(1).is_zero() == Some(true) {
        v[1] = s::one();
    } else {
        // if the first two coordinates aren't zero, we can create a non-zero
        // orthogonal vector by swapping them, negating one, and padding with
        // zeros
        v[0] = ops::neg(p.arg(1));
        v[1] = p.arg(0).clone();
    }
    point(&v)
}

/// `Point.project(a, b)`.
pub fn project(a: &Expr, b: &Expr) -> Expr {
    let v = normalize_dimension(&[new(a, None, None), new(b, None, None)]);
    let (a, b) = (&v[0], &v[1]);
    if is_zero(b) == Some(true) {
        raise(ErrorKind::ValueError, "Cannot project to the zero vector.");
    }
    mul(b, &ops::div(&dot(a, b), &dot(b, b)))
}

/// `p.taxicab_distance(q)`.
pub fn taxicab_distance(p: &Expr, q: &Expr) -> Expr {
    let v = normalize_dimension(&[p.clone(), new(q, None, None)]);
    let pairs = v[0].args().iter().zip(v[1].args());
    add_n(pairs.map(|(a, b)| ops::abs(&ops::sub(a, b))).collect())
}

/// `p.canberra_distance(q)`.
pub fn canberra_distance(p: &Expr, q: &Expr) -> Expr {
    let v = normalize_dimension(&[p.clone(), new(q, None, None)]);
    if is_zero(p) == Some(true) && is_zero(&v[1]) == Some(true) {
        raise(ErrorKind::ValueError, "Cannot project to the zero vector.");
    }
    let term = |(a, b): (&Expr, &Expr)| {
        ops::div(
            &ops::abs(&ops::sub(a, b)),
            &ops::add(&ops::abs(a), &ops::abs(b)),
        )
    };
    add_n(v[0].args().iter().zip(v[1].args()).map(term).collect())
}

/// `p.unit`.
pub fn unit(p: &Expr) -> Expr {
    div(p, &abs(p))
}

/// `Point3D.translate(x, y, z)`. (In the plane: `entity::translate`.)
pub fn translate3(p: &Expr, dx: &Expr, dy: &Expr, dz: &Expr) -> Expr {
    point3(
        &ops::add(&x(p), dx),
        &ops::add(&y(p), dy),
        &ops::add(&z(p), dz),
    )
}

/// `Point3D.scale(x, y, z, pt)`. (In the plane: `entity::scale`.)
pub fn scale3(p: &Expr, sx: &Expr, sy: &Expr, sz: &Expr, pt: Option<&Expr>) -> Expr {
    if let Some(pt) = pt.filter(|p| p.truthy()) {
        let pt = new(pt, Some(3), None);
        let m = neg(&pt);
        let p = translate3(p, m.arg(0), m.arg(1), m.arg(2));
        let p = scale3(&p, sx, sy, sz, None);
        return translate3(&p, pt.arg(0), pt.arg(1), pt.arg(2));
    }
    point3(
        &ops::mul(&x(p), sx),
        &ops::mul(&y(p), sy),
        &ops::mul(&z(p), sz),
    )
}

/// The coordinates of an object with the attributes `x`, `y` and `z`.
fn xyz(q: &Expr) -> &[Expr] {
    if !q.is_cls(C::Point3D) {
        let name = if q.is_cls(C::Point2D) { "z" } else { "x" };
        entity::no_attribute(q, name);
    }
    q.args()
}

/// `p.direction_ratio(q)`.
pub fn direction_ratio(p: &Expr, q: &Expr) -> [Expr; 3] {
    let q = xyz(q);
    std::array::from_fn(|i| ops::sub(&q[i], p.arg(i)))
}

/// `p.direction_cosine(q)`.
pub fn direction_cosine(p: &Expr, q: &Expr) -> [Expr; 3] {
    let a = direction_ratio(p, q);
    let b = sqrt(&add_n(a.iter().map(|i| i.powi(2)).collect()));
    a.map(|i| ops::div(&i, &b))
}

/// `Point.intersection` of two points.
fn point_intersection(e: &Expr, o: &Expr) -> Vec<Expr> {
    if e == o {
        return vec![e.clone()];
    }
    let v = normalize_dimension(&[e.clone(), o.clone()]);
    if v[0] == *e && v[0] == v[1] {
        vec![e.clone()]
    } else {
        vec![]
    }
}

/// `Point.intersection(e, o)`, also of a `Point3D`.
pub(crate) fn intersection(e: &Expr, o: &Expr) -> Vec<Expr> {
    let o = if is_entity(o) {
        o.clone()
    } else {
        new(o, None, None)
    };
    if is_point(&o) {
        point_intersection(e, &o)
    } else {
        entity::intersection(&o, e)
    }
}
