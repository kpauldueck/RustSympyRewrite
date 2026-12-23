//! `sympy.geometry.line`.

use super::deps::{self, simplify};
use super::entity::{self, Entity, is_entity, no_attribute, not_implemented};
use super::point::{self, is_collinear, is_point, new, point2, x, y, z};
use super::util;
use crate::compare::ordered;
use crate::containers::tuple;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::call;
use crate::functions::piecewise::piecewise;
use crate::functions::trigonometric::pi_coeff;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::relational::{self, Fuzzy};
use crate::sets;
use crate::{ops, symbol};

/// The methods of the `LinearEntity` classes.
pub(crate) struct LinearClass;

impl Entity for LinearClass {
    fn rebuild(&self, e: &Expr, args: Vec<Expr>) -> Expr {
        let [p1, p2] = args.as_slice() else {
            not_ported(format!("{}.func of other than two args", e.class_name()));
        };
        construct(e.cls(), p1, p2)
    }

    /// `LinearEntity.__contains__`.
    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        match contains_value(e, o) {
            Fuzzy::Py(None) => raise(
                ErrorKind::Undecidable,
                format!("Cannot decide whether '{e}' contains '{o}'"),
            ),
            v => truth(&v),
        }
    }

    fn contains_method(&self, e: &Expr, o: &Expr) -> bool {
        truth(&contains_value(e, o))
    }

    fn ambient_dimension(&self, e: &Expr) -> usize {
        p1(e).args().len()
    }

    /// `LinearEntity2D.bounds`.
    fn bounds(&self, e: &Expr) -> [Expr; 4] {
        if !is_2d(e) {
            not_implemented("bounds");
        }
        let (a, b) = (p1(e), p2(e));
        let min = |i: usize| sets::py_min(a.arg(i), b.arg(i));
        let max = |i: usize| sets::py_max(a.arg(i), b.arg(i));
        [min(0), min(1), max(0), max(1)]
    }

    fn equals(&self, e: &Expr, o: &Expr) -> Option<bool> {
        Some(if is_line(e) {
            is_line(o)
                && is_collinear(&[p1(e).clone(), p1(o).clone(), p2(e).clone(), p2(o).clone()])
        } else if is_ray(e) {
            is_ray(o) && p1(e) == p1(o) && entity::contains(e, p2(o))
        } else {
            o.cls() == e.cls() && ordered(e.args().to_vec()) == ordered(o.args().to_vec())
        })
    }

    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        intersection(e, o)
    }

    fn is_similar(&self, e: &Expr, o: &Expr) -> bool {
        // l.contains(other)
        truth(&contains_value(&line(p1(e), p2(e)), o))
    }

    fn distance(&self, e: &Expr, o: &Expr) -> Expr {
        if is_line(e) {
            line_distance(e, o)
        } else if is_ray(e) {
            ray_distance(e, o)
        } else {
            segment_distance(e, o)
        }
    }

    fn arbitrary_point(&self, e: &Expr, parameter: &Expr) -> Expr {
        let t = symbol_of(parameter);
        let names = |f: &Expr| f.name() == t.name();
        if e.free_symbols().iter().any(names) {
            raise(
                ErrorKind::ValueError,
                "Symbol already appears in object and cannot be used as a parameter.",
            );
        }
        // multiply on the right so the variable gets
        // combined with the coordinates of the point
        let d = point::sub(p2(e), p1(e));
        point::add(p1(e), &point::mul(&d, &t))
    }
}

/// `_symbol(s, real=True)`: a Symbol as it is, or the real one of that name.
pub(crate) fn symbol_of(e: &Expr) -> Expr {
    if e.is_cls(C::Str) {
        let name = e.name().expect("a Str");
        return symbol::symbol_with(name, &[(crate::Fact::Real, true)]);
    }
    if !e.is_a(Tag::Symbol) {
        raise(
            ErrorKind::ValueError,
            "symbol must be string for symbol name or Symbol",
        );
    }
    e.clone()
}

/// `bool(v)`.
fn truth(v: &Fuzzy) -> bool {
    match v {
        Fuzzy::Py(b) => *b == Some(true),
        Fuzzy::Sym(e) => e.truthy(),
    }
}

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

fn is_2d(e: &Expr) -> bool {
    e.is_a(Tag::LinearEntity2D)
}

fn is_3d(e: &Expr) -> bool {
    e.is_a(Tag::LinearEntity3D)
}

// ---------------------------------------------------------------------------
// constructors

fn node(cls: C, p1: Expr, p2: Expr) -> Expr {
    Expr::make(cls, Data::None, vec![p1, p2])
}

/// `LinearEntity.__new__(cls, p1, p2)` and `LinearEntity3D.__new__`.
fn linear(cls: C, p1: &Expr, p2: &Expr) -> Expr {
    if p1 == p2 {
        raise(
            ErrorKind::ValueError,
            format!("{cls:?}.__new__ requires two unique Points."),
        );
    }
    node(cls, p1.clone(), p2.clone())
}

fn points_of(l: &Expr) -> (Expr, Expr) {
    (l.arg(0).clone(), l.arg(1).clone())
}

/// `LinearEntity.__new__(cls, p1, p2)` for a class of any dimension.
fn linear_nd(cls: C, p1: &Expr, p2: &Expr) -> Expr {
    let (p1, p2) = (new(p1, None, None), new(p2, None, None));
    if p1 != p2 && p1.args().len() != p2.args().len() {
        raise(
            ErrorKind::ValueError,
            format!("{cls:?}.__new__ requires two Points of equal dimension."),
        );
    }
    linear(cls, &p1, &p2)
}

/// `cls(p1, p2)`.
pub(crate) fn construct(cls: C, p1: &Expr, p2: &Expr) -> Expr {
    match cls {
        C::Line => return line(p1, p2),
        C::Ray => return ray(p1, p2),
        C::Segment => return segment(p1, p2),
        _ => {}
    }
    let dim = match cls {
        C::Line2D | C::Ray2D | C::Segment2D => 2,
        _ => 3,
    };
    let start = |e: &Expr| {
        let ok = match cls {
            C::Line2D => is_linear(e),
            C::Line3D | C::Ray3D => is_3d(e),
            _ => false,
        };
        if ok {
            raise(
                ErrorKind::ValueError,
                "if p1 is a LinearEntity, pt must be None.",
            );
        }
        new(e, Some(dim), None)
    };
    let a = start(p1);
    let b = match cls {
        C::Line2D | C::Ray2D => second_point(p2),
        _ => new(p2, Some(dim), None),
    };
    if matches!(cls, C::Segment2D | C::Segment3D) && a == b {
        return a;
    }
    linear(cls, &a, &b)
}

/// `Point(pt, dim=2)`, where a failure means that a slope or an angle was
/// given.
fn second_point(pt: &Expr) -> Expr {
    let p = catch_kind(ErrorKind::ValueError, || {
        catch_kind(ErrorKind::TypeError, || new(pt, Some(2), None))
    });
    p.flatten().unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            "The 2nd argument was not a valid Point",
        )
    })
}

/// `Line(p1, p2)`.
pub fn line(p1: &Expr, p2: &Expr) -> Expr {
    let p1 = if is_linear(p1) {
        raise(
            ErrorKind::ValueError,
            "If p1 is a LinearEntity, p2 must be None.",
        );
    } else {
        new(p1, None, None)
    };
    let p2 = new(p2, None, None);
    match p1.args().len() {
        2 => construct(C::Line2D, &p1, &p2),
        3 => construct(C::Line3D, &p1, &p2),
        _ => linear_nd(C::Line, &p1, &p2),
    }
}

/// `Line(l)` for a linear entity `l`.
pub(crate) fn line_of(l: &Expr) -> Expr {
    match p1(l).args().len() {
        2 => {
            let (a, b) = points_of(l);
            linear(C::Line2D, &a, &b)
        }
        3 => {
            let (a, b) = points_of(l);
            linear(C::Line3D, &a, &b)
        }
        // (`Point(l)` in LinearEntity.__new__)
        _ => new(l, None, None),
    }
}

/// `Line(p1, slope=slope)`.
pub fn line_slope(p1: &Expr, slope: &Expr) -> Expr {
    let p1 = new(p1, Some(2), None);
    let (dx, dy) = if slope.is_finite() == Some(false) {
        // when infinite slope, don't change x
        (s::zero(), s::one())
    } else {
        // go over 1 up slope
        (s::one(), slope.clone())
    };
    // XXX avoiding simplification by adding to coords directly
    let p2 = tuple(vec![ops::add(&x(&p1), &dx), ops::add(&y(&p1), &dy)]);
    let p2 = new(&p2, None, Some(false));
    linear(C::Line2D, &p1, &p2)
}

/// `Line(equation, x=x, y=y)`: `x` and `y` are Symbols, or `Str`s with
/// their names; `None` for a keyword not given while the other one is.
pub(crate) fn line_equation(equation: &Expr, x: Option<&Expr>, y: Option<&Expr>) -> Expr {
    let missing = missing_symbol(equation);
    let equation = if equation.is_cls(C::Equality) {
        ops::sub(equation.arg(0), equation.arg(1))
    } else {
        equation.clone()
    };
    let find_or_missing = |x: Option<&Expr>| match x {
        Some(x) => catch_kind(ErrorKind::ValueError, || util::find(x, &equation))
            .unwrap_or_else(|| missing.clone()),
        None => missing.clone(),
    };
    let (x, y) = (find_or_missing(x), find_or_missing(y));
    if x == y {
        raise(ErrorKind::ValueError, "duplicate generators");
    }
    let Some(v) = crate::linear::linear_coeffs(&equation, &[x, y]) else {
        // (NonlinearError)
        not_ported("Line of a nonlinear equation");
    };
    let (a, b, c) = (&v[0], &v[1], &v[2]);
    let zero = s::zero();
    if b.truthy() {
        let p = tuple(vec![zero, ops::div(&ops::neg(c), b)]);
        return line_slope(&new(&p, None, None), &ops::div(&ops::neg(a), b));
    }
    if a.truthy() {
        let p = tuple(vec![ops::div(&ops::neg(c), a), zero]);
        return line_slope(&new(&p, None, None), &s::infinity());
    }
    raise(ErrorKind::ValueError, "not found in equation")
}

/// `uniquely_named_symbol('?', args)`.
fn missing_symbol(e: &Expr) -> Expr {
    let names: Vec<String> = e
        .free_symbols()
        .iter()
        .filter_map(|x| x.name().map(str::to_string))
        .collect();
    let mut name = "?".to_string();
    let mut i = 0;
    while names.contains(&name) {
        name = format!("?{i}");
        i += 1;
    }
    symbol::symbol(&name)
}

/// `Ray(p1, p2)`.
pub fn ray(p1: &Expr, p2: &Expr) -> Expr {
    let v = point::normalize_dimension(&[new(p1, None, None), new(p2, None, None)]);
    match v[0].args().len() {
        2 => construct(C::Ray2D, &v[0], &v[1]),
        3 => construct(C::Ray3D, &v[0], &v[1]),
        _ => linear(C::Ray, &v[0], &v[1]),
    }
}

/// `Ray(p1, angle=angle)`.
pub fn ray_angle(p1: &Expr, angle: &Expr) -> Expr {
    let p1 = new(p1, Some(2), None);
    // we need to know if the angle is an odd multiple of pi/2
    let at = |a: i64, b: i64| {
        Some(point::add(
            &p1,
            &point2(&Expr::integer(a), &Expr::integer(b)),
        ))
    };
    let mut p2 = None;
    let c = match pi_coeff(angle) {
        Some(c) => {
            if let Some(r) = c.as_rational() {
                let parts = (r.numer().as_i64(), r.denom().as_i64());
                p2 = match parts {
                    (Some(1), Some(2)) => at(0, 1),
                    (Some(3), Some(2)) => at(0, -1),
                    (Some(0), Some(1)) => at(1, 0),
                    (Some(1), Some(1)) => at(-1, 0),
                    _ => None,
                };
            }
            if p2.is_none() {
                ops::mul(&c, &s::pi())
            } else {
                c
            }
        }
        None => ops::rem(angle, &ops::mul(&Expr::integer(2), &s::pi())),
    };
    let p2 = p2.unwrap_or_else(|| {
        let [zero, one, three] = [0, 1, 3].map(Expr::integer);
        let minus = s::negative_one();
        let true_ = s::true_();
        let m = ops::div(&ops::mul(&Expr::integer(2), &c), &s::pi());
        // is it in quadrant 2 or 3?
        let left = crate::logic::boolalg::and(vec![ops::gt(&m, &one), ops::lt(&m, &three)]);
        let eq = |a: &Expr, b: &Expr| relational::equality(a, b);
        let tan = |c: &Expr| call(C::Tan, vec![c.clone()]);
        let x = piecewise(vec![
            (minus.clone(), left.clone()),
            (
                piecewise(vec![
                    (zero.clone(), eq(&ops::rem(&m, &one), &zero)),
                    (one.clone(), true_.clone()),
                ]),
                true_.clone(),
            ),
        ]);
        let y = piecewise(vec![
            (ops::neg(&tan(&c)), left),
            (
                piecewise(vec![
                    (one.clone(), eq(&m, &one)),
                    (minus, eq(&m, &three)),
                    (tan(&c), true_.clone()),
                ]),
                true_,
            ),
        ]);
        point::add(&p1, &point2(&x, &y))
    });
    linear(C::Ray2D, &p1, &p2)
}

/// `cls(p1, direction_ratio=ratio)` for `Line3D` and `Ray3D`.
pub(crate) fn with_direction_ratio(cls: C, p1: &Expr, ratio: &[Expr]) -> Expr {
    let p1 = new(p1, Some(3), None);
    let p2 = point::translate3(&p1, &ratio[0], &ratio[1], &ratio[2]);
    linear(cls, &p1, &p2)
}

/// `Segment(p1, p2)`: a `Point` if they are equal.
pub fn segment(p1: &Expr, p2: &Expr) -> Expr {
    let v = point::normalize_dimension(&[new(p1, None, None), new(p2, None, None)]);
    match v[0].args().len() {
        2 => construct(C::Segment2D, &v[0], &v[1]),
        3 => construct(C::Segment3D, &v[0], &v[1]),
        _ => linear(C::Segment, &v[0], &v[1]),
    }
}

/// `l.p1`.
pub fn p1(l: &Expr) -> &Expr {
    l.arg(0)
}

/// `l.p2`.
pub fn p2(l: &Expr) -> &Expr {
    l.arg(1)
}

// ---------------------------------------------------------------------------
// containment and intersection

/// `Point(other, dim=self.ambient_dimension)` unless it is an entity.
fn entity_of(l: &Expr, other: &Expr) -> Expr {
    if is_entity(other) {
        other.clone()
    } else {
        new(other, Some(p1(l).args().len()), None)
    }
}

/// `l.contains(other)`.
pub fn contains(l: &Expr, other: &Expr) -> Option<bool> {
    match contains_value(l, other) {
        Fuzzy::Py(b) => b,
        Fuzzy::Sym(e) => Some(e.truthy()),
    }
}

/// `l.contains(other)`, as the object it is in SymPy.
pub(crate) fn contains_value(l: &Expr, other: &Expr) -> Fuzzy {
    let yes = |b: bool| Fuzzy::Py(Some(b));
    let other = &entity_of(l, other);
    let (a, b) = (p1(l), p2(l));
    let all = |v: &[&Expr]| is_collinear(&v.iter().map(|&p| p.clone()).collect::<Vec<_>>());
    if is_line(l) {
        if is_point(other) {
            return yes(all(&[other, a, b]));
        }
        if is_linear(other) {
            return yes(all(&[a, b, p1(other), p2(other)]));
        }
        return yes(false);
    }
    let both = || entity::contains(l, p1(other)) && entity::contains(l, p2(other));
    if is_ray(l) {
        if is_point(other) {
            if !all(&[a, b, other]) {
                return yes(false);
            }
            // if we're in the direction of the ray, our
            // direction vector dot the ray's direction vector
            // should be non-negative
            let d = point::dot(&point::sub(b, a), &point::sub(other, a));
            return yes(ops::ge(&d, &s::zero()).truthy());
        } else if is_ray(other) {
            if !all(&[a, b, p1(other), p2(other)]) {
                return yes(false);
            }
            let d = point::dot(&point::sub(b, a), &point::sub(p2(other), p1(other)));
            return yes(ops::gt(&d, &s::zero()).truthy());
        } else if is_segment(other) {
            return yes(both());
        }
        // No other known entity can be contained in a Ray
        return yes(false);
    }
    if is_point(other) {
        if all(&[other, a, b]) {
            return segment_contains(l, other);
        }
    } else if is_segment(other) {
        return yes(both());
    }
    yes(false)
}

/// `Segment.contains(other)` for a point on its line.
fn segment_contains(l: &Expr, other: &Expr) -> Fuzzy {
    let (a, b) = (p1(l), p2(l));
    let zero = s::zero();
    if is_2d(l) {
        // if it is collinear and is in the bounding box of the
        // segment then it must be on the segment
        let vert = deps::expr_equals(&ops::div(&s::one(), &slope(l)), &zero);
        let isin = |i: usize| {
            let part = |p: &Expr| ops::sub(p.arg(i), other.arg(i));
            ops::le(&ops::mul(&part(a), &part(b)), &zero)
        };
        if let Some(vert) = vert {
            let isin = isin(usize::from(vert));
            if crate::logic::boolalg::in_true_false(&isin) {
                return Fuzzy::Sym(isin);
            }
        }
    }
    // use the triangle inequality
    let (d1, d2) = (point::sub(other, a), point::sub(other, b));
    let d = point::sub(b, a);
    // the triangle inequality says that |d1|+|d2| >= |d| and is strict
    // only if other lies in the line segment
    let decided = catch_kind(ErrorKind::TypeError, || {
        let excess = ops::sub(
            &ops::add(&point::abs(&d1), &point::abs(&d2)),
            &point::abs(&d),
        );
        let eq = relational::equality(&excess, &zero);
        let eq = if eq.is_Relational() {
            relational::simplify(&eq)
        } else {
            eq
        };
        eq.truthy()
    });
    let Some(v) = decided else {
        raise(
            ErrorKind::Undecidable,
            format!("Cannot determine if {other} is in {l}"),
        );
    };
    Fuzzy::Py(Some(v))
}

/// `l._span_test(other)`: where the point `other` lies relative to the
/// start of `l`.
fn span_test(l: &Expr, other: &Expr) -> i32 {
    if p1(l) == other {
        return 0;
    }
    let rel_pos = point::sub(other, p1(l));
    if ops::gt(&point::dot(&direction(l), &rel_pos), &s::zero()).truthy() {
        1
    } else {
        -1
    }
}

fn same_direction(a: &Expr, b: &Expr, op: fn(&Expr, &Expr) -> Expr) -> bool {
    op(&point::dot(&direction(a), &direction(b)), &s::zero()).truthy()
}

fn intersect_parallel_rays(ray1: &Expr, ray2: &Expr) -> Vec<Expr> {
    if same_direction(ray1, ray2, ops::gt) {
        // rays point in the same direction
        // so return the one that is "in front"
        let front = if span_test(ray1, p1(ray2)) >= 0 {
            ray2
        } else {
            ray1
        };
        return vec![front.clone()];
    }
    // rays point in opposite directions
    match span_test(ray1, p1(ray2)) {
        -1 => vec![],
        0 => vec![p1(ray2).clone()],
        _ => vec![segment(p1(ray1), p1(ray2))],
    }
}

fn intersect_parallel_ray_and_segment(ray: &Expr, seg: &Expr) -> Vec<Expr> {
    let (st1, st2) = (span_test(ray, p1(seg)), span_test(ray, p2(seg)));
    if st1 < 0 && st2 < 0 {
        vec![]
    } else if st1 >= 0 && st2 >= 0 {
        vec![seg.clone()]
    } else if st1 >= 0 {
        // st2 < 0:
        vec![segment(p1(ray), p1(seg))]
    } else {
        // st1 < 0 and st2 >= 0:
        vec![segment(p1(ray), p2(seg))]
    }
}

fn intersect_parallel_segments(seg1: &Expr, seg2: &Expr) -> Vec<Expr> {
    if truth(&contains_value(seg1, seg2)) {
        return vec![seg2.clone()];
    }
    if truth(&contains_value(seg2, seg1)) {
        return vec![seg1.clone()];
    }
    // direct the segments so they're oriented the same way
    let (mut seg1, mut seg2) = (seg1.clone(), seg2.clone());
    if same_direction(&seg1, &seg2, ops::lt) {
        seg2 = segment(p2(&seg2), p1(&seg2));
    }
    // order the segments so seg1 is "behind" seg2
    if span_test(&seg1, p1(&seg2)) < 0 {
        std::mem::swap(&mut seg1, &mut seg2);
    }
    if span_test(&seg2, p2(&seg1)) < 0 {
        return vec![];
    }
    vec![segment(p1(&seg2), p2(&seg1))]
}

/// `LinearEntity.intersection`.
fn intersection(l: &Expr, other: &Expr) -> Vec<Expr> {
    let other = &entity_of(l, other);
    if is_point(other) {
        return if entity::class(l).contains_method(l, other) {
            vec![other.clone()]
        } else {
            vec![]
        };
    }
    if !is_linear(other) {
        return entity::intersection(other, l);
    }
    // break into cases based on whether
    // the lines are parallel, non-parallel intersecting, or skew
    let pts = [p1(l), p2(l), p1(other), p2(other)].map(Expr::clone);
    let pts = point::normalize_dimension(&pts);
    match point::affine_rank(&pts) {
        1 => {
            // we're collinear
            if is_line(l) {
                return vec![other.clone()];
            }
            if is_line(other) {
                return vec![l.clone()];
            }
            match (is_ray(l), is_ray(other)) {
                (true, true) => intersect_parallel_rays(l, other),
                (true, false) => intersect_parallel_ray_and_segment(l, other),
                (false, true) => intersect_parallel_ray_and_segment(other, l),
                (false, false) => intersect_parallel_segments(l, other),
            }
        }
        2 => intersect_in_plane(l, other, &pts),
        // we're skew
        _ => vec![],
    }
}

fn intersect_in_plane(l: &Expr, other: &Expr, pts: &[Expr]) -> Vec<Expr> {
    // we're in the same plane
    let (l1, l2) = (line(&pts[0], &pts[1]), line(&pts[2], &pts[3]));
    let (d1, d2) = (direction(&l1), direction(&l2));
    // check to see if we're parallel.  If we are, we can't
    // be intersecting, since the collinear case was already
    // handled
    if point::is_scalar_multiple(&d1, &d2) {
        return vec![];
    }
    // find the intersection as if everything were lines
    // by solving the equation t*d + p1 == s*d' + p1'
    let v = point::sub(p1(&l2), p1(&l1));
    let rows = (0..d1.args().len())
        .map(|i| vec![d1.arg(i).clone(), ops::neg(d2.arg(i)), v.arg(i).clone()])
        .collect();
    let (m_rref, pivots) = deps::rref(rows);
    // rank == 2 ensures we have 2 pivots, but let's check anyway
    if pivots.len() != 2 {
        raise(ErrorKind::GeometryError, "Failed when solving Mx=b");
    }
    let coeff = &m_rref[0][2];
    let at = point::add(&point::mul(&d1, coeff), p1(l));
    let has = |l: &Expr| entity::class(l).contains_method(l, &at);
    // if both are lines, skip a containment check
    if is_line(l) && is_line(other) {
        return vec![at];
    }
    if (is_line(l) || has(l)) && has(other) {
        return vec![at];
    }
    if !l.has_cls(C::Float) && !other.has_cls(C::Float) {
        // if it can fail when there are no Floats then
        // maybe the following parametric check should be
        // done
        return vec![];
    }
    // floats may fail exact containment so check that the
    // arbitrary points, when  equal, both give a
    // non-negative parameter when the arbitrary point
    // coordinates are equated
    let (t, u) = (symbol::dummy(Some("t"), &[]), symbol::dummy(Some("u"), &[]));
    let eq = point::sub(
        &entity::arbitrary_point(l, &t),
        &entity::arbitrary_point(other, &u),
    );
    let Some(tu) = deps::solve_floats(eq.args(), &[t, u]) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let ok = |p: &Expr, l: &Expr| {
        let nonnegative = |p: &Expr| p.is_nonnegative() == Some(true);
        if is_line(l) {
            // p > -oo
            true
        } else if is_ray(l) {
            nonnegative(p)
        } else {
            nonnegative(p) && nonnegative(&ops::sub(&s::one(), p))
        }
    };
    if ok(&tu[0], l) && ok(&tu[1], other) {
        return vec![at];
    }
    vec![]
}

/// `Intersection(a, b)`.
fn set_intersection(a: &Expr, b: &Expr) -> Expr {
    sets::intersection(vec![a.clone(), b.clone()])
}

/// The element of a `FiniteSet` with one.
fn only(e: &Expr) -> Option<Expr> {
    match e.args() {
        [one] if e.is_cls(C::FiniteSet) => Some(one.clone()),
        _ => None,
    }
}

/// `LinearEntity.are_concurrent(*lines)`.
pub(crate) fn are_concurrent(lines: &[Expr]) -> bool {
    only(&sets::intersection(lines.to_vec())).is_some()
}

// ---------------------------------------------------------------------------
// measures

/// `l.direction`.
pub fn direction(l: &Expr) -> Expr {
    point::sub(p2(l), p1(l))
}

/// `l.length`.
pub fn length(l: &Expr) -> Expr {
    if is_segment(l) {
        point::distance(p1(l), p2(l))
    } else {
        s::infinity()
    }
}

/// `l.slope`.
pub fn slope(l: &Expr) -> Expr {
    if !is_2d(l) {
        no_attribute(l, "slope");
    }
    let d = point::sub(p1(l), p2(l));
    let (d1, d2) = (d.arg(0), d.arg(1));
    if d1.is_cls(C::Zero) {
        return s::infinity();
    }
    simplify(&ops::div(d2, d1))
}

/// `Line2D.coefficients`.
pub fn coefficients(l: &Expr) -> [Expr; 3] {
    if !l.is_cls(C::Line2D) {
        no_attribute(l, "coefficients");
    }
    let (a, b) = (p1(l), p2(l));
    let ((ax, ay), (bx, by)) = ((x(a), y(a)), (x(b), y(b)));
    if ax == bx {
        return [s::one(), s::zero(), ops::neg(&ax)];
    } else if ay == by {
        return [s::zero(), s::one(), ops::neg(&ay)];
    }
    [
        ops::sub(&ay, &by),
        ops::sub(&bx, &ax),
        ops::sub(&ops::mul(&ax, &by), &ops::mul(&ay, &bx)),
    ]
    .map(|i| simplify(&i))
}

/// `Line2D.equation(x, y)`: Symbols, or `Str`s with their names.
pub fn equation(l: &Expr, x: &Expr, y: &Expr) -> Expr {
    let (sx, sy) = (symbol_of(x), symbol_of(y));
    if !l.is_cls(C::Line2D) {
        no_attribute(l, "equation");
    }
    let (a, b) = (p1(l), p2(l));
    if a.arg(0) == b.arg(0) {
        return ops::sub(&sx, a.arg(0));
    } else if a.arg(1) == b.arg(1) {
        return ops::sub(&sy, a.arg(1));
    }
    let [a, b, c] = coefficients(l);
    ops::add(&ops::add(&ops::mul(&a, &sx), &ops::mul(&b, &sy)), &c)
}

/// `Line3D.equation(x, y, z)`.
pub(crate) fn equation3(l: &Expr, x: &Expr, y: &Expr, z: &Expr) -> Expr {
    let k = Expr::make(C::Str, Data::Str("k".into()), vec![]);
    let vars = [x, y, z].map(symbol_of);
    let k = symbol_of(&k);
    let (a, b) = (p1(l), p2(l));
    let d = point::direction_ratio(a, b);
    // -d1*k + x - x1
    let mut eqs: Vec<Expr> = (0..3)
        .map(|i| {
            let e = ops::add(&ops::mul(&ops::neg(&d[i]), &k), &vars[i]);
            ops::sub(&e, a.arg(i))
        })
        .collect();
    // eliminate k from equations by solving first eq with k for k
    let i = eqs.iter().position(|e| e.has(&k)).expect("two points");
    let e = eqs.remove(i);
    let Some(kk) = deps::solve_linear(&[e], std::slice::from_ref(&k)) else {
        not_ported("Line3D.equation");
    };
    tuple(
        eqs.iter()
            .map(|i| i.subs(&k, &kk[0]).as_numer_denom().0)
            .collect(),
    )
}

/// `acos(v1.dot(v2)/(abs(v1)*abs(v2)))`, or of its absolute value.
fn angle(l1: &Expr, l2: &Expr, smallest: bool) -> Expr {
    if !is_linear(l2) {
        no_attribute(l2, "direction");
    }
    let (v1, v2) = (direction(l1), direction(l2));
    let mut d = point::dot(&v1, &v2);
    if smallest {
        d = ops::abs(&d);
    }
    let q = ops::div(&d, &ops::mul(&point::abs(&v1), &point::abs(&v2)));
    call(C::Acos, vec![q])
}

/// `l1.angle_between(l2)`.
pub fn angle_between(l1: &Expr, l2: &Expr) -> Expr {
    angle(l1, l2, false)
}

/// `l1.smallest_angle_between(l2)`.
pub fn smallest_angle_between(l1: &Expr, l2: &Expr) -> Expr {
    angle(l1, l2, true)
}

/// `Ray2D.closing_angle(r2)`.
pub fn closing_angle(r1: &Expr, r2: &Expr) -> Expr {
    if !r1.is_cls(C::Ray2D) || !r2.is_cls(C::Ray2D) {
        raise(
            ErrorKind::TypeError,
            "Both arguments must be Ray2D objects.",
        );
    }
    let zero = s::zero();
    let angle = |r: &Expr| {
        let d = direction(r);
        call(C::Atan2, vec![y(&d), x(&d)])
    };
    let (mut a1, mut a2) = (angle(r1), angle(r2));
    if ops::lt(&ops::mul(&a1, &a2), &zero).truthy() {
        let turn = ops::mul(&Expr::integer(2), &s::pi());
        for a in [&mut a1, &mut a2] {
            if ops::lt(a, &zero).truthy() {
                *a = ops::add(&turn, a);
            }
        }
    }
    ops::sub(&a1, &a2)
}

/// `Ray.xdirection` (`i` 0), `ydirection` (1) and `zdirection` (2).
pub(crate) fn ray_direction(r: &Expr, i: usize) -> Expr {
    let (a, b) = (p1(r).arg(i), p2(r).arg(i));
    if ops::lt(a, b).truthy() {
        s::infinity()
    } else if a == b {
        s::zero()
    } else {
        s::negative_infinity()
    }
}

/// `l1.is_parallel(l2)`.
pub fn is_parallel(l1: &Expr, l2: &Expr) -> bool {
    if !is_linear(l2) {
        no_attribute(l2, "direction");
    }
    point::is_scalar_multiple(&direction(l1), &direction(l2))
}

/// `l1.is_perpendicular(l2)`.
pub fn is_perpendicular(l1: &Expr, l2: &Expr) -> Option<bool> {
    if !is_linear(l2) {
        no_attribute(l2, "direction");
    }
    let d = point::dot(&direction(l1), &direction(l2));
    deps::expr_equals(&s::zero(), &d)
}

/// `l.parallel_line(p)`.
pub fn parallel_line(l: &Expr, p: &Expr) -> Expr {
    let p = new(p, Some(p1(l).args().len()), None);
    line(&p, &point::add(&p, &direction(l)))
}

/// `l.perpendicular_line(p)`.
pub fn perpendicular_line(l: &Expr, p: &Expr) -> Expr {
    let mut p = new(p, Some(p1(l).args().len()), None);
    let orthogonal = |p: &Expr| point::add(p, &point::orthogonal_direction(&direction(l)));
    if is_2d(l) {
        // any two lines in R^2 intersect, so blindly making
        // a line through p in an orthogonal direction will work
        // and is faster than finding the projection point as in 3D
        return line(&p, &orthogonal(&p));
    }
    if entity::contains(l, &p) {
        p = orthogonal(&p);
    }
    line(&p, &projection(l, &p))
}

/// `l.perpendicular_segment(p)`.
pub fn perpendicular_segment(l: &Expr, p: &Expr) -> Expr {
    let p = new(p, Some(p1(l).args().len()), None);
    if entity::contains(l, &p) {
        return p;
    }
    let perpendicular = perpendicular_line(l, &p);
    // The intersection should be unique, so unpack the singleton
    let both = set_intersection(&line(p1(l), p2(l)), &perpendicular);
    let p2 = only(&both).unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            "not enough or too many values to unpack",
        )
    });
    segment(&p, &p2)
}

/// `Segment.perpendicular_bisector(p)`.
pub fn perpendicular_bisector(l: &Expr, p: Option<&Expr>) -> Expr {
    let mid = midpoint(l);
    let bisector = perpendicular_line(l, &mid);
    if let Some(p) = p {
        let p2 = new(p, Some(p1(l).args().len()), None);
        if entity::contains(&bisector, &p2) {
            return segment(&p2, &mid);
        }
    }
    bisector
}

/// `Segment.midpoint`.
pub fn midpoint(l: &Expr) -> Expr {
    if !is_segment(l) {
        no_attribute(l, "midpoint");
    }
    point::midpoint(p1(l), p2(l))
}

/// `l.projection(other)`.
pub fn projection(l: &Expr, other: &Expr) -> Expr {
    let other = &entity_of(l, other);
    let proj_point = |p: &Expr| {
        let p = point::sub(p, p1(l));
        point::add(&point::project(&p, &direction(l)), p1(l))
    };
    if is_point(other) {
        return proj_point(other);
    }
    if !is_linear(other) {
        raise(
            ErrorKind::GeometryError,
            format!("Do not know how to project {other} onto {l}"),
        );
    }
    let (a, b) = (proj_point(p1(other)), proj_point(p2(other)));
    // test to see if we're degenerate
    if a == b {
        return a;
    }
    let projected = set_intersection(l, &construct(other.cls(), &a, &b));
    if projected.is_cls(C::EmptySet) {
        return projected;
    }
    // if we happen to have intersected in only a point, return that
    if let Some(p) = only(&projected) {
        return p;
    }
    if !is_linear(&projected) {
        no_attribute(&projected, "direction");
    }
    // order args so projection is in the same direction as self
    if same_direction(l, &projected, ops::lt) {
        return projected.func(vec![p2(&projected).clone(), p1(&projected).clone()]);
    }
    projected
}

/// `l.bisectors(other)`.
pub fn bisectors(l: &Expr, other: &Expr) -> Vec<Expr> {
    if !is_linear(other) {
        raise(
            ErrorKind::GeometryError,
            format!("Expecting LinearEntity, not {other}"),
        );
    }
    let (mut l1, mut l2) = (l.clone(), other.clone());
    // make sure dimensions match or else a warning will rise from
    // intersection calculation
    if p1(&l1).args().len() != p1(&l2).args().len() {
        if l1.is_cls(C::Line2D) {
            std::mem::swap(&mut l1, &mut l2);
        }
        let second =
            |a: &Expr, b: &Expr| point::normalize_dimension(&[a.clone(), b.clone()])[1].clone();
        l2 = line(&second(p1(&l1), p1(&l2)), &second(p2(&l1), p2(&l2)));
    }
    // Three cases: Lines may intersect in a point, may be equal or may not intersect.
    let found = util::intersection(&[l1.clone(), l2.clone()], false);
    let Some(pt) = found.first() else {
        raise(ErrorKind::GeometryError, "The lines do not intersect");
    };
    if is_line(pt) {
        // Intersection is a line because both lines are coincident
        return vec![l.clone()];
    }
    let d1 = point::unit(&direction(&l1));
    let d2 = point::unit(&direction(&l2));
    let start = point::add(pt, &d1);
    vec![
        line(pt, &point::add(&start, &d2)),
        line(pt, &point::sub(&start, &d2)),
    ]
}

// ---------------------------------------------------------------------------
// distances

/// `Line.distance` and `Line3D.distance`.
fn line_distance(l: &Expr, other: &Expr) -> Expr {
    if l.is_cls(C::Line3D) {
        let mut other = other.clone();
        if other.is_cls(C::Tuple) {
            other =
                catch_kind(ErrorKind::ValueError, || new(&other, Some(3), None)).unwrap_or(other);
        }
        if other.is_cls(C::Line3D) {
            if *l == other {
                return s::zero();
            }
            if is_parallel(l, &other) {
                return plain_line_distance(l, p1(&other));
            }
            // Skew lines
            let normal = deps::cross(
                &point::direction_ratio(p1(l), p2(l)),
                &point::direction_ratio(p1(&other), p2(&other)),
            );
            let plane = super::plane::with_normal(p1(l), &tuple(normal.to_vec()), true);
            return point::distance(p1(&other), &plane);
        }
        if other.is_cls(C::Plane) {
            return entity::distance(&other, l);
        }
        if !other.is_cls(C::Point3D) {
            not_implemented("Line3D.distance");
        }
        return plain_line_distance(l, &other);
    }
    plain_line_distance(l, other)
}

fn plain_line_distance(l: &Expr, other: &Expr) -> Expr {
    let other = &entity_of(l, other);
    if entity::class(l).contains_method(l, other) {
        return s::zero();
    }
    let seg = perpendicular_segment(l, other);
    if is_point(&seg) {
        return s::zero();
    }
    length(&seg)
}

fn ray_distance(l: &Expr, other: &Expr) -> Expr {
    let other = &entity_of(l, other);
    let has = |p: &Expr| entity::class(l).contains_method(l, p);
    if has(other) {
        return s::zero();
    }
    let proj = projection(&line(p1(l), p2(l)), other);
    let to = if has(&proj) { &proj } else { p1(l) };
    if !is_point(other) {
        raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for -: '{}' and '{}'",
                other.class_name(),
                to.class_name()
            ),
        );
    }
    point::abs(&point::sub(other, to))
}

fn segment_distance(l: &Expr, other: &Expr) -> Expr {
    let other = &entity_of(l, other);
    if is_point(other) {
        let (vp1, vp2) = (point::sub(other, p1(l)), point::sub(other, p2(l)));
        let d = direction(l);
        let zero = s::zero();
        let sign_1 = ops::ge(&point::dot(&d, &vp1), &zero);
        let sign_2 = ops::le(&point::dot(&d, &vp2), &zero);
        match (sign_1.truthy(), sign_2.truthy()) {
            (true, true) => return line_distance(&line(p1(l), p2(l)), other),
            (true, false) => return point::abs(&vp2),
            (false, true) => return point::abs(&vp1),
            _ => {}
        }
    }
    not_implemented("Segment.distance")
}

/// `l.plot_interval(parameter)`.
pub(crate) fn plot_interval(l: &Expr, parameter: &Expr) -> (Expr, i64, i64) {
    let (a, b) = if is_line(l) {
        (-5, 5)
    } else if is_ray(l) {
        (0, 10)
    } else {
        (0, 1)
    };
    (symbol_of(parameter), a, b)
}

/// `l.direction_ratio` and `l.direction_cosine` of the lines in space.
pub(crate) fn direction_ratio(l: &Expr) -> [Expr; 3] {
    if !is_3d(l) {
        no_attribute(l, "direction_ratio");
    }
    let (a, b) = (p1(l), p2(l));
    [x, y, z].map(|c| ops::sub(&c(b), &c(a)))
}

/// `l.random_point(seed)`.
pub(crate) fn random_point(l: &Expr, seed: &rsympy_num::Int) -> Expr {
    let mut rng = rsympy_num::PyRandom::new(seed);
    let t = symbol::dummy(Some("line_dummy"), &[]);
    let pt = entity::arbitrary_point(l, &t);
    let v = if is_ray(l) {
        util::gauss(&mut rng)[0].abs()
    } else if is_segment(l) {
        rng.random()
    } else {
        util::gauss(&mut rng)[0]
    };
    pt.subs(&t, &util::exact(v))
}
