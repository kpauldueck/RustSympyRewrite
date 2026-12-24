//! `sympy.geometry.plane`.

use super::deps;
use super::entity::{self, Entity, is_entity, no_attribute};
use super::line::{self, construct, symbol_of, with_direction_ratio};
use super::point::{self, is_point, new, point3};
use crate::add::add as add_n;
use crate::containers::tuple;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use crate::{ops, sets, symbol};

/// The methods of `Plane`.
pub(crate) struct PlaneClass;

impl Entity for PlaneClass {
    fn rebuild(&self, _: &Expr, args: Vec<Expr>) -> Expr {
        match args.as_slice() {
            [p1, a] => with_normal(p1, a, true),
            [p1, a, b] => through(p1, a, b),
            _ => raise(ErrorKind::TypeError, "Plane.__new__() takes 2 or 3 args"),
        }
    }

    /// `Plane.__contains__`.
    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        let xyz = dummies();
        let k = equation(e, &xyz);
        if line::is_linear(o) {
            let t = symbol::dummy(Some("plane_dummy"), &[]);
            let d = new(&entity::arbitrary_point(o, &t), Some(3), None);
            // k.subs([(x, d.x), (y, d.y), (z, d.z)])
            let e = xyz.iter().zip(d.args()).fold(k, |k, (x, v)| k.subs(x, v));
            return deps::expr_equals(&e, &s::zero()) == Some(true);
        }
        let o = catch_kind(ErrorKind::TypeError, || new(o, Some(3), None));
        o.is_some_and(|o| {
            let rule: PyDict<Expr, Expr> =
                xyz.iter().cloned().zip(o.args().iter().cloned()).collect();
            deps::expr_equals(&k.xreplace(&rule), &s::zero()) == Some(true)
        })
    }

    fn ambient_dimension(&self, _: &Expr) -> usize {
        3
    }

    fn equals(&self, e: &Expr, o: &Expr) -> Option<bool> {
        Some(o.is_cls(C::Plane) && same_plane(e, o))
    }

    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        intersection(e, o)
    }

    fn distance(&self, e: &Expr, o: &Expr) -> Expr {
        distance(e, o)
    }

    fn arbitrary_point(&self, e: &Expr, parameter: &Expr) -> Expr {
        arbitrary_point(e, Some(parameter), None)
    }

    fn parameter_value(&self, e: &Expr, other: &Expr, t: &Expr) -> Vec<(Expr, Expr)> {
        parameter_value(e, other, t, None)
            .unwrap_or_else(|_| not_ported("Plane.parameter_value that gives the point"))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        let dps = rsympy_mpf::prec_to_dps(prec);
        let evalf = |i: &Expr| crate::evalf::evalf(i, dps);
        let normal = e.arg(1).args().iter().map(evalf).collect();
        with_normal(&evalf(e.arg(0)), &tuple(normal), false)
    }
}

/// `x, y, z = [Dummy('plane_dummy') for i in range(3)]`.
fn dummies() -> [Expr; 3] {
    [0, 1, 2].map(|_| symbol::dummy(Some("plane_dummy"), &[]))
}

/// `Plane(p1, normal_vector=a, evaluate=evaluate)`.
pub fn with_normal(p1: &Expr, a: &Expr, evaluate: bool) -> Expr {
    let p1 = new(p1, Some(3), None);
    if !point::is_sequence(a) || a.args().len() != 3 {
        raise(
            ErrorKind::ValueError,
            "Either provide 3 3D points or a point with a normal vector \
             expressed as a sequence of length 3",
        );
    }
    let normal = if evaluate {
        new(a, Some(3), None).args().to_vec()
    } else {
        a.args().to_vec()
    };
    if normal.iter().all(|c| c.is_zero() == Some(true)) {
        raise(ErrorKind::ValueError, "Normal vector cannot be zero vector");
    }
    Expr::make(C::Plane, Data::None, vec![p1, tuple(normal)])
}

/// `Plane(p1, a, b)`.
pub fn through(p1: &Expr, a: &Expr, b: &Expr) -> Expr {
    let [p1, p2, p3] = [p1, a, b].map(|p| new(p, Some(3), None));
    if point::is_collinear(&[p1.clone(), p2.clone(), p3.clone()]) {
        raise(ErrorKind::ValueError, "Enter three non-collinear points");
    }
    let a = point::direction_ratio(&p1, &p2);
    let b = point::direction_ratio(&p1, &p3);
    let normal = deps::cross(&a, &b).to_vec();
    Expr::make(C::Plane, Data::None, vec![p1, tuple(normal)])
}

/// `self.normal_vector`.
pub fn normal_vector(e: &Expr) -> &[Expr] {
    e.arg(1).args()
}

/// `self.p1`.
pub fn p1(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `self.equation(x, y, z)`.
pub fn equation(e: &Expr, xyz: &[Expr; 3]) -> Expr {
    // sum(i*j for i, j in zip(b, c))
    let c = normal_vector(e);
    (0..3).fold(s::zero(), |acc, i| {
        let b = ops::sub(&xyz[i], p1(e).arg(i));
        ops::add(&acc, &ops::mul(&b, &c[i]))
    })
}

/// `cancel(self.equation()/o.equation()).is_constant()`.
fn same_plane(e: &Expr, o: &Expr) -> bool {
    let xyz = dummies();
    deps::is_proportional(&equation(e, &xyz), &equation(o, &xyz))
}

fn norm(v: &[Expr]) -> Expr {
    deps::sqrt(&add_n(v.iter().map(|i| i.powi(2)).collect()))
}

/// `self.angle_between(o)`: `None` for other objects.
pub fn angle_between(e: &Expr, o: &Expr) -> Option<Expr> {
    let n = normal_vector(e);
    let (b, cls) = if o.is_a(Tag::LinearEntity3D) {
        (line::direction_ratio(o).to_vec(), C::Asin)
    } else if o.is_cls(C::Plane) {
        (normal_vector(o).to_vec(), C::Acos)
    } else {
        return None;
    };
    let c = deps::matrix_dot(n, &b);
    let q = ops::div(&c, &ops::mul(&norm(n), &norm(&b)));
    Some(call(cls, vec![q]))
}

/// `self.arbitrary_point(u, v)`.
pub fn arbitrary_point(e: &Expr, u: Option<&Expr>, v: Option<&Expr>) -> Expr {
    let circle = v.is_none();
    let named = |name: &str| symbol::symbol_with(name, &[(crate::Fact::Real, true)]);
    let u = u.map_or_else(|| named(if circle { "t" } else { "u" }), symbol_of);
    let n = normal_vector(e);
    // x1, y1, z1 is a nonzero vector parallel to the plane
    let zero = |x: &Expr| x.is_zero() == Some(true);
    let mut a = if zero(&n[0]) && zero(&n[1]) {
        [s::one(), s::zero(), s::zero()]
    } else {
        [ops::neg(&n[1]), n[0].clone(), s::zero()]
    };
    // x2, y2, z2 is also parallel to the plane, and orthogonal to x1, y1, z1
    let mut b = deps::cross(n, &a);
    let (fu, fv) = match v {
        None => {
            // (the generators read x1, y1 and z1 while these are rebound
            // only after all three are made)
            let (na, nb) = (norm(&a), norm(&b));
            a = a.map(|w| ops::div(&w, &na));
            b = b.map(|w| ops::div(&w, &nb));
            (call(C::Cos, vec![u.clone()]), call(C::Sin, vec![u.clone()]))
        }
        Some(v) => (u, symbol_of(v)),
    };
    let c: [Expr; 3] = std::array::from_fn(|i| {
        let first = ops::add(p1(e).arg(i), &ops::mul(&a[i], &fu));
        ops::add(&first, &ops::mul(&b[i], &fv))
    });
    point3(&c[0], &c[1], &c[2])
}

/// `Plane.are_concurrent(*planes)`.
pub fn are_concurrent(planes: &[Expr]) -> bool {
    let planes = sets::unique(planes.iter().cloned());
    for i in &planes {
        if !i.is_cls(C::Plane) {
            raise(
                ErrorKind::ValueError,
                format!("All objects should be Planes but got {}", i.class_name()),
            );
        }
    }
    let [first, second, rest @ ..] = planes.as_slice() else {
        return false;
    };
    let sol = intersection(first, second);
    let Some(line) = sol.first() else {
        return false;
    };
    // (`planes` lost `first` only, so the loop starts at the third)
    rest.iter().all(|i| {
        intersection(first, i)
            .first()
            .is_some_and(|l| entity::contains(line, l))
    })
}

/// `self.distance(o)`.
fn distance(e: &Expr, o: &Expr) -> Expr {
    if !intersection(e, o).is_empty() {
        return s::zero();
    }
    if matches!(o.cls(), C::Segment3D | C::Ray3D) {
        let (a, b) = (o.arg(0), o.arg(1));
        let at = intersection(e, &construct(C::Line3D, a, b));
        let [pi] = at.as_slice() else {
            raise(
                ErrorKind::ValueError,
                "not enough or too many values to unpack",
            )
        };
        if entity::contains(o, pi) {
            return distance(e, pi);
        }
        // (`in` of a point, if `pi` is `b`)
        if entity::contains(&construct(C::Segment3D, pi, b), a) {
            return distance(e, a);
        }
        if !o.is_cls(C::Segment3D) {
            raise(ErrorKind::AssertionError, "isinstance(o, Segment3D)");
        }
        return distance(e, b);
    }
    // following code handles `Point3D`, `LinearEntity3D`, `Plane`
    let a = if o.is_cls(C::Point3D) {
        o
    } else if line::is_linear(o) || o.is_cls(C::Plane) {
        o.arg(0)
    } else {
        no_attribute(o, "p1")
    };
    let n = point::unit(&new(e.arg(1), Some(3), None));
    ops::abs(&point::dot(&point::sub(a, p1(e)), &n))
}

/// `self.intersection(o)`.
fn intersection(e: &Expr, o: &Expr) -> Vec<Expr> {
    let o = if is_entity(o) {
        o.clone()
    } else {
        new(o, Some(3), None)
    };
    if is_point(&o) {
        return if entity::contains(e, &o) {
            vec![o]
        } else {
            vec![]
        };
    }
    if line::is_linear(&o) {
        // recast to 3D
        let cls = if line::is_segment(&o) {
            C::Segment3D
        } else if line::is_ray(&o) {
            C::Ray3D
        } else {
            C::Line3D
        };
        let o = construct(cls, o.arg(0), o.arg(1));
        if entity::contains(e, &o) {
            return vec![o];
        }
        let t = symbol::dummy(Some("plane_dummy"), &[]);
        let a = new(&entity::arbitrary_point(&o, &t), Some(3), None);
        let n = new(e.arg(1), Some(3), None);
        let eq = point::dot(&point::sub(&a, p1(e)), &n);
        let mut c = deps::solve_single(&eq, &t);
        if c.is_empty() {
            return vec![];
        }
        c.retain(|i| i.is_real() != Some(false));
        if c.len() > 1 {
            c.retain(|i| i.is_real() == Some(true));
        }
        if c.len() != 1 {
            raise(ErrorKind::Undecidable, "not sure which point is real");
        }
        let p = a.subs(&t, &c[0]);
        if !entity::contains(&o, &p) {
            return vec![]; // e.g. a segment might not intersect a plane
        }
        return vec![p];
    }
    if o.is_cls(C::Plane) {
        if same_plane(e, &o) {
            return vec![e.clone()];
        }
        if is_parallel(e, &o) == Some(true) {
            return vec![];
        }
        let c = deps::cross(normal_vector(e), normal_vector(&o));
        return vec![with_direction_ratio(C::Line3D, &common_point(e, &o), &c)];
    }
    // SymPy falls off the end
    not_ported(format!("Plane.intersection of a {}", o.class_name()))
}

/// The solution of the two planes' equations (`linsolve`) with 0 for the
/// free symbol.
fn common_point(e: &Expr, o: &Expr) -> Expr {
    let xyz = dummies();
    let eqs = [e, o].map(|p| equation(p, &xyz));
    let row = |eq: &Expr| {
        let eq = eq.expand(true, &crate::functions::Hints::default());
        let mut c = crate::linear::linear_coeffs(&eq, &xyz)?;
        c[3] = ops::neg(&c[3]);
        c.iter().all(Expr::is_Rational).then_some(c)
    };
    let Some(rows) = eqs.iter().map(row).collect() else {
        let sol = crate::solver_calls::linsolve(&eqs, &xyz).into_iter().next();
        let sol = sol.unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));
        let at_zero = |v: &Expr| xyz.iter().fold(v.clone(), |v, i| v.subs(i, &s::zero()));
        return point3(&at_zero(&sol[0]), &at_zero(&sol[1]), &at_zero(&sol[2]));
    };
    let (rows, pivots) = deps::rref(rows);
    let mut v = [s::zero(), s::zero(), s::zero()];
    for (row, &col) in rows.iter().zip(&pivots) {
        v[col] = row[3].clone();
    }
    point3(&v[0], &v[1], &v[2])
}

/// `self.is_coplanar(o)`: `None` for another kind of object.
pub fn is_coplanar(e: &Expr, o: &Expr) -> Option<bool> {
    if o.is_cls(C::Plane) {
        return Some(same_plane(e, o));
    }
    if o.is_cls(C::Point3D) {
        return Some(entity::contains(e, o));
    } else if o.is_a(Tag::LinearEntity3D) {
        // all(i in self for i in self)
        raise(ErrorKind::TypeError, "'Plane' object is not iterable");
    } else if is_entity(o) {
        // XXX should only be handling 2D objects now
        return Some(normal_vector(e)[..2].iter().all(|i| i.is_cls(C::Zero)));
    }
    None
}

/// `self.is_parallel(l)`: `None` for another kind of object.
pub fn is_parallel(e: &Expr, l: &Expr) -> Option<bool> {
    if l.is_a(Tag::LinearEntity3D) {
        let a = line::direction_ratio(l);
        return Some(deps::matrix_dot(&a, normal_vector(e)).is_cls(C::Zero));
    }
    if l.is_cls(C::Plane) {
        let c = deps::cross(normal_vector(l), normal_vector(e));
        return Some(deps::is_zero_matrix(&c) == Some(true));
    }
    None
}

/// `self.is_perpendicular(l)`.
pub fn is_perpendicular(e: &Expr, l: &Expr) -> bool {
    if l.is_a(Tag::LinearEntity3D) {
        let c = deps::cross(&line::direction_ratio(l), normal_vector(e));
        deps::is_zero_matrix(&c) == Some(true)
    } else if l.is_cls(C::Plane) {
        deps::matrix_dot(normal_vector(l), normal_vector(e)).is_cls(C::Zero)
    } else {
        false
    }
}

/// `self.parallel_plane(pt)`.
pub fn parallel_plane(e: &Expr, pt: &Expr) -> Expr {
    with_normal(pt, e.arg(1), true)
}

/// `self.perpendicular_line(pt)`.
pub fn perpendicular_line(e: &Expr, pt: &Expr) -> Expr {
    if pt.is_a(Tag::LinearEntity3D) {
        raise(
            ErrorKind::ValueError,
            "A 2nd Point or keyword \"direction_ratio\" must be used.",
        );
    }
    with_direction_ratio(C::Line3D, pt, normal_vector(e))
}

/// `self.perpendicular_plane(*pts)`.
pub fn perpendicular_plane(e: &Expr, pts: &[Expr]) -> Expr {
    if pts.len() > 2 {
        raise(
            ErrorKind::ValueError,
            "No more than 2 pts should be provided.",
        );
    }
    let mut pts = pts.to_vec();
    if pts.is_empty() {
        pts.push(p1(e).clone());
    }
    let n = normal_vector(e);
    // x == y == 0
    let upright = n[0] == n[1] && n[1].is_cls(C::Zero);
    let axis = |i: usize| {
        let v: [Expr; 3] = std::array::from_fn(|j| Expr::integer(i64::from(i == j)));
        point3(&v[0], &v[1], &v[2])
    };
    if pts.len() == 1 {
        let dir = axis(if upright { 1 } else { 2 });
        if !is_point(&pts[0]) {
            not_ported("Plane.perpendicular_plane of coordinates");
        }
        pts.push(point::add(&pts[0], &dir));
    }
    let [p1, p2] = [0, 1].map(|i| new(&pts[i], Some(3), None));
    let l = construct(C::Line3D, &p1, &p2);
    let normal = with_direction_ratio(C::Line3D, &p1, n);
    let p3 = if entity::contains(&normal, &l) {
        // XXX should an error be raised instead?
        // there are infinitely many perpendicular planes;
        // the z axis is the normal so pick a pt on the y-axis (case 1)
        // else pick a pt on the z axis (case 2)
        let p3 = axis(if upright { 1 } else { 2 });
        // in case that point is already given, move it a bit
        if entity::contains(&l, &p3) {
            point::mul(&p3, &Expr::integer(2)) // case 3
        } else {
            p3
        }
    } else {
        point::add(&p1, &point::point(n)) // case 4
    };
    through(&p1, &p2, &p3)
}

/// `self.projection_line(line)`.
pub fn projection_line(e: &Expr, l: &Expr) -> Expr {
    if !line::is_linear(l) {
        entity::not_implemented("Enter a linear entity only");
    }
    let (a, b) = (projection(e, l.arg(0)), projection(e, l.arg(1)));
    if a == b {
        // projection does not imply intersection so for
        // this case (line parallel to plane's normal) we
        // return the projection point
        return a;
    }
    let cls = if line::is_line(l) {
        C::Line3D
    } else if line::is_ray(l) {
        C::Ray3D
    } else {
        C::Segment3D
    };
    construct(cls, &a, &b)
}

/// `self.projection(pt)`.
pub fn projection(e: &Expr, pt: &Expr) -> Expr {
    let rv = new(pt, Some(3), None);
    if entity::contains(e, &rv) {
        return rv;
    }
    let end = point::add(&rv, &new(e.arg(1), Some(3), None));
    intersection(e, &construct(C::Line3D, &rv, &end))
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `self.random_point(seed)`.
pub(crate) fn random_point(e: &Expr, rng: &mut rsympy_num::PyRandom) -> Expr {
    use super::util;
    let [x, y, _] = dummies();
    let v = util::gauss(rng);
    let two = Expr::integer(2);
    let params = |v: f64| ops::sub(&ops::mul(&two, &util::exact(v)), &s::one());
    let items = vec![(x.clone(), params(v[0])), (y.clone(), params(v[1]))];
    let pt = arbitrary_point(e, Some(&x), Some(&y));
    crate::basic::subs(&pt, crate::basic::SubsArgs::Unordered(items), false)
}

/// `self.parameter_value(other, u, v)`: a dict, or `other` (as `Err`) if
/// that is `p1`. `u` and `v` are what `isinstance(u, Symbol)` is asked of.
pub(crate) fn parameter_value(
    e: &Expr,
    other: &Expr,
    u: &Expr,
    v: Option<&Expr>,
) -> Result<Vec<(Expr, Expr)>, Expr> {
    let other = if entity::is_entity(other) {
        other.clone()
    } else {
        new(other, Some(3), None)
    };
    if !is_point(&other) {
        raise(ErrorKind::ValueError, "other must be a point");
    }
    if other == *p1(e) {
        return Err(other);
    }
    let sol = match v {
        None if u.is_a(Tag::Symbol) => {
            let delta = point::sub(&arbitrary_point(e, Some(u), None), p1(e));
            let eq = point::sub(&delta, &point::unit(&point::sub(&other, p1(e))));
            deps::solve_dict(&[eq], std::slice::from_ref(u))
        }
        Some(v) if u.is_a(Tag::Symbol) && v.is_a(Tag::Symbol) => {
            let pt = arbitrary_point(e, Some(u), Some(v));
            let eq = point::sub(&pt, &other);
            deps::solve_dict(&[eq], &[u.clone(), v.clone()])
        }
        _ => raise(ErrorKind::ValueError, "expecting 1 or 2 symbols"),
    };
    let sol = sol.into_iter().next();
    Ok(sol.unwrap_or_else(|| raise(ErrorKind::ValueError, "Given point is not on Plane")))
}
