//! `sympy.geometry.ellipse`.

use super::entity::{self, Entity};
use super::helpers::{self, coords, first, py_max, sqrt, symbol, unused};
use super::{deps, line, point, polygon, util};
use crate::basic::{SubsArgs, subs};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::{Data, Expr};
use crate::functions::{abs, cos, sin};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;

/// The methods of `Ellipse` and `Circle`.
pub(crate) struct EllipseClass;

/// The module's `x, y = [Dummy('ellipse_dummy', real=True) for i in range(2)]`.
fn xy() -> [Expr; 2] {
    [101, 102].map(|n| helpers::module_dummy("ellipse_dummy", n))
}

/// `isinstance(e, Ellipse)`.
pub fn is_ellipse(e: &Expr) -> bool {
    e.is_a(Tag::Ellipse)
}

fn is_circle(e: &Expr) -> bool {
    e.is_cls(C::Circle)
}

/// `Point(p, dim=2)`.
fn point_2d(p: &Expr) -> Expr {
    point::new(p, Some(2), None)
}

/// `Ellipse(center, hradius, vradius, eccentricity, evaluate=evaluate)`.
pub fn ellipse(
    center: Option<&Expr>,
    hradius: Option<&Expr>,
    vradius: Option<&Expr>,
    eccentricity: Option<&Expr>,
    evaluate: Option<bool>,
) -> Expr {
    let center = match center {
        None => point::point2(&s::zero(), &s::zero()),
        Some(c) => {
            if !point::is_sequence(c) {
                // `len(center)`
                raise(
                    ErrorKind::TypeError,
                    format!("object of type '{}' has no len()", c.class_name()),
                );
            }
            if c.args().len() != 2 {
                raise(
                    ErrorKind::ValueError,
                    "The center of \"Ellipse\" must be a two dimensional point",
                );
            }
            point_2d(c)
        }
    };
    let given = [hradius, vradius, eccentricity];
    if given.iter().flatten().count() != 2 {
        raise(
            ErrorKind::ValueError,
            "Exactly two arguments of \"hradius\", \"vradius\", and \"eccentricity\" must not \
             be None.",
        );
    }
    let (hradius, vradius) = match (hradius, vradius, eccentricity) {
        (_, _, Some(e)) => {
            if e.is_negative() == Some(true) {
                raise(
                    ErrorKind::GeometryError,
                    "Eccentricity of ellipse/circle should lie between [0, 1)",
                );
            }
            let f = sqrt(&(Expr::integer(1) - e.powi(2)));
            match (hradius, vradius) {
                (None, Some(v)) => (v / &f, v.clone()),
                (Some(h), None) => (h.clone(), h * &f),
                _ => unreachable!("two are given"),
            }
        }
        (Some(h), Some(v), None) => (h.clone(), v.clone()),
        _ => unreachable!("two are given"),
    };
    if hradius == vradius {
        return circle_with(&center, &hradius, evaluate);
    }
    let zero = |e: &Expr| e.is_cls(C::Zero);
    if zero(&hradius) || zero(&vradius) {
        let (x, y) = (center.arg(0), center.arg(1));
        return line::segment(
            &point::point2(&(x - &hradius), &(y - &vradius)),
            &point::point2(&(x + &hradius), &(y + &vradius)),
        );
    }
    if hradius.is_real() == Some(false) || vradius.is_real() == Some(false) {
        raise(
            ErrorKind::GeometryError,
            "Invalid value encountered when computing hradius / vradius.",
        );
    }
    Expr::make(C::Ellipse, Data::None, vec![center, hradius, vradius])
}

/// `Circle(center, radius)`.
pub fn circle(center: &Expr, radius: &Expr) -> Expr {
    circle_with(center, radius, None)
}

/// `Circle(center, radius, evaluate=evaluate)`.
pub fn circle_with(center: &Expr, radius: &Expr, evaluate: Option<bool>) -> Expr {
    let c = point::new(center, Some(2), evaluate);
    // this will prohibit imaginary radius
    let r = catch_kind(ErrorKind::ValueError, || {
        point::x(&point::new(&coords(radius, &s::zero()), None, evaluate))
    })
    .unwrap_or_else(|| {
        raise(
            ErrorKind::GeometryError,
            "Circle with imaginary radius is not permitted",
        )
    });
    new_circle(c, r)
}

/// The end of `Circle.__new__`.
fn new_circle(c: Expr, r: Expr) -> Expr {
    if r.is_cls(C::Zero) {
        return c;
    }
    Expr::make(C::Circle, Data::None, vec![c, r])
}

/// `Circle(p1, p2, p3, evaluate=evaluate)`.
pub fn circle_through(points: &[Expr; 3], evaluate: Option<bool>) -> Expr {
    let args: Vec<Expr> = points
        .iter()
        .map(|a| point::new(a, Some(2), evaluate))
        .collect();
    let t = polygon::triangle(&args, None);
    if !t.is_cls(C::Triangle) {
        return t;
    }
    new_circle(polygon::circumcenter(&t), polygon::circumradius(&t))
}

/// `Circle(equation, x=x, y=y, evaluate=evaluate)`: `x` and `y` are Symbols, or
/// `Str`s.
pub fn circle_from_equation(equation: &Expr, x: &Expr, y: &Expr, evaluate: Option<bool>) -> Expr {
    let bad = || -> ! {
        raise(
            ErrorKind::GeometryError,
            "The given equation is not that of a circle.",
        )
    };
    let mut equation = if equation.is_a(Tag::Relational) {
        equation.func(equation.args().iter().map(expand).collect())
    } else {
        expand(equation)
    };
    if equation.is_cls(C::Equality) {
        equation = equation.arg(0) - equation.arg(1);
    }
    let x = util::find(x, &equation);
    let y = util::find(y, &equation);
    let Some(coeffs) =
        crate::linear::linear_coeffs(&equation, &[x.powi(2), y.powi(2), x.clone(), y.clone()])
    else {
        bad()
    };
    let [a, b, c, d, e] = <[Expr; 5]>::try_from(coeffs).expect("five coefficients");
    if a.is_cls(C::Zero) || b.is_cls(C::Zero) || a != b {
        bad();
    }
    let center_x = -c / &a / 2;
    let center_y = -d / &b / 2;
    let r2 = center_x.powi(2) + center_y.powi(2) - e / &a;
    circle_with(&coords(&center_x, &center_y), &sqrt(&r2), evaluate)
}

/// `e.expand()`.
fn expand(e: &Expr) -> Expr {
    e.expand(true, &crate::functions::Hints::default())
}

/// `Ellipse.__eq__`: also of an Ellipse and a Circle.
pub(crate) fn eq(a: &Expr, b: &Expr) -> bool {
    is_ellipse(a)
        && is_ellipse(b)
        && a.arg(0) == b.arg(0)
        && hradius(a) == hradius(b)
        && vradius(a) == vradius(b)
}

/// `e.center`.
pub fn center(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `e.hradius`.
pub fn hradius(e: &Expr) -> Expr {
    e.arg(1).clone()
}

/// `e.vradius`.
pub fn vradius(e: &Expr) -> Expr {
    if is_circle(e) {
        return abs(e.arg(1));
    }
    e.arg(2).clone()
}

/// `e.major`.
pub fn major(e: &Expr) -> Expr {
    longer(e, true)
}

/// `e.minor`.
pub fn minor(e: &Expr) -> Expr {
    longer(e, false)
}

fn longer(e: &Expr, longer: bool) -> Expr {
    let [a, b] = &e.args()[1..] else {
        return e.arg(1).clone();
    };
    let o = if longer { b - a } else { a - b };
    let o = crate::ops::lt(&o, &s::zero());
    if o.is_cls(C::BooleanTrue) {
        a.clone()
    } else if o.is_cls(C::BooleanFalse) {
        b.clone()
    } else if longer {
        hradius(e)
    } else {
        vradius(e)
    }
}

/// `e.foci`; `None` as in SymPy.
pub fn foci(e: &Expr) -> Option<[Expr; 2]> {
    let c = center(e);
    let (hr, vr) = (hradius(e), vradius(e));
    if hr == vr {
        return Some([c.clone(), c.clone()]);
    }
    // calculate focus distance manually, since focus_distance calls this
    // routine
    let fd = sqrt(&(major(e).powi(2) - minor(e).powi(2)));
    let zero = s::zero();
    let nfd = -&fd;
    let shift = |x: &Expr, y: &Expr| point::add(c, &point::point2(x, y));
    if hr == minor(e) {
        // foci on the y-axis
        Some([shift(&zero, &nfd), shift(&zero, &fd)])
    } else if hr == major(e) {
        // foci on the x-axis
        Some([shift(&nfd, &zero), shift(&fd, &zero)])
    } else {
        None
    }
}

fn some_foci(e: &Expr) -> [Expr; 2] {
    foci(e).unwrap_or_else(|| raise(ErrorKind::TypeError, "the foci are None"))
}

/// `e.focus_distance`.
pub fn focus_distance(e: &Expr) -> Expr {
    point::distance(center(e), &some_foci(e)[0])
}

/// `e.eccentricity`.
pub fn eccentricity(e: &Expr) -> Expr {
    focus_distance(e) / major(e)
}

/// `e.apoapsis`.
pub fn apoapsis(e: &Expr) -> Expr {
    major(e) * (Expr::integer(1) + eccentricity(e))
}

/// `e.periapsis`.
pub fn periapsis(e: &Expr) -> Expr {
    major(e) * (Expr::integer(1) - eccentricity(e))
}

/// `e.semilatus_rectum`.
pub fn semilatus_rectum(e: &Expr) -> Expr {
    major(e) * (Expr::integer(1) - eccentricity(e).powi(2))
}

/// `e.area`.
pub fn area(e: &Expr) -> Expr {
    deps::simplify(&(s::pi() * hradius(e) * vradius(e)))
}

/// `e.circumference`.
pub fn circumference(e: &Expr) -> Expr {
    if is_circle(e) {
        return Expr::integer(2) * s::pi() * e.arg(1);
    }
    let ecc = eccentricity(e);
    if ecc.is_cls(C::One) {
        // degenerate
        Expr::integer(4) * major(e)
    } else if ecc.is_cls(C::Zero) {
        // circle
        Expr::integer(2) * s::pi() * hradius(e)
    } else {
        Expr::integer(4) * major(e) * deps::elliptic_e(&ecc.powi(2))
    }
}

/// `e.equation(x, y, _slope)`: `x` and `y` are Symbols, or `Str`s.
pub fn equation(e: &Expr, x: &Expr, y: &Expr, slope: Option<&Expr>) -> Expr {
    let x = symbol(x, None);
    let y = symbol(y, None);
    let dx = x - center(e).arg(0);
    let dy = y - center(e).arg(1);
    if is_circle(e) {
        return dx.powi(2) + dy.powi(2) - major(e).powi(2);
    }
    if let Some(slope) = slope {
        let l_ = (&dy - slope * &dx).powi(2);
        let l = (slope * &dy + dx).powi(2);
        let h = Expr::integer(1) + slope.powi(2);
        let b = &h * &major(e).powi(2);
        let a = h * minor(e).powi(2);
        return l / b + l_ / a - 1;
    }
    let t1 = (dx / hradius(e)).powi(2);
    let t2 = (dy / vradius(e)).powi(2);
    t1 + t2 - 1
}

/// `e.evolute(x, y)`.
pub fn evolute(e: &Expr, x: &Expr, y: &Expr) -> Expr {
    if e.args().len() != 3 {
        raise(
            ErrorKind::NotImplementedError,
            "Evolute of arbitrary Ellipse is not supported.",
        );
    }
    let x = symbol(x, None);
    let y = symbol(y, None);
    let p = Expr::rational(2, 3);
    let t1 = (hradius(e) * (x - center(e).arg(0))).pow(&p);
    let t2 = (vradius(e) * (y - center(e).arg(1))).pow(&p);
    t1 + t2 - (hradius(e).powi(2) - vradius(e).powi(2)).pow(&p)
}

fn not_two_dimensional() -> ! {
    raise(
        ErrorKind::TypeError,
        "Entity must be two dimensional, not three dimensional",
    )
}

/// `[Point(i) for i in result]`, `ordered`.
fn ordered_points(result: Vec<Vec<Expr>>) -> Vec<Expr> {
    crate::compare::ordered(result.iter().map(|i| point::point(i)).collect())
}

/// `e.is_tangent(o)`.
pub fn is_tangent(e: &Expr, o: &Expr) -> Option<bool> {
    let tangent = |e: &Expr, p: &Expr| first(tangent_lines(e, p));
    if o.is_cls(C::Point2D) {
        Some(false)
    } else if is_ellipse(o) {
        if eq(o, e) {
            return Some(true);
        }
        let hits = entity::intersection(e, o);
        Some(
            !hits.is_empty()
                && hits
                    .iter()
                    .all(|i| entity::equals(&tangent(e, i), &tangent(o, i)) == Some(true)),
        )
    } else if o.is_cls(C::Line2D) {
        let hit = entity::intersection(e, o);
        match hit.as_slice() {
            [] => Some(false),
            [_] => Some(true),
            // might return None if it can't decide
            [a, b, ..] => entity::equals(a, b),
        }
    } else if matches!(o.cls(), C::Segment2D | C::Ray2D) {
        let hit = entity::intersection(e, o);
        Some(match hit.as_slice() {
            [p] => entity::contains(&tangent(e, p), o),
            _ => false,
        })
    } else if o.is_a(Tag::Polygon) {
        Some(
            polygon::sides(o)
                .iter()
                .all(|s| is_tangent(e, s) == Some(true)),
        )
    } else if o.is_a(Tag::LinearEntity3D) || o.is_cls(C::Point3D) {
        not_two_dimensional()
    } else {
        raise(
            ErrorKind::TypeError,
            format!("Is_tangent not handled for {}", o.class_name()),
        )
    }
}

/// `e.normal_lines(p, prec)`.
pub fn normal_lines(e: &Expr, p: &Expr, prec: Option<i64>) -> Vec<Expr> {
    let p = point_2d(p);
    let c = center(e);
    let mut rv = Vec::new();
    if p.arg(0) == c.arg(0) {
        rv.push(line::line_slope(c, &s::infinity()));
    }
    if p.arg(1) == c.arg(1) {
        rv.push(line::line_slope(c, &s::zero()));
    }
    if !rv.is_empty() {
        // at these special orientations of p either 1 or 2 normals
        // exist and we are done
        return rv;
    }
    // find the 4 normal points and construct lines through them with
    // the corresponding slope
    let [x, y] = xy();
    let eq = equation(e, &x, &y, None);
    let dydx = util::idiff(&eq, &y, None, &x, 1).expect("n = 1");
    let norm = Expr::integer(-1) / dydx;
    let slope = line::slope(&line::line(&p, &coords(&x, &y)));
    let seq = slope - &norm;
    let yis = first(deps::solve_one(&seq, &y));
    let xeq = expand(&eq.subs(&y, &yis).as_numer_denom().0);
    if xeq.free_symbols().len() != 1 {
        raise(
            ErrorKind::NotImplementedError,
            "intersections for the general ellipse are not supported",
        );
    }
    let xsol =
        deps::real_roots(&xeq, &x).unwrap_or_else(|| deps::nsort_real(&deps::solve_one(&xeq, &x)));
    let mut points: Vec<Expr> = xsol
        .iter()
        .map(|i| point::point2(i, &first(deps::solve_one(&eq.subs(&x, i), &y))))
        .collect();
    let mut slopes: Vec<Expr> = points
        .iter()
        .map(|pt| {
            let pairs = vec![
                (x.clone(), pt.arg(0).clone()),
                (y.clone(), pt.arg(1).clone()),
            ];
            subs(&norm, SubsArgs::Sequence(pairs), false)
        })
        .collect();
    if let Some(prec) = prec {
        let n = |e: &Expr| crate::evalf::N(e, prec);
        points = points.iter().map(n).collect();
        slopes = slopes
            .iter()
            .map(|i| {
                if crate::basic::is_illegal(i) {
                    i.clone()
                } else {
                    n(i)
                }
            })
            .collect();
    }
    points
        .iter()
        .zip(&slopes)
        .map(|(pt, s)| line::line_slope(pt, s))
        .collect()
}

/// `e.tangent_lines(p)`.
pub fn tangent_lines(e: &Expr, p: &Expr) -> Vec<Expr> {
    let p = point_2d(p);
    if entity::encloses_point(e, &p) == Some(true) {
        return vec![];
    }
    let (px, py) = (p.arg(0), p.arg(1));
    if entity::contains(e, &p) {
        let delta = point::sub(center(e), &p);
        let rise = vradius(e).powi(2) * delta.arg(0);
        let run = -hradius(e).powi(2) * delta.arg(1);
        let p2 = point::point2(
            &deps::simplify(&(px + &run)),
            &deps::simplify(&(py + &rise)),
        );
        return vec![line::line(&p, &p2)];
    }
    let [f1, f2] = some_foci(e);
    let test = Expr::integer(2) * hradius(e) - point::distance(&f1, &p) - point::distance(&f2, &p);
    if test.is_number() && test.is_positive() == Some(true) {
        return vec![];
    }
    // else p is outside the ellipse or we can't tell. In case of the
    // latter, the solutions returned will only be valid if
    // the point is not inside the ellipse; if it is, nan will result.
    let [x, y] = xy();
    let eq = equation(e, &x, &y, None);
    let tangent_points = super::conic::tangent_points(&eq, &p, &x, &y).unwrap_or_else(|| {
        let dydx = util::idiff(&eq, &y, None, &x, 1).expect("n = 1");
        let slope = line::slope(&line::line(&p, &point::point2(&x, &y)));
        deps::solve_tuples(&[slope - dydx, eq], &[x, y])
    });
    let point_at = |i: usize| -> Expr {
        match tangent_points.get(i) {
            Some(t) => crate::containers::tuple(t.clone()),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    };
    // handle horizontal and vertical tangent lines
    if let [t] = tangent_points.as_slice() {
        let along = |x: i64, y: i64| {
            let d = point::point2(&Expr::integer(x), &Expr::integer(y));
            line::line(&p, &point::add(&p, &d))
        };
        if t[0] == *px || t[1] == *py {
            return vec![along(1, 0), along(0, 1)];
        }
        return vec![along(0, 1), line::line(&p, &point_at(0))];
    }
    // others
    vec![line::line(&p, &point_at(0)), line::line(&p, &point_at(1))]
}

/// `e.auxiliary_circle()`.
pub fn auxiliary_circle(e: &Expr) -> Expr {
    let r = crate::functions::minmax::max(vec![hradius(e), vradius(e)]);
    circle(center(e), &r)
}

/// `e.director_circle()`.
pub fn director_circle(e: &Expr) -> Expr {
    circle(center(e), &sqrt(&(hradius(e).powi(2) + vradius(e).powi(2))))
}

/// `e.random_point(seed)`, given the `rng.random()` it uses.
pub fn random_point(e: &Expr, random: f64) -> Expr {
    let t = symbol(&helpers::name("t"), None);
    let p = entity::arbitrary_point(e, &t);
    // get a random value in [-1, 1) corresponding to cos(t)
    // and confirm that it will test as being in the ellipse
    let scale = (1u64 << 53) as f64;
    let r = Expr::rational((random * scale) as i64, 1i64 << 53);
    let c = Expr::integer(2) * r - 1;
    let s = sqrt(&(Expr::integer(1) - c.powi(2)));
    point::point2(&p.arg(0).subs(&cos(&t), &c), &p.arg(1).subs(&sin(&t), &s))
}

/// `e.second_moment_of_area(point)`: (I_xx, I_yy, I_xy).
pub fn second_moment_of_area(e: &Expr, point: Option<&Expr>) -> [Expr; 3] {
    let i_xx = s::pi() * hradius(e) * vradius(e).powi(3) / 4;
    let i_yy = s::pi() * hradius(e).powi(3) * vradius(e) / 4;
    let i_xy = s::zero();
    let Some(p) = point else {
        return [i_xx, i_yy, i_xy];
    };
    // parallel axis theorem
    let (dx, dy) = (p.arg(0) - center(e).arg(0), p.arg(1) - center(e).arg(1));
    let a = area(e);
    [
        i_xx + &a * &dy.powi(2),
        i_yy + &a * &dx.powi(2),
        i_xy + a * dx * dy,
    ]
}

/// `e.polar_second_moment_of_area()`.
pub fn polar_second_moment_of_area(e: &Expr) -> Expr {
    let [a, b, _] = second_moment_of_area(e, None);
    a + b
}

/// `e.section_modulus(point)`.
pub fn section_modulus(e: &Expr, point: Option<&Expr>) -> [Expr; 2] {
    let (x_c, y_c) = (center(e).arg(0), center(e).arg(1));
    let (x, y) = match point {
        None => {
            // taking x and y as maximum distances from centroid
            let [x_min, y_min, x_max, y_max] = entity::bounds(e);
            let y = py_max(vec![y_c - &y_min, y_max - y_c]);
            let x = py_max(vec![x_c - &x_min, x_max - x_c]);
            (x, y)
        }
        Some(p) => {
            // taking x and y as distances of the given point from the center
            let p = point_2d(p);
            (p.arg(0) - x_c, p.arg(1) - y_c)
        }
    };
    let [a, b, _] = second_moment_of_area(e, None);
    [a / y, b / x]
}

/// `e._svg(scale_factor, fill_color)`, given `str(2. * scale_factor)`.
pub(crate) fn svg(e: &Expr, width: &str, fill_color: &str) -> String {
    let n = |e: &Expr| crate::evalf::N(e, 15);
    let c = n(center(e));
    format!(
        "<ellipse fill=\"{fill_color}\" stroke=\"#555555\" stroke-width=\"{width}\" \
         opacity=\"0.6\" cx=\"{}\" cy=\"{}\" rx=\"{}\" ry=\"{}\"/>",
        c.arg(0),
        c.arg(1),
        n(&hradius(e)),
        n(&vradius(e))
    )
}

impl Entity for EllipseClass {
    fn rebuild(&self, e: &Expr, args: Vec<Expr>) -> Expr {
        match (e.cls(), args.as_slice()) {
            (C::Circle, args) => circle_args(args, None),
            (_, args) if args.len() <= 4 => {
                ellipse(args.first(), args.get(1), args.get(2), args.get(3), None)
            }
            _ => raise(ErrorKind::TypeError, "Ellipse() takes at most 4 arguments"),
        }
    }

    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        if point::is_point(o) {
            let [x, y] = xy();
            let res = equation(e, &x, &y, None);
            let at = vec![(x, o.arg(0).clone()), (y, o.arg(1).clone())];
            let res = subs(&res, SubsArgs::Unordered(at), false);
            return deps::simplifies_to_zero(&res);
        }
        eq(e, o)
    }

    fn area(&self, e: &Expr) -> Expr {
        area(e)
    }

    fn center(&self, e: &Expr) -> Expr {
        center(e).clone()
    }

    fn hradius(&self, e: &Expr) -> Expr {
        hradius(e)
    }

    fn ambient_dimension(&self, _e: &Expr) -> usize {
        2
    }

    fn bounds(&self, e: &Expr) -> [Expr; 4] {
        let (h, v) = (hradius(e), vradius(e));
        let (x, y) = (center(e).arg(0), center(e).arg(1));
        [x - &h, y - &v, x + &h, y + &v]
    }

    fn encloses_point(&self, e: &Expr, p: &Expr) -> Option<bool> {
        let p = point_2d(p);
        if entity::contains(e, &p) {
            return Some(false);
        }
        // if the combined distance from the foci to p (h1 + h2) is less
        // than the combined distance from the foci to the minor axis
        // (which is the same as the major axis length) then p is inside
        // the ellipse
        let [h1, h2] = some_foci(e).map(|f| point::distance(&f, &p));
        let test = Expr::integer(2) * major(e) - (h1 + h2);
        test.is_positive()
    }

    /// (`e` itself, in a list, where SymPy returns `e`.)
    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        let [x, y] = xy();
        if point::is_point(o) {
            return match entity::contains(e, o) {
                true => vec![o.clone()],
                false => vec![],
            };
        } else if matches!(o.cls(), C::Segment2D | C::Ray2D) {
            let l = line::equation(&line::line(o.arg(0), o.arg(1)), &x, &y);
            let result = deps::solve_set(&[equation(e, &x, &y, None), l], &[x, y]);
            let inside = result
                .into_iter()
                .filter(|i| entity::contains(o, &crate::containers::tuple(i.clone())))
                .collect();
            return ordered_points(inside);
        } else if o.is_a(Tag::Polygon) {
            return entity::intersection(o, e);
        } else if is_ellipse(o) || o.is_cls(C::Line2D) {
            if eq(o, e) {
                return vec![e.clone()];
            }
            let other = match is_ellipse(o) {
                true => equation(o, &x, &y, None),
                false => line::equation(o, &x, &y),
            };
            let eqs = [equation(e, &x, &y, None), other];
            return ordered_points(deps::solve_set(&eqs, &[x, y]));
        } else if o.is_a(Tag::LinearEntity3D) {
            not_two_dimensional()
        }
        raise(
            ErrorKind::TypeError,
            format!("Intersection not handled for {}", o.class_name()),
        )
    }

    fn equals(&self, e: &Expr, o: &Expr) -> Option<bool> {
        Some(eq(e, o))
    }

    fn arbitrary_point(&self, e: &Expr, parameter: &Expr) -> Expr {
        let t = unused(symbol(parameter, None), &e.free_symbols());
        point::point2(
            &(center(e).arg(0) + hradius(e) * cos(&t)),
            &(center(e).arg(1) + vradius(e) * sin(&t)),
        )
    }

    fn reflect(&self, e: &Expr, line: &Expr) -> Expr {
        let c = || entity::reflect(center(e), line);
        if is_circle(e) {
            return circle(&c(), &-e.arg(1));
        }
        let slope = line::slope(line);
        if slope.is_cls(C::Zero) || slope.is_cls(C::Infinity) {
            return ellipse(
                Some(&c()),
                Some(&-hradius(e)),
                Some(&vradius(e)),
                None,
                None,
            );
        }
        raise(
            ErrorKind::NotImplementedError,
            "General Ellipse is not supported but the equation of the reflected Ellipse is given",
        )
    }

    fn rotate(&self, e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
        let c = || entity::rotate(center(e), angle, pt);
        let integer = |x: Expr| x.is_integer() == Some(true);
        if hradius(e) == vradius(e) {
            return e.func(vec![c(), hradius(e)]);
        }
        if integer(angle / s::pi()) {
            return entity::default_rotate(e, angle, pt);
        }
        if integer(Expr::integer(2) * angle / s::pi()) {
            return e.func(vec![c(), vradius(e), hradius(e)]);
        }
        // XXX see https://github.com/sympy/sympy/issues/2815 for general ellipes
        raise(
            ErrorKind::NotImplementedError,
            "Only rotations of pi/2 are currently supported for Ellipse.",
        )
    }

    fn scale(&self, e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
        if let Some(pt) = pt {
            return about(e, &point_2d(pt), x, y);
        }
        let c = entity::scale(center(e), x, y, None);
        if is_circle(e) {
            let (x, y) = (crate::ops::abs(x), crate::ops::abs(y));
            let r = e.arg(1);
            if x == y {
                return circle(&c, &(x * r));
            }
            return ellipse(Some(&c), Some(&(r * &x)), Some(&(r * &y)), None, None);
        }
        ellipse(
            Some(&c),
            Some(&(hradius(e) * x)),
            Some(&(vradius(e) * y)),
            None,
            None,
        )
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        if is_circle(e) {
            let dps = rsympy_mpf::prec_to_dps(prec);
            let n = |e: &Expr| crate::evalf::evalf(e, dps);
            return circle_with(&n(e.arg(0)), &n(e.arg(1)), Some(false));
        }
        crate::sets::eval_evalf(e, prec)
    }
}

/// `Circle(*args, evaluate=evaluate)`.
pub(crate) fn circle_args(args: &[Expr], evaluate: Option<bool>) -> Expr {
    match args {
        [eq] if eq.is_a(Tag::Expr) || eq.is_cls(C::Equality) => {
            circle_from_equation(eq, &helpers::name("x"), &helpers::name("y"), evaluate)
        }
        [c, r] => circle_with(c, r, evaluate),
        [a, b, c] => circle_through(&[a.clone(), b.clone(), c.clone()], evaluate),
        _ => raise(
            ErrorKind::GeometryError,
            "Circle.__new__ received unknown arguments",
        ),
    }
}

/// `e.translate(*(-pt).args).scale(x, y).translate(*pt.args)`.
pub(crate) fn about(e: &Expr, pt: &Expr, x: &Expr, y: &Expr) -> Expr {
    let back = point::neg(pt);
    let e = entity::translate(e, back.arg(0), back.arg(1));
    let e = entity::scale(&e, x, y, None);
    entity::translate(&e, pt.arg(0), pt.arg(1))
}
