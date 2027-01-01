//! `sympy.geometry.polygon`.

use super::ellipse::{about, circle, circle_through};
use super::entity::{self, Entity};
use super::helpers::{
    self, all_equal, coords, first, gt, le, lt, name, py_max, py_min, symbol, unused,
};
use super::{deps, line, point};
use crate::basic::{SubsArgs, subs};
use crate::compare::ordered;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::{abs, call, cos, sin};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// The methods of `Polygon`, `RegularPolygon` and `Triangle`.
pub(crate) struct PolygonClass;

/// The module's `x, y, T = [Dummy('polygon_dummy', real=True) for i in
/// range(3)]`.
fn xyt() -> [Expr; 3] {
    [201, 202, 203].map(|n| helpers::module_dummy("polygon_dummy", n))
}

/// `isinstance(e, Polygon)`.
pub fn is_polygon(e: &Expr) -> bool {
    e.is_a(Tag::Polygon)
}

fn is_regular(e: &Expr) -> bool {
    e.is_cls(C::RegularPolygon)
}

/// `Point(p, dim=2)`.
fn point_2d(p: &Expr) -> Expr {
    point::new(p, Some(2), None)
}

fn origin() -> Expr {
    coords(&s::zero(), &s::zero())
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

fn attribute_error(what: &str) -> ! {
    raise(ErrorKind::AttributeError, what.to_string())
}

fn value_error(what: &str) -> ! {
    raise(ErrorKind::ValueError, what.to_string())
}

/// `v[i]` for a Python index, as an index of `v`.
fn at(len: usize, i: isize) -> usize {
    let j = if i < 0 { i + len as isize } else { i };
    if j < 0 || j >= len as isize {
        index_error()
    }
    j as usize
}

// ---------------------------------------------------------------------------
// equality: the vertices from any start, either way round

/// A hash of `args` that is the same for every [`same_ring`] of them: a sum
/// over the pairs of neighbours.
pub(crate) fn ring_hash(args: &[Expr]) -> u64 {
    let n = args.len();
    // (not a multiple of `v`, or the sums of other pairs would be the same)
    let mix = |v: u64| {
        let v = (v ^ (v >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let v = (v ^ (v >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        v ^ (v >> 31)
    };
    (0..n)
        .map(|i| {
            let (a, b) = (args[i].hash_value(), args[(i + 1) % n].hash_value());
            mix(mix(a).wrapping_add(mix(b)))
        })
        .fold(n as u64, u64::wrapping_add)
}

/// Whether the `_hashable_content()`s of two Polygons are equal: `b` is a
/// rotation of `a`, or of `a` reversed.
pub(crate) fn same_ring(a: &[Expr], b: &[Expr]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    n == 0
        || (0..n).any(|k| {
            a[0] == b[k]
                && ((1..n).all(|i| a[i] == b[(k + i) % n])
                    || (1..n).all(|i| a[i] == b[(k + n - i) % n]))
        })
}

/// `least_rotation(x)`.
fn least_rotation(x: &[usize]) -> usize {
    let n = x.len();
    let s = |i: usize| x[i % n];
    let mut f: Vec<isize> = vec![-1; 2 * n]; // Failure function
    let mut k = 0; // Least rotation of string found so far
    for j in 1..2 * n {
        let sj = s(j);
        let mut i = f[j - k - 1];
        while i != -1 && sj != s(k + i as usize + 1) {
            if sj < s(k + i as usize + 1) {
                k = j - i as usize - 1;
            }
            i = f[i as usize];
        }
        if sj != s((k as isize + i + 1) as usize) {
            if sj < s(k) {
                k = j;
            }
            f[j - k] = -1;
        } else {
            f[j - k] = i + 1;
        }
    }
    k
}

/// `Polygon._hashable_content()`.
pub(crate) fn hashable_content(e: &Expr) -> Vec<Expr> {
    let args = e.args();
    if args.is_empty() {
        return vec![];
    }
    let d = ordered(crate::sets::unique(args.iter().cloned()));
    let kee: PyDict<Expr, usize> = d.iter().cloned().zip(0..).collect();
    let least = |mut s: Vec<usize>| {
        let k = least_rotation(&s);
        s.rotate_left(k);
        s
    };
    let ranks: Vec<usize> = args
        .iter()
        .map(|p| kee.get(p).copied().expect("a key"))
        .collect();
    let r_rev = least(ranks.iter().rev().copied().collect());
    let r_nor = least(ranks);
    let r = if r_nor < r_rev { r_nor } else { r_rev };
    r.into_iter().map(|i| d[i].clone()).collect()
}

// ---------------------------------------------------------------------------
// constructors

/// `[Point(a, dim=2) for a in args]` without consecutive duplicates.
fn distinct_vertices(args: &[Expr], evaluate: Option<bool>) -> Vec<Expr> {
    let mut nodup: Vec<Expr> = Vec::new();
    for a in args
        .iter()
        .map(|a| point::new(a, Some(2), evaluate))
        .collect::<Vec<_>>()
    {
        if nodup.last() != Some(&a) {
            nodup.push(a);
        }
    }
    if nodup.len() > 1 && nodup.last() == nodup.first() {
        nodup.pop(); // last point was same as first
    }
    nodup
}

/// What is left of too few vertices: a Segment or a Point.
fn degenerate(vertices: &[Expr]) -> Expr {
    match vertices {
        [a, b] => line::segment(a, b),
        [p] => p.clone(),
        _ => value_error("Point requires 2 or more coordinates or keyword `dim` > 1."),
    }
}

/// `Polygon(*args)`.
pub fn polygon(args: &[Expr]) -> Expr {
    polygon_with(args, None)
}

/// `Polygon(*args, evaluate=evaluate)`.
pub fn polygon_with(args: &[Expr], evaluate: Option<bool>) -> Expr {
    let mut nodup = distinct_vertices(args, evaluate);
    // remove collinear points
    let mut i: isize = -3;
    while i < nodup.len() as isize - 3 && nodup.len() > 2 {
        let [a, b, c] = [i, i + 1, i + 2].map(|i| nodup[at(nodup.len(), i)].clone());
        if point::is_collinear(&[a.clone(), b, c.clone()]) {
            nodup.remove(at(nodup.len(), i + 1));
            if a == c {
                nodup.remove(at(nodup.len(), i));
            }
        } else {
            i += 1;
        }
    }
    match nodup.len() {
        0..=2 => degenerate(&nodup),
        3 => triangle(&nodup, evaluate),
        _ => Expr::make(C::Polygon, Data::None, nodup),
    }
}

/// `RegularPolygon(c, r, n, rot, evaluate=evaluate)`.
pub fn regular_polygon(
    c: &Expr,
    r: &Expr,
    n: &Expr,
    rot: Option<&Expr>,
    evaluate: Option<bool>,
) -> Expr {
    let rot = rot.cloned().unwrap_or_else(s::zero);
    let c = point::new(c, Some(2), evaluate);
    if !r.is_a(Tag::Expr) {
        raise(
            ErrorKind::GeometryError,
            format!("r must be an Expr object, not {r}"),
        );
    }
    if n.is_Number() {
        if !n.is_Integer() {
            value_error("n is not an integer"); // as_int(n)
        }
        if lt(n, &Expr::integer(3)) {
            raise(
                ErrorKind::GeometryError,
                format!("n must be a >= 3, not {n}"),
            );
        }
    }
    let rot = if rot.is_number() {
        &rot % &(Expr::integer(2) * s::pi() / n)
    } else {
        rot
    };
    raw_regular(c, r.clone(), n.clone(), rot)
}

fn raw_regular(c: Expr, r: Expr, n: Expr, rot: Expr) -> Expr {
    Expr::make(C::RegularPolygon, Data::None, vec![c, r, n, rot])
}

/// `Triangle(*args, evaluate=evaluate)` for three points.
pub fn triangle(args: &[Expr], evaluate: Option<bool>) -> Expr {
    if args.len() != 3 {
        raise(
            ErrorKind::GeometryError,
            "Triangle instantiates with three points or a valid keyword.",
        );
    }
    let mut nodup = distinct_vertices(args, evaluate);
    // remove collinear points
    let mut i: isize = -3;
    while i < nodup.len() as isize - 3 && nodup.len() > 2 {
        let mut abc = [i, i + 1, i + 2].map(|i| nodup[at(nodup.len(), i)].clone());
        crate::compare::sorted_default(&mut abc);
        if point::is_collinear(&abc) {
            let k = at(nodup.len(), i);
            nodup[k] = abc[0].clone();
            nodup.remove(at(nodup.len(), i + 1));
        }
        i += 1;
    }
    if nodup.len() == 3 {
        return Expr::make(C::Triangle, Data::None, nodup);
    }
    degenerate(&nodup)
}

/// `rad(d)`: the radian value for the given degrees.
pub fn rad(d: &Expr) -> Expr {
    d * &s::pi() / 180
}

/// `deg(r)`: the degree value for the given radians.
pub fn deg(r: &Expr) -> Expr {
    r / &s::pi() * 180
}

/// `_slope(d)`.
fn slope_of(d: &Expr) -> Expr {
    call(C::Tan, vec![rad(d)])
}

/// `Triangle(asa=(d1, l, d2))`.
pub fn asa(args: &[Expr; 3]) -> Expr {
    // simplify(a) for a in kwargs['asa']
    let [d1, l, d2] = args.each_ref().map(deps::simplify);
    let far = coords(&l, &s::zero());
    let l1 = line::line_slope(&origin(), &slope_of(&d1));
    let l2 = line::line_slope(&far, &slope_of(&(Expr::integer(180) - d2)));
    let xy = first(entity::intersection(&l1, &l2));
    triangle(&[origin(), far, xy], None)
}

/// `Triangle(sss=(l1, l2, l3))`; `None` if there is none.
pub fn sss(args: &[Expr; 3]) -> Option<Expr> {
    let [l1, l2, l3] = args.each_ref().map(deps::simplify);
    let far = coords(&l1, &s::zero());
    let c1 = circle(&origin(), &l3);
    let c2 = circle(&far, &l2);
    let pt = entity::intersection(&c1, &c2)
        .into_iter()
        .filter(|a| a.arg(1).is_nonnegative() == Some(true))
        .collect::<Vec<_>>();
    let pt = pt.into_iter().next()?;
    Some(triangle(&[origin(), far, pt], None))
}

/// `Triangle(sas=(l1, d, l2))`.
pub fn sas(args: &[Expr; 3]) -> Expr {
    let [l1, d, l2] = args.each_ref().map(deps::simplify);
    let p1 = point::point2(&s::zero(), &s::zero());
    let p2 = point::point2(&l2, &s::zero());
    let p3 = point::point2(&(cos(&rad(&d)) * &l1), &(sin(&rad(&d)) * &l1));
    triangle(&[p1, p2, p3], None)
}

// ---------------------------------------------------------------------------
// what all polygons have

/// `RegularPolygon`'s `(_center, _radius, _n, _rot)`.
fn regular(e: &Expr) -> [&Expr; 4] {
    [e.arg(0), e.arg(1), e.arg(2), e.arg(3)]
}

/// The `RegularPolygon` that `e.spin(angle)` makes of `e`.
pub fn spun(e: &Expr, angle: &Expr) -> Expr {
    let [c, r, n, rot] = regular(e).map(Expr::clone);
    Expr::make(C::RegularPolygon, Data::None, vec![c, r, n, rot + angle])
}

/// `e.vertices`.
pub fn vertices(e: &Expr) -> Vec<Expr> {
    if !is_regular(e) {
        return e.args().to_vec();
    }
    let [c, r, n, rot] = regular(e);
    let r = abs(r);
    let v = Expr::integer(2) * s::pi() / n;
    let Some(n) = n.as_int() else {
        raise(
            ErrorKind::TypeError,
            "'Symbol' object cannot be interpreted as an integer",
        )
    };
    let n = n
        .as_i64()
        .unwrap_or_else(|| not_ported("a RegularPolygon of this size"));
    rsympy_num::limit::room_of::<Expr>(usize::try_from(n).unwrap_or(0));
    (0..n)
        .map(|k| {
            rsympy_num::limit::tick();
            let a = Expr::integer(k) * &v + rot;
            point::point2(&(c.arg(0) + &r * &cos(&a)), &(c.arg(1) + &r * &sin(&a)))
        })
        .collect()
}

/// `e.sides`.
pub fn sides(e: &Expr) -> Vec<Expr> {
    let v = vertices(e);
    (0..v.len())
        .map(|i| line::segment(&v[i], &v[(i + 1) % v.len()]))
        .collect()
}

/// `(args[i - 1], args[i])` for each vertex.
fn edges(v: &[Expr]) -> impl Iterator<Item = (&Expr, &Expr)> {
    (0..v.len()).map(|i| (&v[(i + v.len() - 1) % v.len()], &v[i]))
}

/// `x1*y2 - x2*y1`.
fn cross(p1: &Expr, p2: &Expr) -> Expr {
    p1.arg(0) * p2.arg(1) - p2.arg(0) * p1.arg(1)
}

/// `e.area`.
pub fn area(e: &Expr) -> Expr {
    if is_regular(e) {
        let [_, r, n, _] = regular(e);
        let tan = call(C::Tan, vec![s::pi() / n]);
        return crate::functions::sign(r) * n * length(e).powi(2) / (Expr::integer(4) * tan);
    }
    let mut area = s::zero();
    for (p1, p2) in edges(e.args()) {
        area = area + cross(p1, p2);
    }
    deps::simplify(&area) / 2
}

/// `Polygon._is_clockwise(a, b, c)`.
pub fn is_clockwise(a: &Expr, b: &Expr, c: &Expr) -> bool {
    let ba = point::sub(b, a);
    let ca = point::sub(c, a);
    let t_area = deps::simplify(&(ba.arg(0) * ca.arg(1) - ca.arg(0) * ba.arg(1)));
    t_area
        .is_nonpositive()
        .unwrap_or_else(|| value_error("Can't determine orientation"))
}

/// `e.angles`: the angle at each vertex.
pub fn angles(e: &Expr) -> PyDict<Expr, Expr> {
    if is_regular(e) {
        let ang = interior_angle(e);
        return vertices(e).into_iter().map(|v| (v, ang.clone())).collect();
    }
    let args = vertices(e);
    let n = args.len();
    let mut ret: PyDict<Expr, Expr> = PyDict::new();
    let two_pi = Expr::integer(2) * s::pi();
    for i in 0..n {
        let (a, b, c) = (&args[(i + n - 2) % n], &args[(i + n - 1) % n], &args[i]);
        let reflex_ang = line::angle_between(&line::ray(b, a), &line::ray(b, c));
        let ang = if is_clockwise(a, b, c) {
            &two_pi - &reflex_ang
        } else {
            reflex_ang
        };
        ret.insert(b.clone(), ang);
    }
    // internal sum should be pi*(n - 2), not pi*(n+2)
    // so if ratio is (n+2)/(n-2) > 1 it is wrong
    let sum = ret.values().fold(s::zero(), |t, v| t + v);
    let ratio = (sum / s::pi() - 1) / Expr::integer(n as i64 - 2) - 1;
    match ratio.is_positive() {
        Some(true) => ret.iter().map(|(b, a)| (b.clone(), &two_pi - a)).collect(),
        Some(false) => ret,
        None => value_error("could not determine Polygon orientation."),
    }
}

/// `e.perimeter`.
pub fn perimeter(e: &Expr) -> Expr {
    let v = vertices(e);
    let mut p = s::zero();
    for (a, b) in edges(&v) {
        p = p + point::distance(a, b);
    }
    deps::simplify(&p)
}

/// `e.centroid`.
pub fn centroid(e: &Expr) -> Expr {
    if is_regular(e) {
        return e.arg(0).clone();
    }
    let a = Expr::integer(1) / (Expr::integer(6) * area(e));
    let (mut cx, mut cy) = (s::zero(), s::zero());
    for (p1, p2) in edges(e.args()) {
        let v = cross(p1, p2);
        cx = cx + &v * &(p1.arg(0) + p2.arg(0));
        cy = cy + v * (p1.arg(1) + p2.arg(1));
    }
    point::point2(&deps::simplify(&(&a * &cx)), &deps::simplify(&(a * cy)))
}

/// `e.second_moment_of_area(point)`: (I_xx, I_yy, I_xy).
pub fn second_moment_of_area(e: &Expr, point: Option<&Expr>) -> [Expr; 3] {
    let [mut i_xx, mut i_yy, mut i_xy] = [s::zero(), s::zero(), s::zero()];
    let args = vertices(e);
    for (p1, p2) in edges(&args) {
        let (x1, y1, x2, y2) = (p1.arg(0), p1.arg(1), p2.arg(0), p2.arg(1));
        let v = cross(p1, p2);
        i_xx = i_xx + (y1.powi(2) + y1 * y2 + y2.powi(2)) * &v;
        i_yy = i_yy + (x1.powi(2) + x1 * x2 + x2.powi(2)) * &v;
        let two = Expr::integer(2);
        i_xy = i_xy + (x1 * y2 + &two * x1 * y1 + two * x2 * y2 + x2 * y1) * v;
    }
    let a = area(e);
    let c = centroid(e);
    let (c_x, c_y) = (c.arg(0), c.arg(1));
    // parallel axis theorem
    let i_xx_c = i_xx / 12 - &a * &c_y.powi(2);
    let i_yy_c = i_yy / 12 - &a * &c_x.powi(2);
    let i_xy_c = i_xy / 24 - &a * &(c_x * c_y);
    let Some(p) = point else {
        return [i_xx_c, i_yy_c, i_xy_c];
    };
    let (dx, dy) = (p.arg(0) - c_x, p.arg(1) - c_y);
    [
        i_xx_c + &a * &dy.powi(2),
        i_yy_c + &a * &dx.powi(2),
        i_xy_c + a * (dx * dy),
    ]
}

/// `e.first_moment_of_area(point)`: (Q_x, Q_y).
pub fn first_moment_of_area(e: &Expr, point: Option<&Expr>) -> [Expr; 2] {
    let c = centroid(e);
    let point = point.unwrap_or(&c);
    let h_line = line::line_slope(point, &s::zero());
    let v_line = line::line_slope(point, &s::infinity());
    let h_poly = cut_section(e, &h_line);
    let v_poly = cut_section(e, &v_line);
    let smaller = |poly: [Option<Expr>; 2]| match poly {
        [Some(a), Some(b)] => {
            if le(&area(&a), &area(&b)) {
                a
            } else {
                b
            }
        }
        _ => attribute_error("'NoneType' object has no attribute 'area'"),
    };
    let poly_1 = smaller(h_poly);
    let poly_2 = smaller(v_poly);
    [
        (centroid(&poly_1).arg(1) - c.arg(1)) * area(&poly_1),
        (centroid(&poly_2).arg(0) - c.arg(0)) * area(&poly_2),
    ]
}

/// `e.polar_second_moment_of_area()`.
pub fn polar_second_moment_of_area(e: &Expr) -> Expr {
    let [a, b, _] = second_moment_of_area(e, None);
    a + b
}

/// `e.section_modulus(point)`: (S_x, S_y).
pub fn section_modulus(e: &Expr, point: Option<&Expr>) -> [Expr; 2] {
    let c = centroid(e);
    let (x_c, y_c) = (c.arg(0), c.arg(1));
    let (x, y) = match point {
        None => {
            // taking x and y as maximum distances from centroid
            let [x_min, y_min, x_max, y_max] = entity::bounds(e);
            let y = py_max(vec![y_c - &y_min, y_max - y_c]);
            let x = py_max(vec![x_c - &x_min, x_max - x_c]);
            (x, y)
        }
        // taking x and y as distances of the given point from the centroid
        Some(p) => (p.arg(0) - x_c, p.arg(1) - y_c),
    };
    let [a, b, _] = second_moment_of_area(e, None);
    [a / y, b / x]
}

/// `e.is_convex()`.
pub fn is_convex(e: &Expr) -> bool {
    // Determine orientation of points
    let args = vertices(e);
    let n = args.len();
    let cw = is_clockwise(&args[n - 2], &args[n - 1], &args[0]);
    for i in 1..n {
        if cw != is_clockwise(&args[(i + n - 2) % n], &args[i - 1], &args[i]) {
            return false;
        }
    }
    // check for intersecting sides
    let sides = sides(e);
    for (i, si) in enumerate(&sides) {
        let pts = si.args();
        // exclude the sides connected to si
        for j in isize::from(i == n as isize - 1)..i - 1 {
            let sj = &sides[j as usize];
            if !pts.contains(sj.arg(0))
                && !pts.contains(sj.arg(1))
                && !entity::intersection(si, sj).is_empty()
            {
                return false;
            }
        }
    }
    true
}

fn enumerate(v: &[Expr]) -> impl Iterator<Item = (isize, &Expr)> {
    (0..).zip(v)
}

/// `Polygon.encloses_point(e, p)`.
fn general_encloses_point(e: &Expr, p: &Expr) -> Option<bool> {
    let p = point_2d(p);
    let v = vertices(e);
    if v.contains(&p) || sides(e).iter().any(|s| entity::contains(s, &p)) {
        return Some(false);
    }
    // move to p, checking that the result is numeric
    let mut lit = Vec::new();
    for v in &v {
        let d = point::sub(v, &p); // the difference is simplified
        if !d.free_symbols().is_empty() {
            return None;
        }
        lit.push(d);
    }
    let poly = polygon(&lit);
    // polygon closure is assumed in the following test but Polygon removes duplicate pts so
    // the last point has to be added so all sides are computed. Using Polygon.sides is
    // not good since Segments are unordered.
    let args = poly.args();
    let n = args.len();
    if !is_polygon(&poly) {
        entity::no_attribute(&poly, "is_convex");
    }
    if is_convex(&poly) {
        let mut orientation = None;
        for i in 0..=n {
            let (a, b) = (&args[i % n], &args[(i + 1) % n]);
            let test = (-a.arg(1) * (b.arg(0) - a.arg(0)) - -a.arg(0) * (b.arg(1) - a.arg(1)))
                .is_negative();
            if orientation.is_none() {
                orientation = test;
            } else if test != orientation {
                return Some(false);
            }
        }
        return Some(true);
    }
    let zero = s::zero();
    let mut hit_odd = false;
    let (mut p1x, mut p1y) = (args[0].arg(0), args[0].arg(1));
    for i in 1..=n {
        let (p2x, p2y) = (args[i % n].arg(0), args[i % n].arg(1));
        let two = |a: &Expr, b: &Expr| vec![a.clone(), b.clone()];
        // (0 > min(...) is min(...) < 0, and so on)
        if lt(&py_min(two(p1y, p2y)), &zero)
            && ops::ge(&py_max(two(p1y, p2y)), &zero).truthy()
            && ops::ge(&py_max(two(p1x, p2x)), &zero).truthy()
            && p1y != p2y
        {
            let xinters = -p1y * (p2x - p1x) / (p2y - p1y) + p1x;
            if p1x == p2x || ops::ge(&xinters, &zero).truthy() {
                hit_odd = !hit_odd;
            }
        }
        (p1x, p1y) = (p2x, p2y);
    }
    Some(hit_odd)
}

/// `e.cut_section(line)`: the parts above and below the line.
pub fn cut_section(e: &Expr, line: &Expr) -> [Option<Expr>; 2] {
    if entity::intersection(e, line).is_empty() {
        value_error("This line does not intersect the polygon");
    }
    let mut points = vertices(e);
    points.push(points[0].clone());

    let [x, y, _] = xyt();
    let eq = line::equation(line, &x, &y);

    // considering equation of line to be `ax +by + c`
    let a = eq.coeff(&x, 1, false);
    let b = eq.coeff(&y, 1, false);

    let mut upper_vertices = Vec::new();
    let mut lower_vertices = Vec::new();
    // prev is true when previous point is above the line
    let mut prev = true;
    let mut prev_point: Option<&Expr> = None;
    for point in &points {
        // when coefficient of y is 0, right side of the line is
        // considered
        let (px, py) = (point.arg(0).clone(), point.arg(1).clone());
        let compare = if b.truthy() {
            let at = vec![(x.clone(), px), (y.clone(), py)];
            subs(&eq, SubsArgs::Unordered(at), false) / &b
        } else {
            eq.subs(&x, &px) / &a
        };
        let crossing = |prev_point: &Expr| {
            let edge = line::line(point, prev_point);
            first(entity::intersection(&edge, line))
        };
        // if point lies above line
        if gt(&compare, &s::zero()) {
            if !prev {
                // if previous point lies below the line, the intersection
                // point of the polygon edge and the line has to be included
                let new_point = crossing(prev_point.expect("a point below"));
                upper_vertices.push(new_point.clone());
                lower_vertices.push(new_point);
            }
            upper_vertices.push(point.clone());
            prev = true;
        } else {
            if prev && let Some(p) = prev_point {
                let new_point = crossing(p);
                upper_vertices.push(new_point.clone());
                lower_vertices.push(new_point);
            }
            lower_vertices.push(point.clone());
            prev = false;
        }
        prev_point = Some(point);
    }
    [upper_vertices, lower_vertices].map(|v| {
        if v.is_empty() {
            return None;
        }
        Some(polygon(&v)).filter(is_polygon)
    })
}

/// `e._do_poly_distance(e2)`: the least distance between two convex polygons
/// that do not intersect.
pub fn do_poly_distance(e1: &Expr, e2: &Expr) -> Expr {
    let e1_center = centroid(e1);
    let e2_center = centroid(e2);
    let max_radius = |e: &Expr, center: &Expr| {
        let mut radius = s::zero();
        for vertex in vertices(e) {
            let r = point::distance(center, &vertex);
            if lt(&radius, &r) {
                radius = r;
            }
        }
        radius
    };
    let e1_max_radius = max_radius(e1, &e1_center);
    let e2_max_radius = max_radius(e2, &e2_center);
    let center_dist = point::distance(&e1_center, &e2_center);
    if le(&center_dist, &(e1_max_radius + e2_max_radius)) {
        crate::warnings::warn(
            ErrorKind::UserWarning,
            "Polygons may intersect producing erroneous output",
        );
    }

    // Find the upper rightmost vertex of e1 and the lowest leftmost vertex of e2
    let extreme = |e: &Expr, start: Expr, beyond: fn(&Expr, &Expr) -> bool| {
        let mut best = point::point2(&s::zero(), &start);
        for v in vertices(e) {
            if beyond(v.arg(1), best.arg(1))
                || v.arg(1) == best.arg(1) && beyond(v.arg(0), best.arg(0))
            {
                best = v;
            }
        }
        best
    };
    let e1_ymax = extreme(e1, s::negative_infinity(), gt);
    let e2_ymin = extreme(e2, s::infinity(), lt);
    let mut min_dist = point::distance(&e1_ymax, &e2_ymin);

    // Produce a dictionary with vertices of e1 as the keys and, for each vertex, the points
    // to which the vertex is connected as its value. The same is then done for e2.
    let connections = |e: &Expr| {
        let mut d: PyDict<Expr, Vec<Expr>> = PyDict::new();
        for side in sides(e) {
            let (p1, p2) = (side.arg(0), side.arg(1));
            d.setdefault_with(p1.clone(), Vec::new).push(p2.clone());
            d.setdefault_with(p2.clone(), Vec::new).push(p1.clone());
        }
        d
    };
    let e1_connections = connections(e1);
    let e2_connections = connections(e2);
    let connected = |d: &PyDict<Expr, Vec<Expr>>, p: &Expr| -> [Expr; 2] {
        match d.get(p).map(Vec::as_slice) {
            Some([a, b, ..]) => [a.clone(), b.clone()],
            Some(_) => index_error(),
            None => raise(ErrorKind::KeyError, format!("{p}")),
        }
    };

    if rsympy_num::fixes::on() {
        return least_distance(e1, e2);
    }

    let mut e1_current = e1_ymax.clone();
    let mut e2_current = e2_ymin.clone();
    let mut support_line = line::line(
        &point::point2(&s::zero(), &s::zero()),
        &point::point2(&s::one(), &s::zero()),
    );

    // Determine which point in e1 and e2 will be selected after e2_ymin and e1_ymax,
    // this information combined with the above produced dictionaries determines the
    // path that will be taken around the polygons
    let next = |d: &PyDict<Expr, Vec<Expr>>, from: &Expr, before: fn(&Expr, &Expr) -> bool| {
        let [point1, point2] = connected(d, from);
        let angle1 = line::angle_between(&support_line, &line::line(from, &point1));
        let angle2 = line::angle_between(&support_line, &line::line(from, &point2));
        if before(&angle1, &angle2) {
            point1
        } else if before(&angle2, &angle1) {
            point2
        } else if gt(
            &point::distance(from, &point1),
            &point::distance(from, &point2),
        ) {
            point2
        } else {
            point1
        }
    };
    let mut e1_next = next(&e1_connections, &e1_ymax, lt);
    let mut e2_next = next(&e2_connections, &e2_ymin, gt);

    let advance = |d: &PyDict<Expr, Vec<Expr>>, current: &mut Expr, next: &mut Expr| {
        let [a, b] = connected(d, next);
        let after = if a != *current { a } else { b };
        *current = std::mem::replace(next, after);
    };

    // Loop which determines the distance between anti-podal pairs and updates the
    // minimum distance accordingly. It repeats until it reaches the starting position.
    loop {
        let e1_angle = line::angle_between(&support_line, &line::line(&e1_current, &e1_next));
        let e2_angle =
            s::pi() - line::angle_between(&support_line, &line::line(&e2_current, &e2_next));
        // (`(e1_angle < e2_angle) is True` is false for S.true, and so is
        // the test for `>`: SymPy only ever takes the last branch)
        ops::lt(&e1_angle, &e2_angle);
        ops::gt(&e1_angle, &e2_angle);
        support_line = line::line(&e1_current, &e1_next);
        let e1_segment = line::segment(&e1_current, &e1_next);
        let e2_segment = line::segment(&e2_current, &e2_next);
        let min1 = entity::distance(&e1_segment, &e2_next);
        let min2 = entity::distance(&e2_segment, &e1_next);
        let min_dist_current = py_min(vec![min1, min2]);
        let n = |e: &Expr| crate::evalf::evalf(e, 15);
        if lt(&n(&min_dist_current), &n(&min_dist)) {
            min_dist = min_dist_current;
        }
        advance(&e1_connections, &mut e1_current, &mut e1_next);
        advance(&e2_connections, &mut e2_current, &mut e2_next);
        if e1_current == e1_ymax && e2_current == e2_ymin {
            break;
        }
    }
    min_dist
}

/// The least distance between the outlines of two polygons that do not
/// intersect: one end of it is a corner.
fn least_distance(e1: &Expr, e2: &Expr) -> Expr {
    let mut least: Option<(Expr, Expr)> = None;
    for (corners, others) in [(e1, e2), (e2, e1)] {
        for corner in vertices(corners) {
            for side in sides(others) {
                let d = entity::distance(&side, &corner);
                let size = crate::evalf::evalf(&d, 15);
                if least.as_ref().is_none_or(|(_, least)| lt(&size, least)) {
                    least = Some((d, size));
                }
            }
        }
    }
    least.expect("a polygon has corners and sides").0
}

/// `Polygon.bisectors(e, prec)`, or `Triangle.bisectors(e)`: the bisector at
/// each vertex.
pub fn bisectors(e: &Expr, prec: Option<i64>) -> PyDict<Expr, Expr> {
    if e.is_cls(C::Triangle) {
        return triangle_bisectors(e);
    }
    if is_regular(e) {
        // p.args are not the vertices, but the center, the radius, ...
        let radius = e.arg(1).class_name();
        let center = e.arg(0).class_name();
        raise(
            ErrorKind::TypeError,
            format!("unsupported operand type(s) for -: '{radius}' and '{center}'"),
        );
    }
    let mut pts = e.args().to_vec();
    pts.push(pts[0].clone()); // close it
    if is_clockwise(&pts[0], &pts[1], &pts[2]) {
        pts.reverse();
    }
    let mut b = PyDict::new();
    for (v, a) in angles(e) {
        let i = pts.iter().position(|p| *p == v).expect("a vertex");
        let ray = line::ray(&pts[i], &pts[i + 1]);
        let ray = entity::rotate(&ray, &(a / 2), Some(&v));
        let dir = line::direction(&ray);
        let unit = point::div(&dir, &point::distance(&dir, &origin()));
        let mut ray = line::ray(ray.arg(0), &point::add(ray.arg(0), &unit));
        if let Some(prec) = prec {
            ray = line::ray(ray.arg(0), &crate::evalf::N(ray.arg(1), prec));
        }
        b.insert(v, ray);
    }
    b
}

/// `e._svg(scale_factor, fill_color)`, given `str(2. * scale_factor)`.
pub(crate) fn svg(e: &Expr, width: &str, fill_color: &str) -> String {
    let coords: Vec<String> = vertices(e)
        .iter()
        .map(|v| crate::evalf::N(v, 15))
        .map(|p| format!("{},{}", p.arg(0), p.arg(1)))
        .collect();
    format!(
        "<path fill-rule=\"evenodd\" fill=\"{fill_color}\" stroke=\"#555555\" \
         stroke-width=\"{width}\" opacity=\"0.6\" d=\"M {} L {} z\" />",
        coords[0],
        coords[1..].join(" L ")
    )
}

// ---------------------------------------------------------------------------
// RegularPolygon

/// `RegularPolygon.length`.
pub fn length(e: &Expr) -> Expr {
    let [_, r, n, _] = regular(e);
    r * 2 * sin(&(s::pi() / n))
}

/// `RegularPolygon.apothem`.
pub fn apothem(e: &Expr) -> Expr {
    let [_, r, n, _] = regular(e);
    r * cos(&(s::pi() / n))
}

/// `RegularPolygon.interior_angle`.
pub fn interior_angle(e: &Expr) -> Expr {
    let n = e.arg(2);
    (n - 2) * s::pi() / n
}

/// `RegularPolygon.exterior_angle`.
pub fn exterior_angle(e: &Expr) -> Expr {
    Expr::integer(2) * s::pi() / e.arg(2)
}

// ---------------------------------------------------------------------------
// Triangle, and what RegularPolygon has under the same name

/// `[side.length for side in e.sides]`.
fn lengths(e: &Expr) -> Vec<Expr> {
    sides(e).iter().map(line::length).collect()
}

/// `e.circumcenter`.
pub fn circumcenter(e: &Expr) -> Expr {
    if is_regular(e) {
        return e.arg(0).clone();
    }
    let v: Vec<Expr> = sides(e)
        .iter()
        .map(|x| line::perpendicular_bisector(x, None))
        .collect();
    first(entity::intersection(&v[0], &v[1]))
}

/// `e.circumradius`.
pub fn circumradius(e: &Expr) -> Expr {
    if is_regular(e) {
        return e.arg(1).clone();
    }
    point::distance(&circumcenter(e), e.arg(0))
}

/// `e.circumcircle`.
pub fn circumcircle(e: &Expr) -> Expr {
    circle(&circumcenter(e), &circumradius(e))
}

/// `e.inradius`.
pub fn inradius(e: &Expr) -> Expr {
    if is_regular(e) {
        return apothem(e);
    }
    deps::simplify(&(Expr::integer(2) * area(e) / perimeter(e)))
}

/// `e.incircle`.
pub fn incircle(e: &Expr) -> Expr {
    let center = if is_regular(e) {
        e.arg(0).clone()
    } else {
        incenter(e)
    };
    circle(&center, &inradius(e))
}

/// `Triangle.is_similar(t1, t2)`.
fn triangles_similar(t1: &Expr, t2: &Expr) -> bool {
    if !is_polygon(t2) {
        return false;
    }
    let s1 = lengths(t1);
    let s2 = lengths(t2);
    let are_similar = |i: usize, j: usize, k: usize| {
        if s2.len() != 3 {
            raise(ErrorKind::TypeError, "_are_similar() takes 6 arguments");
        }
        let e1 = deps::simplify(&(&s1[i] / &s2[0]));
        let e2 = deps::simplify(&(&s1[j] / &s2[1]));
        let e3 = deps::simplify(&(&s1[k] / &s2[2]));
        e1 == e2 && e2 == e3
    };
    // There's only 6 permutations, so write them out
    are_similar(0, 1, 2)
        || are_similar(0, 2, 1)
        || are_similar(1, 0, 2)
        || are_similar(1, 2, 0)
        || are_similar(2, 0, 1)
        || are_similar(2, 1, 0)
}

/// `Triangle.is_equilateral()`.
pub fn is_equilateral(e: &Expr) -> bool {
    all_equal(&lengths(e))
}

/// `Triangle.is_isosceles()`.
pub fn is_isosceles(e: &Expr) -> bool {
    let v = lengths(e);
    crate::sets::unique(v.iter().cloned()).len() < v.len()
}

/// `Triangle.is_scalene()`.
pub fn is_scalene(e: &Expr) -> bool {
    !is_isosceles(e)
}

/// `Triangle.is_right()`.
pub fn is_right(e: &Expr) -> Option<bool> {
    let s = sides(e);
    let mut last = None;
    for (i, j) in [(0, 1), (1, 2), (0, 2)] {
        last = line::is_perpendicular(&s[i], &s[j]);
        if last == Some(true) {
            break;
        }
    }
    last
}

/// A dict of the vertices of a triangle: `f(vertex, the opposite side)`.
fn by_vertex(e: &Expr, sides: &[Expr], f: impl Fn(&Expr, &Expr) -> Expr) -> PyDict<Expr, Expr> {
    (0..3)
        .map(|i| (e.arg(i).clone(), f(e.arg(i), &sides[(i + 1) % 3])))
        .collect()
}

/// `Triangle.altitudes`.
pub fn altitudes(e: &Expr) -> PyDict<Expr, Expr> {
    by_vertex(e, &sides(e), |v, s| line::perpendicular_segment(s, v))
}

/// `Line(l)` of a LinearEntity.
fn line_through(l: &Expr) -> Expr {
    if !line::is_linear(l) {
        value_error("A 2nd Point or keyword \"slope\" must be used.");
    }
    line::line(l.arg(0), l.arg(1))
}

/// `Triangle.orthocenter`.
pub fn orthocenter(e: &Expr) -> Expr {
    let a = altitudes(e);
    let of = |i: usize| line_through(a.get(e.arg(i)).expect("a vertex"));
    first(entity::intersection(&of(0), &of(1)))
}

fn triangle_bisectors(e: &Expr) -> PyDict<Expr, Expr> {
    // use lines containing sides so containment check during
    // intersection calculation can be avoided, thus reducing
    // the processing time for calculating the bisectors
    let s: Vec<Expr> = sides(e).iter().map(line_through).collect();
    let c = incenter(e);
    by_vertex(e, &s, |v, s| {
        line::segment(v, &first(entity::intersection(&line::line(v, &c), s)))
    })
}

/// `Triangle.incenter`.
pub fn incenter(e: &Expr) -> Expr {
    let s = lengths(e);
    let l = [&s[1], &s[2], &s[0]];
    let p = l.iter().fold(s::zero(), |t, x| t + *x);
    // simplify(l.dot(Matrix([vi.x for vi in v]))/p)
    let mean = |k: usize| {
        let dot = crate::add::add((0..3).map(|i| l[i] * e.arg(i).arg(k)).collect());
        deps::simplify(&(dot / &p))
    };
    point::point2(&mean(0), &mean(1))
}

/// `Triangle.exradii`: by side.
pub fn exradii(e: &Expr) -> PyDict<Expr, Expr> {
    let sides = sides(e);
    let l = lengths(e);
    let s = (&l[0] + &l[1] + &l[2]) / 2;
    let area = area(e);
    sides
        .into_iter()
        .zip(&l)
        .map(|(side, a)| (side, deps::simplify(&(&area / &(&s - a)))))
        .collect()
}

/// `Triangle.excenters`: by side.
pub fn excenters(e: &Expr) -> PyDict<Expr, Expr> {
    let s = sides(e);
    let l = lengths(e);
    let (a, b, c) = (&l[0], &l[1], &l[2]);
    let coordinate = |k: usize| -> [Expr; 3] {
        let x = |i: usize| e.arg(i).arg(k);
        [
            -a * x(0) + b * x(1) + c * x(2) / (-a + b + c),
            a * x(0) - b * x(1) + c * x(2) / (a - b + c),
            a * x(0) + b * x(1) - c * x(2) / (a + b - c),
        ]
        .map(|v| deps::simplify(&v))
    };
    let (x, y) = (coordinate(0), coordinate(1));
    s.into_iter()
        .zip(x.iter().zip(&y))
        .map(|(s, (x, y))| (s, point::point2(x, y)))
        .collect()
}

/// `Triangle.medians`.
pub fn medians(e: &Expr) -> PyDict<Expr, Expr> {
    by_vertex(e, &sides(e), |v, s| line::segment(v, &line::midpoint(s)))
}

/// `Triangle.medial`.
pub fn medial(e: &Expr) -> Expr {
    let m: Vec<Expr> = sides(e).iter().map(line::midpoint).collect();
    triangle(&m, None)
}

/// `Triangle.nine_point_circle`.
pub fn nine_point_circle(e: &Expr) -> Expr {
    let v = <[Expr; 3]>::try_from(vertices(&medial(e))).unwrap_or_else(|_| {
        raise(
            ErrorKind::GeometryError,
            "Circle received unknown arguments",
        )
    });
    circle_through(&v, None)
}

/// `Triangle.eulerline`: a Point for an equilateral triangle.
pub fn eulerline(e: &Expr) -> Expr {
    if is_equilateral(e) {
        return orthocenter(e);
    }
    line::line(&orthocenter(e), &circumcenter(e))
}

impl Entity for PolygonClass {
    fn rebuild(&self, e: &Expr, args: Vec<Expr>) -> Expr {
        match e.cls() {
            C::RegularPolygon => match args.as_slice() {
                [c, r, n] => regular_polygon(c, r, n, None, None),
                [c, r, n, rot] => regular_polygon(c, r, n, Some(rot), None),
                _ => raise(
                    ErrorKind::TypeError,
                    "RegularPolygon() takes 3 or 4 arguments",
                ),
            },
            C::Triangle => triangle(&args, None),
            _ => polygon(&args),
        }
    }

    fn contains(&self, e: &Expr, o: &Expr) -> bool {
        if is_polygon(o) {
            return e == o;
        } else if line::is_segment(o) {
            return sides(e).iter().any(|s| entity::contains(s, o));
        } else if point::is_point(o) {
            return vertices(e).contains(o) || sides(e).iter().any(|s| entity::contains(s, o));
        }
        false
    }

    fn ambient_dimension(&self, e: &Expr) -> usize {
        entity::ambient_dimension(&vertices(e)[0])
    }

    fn bounds(&self, e: &Expr) -> [Expr; 4] {
        let v = vertices(e);
        let all = |k: usize| v.iter().map(|p| p.arg(k).clone()).collect::<Vec<_>>();
        let (xs, ys) = (all(0), all(1));
        [
            py_min(xs.clone()),
            py_min(ys.clone()),
            py_max(xs),
            py_max(ys),
        ]
    }

    fn encloses_point(&self, e: &Expr, p: &Expr) -> Option<bool> {
        if is_regular(e) {
            let seg = line::segment(e.arg(0), p);
            let d = if point::is_point(&seg) {
                s::zero()
            } else {
                line::length(&seg)
            };
            if ops::ge(&d, e.arg(1)).truthy() {
                return Some(false);
            } else if lt(&d, &inradius(e)) {
                return Some(true);
            }
            // now enumerate the RegularPolygon like a general polygon.
        }
        general_encloses_point(e, p)
    }

    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        let k = if is_polygon(o) {
            sides(o)
        } else {
            vec![o.clone()]
        };
        let mut result = Vec::new();
        for side in sides(e) {
            for side1 in &k {
                result.extend(entity::intersection(&side, side1));
            }
        }
        let result = crate::sets::unique(result);
        let mut points: Vec<Expr> = result
            .iter()
            .filter(|e| point::is_point(e))
            .cloned()
            .collect();
        let segments: Vec<Expr> = result
            .iter()
            .filter(|e| line::is_segment(e))
            .cloned()
            .collect();
        if !points.is_empty() && !segments.is_empty() {
            points.retain(|p| !segments.iter().any(|s| entity::contains(s, p)));
            let mut all = segments;
            all.extend(points);
            return ordered(all);
        }
        ordered(result)
    }

    fn vertices(&self, e: &Expr) -> Vec<Expr> {
        vertices(e)
    }

    fn area(&self, e: &Expr) -> Expr {
        area(e)
    }

    fn centroid(&self, e: &Expr) -> Expr {
        centroid(e)
    }

    fn center(&self, e: &Expr) -> Expr {
        if !is_regular(e) {
            entity::no_attribute(e, "center");
        }
        e.arg(0).clone()
    }

    fn is_similar(&self, e: &Expr, other: &Expr) -> bool {
        if e.is_cls(C::Triangle) {
            return triangles_similar(e, other);
        }
        entity::not_implemented("is_similar")
    }

    fn distance(&self, e: &Expr, o: &Expr) -> Expr {
        if point::is_point(o) {
            let mut dist = s::infinity();
            for side in sides(e) {
                let current = entity::distance(&side, o);
                if current.is_cls(C::Zero) {
                    return s::zero();
                } else if lt(&current, &dist) {
                    dist = current;
                }
            }
            return dist;
        } else if is_polygon(o) && is_convex(e) && is_convex(o) {
            return do_poly_distance(e, o);
        }
        entity::not_implemented("distance")
    }

    fn arbitrary_point(&self, e: &Expr, parameter: &Expr) -> Expr {
        let t = unused(symbol(parameter, None), &e.free_symbols());
        let mut pieces = Vec::new();
        let perimeter = perimeter(e);
        let mut perim_fraction_start = s::zero();
        for (i, side) in enumerate(&sides(e)) {
            let side_perim_fraction = line::length(side) / &perimeter;
            let perim_fraction_end = &perim_fraction_start + &side_perim_fraction;
            let pt = entity::arbitrary_point(side, parameter)
                .subs(&t, &((&t - &perim_fraction_start) / &side_perim_fraction));
            let from = if i == 0 {
                ops::ge(&t, &perim_fraction_start) // 0 <= t, of a Python int
            } else {
                ops::le(&perim_fraction_start, &t)
            };
            let cond = boolalg::and(vec![from, ops::lt(&t, &perim_fraction_end)]);
            pieces.push((pt, cond));
            perim_fraction_start = perim_fraction_end;
        }
        crate::functions::piecewise::piecewise(pieces)
    }

    fn parameter_value(&self, e: &Expr, other: &Expr, t: &Expr) -> Vec<(Expr, Expr)> {
        let other = if entity::is_entity(other) {
            other.clone()
        } else {
            point::new(other, Some(entity::ambient_dimension(e)), None)
        };
        if !point::is_point(&other) {
            value_error("other must be a point");
        }
        if !other.free_symbols().is_empty() {
            entity::not_implemented("non-numeric coordinates");
        }
        let [_, _, big_t] = xyt();
        let p = entity::arbitrary_point(e, &big_t);
        let syms = std::slice::from_ref(&big_t);
        for piece in p.args() {
            let (pt, cond) = (piece.arg(0), piece.arg(1));
            let Some(sol) = deps::solve_linear(point::sub(pt, &other).args(), syms) else {
                continue;
            };
            let value = sol[0].clone();
            if deps::simplify(&cond.subs(&big_t, &value)).is_cls(C::BooleanTrue) {
                return vec![(t.clone(), value)];
            }
        }
        value_error("Given point is not on the polygon, or may not be")
    }

    fn reflect(&self, e: &Expr, line: &Expr) -> Expr {
        if !is_regular(e) {
            return entity::default_reflect(e, line);
        }
        let [c, r, n, rot] = regular(e);
        let v = first(vertices(e));
        let d = point::sub(&v, c);
        let cc = entity::reflect(c, line);
        let vv = entity::reflect(&v, line);
        let dd = point::sub(&vv, &cc);
        // calculate rotation about the new center
        // which will align the vertices
        let l1 = line::ray(&origin(), &dd);
        let l2 = line::ray(&origin(), &d);
        let ang = line::closing_angle(&l1, &l2);
        // change sign of radius as point traversal is reversed
        regular_polygon(&cc, &-r, n, Some(&(rot + ang)), None)
    }

    fn rotate(&self, e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
        if !is_regular(e) {
            return entity::default_rotate(e, angle, pt);
        }
        let [c, r, n, rot] = regular(e);
        let r = raw_regular(c.clone(), r.clone(), n.clone(), rot + angle);
        entity::default_rotate(&r, angle, pt)
    }

    fn scale(&self, e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
        if !is_regular(e) {
            return entity::default_scale(e, x, y, pt);
        }
        if let Some(pt) = pt {
            return about(e, &point_2d(pt), x, y);
        }
        if x != y {
            return entity::scale(&polygon(&vertices(e)), x, y, None);
        }
        let [c, r, n, rot] = regular(e);
        regular_polygon(c, &(r * x), n, Some(rot), None)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        if !is_regular(e) {
            return crate::sets::eval_evalf(e, prec);
        }
        let dps = rsympy_mpf::prec_to_dps(prec);
        let [c, r, a] = [e.arg(0), e.arg(1), e.arg(3)].map(|i| crate::evalf::evalf(i, dps));
        regular_polygon(&c, &r, e.arg(2), Some(&a), None)
    }

    fn sstr(&self, e: &Expr) -> Option<String> {
        is_regular(e).then(|| {
            let args: Vec<String> = e.args().iter().map(|a| a.to_string()).collect();
            format!("RegularPolygon({})", args.join(", "))
        })
    }
}

/// `e.arbitrary_point('t')`.
pub fn arbitrary_point(e: &Expr) -> Expr {
    entity::arbitrary_point(e, &name("t"))
}
