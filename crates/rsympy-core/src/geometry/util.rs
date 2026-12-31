//! `sympy.geometry.util`.

use std::collections::VecDeque;

use super::entity::{self, is_entity};
use super::point::{self, new, point as point_of};
use super::{deps, line, plane, polygon};
use crate::basic::{Pattern, atoms};
use crate::compare::{ordered, py_sort_by};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use crate::{evalf, exprtools, ops, sets};

/// `intersection(*entities, pairwise=pairwise)`.
pub fn intersection(entities: &[Expr], pairwise: bool) -> Vec<Expr> {
    if entities.len() <= 1 {
        return vec![];
    }
    let mut prec: Option<i64> = None;
    let entities: Vec<Expr> = entities
        .iter()
        .map(|e| {
            // entities may be an immutable tuple
            let e = if is_entity(e) {
                e.clone()
            } else {
                new(e, None, None)
            };
            // convert to exact Rationals
            for f in atoms(&e, &[Pattern::Class(C::Float)]) {
                let p = f.as_float().expect("a Float").1;
                prec = Some(prec.map_or(p, |q| q.min(p)));
            }
            deps::rationalize(&e)
        })
        .collect();
    let res = if !pairwise {
        // find the intersection common to all objects
        let mut res = entity::intersection(&entities[0], &entities[1]);
        for e in &entities[2..] {
            res = res
                .iter()
                .flat_map(|x| entity::intersection(x, e))
                .collect();
        }
        res
    } else {
        // find all pairwise intersections
        let mut ans = Vec::new();
        for (j, a) in entities.iter().enumerate() {
            for b in &entities[j + 1..] {
                ans.extend(intersection(&[a.clone(), b.clone()], false));
            }
        }
        ordered(sets::unique(ans))
    };
    // convert back to Floats
    match prec {
        Some(p) => {
            let n = rsympy_mpf::prec_to_dps(p);
            res.iter().map(|i| evalf::evalf(i, n)).collect()
        }
        None => res,
    }
}

/// `find(x, equation)`: the free symbol `x` (a Symbol, or a `Str` with its
/// name).
pub fn find(x: &Expr, equation: &Expr) -> Expr {
    let by_name = x.is_cls(C::Str);
    let mut xs = equation.free_symbols();
    xs.retain(|i| {
        if by_name {
            i.name() == x.name()
        } else {
            i == x
        }
    });
    match xs.as_slice() {
        [one] => one.clone(),
        [] => raise(ErrorKind::ValueError, format!("could not find {x}")),
        _ => raise(ErrorKind::ValueError, format!("ambiguous {x}")),
    }
}

/// `a.args < b.args`: the first coordinates that differ decide.
fn args_lt(a: &Expr, b: &Expr) -> bool {
    let differ = a.args().iter().zip(b.args()).find(|(x, y)| x != y);
    match differ {
        Some((x, y)) => ops::lt(x, y).truthy(),
        None => a.args().len() < b.args().len(),
    }
}

/// `p.in_order(key=lambda x: x.args)`, where a `TypeError` becomes a
/// `ValueError`.
fn sort_points(p: &mut Vec<Expr>) {
    let sorted = catch_kind(ErrorKind::TypeError, || {
        let mut v = p.clone();
        py_sort_by(&mut v, args_lt);
        v
    });
    match sorted {
        Some(v) => *p = v,
        None => raise(ErrorKind::ValueError, "The points could not be sorted."),
    }
}

/// `are_coplanar(*e)`.
pub fn are_coplanar(e: &[Expr]) -> bool {
    let e = sets::unique(e.iter().cloned());
    // first work with a Plane if present
    if let Some(i) = e.iter().position(|i| i.is_cls(C::Plane)) {
        if e.iter().filter(|i| i.is_cls(C::Plane)).count() > 1 && e.len() > 2 {
            // which plane comes first depends on the order of a set, but the
            // answer only for lines, which raise
            if e.iter().any(|i| i.is_a(Tag::LinearEntity3D)) {
                not_ported("are_coplanar: Python's set order");
            }
        }
        let mut rest = e;
        let first = rest.remove(i);
        return rest.iter().all(|p| {
            // p.is_coplanar(i)
            if p.is_cls(C::Plane) {
                plane::is_coplanar(p, &first) == Some(true)
            } else {
                entity::no_attribute(p, "is_coplanar")
            }
        });
    }
    if e.iter().all(|i| i.is_cls(C::Point3D)) {
        if e.len() < 3 {
            return false;
        }
        // remove pts that are collinear with 2 pts
        let (a, b) = (&e[0], &e[1]);
        let rest: Vec<&Expr> = e[2..]
            .iter()
            .filter(|i| !point::is_collinear(&[a.clone(), b.clone(), (*i).clone()]))
            .collect();
        let Some((third, rest)) = rest.split_first() else {
            return false;
        };
        // define a plane
        let p = plane::through(a, b, third);
        return rest.iter().all(|i| entity::contains(&p, i));
    }
    let mut pt3d: Vec<Expr> = Vec::new();
    for i in &e {
        if i.is_cls(C::Point3D) {
            pt3d.push(i.clone());
        } else if i.is_a(Tag::LinearEntity3D) {
            pt3d.extend(i.args().iter().cloned());
        } else if is_entity(i) {
            // all 2D objects have some Point that defines them; so convert
            // those points to 3D pts by making z=0
            for p in i.args().iter().filter(|p| point::is_point(p)) {
                let mut v = p.args().to_vec();
                v.push(s::zero());
                pt3d.push(new(&crate::containers::tuple(v), Some(3), None));
            }
        }
    }
    are_coplanar(&pt3d)
}

/// `are_similar(e1, e2)`.
pub fn are_similar(e1: &Expr, e2: &Expr) -> bool {
    if e1 == e2 {
        return true;
    }
    // (every GeometryEntity has the method)
    for (a, b) in [(e1, e2), (e2, e1)] {
        if is_entity(a) {
            return entity::is_similar(a, b);
        }
    }
    raise(
        ErrorKind::GeometryError,
        format!(
            "Cannot test similarity between {} and {}",
            e1.class_name(),
            e2.class_name()
        ),
    )
}

/// `centroid(*args)`: `None` without arguments.
pub fn centroid(args: &[Expr]) -> Option<Expr> {
    if args.is_empty() {
        return None;
    }
    let mut c = point_of(&[s::zero(), s::zero()]);
    let mut den = s::zero();
    if args.iter().all(point::is_point) {
        for g in args {
            c = point::add(&c, g);
        }
        den = Expr::integer(args.len() as i64);
    } else {
        let segments = args.iter().all(line::is_segment);
        if !segments && !args.iter().all(|g| g.is_a(Tag::Polygon)) {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'c'",
            );
        }
        for g in args {
            let class = entity::class(g);
            let (weight, at) = if segments {
                (line::length(g), line::midpoint(g))
            } else {
                (class.area(g), class.centroid(g))
            };
            c = point::add(&c, &point::mul(&at, &weight));
            den = ops::add(&den, &weight);
        }
    }
    let c = point::div(&c, &den);
    let v = c.args().iter().map(deps::simplify).collect();
    Some(c.func(v))
}

/// `hypot(x, y)`, which `closest_points` and `farthest_points` compare:
/// `math.hypot` when every coordinate is Rational, else `math.sqrt` of a
/// Rational and `sqrt` of the others.
fn hypot(x: &Expr, y: &Expr) -> Expr {
    let arg = ops::add(&ops::mul(x, x), &ops::mul(y, y));
    if arg.is_Rational() {
        let v = evalf::evalf_prec(&arg, 200);
        let Some((m, _)) = v.as_float() else {
            return arg; // zero
        };
        let root = rsympy_mpf::mpf_sqrt(m, 53, rsympy_mpf::Rnd::Nearest)
            .unwrap_or_else(|e| crate::error::raise_mpf(e));
        return crate::numbers::float_new(root, 53, false);
    }
    deps::sqrt(&arg)
}

/// `[Point2D(i) for i in set(args)]`.
fn points2(args: &[Expr]) -> Vec<Expr> {
    sets::unique(args.iter().cloned())
        .iter()
        .map(|i| new(i, Some(2), None))
        .collect()
}

fn gap(p: &Expr, q: &Expr) -> Expr {
    hypot(&ops::sub(p.arg(0), q.arg(0)), &ops::sub(p.arg(1), q.arg(1)))
}

/// `closest_points(*args)`: pairs, in no particular order.
pub fn closest_points(args: &[Expr]) -> Vec<(Expr, Expr)> {
    let mut p = points2(args);
    if p.len() < 2 {
        raise(
            ErrorKind::ValueError,
            "At least 2 distinct points must be given.",
        );
    }
    sort_points(&mut p);
    let mut rv = vec![(0, 1)];
    let mut best_dist = gap(&p[1], &p[0]);
    let mut left = 0;
    let mut bx: VecDeque<usize> = VecDeque::from([0, 1]);
    for i in 2..p.len() {
        while left < i && ops::gt(&ops::sub(p[i].arg(0), p[left].arg(0)), &best_dist).truthy() {
            bx.pop_front();
            left += 1;
        }
        for &j in &bx {
            let d = gap(&p[i], &p[j]);
            if ops::lt(&d, &best_dist).truthy() {
                rv = vec![(j, i)];
            } else if d == best_dist {
                rv.push((j, i));
            } else {
                continue;
            }
            best_dist = d;
        }
        bx.push_back(i);
    }
    unique_pairs(rv.into_iter().map(|(i, j)| (p[i].clone(), p[j].clone())))
}

fn unique_pairs(v: impl Iterator<Item = (Expr, Expr)>) -> Vec<(Expr, Expr)> {
    let mut out = Vec::new();
    for x in v {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// What `convex_hull(*args, polygon=False)` finds.
pub enum Hull {
    /// One object (a point or a segment), and `None`.
    One(Expr),
    /// The upper and the lower hull.
    Sides(Vec<Expr>, Vec<Expr>),
}

/// `convex_hull(*args)`.
pub fn convex_hull(args: &[Expr]) -> Expr {
    match hull(args, true) {
        Hull::One(e) => e,
        Hull::Sides(..) => unreachable!("only without polygon"),
    }
}

/// `convex_hull(*args, polygon=False)`: the upper and lower hulls.
pub fn convex_hull_sides(args: &[Expr]) -> Hull {
    hull(args, false)
}

fn hull(args: &[Expr], as_polygon: bool) -> Hull {
    let mut p: Vec<Expr> = Vec::new();
    for e in args {
        let e = if is_entity(e) {
            e.clone()
        } else {
            new(e, None, None)
        };
        if point::is_point(&e) {
            p.push(e);
        } else if line::is_segment(&e) {
            p.extend(e.args().iter().cloned());
        } else if e.is_a(Tag::Polygon) {
            p.extend(entity::class(&e).vertices(&e));
        } else {
            entity::not_implemented("Convex hull not implemented.");
        }
    }
    let mut p = sets::unique(p);
    // make sure all our points are of the same dimension
    if p.iter().any(|x| x.args().len() != 2) {
        raise(
            ErrorKind::ValueError,
            "Can only compute the convex hull in two dimensions",
        );
    }
    match p.as_slice() {
        [one] => return Hull::One(one.clone()),
        [a, b] => return Hull::One(line::segment(a, b)),
        _ => {}
    }
    let orientation = |p: &Expr, q: &Expr, r: &Expr| {
        let side = |a: usize, b: usize| {
            ops::mul(&ops::sub(q.arg(a), p.arg(a)), &ops::sub(r.arg(b), p.arg(b)))
        };
        ops::sub(&side(1, 0), &side(0, 1))
    };
    // scan to find upper and lower convex hulls of a set of 2d points.
    sort_points(&mut p);
    let zero = s::zero();
    let (mut upper, mut lower): (Vec<Expr>, Vec<Expr>) = (Vec::new(), Vec::new());
    for p_i in &p {
        for (side, op) in [
            (&mut upper, ops::le as fn(&Expr, &Expr) -> Expr),
            (&mut lower, ops::ge),
        ] {
            while let [.., a, b] = side.as_slice()
                && op(&orientation(a, b, p_i), &zero).truthy()
            {
                side.pop();
            }
        }
        upper.push(p_i.clone());
        lower.push(p_i.clone());
    }
    // convexHull = tuple(L + U[1:-1]) of the reversed U
    let mut all = lower.clone();
    if upper.len() > 2 {
        all.extend(upper[1..upper.len() - 1].iter().rev().cloned());
    }
    if let [a, b] = all.as_slice() {
        return Hull::One(line::segment(a, b));
    }
    if as_polygon {
        Hull::One(polygon::polygon(&all))
    } else {
        Hull::Sides(upper, lower)
    }
}

/// `farthest_points(*args)`: pairs, in no particular order.
pub fn farthest_points(args: &[Expr]) -> Vec<(Expr, Expr)> {
    let _ = points2(args);
    if args.is_empty() {
        // (no pair to look at, in no hull)
        return vec![];
    }
    let mut pairs: Vec<(Expr, Expr)> = Vec::new();
    match hull(args, false) {
        Hull::One(e) if point::is_point(&e) => raise(
            ErrorKind::ValueError,
            "At least two distinct points must be given.",
        ),
        Hull::One(e) => pairs.push((e.arg(0).clone(), e.arg(1).clone())),
        Hull::Sides(u, l) => {
            // rotatingCalipers
            let (mut i, mut j) = (0, l.len() - 1);
            while i < u.len() - 1 || j > 0 {
                pairs.push((u[i].clone(), l[j].clone()));
                // if all the way through one side of hull, advance the other side
                if i == u.len() - 1 {
                    j -= 1;
                } else if j == 0 {
                    i += 1;
                } else {
                    // still points left on both lists, compare slopes of next
                    // hull edges being careful to avoid divide-by-zero in
                    // slope calculation
                    let d = |a: &Expr, b: &Expr, k: usize| ops::sub(a.arg(k), b.arg(k));
                    let left = ops::mul(&d(&u[i + 1], &u[i], 1), &d(&l[j], &l[j - 1], 0));
                    let right = ops::mul(&d(&l[j], &l[j - 1], 1), &d(&u[i + 1], &u[i], 0));
                    if ops::gt(&left, &right).truthy() {
                        i += 1;
                    } else {
                        j -= 1;
                    }
                }
            }
        }
    }
    let mut rv = Vec::new();
    let mut diam = s::zero();
    for (a, b) in pairs {
        // _ordered_points
        let (h, q) = if args_lt(&b, &a) { (b, a) } else { (a, b) };
        let d = gap(&h, &q);
        if ops::gt(&d, &diam).truthy() {
            rv = vec![(h, q)];
        } else if d == diam {
            rv.push((h, q));
        } else {
            continue;
        }
        diam = d;
    }
    unique_pairs(rv.into_iter())
}

/// `idiff(eq, y, x, n)`: `y` as `dep[0]`, the dependent symbols `dep`.
pub fn idiff(eq: &Expr, y: &Expr, dep: Option<&[Expr]>, x: &Expr, n: i64) -> Option<Expr> {
    let of_x = |v: &Expr| {
        let f = crate::functions::undefined_function(v.name().expect("a Symbol"), &[]);
        crate::functions::call_undefined(&f, vec![x.clone()])
    };
    let function = y.is_a(Tag::Function) || y.is_a(Tag::AppliedUndef);
    let dep = match dep {
        Some(dep) => Some(dep),
        None if y.is_a(Tag::Symbol) => Some(std::slice::from_ref(y)),
        None if function => None,
        None => raise(
            ErrorKind::ValueError,
            format!("expecting x-dependent symbol(s) or function(s) but got: {y}"),
        ),
    };
    let mut f: Vec<(Expr, Expr)> = Vec::new();
    for v in eq.free_symbols() {
        if v == *x {
            continue;
        }
        let Some(dep) = dep else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'dep'",
            );
        };
        if dep.contains(&v) {
            let image = of_x(&v);
            f.push((v, image));
        }
    }
    let mut dydx = if y.is_a(Tag::Symbol) {
        of_x(y).diff(x)
    } else {
        y.diff(x)
    };
    let mut eq = crate::basic::subs(eq, crate::basic::SubsArgs::Unordered(f.clone()), false);
    let mut derivs: Vec<(Expr, Expr)> = Vec::new();
    for i in 0..n {
        // equation will be linear in dydx, a*dydx + b, so dydx = -b/a
        let rule = |v: Expr| -> PyDict<Expr, Expr> { [(dydx.clone(), v)].into_iter().collect() };
        let deq = eq.diff(x);
        let b = deq.xreplace(&rule(s::zero()));
        let a = ops::sub(&deq, &b).xreplace(&rule(s::one()));
        let q = ops::div(&ops::neg(&b), &a);
        let q = crate::basic::subs(&q, crate::basic::SubsArgs::Unordered(derivs.clone()), false);
        let e = crate::expand::expand_mul(&deps::cancel(&q), false);
        let yp = exprtools::factor_terms(&e, false, false, false, true);
        if i == n - 1 {
            let back = f.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
            let v = crate::basic::subs(&yp, crate::basic::SubsArgs::Sequence(back), false);
            return Some(v);
        }
        derivs.push((dydx.clone(), yp.clone()));
        eq = ops::sub(&dydx, &yp);
        dydx = dydx.diff(x);
    }
    None
}

/// The first two of `rng.gauss(0, 1)`.
pub(crate) fn gauss(rng: &mut rsympy_num::PyRandom) -> [f64; 2] {
    let x2pi = rng.random() * std::f64::consts::TAU;
    let g2rad = (-2.0 * (1.0 - rng.random()).ln()).sqrt();
    [x2pi.cos() * g2rad, x2pi.sin() * g2rad]
}

/// `Rational(v)` of a Python float.
pub(crate) fn exact(v: f64) -> Expr {
    let f = crate::numbers::float_from_f64(v);
    match f.as_float().map(|(m, _)| rsympy_mpf::to_rational(m)) {
        Some(Ok((p, q))) => Expr::rational(p, q),
        _ => not_ported("Rational of this float"),
    }
}

/// `_ordered_points(p)`.
pub(crate) fn ordered_points(p: &[Expr]) -> Vec<Expr> {
    let mut v = p.to_vec();
    py_sort_by(&mut v, args_lt);
    v
}
