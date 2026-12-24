//! `sympy.integrals.intpoly`: integrals of polynomials over polytopes.
//!
//! Coordinates, coefficients and powers may be Python ints or expressions,
//! and the results show which: the arithmetic is Python's
//! ([`crate::holonomic::py`]).

use crate::compare::py_sort_by;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::holonomic::py::{add, dict, div, eq, get, items, mul, no_attribute, num, pow, set, sub};
use crate::holonomic::py::{index, len, sym, test};
use crate::numbers::s;
use crate::ops;
use crate::parsing::{Obj, dispatch};
use crate::subs_class::{self, SubsItem};

fn obj(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn zero() -> Obj {
    obj(s::zero())
}

/// `sympy.abc.x`, `y`, `z`.
fn gens() -> [Expr; 3] {
    ["x", "y", "z"].map(crate::symbol::symbol)
}

/// A function of `sympy.polys.polytools`.
fn polytools(name: &str, args: Vec<Obj>) -> Obj {
    let f = dispatch::object(&format!("sympy.polys.polytools.{name}"), false);
    dispatch::call(&f, args, vec![])
}

/// `o.is_zero` in a condition.
fn is_zero(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) => e.is_zero() == Some(true),
        o => no_attribute(o, "is_zero"),
    }
}

/// `sum(items)`.
fn sum(items: impl Iterator<Item = Obj>) -> Obj {
    dispatch::sum(items.collect(), num(0))
}

/// `isinstance(o, Polygon)`.
pub(crate) fn is_polygon(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) if e.is_cls(C::RegularPolygon) => {
            not_ported("the vertices of a RegularPolygon (sympy.geometry)")
        }
        Obj::Expr(e) => e.is_cls(C::Polygon) || e.is_cls(C::Triangle),
        _ => false,
    }
}

fn is_point(e: &Expr) -> bool {
    e.is_cls(C::Point2D) || e.is_cls(C::Point3D) || e.is_cls(C::Point)
}

/// The coordinates of a point, or the items of a tuple.
fn coordinates(p: &Obj) -> Vec<Obj> {
    match p {
        Obj::Expr(e) if is_point(e) => e.args().iter().cloned().map(obj).collect(),
        p => items(p),
    }
}

fn args_of(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Expr(e) => e.args().iter().cloned().map(obj).collect(),
        _ => unreachable!("a Polygon"),
    }
}

/// `segment.points`.
fn points(o: &Obj) -> [Obj; 2] {
    match o {
        Obj::Expr(e) if e.is_cls(C::Segment2D) || e.is_cls(C::Segment3D) => {
            [0, 1].map(|i| obj(e.arg(i).clone()))
        }
        Obj::Expr(e) if e.is_a(Tag::Expr) => no_attribute(o, "points"),
        o => not_ported(format!("the points of {o:?}")),
    }
}

/// `Point(*coordinates)` for coordinates that it keeps.
fn point(c: Vec<Obj>) -> Expr {
    let c: Vec<Expr> = c.iter().map(sym).collect();
    if c.iter().any(|e| e.has_cls(C::Float) || !e.is_number()) {
        not_ported("Point (sympy.geometry) of coordinates that are Floats or no numbers");
    }
    let class = if c.len() == 2 { C::Point2D } else { C::Point3D };
    crate::construct::raw(class, c)
}

/// `Segment2D(p, q)`.
fn segment(p: Option<Vec<Obj>>, q: Option<Vec<Obj>>) -> Obj {
    let (Some(p), Some(q)) = (p, q) else {
        not_ported("Segment2D (sympy.geometry) between parallel lines");
    };
    let (p, q) = (point(p), point(q));
    obj(match p == q {
        true => p,
        false => crate::construct::raw(C::Segment2D, vec![p, q]),
    })
}

/// `poly.sides`.
fn sides(vertices: &[Obj]) -> Vec<Obj> {
    let next = vertices.iter().cycle().skip(1);
    let ends = vertices.iter().zip(next);
    ends.map(|(p, q)| obj(crate::construct::raw(C::Segment2D, vec![sym(p), sym(q)])))
        .collect()
}

/// A hyperplane: `(a, b)`.
pub(crate) struct Plane {
    a: Obj,
    b: Obj,
}

impl Plane {
    fn of(o: &Obj) -> Plane {
        match &items(o)[..] {
            [a, b, ..] => Plane {
                a: a.clone(),
                b: b.clone(),
            },
            _ => raise(ErrorKind::IndexError, "tuple index out of range"),
        }
    }

    fn obj(&self) -> Obj {
        Obj::tuple(vec![self.a.clone(), self.b.clone()])
    }

    /// `b / norm(a)`.
    fn distance(&self) -> Obj {
        div(&self.b, &norm(&self.a))
    }
}

fn planes(o: &Obj) -> Vec<Plane> {
    items(o).iter().map(Plane::of).collect()
}

/// `polytope_integrate(poly, expr, clockwise=clockwise,
/// max_degree=max_degree)`.
pub(crate) fn polytope_integrate(poly: &Obj, expr: &Obj, clockwise: bool, max_degree: &Obj) -> Obj {
    let has_expr = !matches!(expr, Obj::None);
    let has_degree = !matches!(max_degree, Obj::None);
    let no_expr = || -> ! {
        raise(
            ErrorKind::TypeError,
            "Input expression must be a valid SymPy expression",
        )
    };
    let mut poly = poly.clone();
    if clockwise {
        if !is_polygon(&poly) {
            raise(
                ErrorKind::TypeError,
                "clockwise=True works for only 2-PolytopeV-representation input",
            );
        }
        poly = polygon(point_sort(&poly, &Obj::None, true));
    }
    let hp: Vec<Plane>;
    let facets: Vec<Obj>;
    let mut vertices = Vec::new();
    let is_3d;
    if is_polygon(&poly) {
        // Vertex Representation (2D case)
        hp = plane_parameters(&poly, None);
        facets = sides(&args_of(&poly));
        is_3d = false;
    } else {
        let all = items(&poly);
        let Some(first) = all.first() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if len(first) == 2 {
            // Hyperplane Representation (2D case)
            if len(&items(first)[0]) != 2 {
                raise(
                    ErrorKind::NotImplementedError,
                    "Integration for H-representation 3Dcase not implemented yet.",
                );
            }
            hp = planes(&poly);
            let n = hp.len();
            let meets: Vec<_> = (0..n)
                .map(|i| planes_meet(&hp[(i + n - 1) % n], &hp[i]))
                .collect();
            facets = (0..n)
                .map(|i| segment(meets[i].clone(), meets[(i + 1) % n].clone()))
                .collect();
            is_3d = false;
        } else {
            // Vertex Representation (3D case)
            vertices = items(first);
            facets = all[1..].to_vec();
            hp = plane_parameters(&Obj::list(facets.clone()), Some(&vertices));
            if !has_degree {
                if !has_expr {
                    no_expr();
                }
                return main_integrate3d(expr, &facets, &vertices, &hp, &Obj::None);
            }
            is_3d = true;
        }
    }
    if !has_degree {
        if !has_expr {
            no_expr();
        }
        return main_integrate(expr, &facets, &hp, &Obj::None);
    }
    let mut wanted = Vec::new();
    if has_expr {
        for e in items(expr) {
            let parts = decompose(&e);
            let constant = parts.len() == 1 && !parts[0].0.truthy();
            let low = || {
                let poly = polytools("Poly", vec![e.clone()]);
                let degree = dispatch::method(&poly, "total_degree", vec![], vec![]);
                test("<=", &degree, max_degree)
            };
            if constant || low() {
                wanted.push(e);
            }
        }
    }
    let all = match is_3d {
        true => main_integrate3d(&num(0), &facets, &vertices, &hp, max_degree),
        false => main_integrate(&num(0), &facets, &hp, max_degree),
    };
    if !has_expr {
        return all;
    }
    let Obj::Dict(all) = &all else {
        not_ported("polytope_integrate with a max_degree of 0");
    };
    let mut result: Vec<(Obj, Obj)> = Vec::new();
    for poly in &wanted {
        let poly = obj(sym(poly));
        if get(&result, &poly).is_some() {
            continue;
        }
        if is_zero(&poly) {
            set(&mut result, zero(), zero());
            continue;
        }
        let mut value = zero();
        for monom in monomials(&poly) {
            let (coeff, m) = strip(&nsimplify(&sym(&monom)));
            let Some(v) = get(&all.borrow(), &m) else {
                raise(ErrorKind::KeyError, format!("{m:?}"));
            };
            value = add(&value, &mul(&v, &coeff));
        }
        set(&mut result, poly, value);
    }
    dict(result)
}

/// `Polygon(*points, evaluate=False)` where no point is superfluous.
fn polygon(p: Vec<Obj>) -> Obj {
    let n = p.len();
    let c: Vec<Vec<Obj>> = p.iter().map(coordinates).collect();
    for i in 0..n {
        let (a, b, c) = (&c[i], &c[(i + 1) % n], &c[(i + 2) % n]);
        let side = |i: usize, p: &[Obj]| sub(&p[i], &a[i]);
        let det = sub(
            &mul(&side(0, b), &side(1, c)),
            &mul(&side(1, b), &side(0, c)),
        );
        if sym(&det).is_zero() != Some(false) {
            not_ported("Polygon (sympy.geometry) with three points on a line");
        }
    }
    let class = if n == 3 { C::Triangle } else { C::Polygon };
    obj(crate::construct::raw(class, p.iter().map(sym).collect()))
}

/// `nsimplify(e)` for what it does not change: monomials without Floats,
/// and small fractions.
fn nsimplify(e: &Expr) -> Expr {
    let small = |i: &rsympy_num::Int| i.as_i64().is_some_and(|i| i.abs() <= 100);
    if e.is_Integer() || (!e.free_symbols().is_empty() && !e.has_cls(C::Float)) {
        return e.clone();
    }
    match e.as_rational() {
        Some(q) if small(q.numer()) && small(q.denom()) => e.clone(),
        _ => not_ported("nsimplify"),
    }
}

/// `strip(monom)`: its coefficient, and the rest.
pub(crate) fn strip(monom: &Expr) -> (Obj, Obj) {
    if monom.is_zero() == Some(true) {
        return (zero(), zero());
    }
    if monom.is_number() {
        return (obj(monom.clone()), obj(s::one()));
    }
    let coeff = polytools("LC", vec![obj(monom.clone())]);
    let rest = div(&obj(monom.clone()), &coeff);
    (coeff, rest)
}

/// `_polynomial_integrate(polynomials, facets, hp_params)`.
fn polynomial_integrate(polynomials: &[(Obj, Obj)], facets: &[Obj], hp: &[Plane]) -> Obj {
    let mut integral = zero();
    for (deg, poly) in polynomials {
        let mut part = zero();
        for (i, p) in hp.iter().enumerate() {
            let v = integration_reduction(facets, i, poly, deg);
            part = add(&part, &mul(&v, &p.distance()));
        }
        part = div(&part, &add(&num(2), deg));
        integral = add(&integral, &part);
    }
    integral
}

/// A monomial of degree `(x, y, z)` and the integral over a facet.
struct Monomial {
    term: Obj,
    x: i64,
    y: i64,
    z: i64,
    value: Obj,
}

/// `main_integrate3d(expr, facets, vertices, hp_params, max_degree)`.
pub(crate) fn main_integrate3d(
    expr: &Obj,
    facets: &[Obj],
    vertices: &[Obj],
    hp: &[Plane],
    max_degree: &Obj,
) -> Obj {
    if !max_degree.truthy() {
        let mut integral = zero();
        for (deg, _) in decompose(expr) {
            let mut part = zero();
            for (i, facet) in facets.iter().enumerate() {
                if is_zero(&hp[i].b) {
                    continue;
                }
                let v = polygon_integrate(facet, &hp[i].a, vertices, expr, &deg);
                part = add(&part, &mul(&v, &hp[i].distance()));
            }
            part = div(&part, &add(&num(3), &deg));
            integral = add(&integral, &part);
        }
        return integral;
    }
    let mut terms = gradient_terms_3d(index(max_degree));
    let mut result: Vec<(Obj, Obj)> = Vec::new();
    for t in terms.iter().flatten().flatten() {
        set(&mut result, t.term.clone(), num(0));
    }
    for (count, p) in hp.iter().enumerate() {
        let x0 = coordinates(&at(vertices, &items(&facets[count])[0]));
        for total in 0..terms.len() {
            for i in 0..terms[total].len() {
                for j in 0..terms[total][i].len() {
                    let m = &terms[total][i][j];
                    let degree = m.x + m.y + m.z;
                    let v = match is_zero(&p.b) {
                        true => zero(),
                        false => reduction_3d(&terms, m, &x0, (&facets[count], &p.a), vertices),
                    };
                    let term = m.term.clone();
                    let part = div(&mul(&v, &p.distance()), &num(3 + degree));
                    terms[total][i][j].value = v;
                    let old = get(&result, &term).expect("a term");
                    set(&mut result, term, add(&old, &part));
                }
            }
        }
    }
    dict(result)
}

/// `integration_reduction_dynamic` for three dimensions.
fn reduction_3d(
    terms: &[Vec<Vec<Monomial>>],
    m: &Monomial,
    x0: &[Obj],
    (facet, normal): (&Obj, &Obj),
    vertices: &[Obj],
) -> Obj {
    if eq(&m.term, &zero()) {
        return m.term.clone();
    }
    let mut value = zero();
    let degree = m.x + m.y + m.z;
    if !sym(&m.term).is_number() {
        // (the terms of one power of x have those of z from 0 up)
        let lower = |x: i64, z: i64| {
            let of = &terms[degree as usize - 1][x as usize][z as usize];
            of.value.clone()
        };
        let part = |n: i64, v: &dyn Fn() -> Obj, x: &Obj| {
            let v = if n > 0 { v() } else { num(0) };
            mul(&mul(&num(n), &v), x)
        };
        let sum = add(
            &part(m.x, &|| lower(m.x - 1, m.z), &x0[0]),
            &part(m.y, &|| lower(m.x, m.z), &x0[1]),
        );
        let sum = add(&sum, &part(m.z, &|| lower(m.x, m.z - 1), &x0[2]));
        value = add(&value, &sum);
    }
    let facet_value = left_integral3d(facet, &m.term, vertices, normal, &num(degree));
    div(&add(&value, &facet_value), &num(3 + degree - 1))
}

/// `main_integrate(expr, facets, hp_params, max_degree)`.
pub(crate) fn main_integrate(expr: &Obj, facets: &[Obj], hp: &[Plane], max_degree: &Obj) -> Obj {
    if !max_degree.truthy() {
        let Obj::List(all) = expr else {
            return polynomial_integrate(&decompose(expr), facets, hp);
        };
        let mut out = Vec::new();
        for e in all.borrow().iter() {
            set(
                &mut out,
                e.clone(),
                polynomial_integrate(&decompose(e), facets, hp),
            );
        }
        return dict(out);
    }
    let max = index(max_degree);
    let mut terms = vec![Monomial {
        term: num(0),
        x: 0,
        y: 0,
        z: 0,
        value: num(0),
    }];
    terms.extend(gradient_terms_2d(max));
    let mut result: Vec<(Obj, Obj)> = Vec::new();
    for (count, p) in hp.iter().enumerate() {
        let x0 = points(&facets[count])[0].clone();
        for i in 0..terms.len() {
            let mut degree = zero();
            let mut v = zero();
            if !is_zero(&p.b) {
                degree = num(terms[i].x + terms[i].y);
                let term = terms[i].term.clone();
                v = reduction_2d(
                    facets, count, &term, &degree, terms[i].x, max, &x0, &terms, i,
                );
            }
            terms[i].value = v.clone();
            let part = div(&mul(&v, &p.distance()), &add(&num(2), &degree));
            let m = terms[i].term.clone();
            let part = match get(&result, &m) {
                Some(old) => add(&old, &part),
                None => part,
            };
            set(&mut result, m, part);
        }
    }
    dict(result)
}

/// `integration_reduction_dynamic(facets, index, a, b, expr, degree, dims,
/// x_index, y_index, max_index, x0, monomial_values, monom_index)` for two
/// dimensions.
#[allow(clippy::too_many_arguments)]
fn reduction_2d(
    facets: &[Obj],
    index: usize,
    expr: &Obj,
    degree: &Obj,
    x_index: i64,
    max_index: i64,
    x0: &Obj,
    terms: &[Monomial],
    at: usize,
) -> Obj {
    if eq(expr, &zero()) {
        return expr.clone();
    }
    let mut value = zero();
    let e = match expr {
        Obj::Expr(e) => e.clone(),
        o => no_attribute(o, "is_number"),
    };
    let x0 = coordinates(x0);
    if !e.is_number() {
        let (x, y) = (terms[at].x, terms[at].y);
        let at = at as i64;
        // (a negative index counts from the end)
        let value_at = |i: i64| {
            let i = if i < 0 { i + terms.len() as i64 } else { i };
            match terms.get(i as usize) {
                Some(t) => t.value.clone(),
                None => raise(ErrorKind::IndexError, "list index out of range"),
            }
        };
        let x_value = value_at(if x > 0 {
            at - max_index + x_index - 2
        } else {
            0
        });
        let y_value = value_at(if y > 0 { at - 1 } else { 0 });
        let part = |n: i64, v: &Obj, x: &Obj| mul(&mul(&num(n), v), x);
        value = add(
            &value,
            &add(&part(x, &x_value, &x0[0]), &part(y, &y_value, &x0[1])),
        );
    }
    value = add(&value, &left_integral2d(index, facets, &x0, &e));
    div(&value, &sub(&add(&num(2), degree), &num(1)))
}

/// `integration_reduction_dynamic` by its Python arguments.
pub(crate) fn integration_reduction_dynamic(args: &[Obj]) -> Obj {
    let [
        facets,
        at,
        _,
        _,
        expr,
        degree,
        dims,
        x_index,
        _,
        max,
        x0,
        terms,
        i,
    ] = args
    else {
        not_ported("integration_reduction_dynamic for three dimensions");
    };
    if len(dims) != 2 {
        not_ported("integration_reduction_dynamic for three dimensions");
    }
    let terms: Vec<Monomial> = items(terms)
        .iter()
        .map(|t| match &items(t)[..] {
            [term, x, y, value] => Monomial {
                term: term.clone(),
                x: index(x),
                y: index(y),
                z: 0,
                value: value.clone(),
            },
            _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
        })
        .collect();
    let (at, i) = (index(at), index(i));
    if at < 0 || i < 0 {
        not_ported("integration_reduction_dynamic with an index from the end");
    }
    reduction_2d(
        &items(facets),
        at as usize,
        expr,
        degree,
        index(x_index),
        index(max),
        x0,
        &terms,
        i as usize,
    )
}

/// `sequence[i]`.
fn at(v: &[Obj], i: &Obj) -> Obj {
    let i = index(i);
    let i = if i < 0 { i + v.len() as i64 } else { i };
    match usize::try_from(i).ok().and_then(|i| v.get(i)) {
        Some(o) => o.clone(),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// The value of the gradient of `expr` in the direction of `x0`.
fn gradient(expr: &Expr, x0: &[Obj]) -> Obj {
    let parts = x0.iter().zip(gens());
    let mut parts = parts.map(|(c, x)| mul(&obj(expr.diff(&x)), c));
    let first = parts.next().expect("a coordinate");
    parts.fold(first, |sum, t| add(&sum, &t))
}

/// `polygon_integrate(facet, hp_param, index, facets, vertices, expr,
/// degree)`, where `normal` is `hp_param[0]`.
pub(crate) fn polygon_integrate(
    facet: &Obj,
    normal: &Obj,
    vertices: &[Obj],
    expr: &Obj,
    degree: &Obj,
) -> Obj {
    let e = sym(expr);
    if e.is_zero() == Some(true) {
        return zero();
    }
    let mut result = add(
        &zero(),
        &left_integral3d(facet, &obj(e.clone()), vertices, normal, degree),
    );
    if !e.is_number() {
        let x0 = coordinates(&at(vertices, &items(facet)[0]));
        let e = gradient(&e, &x0[..3]);
        let less = sub(degree, &num(1));
        let part = polygon_integrate(facet, normal, vertices, &e, &less);
        result = add(&result, &part);
    }
    div(&result, &add(degree, &num(2)))
}

/// `left_integral3D(facets, index, expr, vertices, hp_param, degree)`.
fn left_integral3d(facet: &Obj, expr: &Obj, vertices: &[Obj], normal: &Obj, degree: &Obj) -> Obj {
    let facet = items(facet);
    let x0 = at(vertices, &facet[0]);
    let mut value = zero();
    for (i, v) in facet.iter().enumerate() {
        let side = [at(vertices, v), at(vertices, &facet[(i + 1) % facet.len()])];
        let d = distance_to_side(&x0, &side, normal);
        value = add(&value, &mul(&d, &lineseg_integrate(&side, expr, degree)));
    }
    value
}

/// `distance_to_side(point, line_seg, A)`.
pub(crate) fn distance_to_side(point: &Obj, line: &[Obj; 2], a: &Obj) -> Obj {
    let [x1, x2] = line.each_ref().map(coordinates);
    let point = coordinates(point);
    let length = norm(a);
    let reverse: Vec<Obj> = coordinates(a)
        .iter()
        .map(|i| div(&mul(&num(-1), &obj(sym(i))), &length))
        .collect();
    let three = |f: &dyn Fn(usize) -> Obj| -> Vec<Obj> { (0..3).map(f).collect() };
    let vector = three(&|i| sub(&x2[i], &x1[i]));
    let length = norm(&Obj::list(vector.clone()));
    let vector = three(&|i| div(&vector[i], &length));
    let side = cross_product(&[num(0), num(0), num(0)], &reverse, &vector);
    sum((0..3).map(|i| mul(&sub(&x1[i], &point[i]), &side[i])))
}

/// `expr.subs({x: p[0], ...})`.
fn at_point(expr: &Expr, p: &[Obj]) -> Obj {
    let pairs = gens().into_iter().zip(p);
    let pairs = pairs.map(|(x, c)| (SubsItem::Expr(x), SubsItem::Expr(sym(c))));
    match subs_class::subs(expr, pairs.collect(), true, false) {
        SubsItem::Expr(e) => obj(e),
        SubsItem::Class(_) => unreachable!("an expression"),
    }
}

/// `lineseg_integrate(polygon, index, line_seg, expr, degree)`.
pub(crate) fn lineseg_integrate(line: &[Obj; 2], expr: &Obj, degree: &Obj) -> Obj {
    let e = sym(expr);
    if e.is_zero() == Some(true) {
        return zero();
    }
    if !e.is_a(Tag::Expr) {
        not_ported("lineseg_integrate of what is no Expr");
    }
    let [x0, x1] = line.each_ref().map(coordinates);
    let side = (0..3).map(|i| sub(&x1[i], &x0[i])).collect();
    let distance = norm(&Obj::tuple(side));
    let mut result = add(&zero(), &mul(&distance, &at_point(&e, &x1[..3])));
    let e = gradient(&e, &x0[..3]);
    let rest = lineseg_integrate(line, &e, &sub(degree, &num(1)));
    result = add(&result, &rest);
    div(&result, &add(degree, &num(1)))
}

/// `integration_reduction(facets, index, a, b, expr, dims, degree)` for two
/// dimensions.
pub(crate) fn integration_reduction(facets: &[Obj], index: usize, expr: &Obj, degree: &Obj) -> Obj {
    let e = sym(expr);
    if e.is_zero() == Some(true) {
        return obj(e);
    }
    let mut value = zero();
    let Some(facet) = facets.get(index) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let x0 = coordinates(&points(facet)[0]);
    let inner = gradient(&e, &x0[..2]);
    if !eq(&inner, &num(0)) {
        let less = sub(degree, &num(1));
        value = add(&value, &integration_reduction(facets, index, &inner, &less));
    }
    value = add(&value, &left_integral2d(index, facets, &x0, &e));
    div(&value, &sub(&add(&num(2), degree), &num(1)))
}

/// `left_integral2D(m, index, facets, x0, expr, gens)`.
fn left_integral2d(index: usize, facets: &[Obj], x0: &[Obj], expr: &Expr) -> Obj {
    let m = facets.len();
    let mut value = zero();
    for j in 0..m {
        if j != (index + m - 1) % m && j != (index + 1) % m {
            continue;
        }
        let Some(p) = segments_meet(&facets[index], &facets[j]) else {
            continue;
        };
        let away = p.iter().zip(x0).map(|(p, x)| sub(p, x)).collect();
        let distance = norm(&Obj::tuple(away));
        if !expr.is_a(Tag::Expr) {
            not_ported("integrals over polytopes of what is no Expr");
        }
        value = add(&value, &mul(&distance, &at_point(expr, &p)));
    }
    value
}

fn gradient_terms_2d(power: i64) -> Vec<Monomial> {
    let [x, y, _] = gens();
    let mut terms = Vec::new();
    for i in 0..=power {
        for j in 0..=power - i {
            terms.push(Monomial {
                term: obj(ops::mul(&x.powi(i), &y.powi(j))),
                x: i,
                y: j,
                z: 0,
                value: num(0),
            });
        }
    }
    terms
}

fn gradient_terms_3d(power: i64) -> Vec<Vec<Vec<Monomial>>> {
    let [x, y, z] = gens();
    let term = |i: i64, j: i64, k: i64| Monomial {
        term: obj(ops::mul(&ops::mul(&x.powi(i), &y.powi(j)), &z.powi(k))),
        x: i,
        y: j,
        z: k,
        value: num(0),
    };
    let row = |n: i64, i: i64| (0..=n - i).map(|k| term(i, n - i - k, k)).collect();
    (0..=power)
        .map(|n| (0..=n).map(|i| row(n, i)).collect())
        .collect()
}

/// `gradient_terms(binomial_power, no_of_gens)`.
pub(crate) fn gradient_terms(power: i64, count: i64) -> Obj {
    if count == 2 {
        let list = |m: Monomial| Obj::list(vec![m.term, num(m.x), num(m.y), m.value]);
        return Obj::list(gradient_terms_2d(power).into_iter().map(list).collect());
    }
    let list = |m: Monomial| {
        let n = m.x + m.y + m.z;
        let numbers = [m.x, m.y, m.z, n, m.x, m.z];
        let mut v = vec![m.term];
        v.extend(numbers.map(num));
        v.push(m.value);
        Obj::list(v)
    };
    let row = |r: Vec<Monomial>| Obj::list(r.into_iter().map(list).collect());
    let table = |t: Vec<Vec<Monomial>>| Obj::list(t.into_iter().map(row).collect());
    Obj::list(gradient_terms_3d(power).into_iter().map(table).collect())
}

/// `hyperplane_parameters(poly, vertices)`.
pub(crate) fn hyperplane_parameters(poly: &Obj, vertices: Option<&[Obj]>) -> Obj {
    let all = plane_parameters(poly, vertices);
    Obj::list(all.iter().map(Plane::obj).collect())
}

fn plane_parameters(poly: &Obj, vertices: Option<&[Obj]>) -> Vec<Plane> {
    let gcd = |v: Vec<Obj>| polytools("gcd_list", vec![Obj::list(v)]);
    if is_polygon(poly) {
        let v: Vec<Vec<Obj>> = args_of(poly).iter().map(coordinates).collect();
        let next = v.iter().cycle().skip(1);
        return (v.iter().zip(next))
            .map(|(v1, v2)| {
                let a1 = sub(&v1[1], &v2[1]);
                let a2 = sub(&v2[0], &v1[0]);
                let b = sub(&mul(&v2[0], &v1[1]), &mul(&v2[1], &v1[0]));
                let factor = gcd(vec![a1.clone(), a2.clone(), b.clone()]);
                Plane {
                    a: Obj::tuple(vec![div(&a1, &factor), div(&a2, &factor)]),
                    b: div(&b, &factor),
                }
            })
            .collect();
    }
    let Some(vertices) = vertices else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        );
    };
    items(poly)
        .iter()
        .map(|polygon| {
            let v: Vec<Vec<Obj>> = (items(polygon).iter().take(3))
                .map(|v| coordinates(&at(vertices, v)))
                .collect();
            let [v1, v2, v3] = &v[..] else {
                raise(ErrorKind::ValueError, "not enough values to unpack");
            };
            let normal = cross_product(v1, v2, v3);
            let b = sum((0..3).map(|j| mul(&normal[j], &v1[j])));
            let mut fac = gcd(normal.clone());
            if is_zero(&fac) {
                fac = num(1);
            }
            Plane {
                a: Obj::list(normal.iter().map(|j| div(j, &fac)).collect()),
                b: div(&b, &fac),
            }
        })
        .collect()
}

/// `cross_product(v1, v2, v3)`.
pub(crate) fn cross_product(v1: &[Obj], v2: &[Obj], v3: &[Obj]) -> Vec<Obj> {
    let from = |v: &[Obj]| -> Vec<Obj> { (0..3).map(|j| sub(&v[j], &v1[j])).collect() };
    let (v2, v3) = (from(v2), from(v3));
    let part = |i: usize, j: usize| sub(&mul(&v3[j], &v2[i]), &mul(&v3[i], &v2[j]));
    vec![part(1, 2), part(2, 0), part(0, 1)]
}

/// `best_origin(a, b, lineseg, expr)`.
pub(crate) fn best_origin(a: &Obj, b: &Obj, line: &Obj, expr: &Obj) -> Obj {
    let [p, q] = points(line).map(|p| coordinates(&p));
    let a = coordinates(a);
    let first = || Obj::tuple(p[..2].to_vec());
    // whether the line meets the axis where coordinate `i` is 0
    let cut = |i: usize| is_zero(&p[i]) || is_zero(&q[i]) || test("<", &div(&p[i], &q[i]), &zero());
    let (x_axis_cut, y_axis_cut) = (|| cut(1), || cut(0));
    let on_y = || Obj::tuple(vec![zero(), div(b, &a[1])]);
    let on_x = || Obj::tuple(vec![div(b, &a[0]), zero()]);
    // vertical and horizontal lines
    if eq(&a[0], &num(0)) {
        return if y_axis_cut() { on_y() } else { first() };
    }
    if eq(&a[1], &num(0)) {
        return if x_axis_cut() { on_x() } else { first() };
    }
    let Obj::Expr(e) = expr else {
        return first();
    };
    // the powers of x and y
    let [x, y, _] = gens();
    let mut powers = [zero(), zero()];
    let place = |e: &Expr| [&x, &y].iter().position(|g| *g == e);
    let mut count = |term: &Expr| match (term.args(), place(term)) {
        ([], Some(i)) => powers[i] = add(&powers[i], &num(1)),
        ([base, exp], _) => {
            if let Some(i) = place(base) {
                powers[i] = add(&powers[i], &obj(exp.clone()));
            }
        }
        _ => {}
    };
    if e.is_Add() {
        for m in e.args() {
            if m.is_Pow() {
                if place(m.arg(0)).is_some() {
                    count(m);
                }
            } else {
                m.args().iter().for_each(&mut count);
            }
        }
    } else if e.is_Mul() {
        e.args().iter().for_each(&mut count);
    } else if e.is_Pow() || e.is_Symbol() {
        let (base, power) = match e.is_Pow() {
            true => (e.arg(0).clone(), obj(e.arg(1).clone())),
            false => (e.clone(), num(1)),
        };
        match place(&base) {
            Some(i) => powers[i] = add(&zero(), &power),
            None if e.is_Symbol() => raise(ErrorKind::KeyError, base.to_string()),
            // (the first two names in alphabetic order are compared)
            None => not_ported("best_origin for a power of what is not x or y"),
        }
    }
    let x_first = test(">=", &powers[0], &powers[1]);
    if x_first && y_axis_cut() {
        on_y()
    } else if x_axis_cut() {
        on_x()
    } else if !x_first && y_axis_cut() {
        on_y()
    } else {
        first()
    }
}

/// `decompose(expr)`: the parts by degree.
pub(crate) fn decompose(expr: &Obj) -> Vec<(Obj, Obj)> {
    let e = match expr {
        Obj::Expr(e) if e.is_a(Tag::Expr) && !e.is_number() => e,
        o => return vec![(num(0), o.clone())],
    };
    if e.is_Symbol() {
        return vec![(num(1), expr.clone())];
    }
    if e.is_Add() {
        let mut out: Vec<(Obj, Obj)> = Vec::new();
        for m in e.args() {
            let degree = degree_of(m, e);
            let m = obj(m.clone());
            let m = match get(&out, &degree).filter(Obj::truthy) {
                Some(old) => add(&old, &m),
                None => m,
            };
            set(&mut out, degree, m);
        }
        return out;
    }
    if e.is_Pow() {
        return vec![(obj(e.arg(1).clone()), expr.clone())];
    }
    let mut degree = num(0);
    for t in e.args() {
        match t.args() {
            [] if t.is_Symbol() => degree = add(&degree, &num(1)),
            [_, exp] => degree = add(&degree, &obj(exp.clone())),
            _ => {}
        }
    }
    vec![(degree, expr.clone())]
}

/// `sum(degree_list(monom, *symbols))` for the symbols of `sum`.
fn degree_of(monom: &Expr, whole: &Expr) -> Obj {
    fn symbols(e: &Expr, out: &mut Vec<Obj>) {
        if e.is_Symbol() {
            let known = out.iter().any(|o| matches!(o, Obj::Expr(s) if s == e));
            if !known {
                out.push(obj(e.clone()));
            }
        }
        e.args().iter().for_each(|a| symbols(a, out));
    }
    let mut args = vec![obj(monom.clone())];
    let mut found = Vec::new();
    symbols(whole, &mut found);
    args.extend(found);
    sum(items(&polytools("degree_list", args)).into_iter())
}

/// `decompose(expr, separate=True)`: a set.
pub(crate) fn monomials(expr: &Obj) -> Vec<Obj> {
    let mut out: Vec<Obj> = Vec::new();
    let parts = match expr {
        Obj::Expr(e) if e.is_Add() && !e.is_number() => {
            let part = |m: &Expr| {
                degree_of(m, e);
                obj(m.clone())
            };
            e.args().iter().map(part).collect()
        }
        o => decompose(o).into_iter().map(|(_, v)| v).collect::<Vec<_>>(),
    };
    for p in parts {
        if !out.iter().any(|o| eq(o, &p)) {
            out.push(p);
        }
    }
    out
}

/// `point_sort(poly, normal, clockwise)`.
pub(crate) fn point_sort(poly: &Obj, normal: &Obj, clockwise: bool) -> Vec<Obj> {
    let mut pts = match is_polygon(poly) {
        true => args_of(poly),
        false => items(poly),
    };
    let n = pts.len();
    if n < 2 {
        return pts;
    }
    if !pts.iter().all(|p| matches!(p, Obj::Expr(e) if is_point(e))) {
        no_attribute(&pts[0], "x");
    }
    let dim = coordinates(&pts[0]).len();
    let mean = |i: usize| {
        let all = pts.iter().map(|p| coordinates(p)[i].clone());
        div(&sum(all), &num(n as i64))
    };
    let center = point((0..dim.min(3)).map(mean).collect());
    let center = coordinates(&obj(center));
    let holds = |op: &str, a: &Obj, b: &Obj| test(op, a, b);
    // whether `compare(a, b)` is `-order`; `None` for neither
    let before = |a: &Obj, b: &Obj| -> bool {
        let (a, b) = (coordinates(a), coordinates(b));
        let from = |p: &[Obj], i: usize| sub(&p[i], &center[i]);
        let (ax, ay, bx, by) = (from(&a, 0), from(&a, 1), from(&b, 0), from(&b, 1));
        let o = zero();
        if holds(">=", &ax, &o) && holds("<", &bx, &o) {
            return true;
        }
        if holds("<", &ax, &o) && holds(">=", &bx, &o) {
            return false;
        }
        if eq(&ax, &o) && eq(&bx, &o) {
            if holds(">=", &ay, &o) || holds(">=", &by, &o) {
                return holds(">", &a[1], &b[1]);
            }
            return holds(">", &b[1], &a[1]);
        }
        let det = sub(&mul(&ax, &by), &mul(&bx, &ay));
        if holds("<", &det, &o) {
            return true;
        }
        if holds(">", &det, &o) {
            return false;
        }
        let square = |x: &Obj, y: &Obj| add(&mul(x, x), &mul(y, y));
        holds(">", &square(&ax, &ay), &square(&bx, &by))
    };
    let before_3d = |a: &Obj, b: &Obj| -> bool {
        let det = cross_product(&center, &coordinates(a), &coordinates(b));
        let normal = coordinates(normal);
        let dot = sum((0..3).map(|i| mul(&det[i], &normal[i])));
        if test("<", &dot, &num(0)) {
            true
        } else if test(">", &dot, &num(0)) {
            false
        } else {
            raise(
                ErrorKind::TypeError,
                "'<' not supported between instances of 'NoneType' and 'int'",
            )
        }
    };
    py_sort_by(&mut pts, |a, b| {
        let first = if dim == 2 {
            before(a, b)
        } else {
            before_3d(a, b)
        };
        first == clockwise
    });
    pts
}

/// `norm(point)`.
pub(crate) fn norm(point: &Obj) -> Obj {
    let half = obj(s::half());
    let squares = |v: Vec<Obj>| sum(v.iter().map(|c| pow(c, &num(2))));
    let sum = match point {
        Obj::List(_) | Obj::Tuple(_) => squares(items(point)),
        Obj::Dict(d) => squares(d.borrow().iter().map(|(_, v)| v.clone()).collect()),
        Obj::Expr(e) if e.is_cls(C::Point2D) => squares(coordinates(point)),
        // (`z` is not squared)
        Obj::Expr(e) if e.is_cls(C::Point3D) => {
            let c = coordinates(point);
            add(&squares(c[..2].to_vec()), &c[2])
        }
        _ => return Obj::None,
    };
    pow(&sum, &half)
}

/// `intersection(geom_1, geom_2, "segment2D")`.
fn segments_meet(a: &Obj, b: &Obj) -> Option<Vec<Obj>> {
    let ends = |o: &Obj| {
        let [p, q] = points(o).map(|p| coordinates(&p));
        [p[0].clone(), p[1].clone(), q[0].clone(), q[1].clone()]
    };
    let ([x1, y1, x2, y2], [x3, y3, x4, y4]) = (ends(a), ends(b));
    let cross = |a: &Obj, b: &Obj, c: &Obj, d: &Obj| sub(&mul(a, b), &mul(c, d));
    let (dx, dy) = (sub(&x1, &x2), sub(&y1, &y2));
    let (ex, ey) = (sub(&x3, &x4), sub(&y3, &y4));
    let denom = cross(&dx, &ey, &dy, &ex);
    denom.truthy().then(|| {
        let t1 = cross(&x1, &y2, &y1, &x2);
        let t2 = cross(&x3, &y4, &x4, &y3);
        let part = |e: &Obj, d: &Obj| div(&obj(sym(&cross(&t1, e, &t2, d))), &denom);
        vec![part(&ex, &dx), part(&ey, &dy)]
    })
}

/// `intersection(geom_1, geom_2, "plane2D")`.
fn planes_meet(p: &Plane, q: &Plane) -> Option<Vec<Obj>> {
    let (a, c) = (coordinates(&p.a), coordinates(&q.a));
    let [a1x, a1y] = &a[..] else { unpack() };
    let [a2x, a2y] = &c[..] else { unpack() };
    let cross = |a: &Obj, b: &Obj, c: &Obj, d: &Obj| sub(&mul(a, b), &mul(c, d));
    let denom = cross(a1x, a2y, a2x, a1y);
    denom.truthy().then(|| {
        let part = |v: Obj| div(&obj(sym(&v)), &denom);
        vec![
            part(cross(&p.b, a2y, &q.b, a1y)),
            part(cross(&q.b, a1x, &p.b, a2x)),
        ]
    })
}

fn unpack() -> ! {
    raise(ErrorKind::ValueError, "too many values to unpack")
}

/// `intersection(geom_1, geom_2, intersection_type)`.
pub(crate) fn intersection(a: &Obj, b: &Obj, kind: &str) -> Obj {
    let p = match kind {
        "segment2D" => segments_meet(a, b),
        "plane2D" => planes_meet(&Plane::of(a), &Plane::of(b)),
        kind => not_ported(format!("intersection of the type {kind}")),
    };
    p.map_or(Obj::None, Obj::tuple)
}

/// `is_vertex(ent)`.
pub(crate) fn is_vertex(o: &Obj) -> bool {
    match o {
        Obj::Tuple(t) => matches!(t.len(), 2 | 3),
        Obj::Expr(e) => is_point(e),
        _ => false,
    }
}

/// The functions of the module by name; the arguments are in their places,
/// `None` for the ones that were not given.
pub(crate) fn call(name: &str, args: &[Obj]) -> Option<Obj> {
    let line = |o: &Obj| -> [Obj; 2] {
        match &items(o)[..] {
            [a, b] => [a.clone(), b.clone()],
            _ => unpack(),
        }
    };
    let place = |o: &Obj| {
        let i = index(o);
        usize::try_from(i).unwrap_or_else(|_| not_ported("an index from the end"))
    };
    let given = |o: &Obj| !matches!(o, Obj::None);
    Some(match (name, args) {
        ("strip", [m]) => {
            let (a, b) = strip(&sym(m));
            Obj::tuple(vec![a, b])
        }
        ("main_integrate3d", [e, facets, v, hp, max]) => {
            main_integrate3d(e, &items(facets), &items(v), &planes(hp), max)
        }
        ("main_integrate", [e, facets, hp, max]) => {
            main_integrate(e, &items(facets), &planes(hp), max)
        }
        ("polygon_integrate", [facet, hp, _, _, v, e, degree]) => {
            polygon_integrate(facet, &items(hp)[0], &items(v), e, degree)
        }
        ("distance_to_side", [p, l, a]) => distance_to_side(p, &line(l), a),
        ("lineseg_integrate", [_, _, l, e, degree]) => lineseg_integrate(&line(l), e, degree),
        ("integration_reduction", [facets, i, _, _, e, dims, degree]) if len(dims) == 2 => {
            integration_reduction(&items(facets), place(i), e, degree)
        }
        ("integration_reduction_dynamic", args) => {
            let n = args.iter().rposition(given).map_or(0, |i| i + 1);
            integration_reduction_dynamic(&args[..n])
        }
        ("gradient_terms", [power, count]) => {
            let or = |o: &Obj, default: i64| if given(o) { index(o) } else { default };
            gradient_terms(or(power, 0), or(count, 2))
        }
        ("hyperplane_parameters", [poly, v]) => {
            hyperplane_parameters(poly, given(v).then(|| items(v)).as_deref())
        }
        ("cross_product", [a, b, c]) => {
            let [a, b, c] = [a, b, c].map(coordinates);
            Obj::list(cross_product(&a, &b, &c))
        }
        ("best_origin", [a, b, l, e]) => best_origin(a, b, l, e),
        ("decompose", [e, separate]) => match separate.truthy() {
            true => Obj::Set(monomials(e).into()),
            false => dict(decompose(e)),
        },
        ("norm", [p]) => norm(p),
        ("intersection", [a, b, Obj::Str(kind)]) => intersection(a, b, kind),
        ("is_vertex", [o]) => Obj::Bool(is_vertex(o)),
        _ => return None,
    })
}
