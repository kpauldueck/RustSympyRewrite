//! `sympy.vector.operators`.

use crate::construct::raw;
use crate::derivative::derivative;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::traversal::{Keys, PreorderTraversal, preorder_traversal};
use crate::{add, mul};

use super::api::{self, base_scalars, base_vectors, doit, lame_coefficients, vector_zero};
use super::functions;

/// `_get_coord_systems(expr)`: SymPy's is a frozenset, this is in the order
/// of the expression. An answer must not depend on it.
pub fn coord_systems(expr: &Expr) -> Vec<Expr> {
    let mut g = preorder_traversal(expr, Keys::None);
    let mut ret: Vec<Expr> = vec![];
    while let Some(i) = g.next() {
        if i.is_cls(C::CoordSys3D) {
            PreorderTraversal::skip(&mut g);
            if !ret.contains(&i) {
                ret.push(i);
            }
        }
    }
    ret
}

/// `_split_mul_args_wrt_coordsys(expr)`.
pub fn split_mul_args_wrt_coordsys(expr: &Expr) -> Vec<Expr> {
    let mut d: Vec<(Vec<Expr>, Expr)> = vec![];
    for i in expr.args() {
        let systems = coord_systems(i);
        let same =
            |o: &Vec<Expr>| o.len() == systems.len() && o.iter().all(|s| systems.contains(s));
        match d.iter_mut().find(|(k, _)| same(k)) {
            Some((_, v)) => *v = ops::mul(v, i),
            None => d.push((systems, ops::mul(&s::one(), i))),
        }
    }
    d.into_iter().map(|(_, v)| v).collect()
}

/// `Gradient(expr)`, `Divergence(expr)`, `Curl(expr)`, `Laplacian(expr)`.
pub fn new(cls: C, expr: &Expr) -> Expr {
    raw(cls, vec![expr.clone()])
}

/// Their `doit()`.
pub fn operator_doit(e: &Expr) -> Expr {
    match e.cls() {
        C::Gradient => gradient(e.arg(0), true),
        C::Divergence => divergence(e.arg(0), true),
        C::Curl => curl(e.arg(0), true),
        C::Laplacian => functions::laplacian(e.arg(0)),
        _ => unreachable!("no operator"),
    }
}

/// `isinstance(expr, (Cross, Curl, Gradient))`.
fn is_operator(e: &Expr) -> bool {
    matches!(e.cls(), C::Cross | C::Curl | C::Gradient)
}

fn is_sum(e: &Expr) -> bool {
    matches!(e.cls(), C::Add | C::VectorAdd)
}

fn is_product(e: &Expr) -> bool {
    matches!(e.cls(), C::Mul | C::VectorMul)
}

/// The vector factor of a product, and the product of the others.
fn vector_and_scalar(e: &Expr) -> (Expr, Expr) {
    let is = |i: &&Expr| i.is_a(Tag::Vector) || i.is_cls(C::Gradient);
    let Some(vector) = e.args().iter().find(is) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let scalar = e.args().iter().filter(|i| !is(i)).cloned().collect();
    (vector.clone(), mul::mul(scalar))
}

/// `vect.dot(other)`: an AttributeError for what is no Vector.
fn dot(vect: &Expr, other: &Expr) -> Expr {
    if !vect.is_a(Tag::Vector) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'dot'", vect.class_name()),
        );
    }
    api::dot(vect, other)
}

fn d(e: &Expr, x: &Expr) -> Expr {
    derivative(e, std::slice::from_ref(x))
}

/// `curl(vect, doit=doit)`.
pub fn curl(vect: &Expr, do_it: bool) -> Expr {
    let coord_sys = coord_systems(vect);
    match coord_sys.as_slice() {
        [] => return vector_zero(),
        [sys] => {
            let [i, j, k] = base_vectors(sys);
            let [x, y, z] = base_scalars(sys);
            let [h1, h2, h3] = lame_coefficients(sys);
            let vectx = dot(vect, &i);
            let vecty = dot(vect, &j);
            let vectz = dot(vect, &k);
            // (Derivative(p*hp, x) - Derivative(q*hq, y)) * unit / (hq*hp)
            type Part<'a> = (&'a Expr, &'a Expr, &'a Expr);
            let part = |(p, hp, x): Part, (q, hq, y): Part, unit: &Expr, h: Expr| {
                let diff = ops::sub(&d(&ops::mul(p, hp), x), &d(&ops::mul(q, hq), y));
                ops::div(&ops::mul(&diff, unit), &h)
            };
            let mut outvec = vector_zero();
            let h = ops::mul(&h2, &h3);
            outvec = ops::add(&outvec, &part((&vectz, &h3, &y), (&vecty, &h2, &z), &i, h));
            let h = ops::mul(&h1, &h3);
            outvec = ops::add(&outvec, &part((&vectx, &h1, &z), (&vectz, &h3, &x), &j, h));
            let h = ops::mul(&h2, &h1);
            outvec = ops::add(&outvec, &part((&vecty, &h2, &x), (&vectx, &h1, &y), &k, h));
            return if do_it { doit(&outvec) } else { outvec };
        }
        _ => {}
    }
    if is_sum(vect) {
        // cs = next(iter(coord_sys)): any of them
        let results: Vec<Expr> = coord_sys
            .iter()
            .map(|cs| {
                let args = catch_kind(ErrorKind::ValueError, || {
                    vect.args()
                        .iter()
                        .map(|i| functions::express(i, cs, None, true))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_else(|| vect.args().to_vec());
                api::vector_add(args.iter().map(|i| curl(i, do_it)).collect())
            })
            .collect();
        same(results, "curl")
    } else if is_product(vect) {
        let (vector, scalar) = vector_and_scalar(vect);
        let cross = doit(&api::new_cross(&gradient(&scalar, true), &vector));
        let res = ops::add(&cross, &ops::mul(&scalar, &curl(&vector, do_it)));
        if do_it { doit(&res) } else { res }
    } else if is_operator(vect) {
        new(C::Curl, vect)
    } else {
        raise(ErrorKind::ValueError, "Invalid argument for curl")
    }
}

/// The one answer for any choice from a set.
pub(super) fn same(results: Vec<Expr>, what: &str) -> Expr {
    if results.iter().any(|r| *r != results[0]) {
        not_ported(format!("{what}: a choice from a set of coordinate systems"));
    }
    results.into_iter().next().expect("a coordinate system")
}

/// `divergence(vect, doit=doit)`.
pub fn divergence(vect: &Expr, do_it: bool) -> Expr {
    let coord_sys = coord_systems(vect);
    match coord_sys.as_slice() {
        [] => return s::zero(),
        [_] if is_operator(vect) => return new(C::Divergence, vect),
        [sys] => {
            let [i, j, k] = base_vectors(sys);
            let [x, y, z] = base_scalars(sys);
            let [h1, h2, h3] = lame_coefficients(sys);
            let part = |unit: &Expr, x: &Expr, c1: &Expr, c2: &Expr| {
                let v = diff_conditional(&dot(vect, unit), x, c1, c2);
                ops::div(&v, &ops::mul(&ops::mul(&h1, &h2), &h3))
            };
            let vx = part(&i, &x, &h2, &h3);
            let vy = part(&j, &y, &h3, &h1);
            let vz = part(&k, &z, &h1, &h2);
            let res = ops::add(&ops::add(&vx, &vy), &vz);
            return if do_it { doit(&res) } else { res };
        }
        _ => {}
    }
    if is_sum(vect) {
        add::add(vect.args().iter().map(|i| divergence(i, do_it)).collect())
    } else if is_product(vect) {
        let (vector, scalar) = vector_and_scalar(vect);
        let dot = api::new_dot(&vector, &gradient(&scalar, true));
        let res = ops::add(&dot, &ops::mul(&scalar, &divergence(&vector, do_it)));
        if do_it { doit(&res) } else { res }
    } else if is_operator(vect) {
        new(C::Divergence, vect)
    } else {
        raise(ErrorKind::ValueError, "Invalid argument for divergence")
    }
}

/// `gradient(scalar_field, doit=doit)`.
pub fn gradient(field: &Expr, do_it: bool) -> Expr {
    let coord_sys = coord_systems(field);
    match coord_sys.as_slice() {
        [] => return vector_zero(),
        [sys] => {
            let [h1, h2, h3] = lame_coefficients(sys);
            let [i, j, k] = base_vectors(sys);
            let [x, y, z] = base_scalars(sys);
            let vx = ops::div(&d(field, &x), &h1);
            let vy = ops::div(&d(field, &y), &h2);
            let vz = ops::div(&d(field, &z), &h3);
            let v = ops::add(&ops::mul(&vx, &i), &ops::mul(&vy, &j));
            let v = ops::add(&v, &ops::mul(&vz, &k));
            return if do_it { doit(&v) } else { v };
        }
        _ => {}
    }
    if is_sum(field) {
        return api::vector_add(field.args().iter().map(|i| gradient(i, true)).collect());
    }
    if is_product(field) {
        let parts = split_mul_args_wrt_coordsys(field);
        let part = |i: &Expr| ops::mul(&ops::div(field, i), &gradient(i, true));
        return api::vector_add(parts.iter().map(part).collect());
    }
    new(C::Gradient, field)
}

/// `_diff_conditional(expr, base_scalar, coeff_1, coeff_2)`.
fn diff_conditional(expr: &Expr, base_scalar: &Expr, coeff_1: &Expr, coeff_2: &Expr) -> Expr {
    let new_expr = functions::express(expr, &api::system_of(base_scalar), None, true);
    let arg = ops::mul(&ops::mul(coeff_1, coeff_2), &new_expr);
    if arg.truthy() {
        d(&arg, base_scalar)
    } else {
        s::zero()
    }
}

/// `v == Vector.zero`.
pub(super) fn is_zero_vector(v: &Expr) -> bool {
    py_eq(v, &vector_zero())
}
