//! `sympy.simplify`, the few functions `core.relational` calls:
//! `signsimp` (with `cse_opts.sub_pre` and `sub_post`) and
//! `clear_coefficients`.

use crate::compare::sorted_default;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// `expr.replace(lambda x: x.is_Mul and -(-x) != x, lambda x: -(-x))`: the
/// args first, then the node.
fn renegate(e: &Expr) -> Expr {
    let mut rv = e.clone();
    if !e.args().is_empty() {
        let new: Vec<Expr> = e.args().iter().map(renegate).collect();
        if new.as_slice() != e.args() {
            rv = rv.func(new.clone());
            // if rv is something that was already matched (that was
            // changed) then skip applying F again
            if e.args().iter().zip(&new).any(|(a, n)| rv == *a && a != n) {
                return rv;
            }
        }
    }
    if rv.is_Mul() {
        return ops::neg(&ops::neg(&rv));
    }
    rv
}

/// `sub_pre(e)`: replaces `y - x` with `-(x - y)` if -1 can be extracted
/// from `y - x`.
fn sub_pre(e: &Expr) -> Expr {
    let adds = |e: &Expr| e.atoms_where(|a| a.is_cls(C::Add));

    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    let mut ignore = Vec::new();
    for a in adds(e) {
        if !a.could_extract_minus_sign() {
            continue;
        }
        let na = ops::neg(&a);
        if na.is_Mul() {
            ignore.push(a);
            continue;
        }
        reps.insert(a, raw_mul(vec![s::negative_one(), na]));
    }
    let e = crate::basic::xreplace(e, &reps);
    // repeat again for persisting Adds but mark these with a leading 1, -1
    // e.g. y - x -> 1*-1*(x - y)
    let mut negs: PyDict<Expr, Expr> = PyDict::new();
    let mut persisting = adds(&e);
    sorted_default(&mut persisting);
    for a in persisting {
        if ignore.contains(&a) {
            continue;
        }
        if let Some(r) = reps.get(&a) {
            let r = r.clone();
            negs.insert(a, r);
        } else if a.could_extract_minus_sign() {
            let na = ops::neg(&a);
            negs.insert(a, raw_mul(vec![s::one(), s::negative_one(), na]));
        }
    }
    crate::basic::xreplace(&e, &negs)
}

/// `sub_post(e)`: replaces `1*-1*x` with `-x`.
fn sub_post(e: &Expr) -> Expr {
    let mut replacements = Vec::new();
    for node in e.preorder() {
        if node.is_Mul() && node.arg(0).is_cls(C::One) && node.arg(1).is_cls(C::NegativeOne) {
            let rest = raw_mul(node.args()[2..].to_vec());
            replacements.push((node.clone(), ops::neg(&rest)));
        }
    }
    let mut e = e.clone();
    for (node, replacement) in replacements {
        let rule: PyDict<Expr, Expr> = std::iter::once((node, replacement)).collect();
        e = crate::basic::xreplace(&e, &rule);
    }
    e
}

/// `signsimp(expr, evaluate=evaluate)`.
pub fn signsimp(expr: &Expr, evaluate: bool) -> Expr {
    let plain = |e: &Expr| !(e.is_a(Tag::Expr) || e.is_a(Tag::Relational)) || e.is_Atom();
    if plain(expr) {
        return expr.clone();
    }
    // get rid of an pre-existing unevaluation regarding sign
    let e = sub_post(&sub_pre(&renegate(expr)));
    if plain(&e) {
        return e;
    }
    if e.is_Add() {
        let rv = e.func(
            e.args()
                .iter()
                .map(|a| signsimp(a, crate::ctx::evaluate()))
                .collect(),
        );
        if !evaluate && rv.is_cls(C::Add) && rv.could_extract_minus_sign() {
            return crate::mul::mul_with(vec![s::negative_one(), ops::neg(&rv)], false);
        }
        return rv;
    }
    if evaluate { renegate(&e) } else { e }
}

/// `clear_coefficients(expr, rhs)`: `expr` without its Rational additive
/// and multiplicative coefficients, and `rhs` after the same operations.
pub fn clear_coefficients(expr: &Expr, rhs: &Expr) -> (Expr, Expr) {
    let mut was: Option<Expr> = None;
    let free = !expr.free_symbols().is_empty();
    if expr.is_Rational() {
        return (s::zero(), ops::sub(rhs, expr));
    }
    let (mut expr, mut rhs) = (expr.clone(), rhs.clone());
    while expr.truthy() && was.as_ref() != Some(&expr) {
        was = Some(expr.clone());
        let (m, e) = if free {
            expr.as_content_primitive(false, true)
        } else {
            crate::exprtools::factor_terms(&expr, false, false, false, true).as_coeff_Mul(true)
        };
        rhs = ops::div(&rhs, &m);
        let (c, e) = e.as_coeff_Add(true);
        rhs = ops::sub(&rhs, &c);
        expr = e;
    }
    expr = signsimp(&expr, false);
    if expr.could_extract_minus_sign() {
        expr = ops::neg(&expr);
        rhs = ops::neg(&rhs);
    }
    (expr, rhs)
}

/// `Mul._from_args(args)`.
fn raw_mul(args: Vec<Expr>) -> Expr {
    crate::construct::assoc_from_args(C::Mul, args, None)
}
