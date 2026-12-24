//! `_hyperexpand`.

use crate::expr::Expr;
use crate::functions::complexes::{polarify, unpolarify};
use crate::numbers::s;
use crate::ops;

use super::deps::{has_class, powdenest_polar, replace_class, simp_rational, simplify};
use super::formula::{Formula, FormulaCollection};
use super::functions::HyperFunction;
use super::matrix::Mat;
use super::operators::{Operator, apply_operators, derivative_operator, reduce_order, z0};
use super::plan::devise_plan;
use super::recognize::{
    build_hypergeometric_formula, hyperexpand_special, try_lerchphi, try_polynomial,
    try_shifted_sum,
};
use super::z_derivative;

/// The keyword arguments of `_hyperexpand` that `_meijergexpand` gives: the
/// result, in terms of `z0`, is multiplied by `premult = a*z0**prem`, then
/// `ops0` is applied.
pub(super) struct After<'a> {
    pub ops0: &'a [Operator],
    pub z0: Expr,
    pub premult: Expr,
    pub prem: Expr,
}

/// `_hyperexpand(func, z, rewrite=rewrite)`.
pub(super) fn expand_hyper(func: &HyperFunction, z: &Expr, rewrite: Option<&str>) -> Expr {
    let after = After {
        ops0: &[],
        z0: z0(),
        premult: s::one(),
        prem: s::zero(),
    };
    expand_hyper_with(func, z, &after, rewrite)
}

/// `carryout_plan(f, ops)`.
fn carryout_plan(
    f: &Formula,
    ops: &[Operator],
    z: &Expr,
    after: &After<'_>,
    rewrite: Option<&str>,
) -> Expr {
    let z0 = &after.z0;
    let at_z0 = |m: &Mat| m.applyfunc(|e| e.subs(&f.z, z0));
    let m = at_z0(&f.m);
    let c = apply_operators(&at_z0(&f.c), ops, &derivative_operator(&m, z0));
    let shifted = m.plus(&Mat::eye(m.rows).scale(&after.prem));
    let mut c = apply_operators(&c, after.ops0, &derivative_operator(&shifted, z0));

    if after.premult == s::one() {
        c = c.applyfunc(|e| simp_rational(e, z0));
    }
    let r = c.dot(&at_z0(&f.b)) * &after.premult;
    let res = r.subs(z0, z);
    match rewrite {
        Some(rule) if !rule.is_empty() => res.rewrite(rule),
        _ => res,
    }
}

/// `e.replace(hyper, hyperexpand_special)`.
fn replace_special(e: &Expr) -> Expr {
    replace_class(e, "hyper", &|args| {
        Some(hyperexpand_special(
            args[0].args(),
            args[1].args(),
            &args[2],
        ))
    })
}

/// `_hyperexpand(func, z, ops0, z0, premult, prem, rewrite)`.
pub(super) fn expand_hyper_with(
    func: &HyperFunction,
    z: &Expr,
    after: &After<'_>,
    rewrite: Option<&str>,
) -> Expr {
    if z.is_zero() == Some(true) {
        return s::one();
    }

    let z = &polarify(z, false, false).0;
    let rewrite = match rewrite {
        Some("default") => Some("nonrepsmall"),
        r => r,
    };
    let z0 = &after.z0;
    // The operators for an expression in z0, then `premult`, then `ops0`.
    let applied = |p: &Expr, ops: &[Operator]| {
        if *p == s::zero() {
            return s::zero();
        }
        let p = apply_operators(p, ops, &z_derivative(z0));
        apply_operators(&(p * &after.premult), after.ops0, &z_derivative(z0))
    };

    // First reduce order as much as possible.
    let (mut func, mut ops) = reduce_order(func);

    // Now try polynomial cases
    if let Some(res) = try_polynomial(&func, z0) {
        let p = applied(&res, &ops);
        return unpolarify(&simplify(&p).subs(z0, z), false);
    }

    // Try to recognise a shifted sum.
    let mut p = s::zero();
    if let Some((newfunc, nops, start)) = try_shifted_sum(&func, z0) {
        func = newfunc;
        ops.extend(nops);
        p = start;
    }

    // apply the plan for poly
    let p = simplify(&applied(&p, &ops)).subs(z0, z);

    // Try special expansions early.
    let special = unpolarify(z, false);
    if (special == s::one() || special == s::negative_one()) && func.sizes() == (2, 1) {
        let f = build_hypergeometric_formula(&func);
        let r = replace_special(&carryout_plan(&f, &ops, z, after, rewrite));
        if !has_class(&r, "hyper") {
            return ops::add(&r, &p);
        }
    }

    // Try to find a formula in our collection, then a lerch phi formula;
    // else answer in terms of simpler hypergeometric functions.
    let formula = FormulaCollection::new()
        .lookup_origin(&func)
        .or_else(|| try_lerchphi(&func))
        .unwrap_or_else(|| build_hypergeometric_formula(&func));

    // We need to find the operators that convert formula into func.
    ops.extend(devise_plan(&func, &formula.func, z0));

    // Now carry out the plan.
    let r = carryout_plan(&formula, &ops, z, after, rewrite) + p;

    replace_special(&powdenest_polar(&r))
}
