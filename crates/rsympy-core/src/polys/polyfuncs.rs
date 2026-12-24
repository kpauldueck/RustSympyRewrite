//! `sympy.polys.polyfuncs`: symmetric reduction, Horner form, interpolation
//! and Viete's formulas.

use super::domains::poly_as_expr;
use super::options::{Keywords, Options};
use super::poly::Poly;
use super::polytools::{poly_from_expr, sring};
use super::specialpolys::{interpolating_poly, symmetric_poly};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::via;
use crate::functions::Hints;
use crate::matrices::reductions::{ISZERO, SIMPLIFY};
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::symbol::{dummy, symbol};

/// What `symmetrize` gives: the symmetric part and the remainder of each
/// expression, and the elementary symmetric polynomials with their names.
pub type Symmetrized = (Vec<(Expr, Expr)>, Vec<(Expr, Expr)>);

/// `symmetrize(exprs, *opt.gens, formal=formal, symbols=symbols)`; the
/// default symbols are `s1`, `s2`, ...
pub fn symmetrize(
    exprs: &[Expr],
    opt: &Options,
    formal: bool,
    symbols: Option<&[Expr]>,
) -> Symmetrized {
    let (_, polys, opt) = sring(exprs, opt);
    let gens = &opt.gens;
    let symbols: Vec<Expr> = match symbols {
        Some(v) if v.len() < gens.len() => not_ported("symmetrize with too few symbols"),
        Some(v) => v[..gens.len()].to_vec(),
        None => (1..=gens.len()).map(|i| symbol(&format!("s{i}"))).collect(),
    };
    let mut result = vec![];
    let mut mapping = vec![];
    for f in &polys {
        let (p, r, m) = f.symmetrize();
        result.push((
            poly_as_expr(&p, Some(&symbols)),
            poly_as_expr(&r, Some(gens)),
        ));
        mapping = m;
    }
    let polys: Vec<(Expr, Expr)> = symbols
        .into_iter()
        .zip(mapping.iter().map(|g| poly_as_expr(g, None)))
        .collect();
    if !formal {
        for (sym, _) in &mut result {
            *sym = via::subs_list(sym, &polys);
        }
    }
    (result, polys)
}

/// `horner(f, *gens, **args)`.
pub fn horner(f: &Expr, gens: &[Obj], args: &Keywords) -> Expr {
    let f = match poly_from_expr(f, &Options::build(gens, args)) {
        Ok((f, _)) => f,
        Err(e) => return e.0[0].clone(),
    };
    let r#gen = f.generator().clone();
    if f.is_univariate() {
        return (f.all_coeffs().iter()).fold(s::zero(), |form, c| form * &r#gen + c);
    }
    let main = Poly::from_basic(&f.expr(), &Options::with_gens(std::slice::from_ref(&r#gen)));
    let gens = gens.get(1..).unwrap_or(&[]);
    (main.all_coeffs().iter()).fold(s::zero(), |form, c| form * &r#gen + horner(c, gens, args))
}

/// `interpolate((X, Y), x)`: the polynomial through the points, or the
/// value given for `x` itself.
pub fn interpolate(xs: &[Expr], ys: &[Expr], x: &Expr) -> Expr {
    if let Some(i) = xs.iter().position(|a| a == x) {
        return ys[i].clone();
    }
    let free = x.free_symbols();
    let occurs = |e: &Expr| e.free_symbols().iter().any(|a| free.contains(a));
    if free.is_empty() || xs.iter().chain(ys).any(occurs) {
        let d = dummy(None, &[]);
        let p = interpolating_poly(xs.len(), &d, xs, ys);
        return p.expand(true, &Hints::default()).subs(&d, x);
    }
    interpolating_poly(xs.len(), x, xs, ys).expand(true, &Hints::default())
}

/// `rational_interpolate(data, degnum, X)` of the points `(xs, ys)`.
pub fn rational_interpolate(xs: &[Expr], ys: &[Expr], degnum: usize, x: &Expr) -> Expr {
    let Some(k) = xs.len().checked_sub(degnum + 1) else {
        raise(
            ErrorKind::OptionError,
            "Too few values for the required degree.",
        );
    };
    let (rows, cols) = (degnum + k + 1, degnum + k + 2);
    let mut c = vec![vec![s::one(); cols]; rows];
    for j in 0..degnum.max(k) {
        for (row, a) in c.iter_mut().zip(xs) {
            row[j + 1] = &row[j] * a;
        }
    }
    for j in 0..=k {
        for (row, b) in c.iter_mut().zip(ys) {
            row[degnum + k + 1 - j] = -&row[k - j] * b;
        }
    }
    let c = Mat::new(MatClass::Dense, rows, cols, c.concat());
    let r = c.nullspace(ISZERO, SIMPLIFY).swap_remove(0);
    let part = |from: usize, n: usize| {
        let term = |i: usize| r.get(i + from, 0) * ops::pow(x, &Expr::integer(i as i64));
        (0..n).map(term).fold(s::zero(), |a, b| a + b)
    };
    ops::div(&part(0, degnum + 1), &part(degnum + 1, k + 1))
}

/// `viete(f, roots)`: the elementary symmetric polynomials of the roots,
/// each with its value. The default roots are `r1`, `r2`, ...
pub fn viete(f: &Poly, roots: Option<&[Expr]>) -> Vec<(Expr, Expr)> {
    if !f.is_univariate() {
        raise(
            ErrorKind::MultivariatePolynomialError,
            "multivariate polynomials are not allowed",
        );
    }
    let n = match f.degree(0) {
        Some(n) if n >= 1 => n as usize,
        _ => raise(
            ErrorKind::ValueError,
            "Cannot derive Viete's formulas for a constant polynomial",
        ),
    };
    let roots: Vec<Expr> = match roots {
        Some(v) => v.iter().take(n).cloned().collect(),
        None => (1..=n).map(|i| symbol(&format!("r{i}"))).collect(),
    };
    if n != roots.len() {
        raise(
            ErrorKind::ValueError,
            format!("required {n} roots, got {}", roots.len()),
        );
    }
    let (lc, coeffs) = (f.lc(), f.all_coeffs());
    let mut sign = s::negative_one();
    let mut result = vec![];
    for (i, c) in coeffs[1..].iter().enumerate() {
        result.push((symmetric_poly(i + 1, &roots), &sign * ops::div(c, &lc)));
        sign = -sign;
    }
    result
}
