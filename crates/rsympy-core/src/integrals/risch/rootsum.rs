//! `sympy.polys.rootoftools.RootSum` as far as it gives an expression, and
//! the real roots that need no `CRootOf`.
//!
//! (The class itself is not ported: a sum over the roots of an irreducible
//! factor of degree 2 or more that is not a rational function says so.)

use rsympy_poly::El;

use crate::basic::{Pattern, SubsArgs, subs};
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::numbers::s;
use crate::ops;
use crate::polys::domains;
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::polyroots::{preprocess_roots, roots_linear, roots_quadratic};
use crate::polys::polytools::{factor, sring};
use crate::polys::polyutils::Rep;
use crate::polys::rationaltools::together;
use crate::symbol::symbol;

/// `RootSum(poly, Lambda(var, expr))`.
pub fn root_sum(poly: &Poly, var: &Expr, expr: &Expr) -> Expr {
    root_sum_with(poly, var, expr, false)
}

/// `RootSum(poly, Lambda(var, expr), quadratic=quadratic)`.
pub fn root_sum_with(poly: &Poly, var: &Expr, expr: &Expr, quadratic: bool) -> Expr {
    // _transform
    let pure = Poly {
        pure: true,
        ..poly.clone()
    };
    let (coeff, poly) = preprocess_roots(&pure);
    if !poly.is_univariate() {
        raise(
            ErrorKind::MultivariatePolynomialError,
            "only univariate polynomials are allowed",
        );
    }
    let mut expr = expr.clone();
    if !coeff.is_cls(crate::generated::ClassId::One) {
        expr = expr.subs(var, &ops::mul(&coeff, var));
    }
    let deg = Expr::integer(super::extension::degree(&poly));
    if !expr.has(var) {
        return ops::mul(&deg, &expr);
    }

    let deps = [Pattern::Expr(var.clone())];
    let (mut add_const, mut mul_const) = (s::zero(), s::one());
    if expr.is_Add() {
        (add_const, expr) = expr.as_independent(&deps, None);
    }
    if expr.is_Mul() {
        (mul_const, expr) = expr.as_independent(&deps, None);
    }

    let rational = expr.is_rational_function(std::slice::from_ref(var)) == Some(true);
    // _pure_factors(poly)
    let func = |root: &Expr| {
        let rule = [(var.clone(), root.clone())].into_iter().collect();
        expr.xreplace(&rule)
    };
    let mut terms = vec![];
    for (f, k) in poly.factor_list().1 {
        let term = if f.degree(0) == Some(1) {
            func(&roots_linear(&f)[0])
        } else if quadratic && f.degree(0) == Some(2) {
            (roots_quadratic(&f).iter()).fold(s::zero(), |sum, r| ops::add(&sum, &func(r)))
        } else if rational {
            rational_case(&f, var, &expr)
        } else {
            not_ported("class RootSum")
        };
        terms.push(ops::mul(&Expr::integer(k), &term));
    }
    ops::add(
        &ops::mul(&mul_const, &crate::add::add(terms)),
        &ops::mul(&deg, &add_const),
    )
}

/// `RootSum._rational_case(poly, func)`.
fn rational_case(poly: &Poly, var: &Expr, expr: &Expr) -> Expr {
    let n = super::extension::degree(poly);
    let roots: Vec<Expr> = (0..n).map(|i| symbol(&format!("r{i}"))).collect();

    let f = (roots.iter()).fold(s::zero(), |sum, r| ops::add(&sum, &expr.subs(var, r)));
    let (p, q) = together(&f, false, true).as_numer_denom();

    let opt = Options {
        domain: Some(domains::poly_ring(&rsympy_poly::Dom::QQ, &roots)),
        expand: Some(false),
        ..Options::default()
    }
    .done();
    // the polynomial, if it has generators, and its coefficients
    let split = |p: &Expr| {
        let p = p.expand(true, &Hints::default());
        match catch_any(&[ErrorKind::GeneratorsNeeded], || {
            Poly::from_basic(&p, &opt)
        }) {
            Ok(p) => {
                let (monoms, coeffs): (Vec<_>, Vec<Expr>) = p.terms(None).into_iter().unzip();
                (Some((monoms, p.gens)), coeffs)
            }
            Err(_) => (None, vec![p]),
        }
    };
    let (p, p_coeff) = split(&p);
    let (q, q_coeff) = split(&q);

    let all = [p_coeff.clone(), q_coeff].concat();
    let (coeffs, symbols) = symmetrize(&all);
    let values: Vec<(Expr, Expr)> = symbols.into_iter().zip(viete(poly)).collect();
    let coeffs: Vec<Expr> = coeffs
        .iter()
        .map(|c| subs(c, SubsArgs::Sequence(values.clone()), false))
        .collect();

    let (p_coeff, q_coeff) = coeffs.split_at(p_coeff.len());
    let join = |p: Option<(Vec<Vec<i64>>, Vec<Expr>)>, coeffs: &[Expr]| match p {
        Some((monoms, gens)) => {
            let rep: Rep = monoms.into_iter().zip(coeffs.iter().cloned()).collect();
            Poly::from_rep(&rep, &Options::with_gens(&gens)).as_expr()
        }
        None => coeffs[0].clone(),
    };
    factor(&ops::div(&join(p, p_coeff), &join(q, q_coeff)))
}

/// The symmetric parts of `symmetrize(F, formal=True)`, and the symbols for
/// the elementary symmetric polynomials.
fn symmetrize(f: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let (ring, polys, _) = sring(f, &Options::default());
    let symbols: Vec<Expr> = (1..=ring.ngens())
        .map(|i| symbol(&format!("s{i}")))
        .collect();
    let parts = polys
        .iter()
        .map(|p| domains::poly_as_expr(&p.symmetrize().0, Some(&symbols)))
        .collect();
    (parts, symbols)
}

/// The values of `viete(f, roots)`: the elementary symmetric polynomials of
/// the roots.
fn viete(f: &Poly) -> Vec<Expr> {
    let coeffs = f.all_coeffs();
    let mut sign = s::negative_one();
    coeffs[1..]
        .iter()
        .map(|c| {
            let v = ops::mul(&sign, &ops::div(c, &coeffs[0]));
            sign = ops::neg(&sign);
            v
        })
        .collect()
}

/// `coeff, factors` for the roots of `f`: `CRootOf._preprocess_roots` and
/// the factors.
fn factors(f: &Poly) -> (Expr, Vec<(Poly, i64)>) {
    if !f.is_univariate() {
        raise(
            ErrorKind::PolynomialError,
            "only univariate polynomials are allowed",
        );
    }
    let dom = f.dom();
    if dom.is_alg() || dom.is_gaussian() {
        not_ported("real_roots over an algebraic field");
    }
    let f = if dom.is_exact() {
        f.clone()
    } else {
        f.to_exact()
    };
    let (coeff, f) = preprocess_roots(&f);
    if !f.dom().is_zz() {
        raise(
            ErrorKind::NotImplementedError,
            format!("sorted roots not supported over {}", domains::name(f.dom())),
        );
    }
    (coeff, f.factor_list().1)
}

/// How many real roots a square-free `f` over ZZ has (Sturm's theorem).
fn count_real_roots(f: &Poly) -> usize {
    let mut chain = vec![f.to_field(), f.to_field().diff(&[])];
    loop {
        let [.., a, b] = &chain[..] else { return 0 };
        if b.rep.is_zero() {
            chain.pop();
            break;
        }
        let r = a.rem(b, true).neg();
        chain.push(r);
    }
    let sign = |p: &Poly, minus: bool| {
        let negative = match p.rep.lc() {
            El::Rat(c) => c.is_negative(),
            El::Int(c) => c.is_negative(),
            _ => not_ported("a Sturm chain over this domain"),
        };
        negative != (minus && super::extension::degree(p) % 2 == 1)
    };
    let changes = |minus: bool| {
        let signs: Vec<bool> = chain.iter().map(|p| sign(p, minus)).collect();
        signs.windows(2).filter(|w| w[0] != w[1]).count()
    };
    changes(true) - changes(false)
}

/// Whether all of `real_roots(f)` are Integers.
pub(super) fn integer_real_roots(f: &Poly) -> bool {
    let (coeff, factors) = factors(f);
    factors.iter().all(|(f, _)| {
        if f.degree(0) == Some(1) {
            return ops::mul(&coeff, &roots_linear(f)[0]).is_Integer();
        }
        // (coeff is a number: it makes no irrational root an Integer unless
        // it is irrational itself)
        if !coeff.is_Rational() {
            not_ported("real_roots with symbolic coefficients");
        }
        count_real_roots(f) == 0
    })
}

/// `real_roots(f)`, `None` if one of them is a `CRootOf`.
pub(super) fn simple_real_roots(f: &Poly) -> Option<Vec<Expr>> {
    let (coeff, factors) = factors(f);
    let mut roots = vec![];
    for (f, k) in factors {
        let of_f = match f.degree(0) {
            Some(1) => roots_linear(&f),
            _ if count_real_roots(&f) == 0 => continue,
            Some(2) => roots_quadratic(&f),
            _ => return None,
        };
        for r in of_f {
            roots.extend((0..k).map(|_| r.clone()));
        }
    }
    let mut known = true;
    crate::compare::py_sort_by(&mut roots, |a: &Expr, b: &Expr| {
        let d = ops::sub(a, b);
        let less = d.is_negative();
        known &= less.is_some();
        less == Some(true)
    });
    if !known {
        not_ported("the order of real_roots");
    }
    Some(roots.iter().map(|r| ops::mul(&coeff, r)).collect())
}
