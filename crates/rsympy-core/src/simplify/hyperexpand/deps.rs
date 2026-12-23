//! What `hyperexpand` calls in packages that other modules port: each is one
//! function or method here with SymPy's name, so connecting the real one
//! changes one place.
//!
//! A class is looked up in the class table by its SymPy name.

use crate::basic::{Pattern, SubsArgs, subs};
use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions;
use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::parsing::pyobj::Obj;
use crate::polys::options::Options;
use crate::polys::partfrac::Apart;
use crate::polys::poly::{Poly, coefficients};
use crate::polys::polytools::poly;
use crate::testing::class_by_name;

use super::functions::GFunction;

/// `name(*args)` for a special function.
fn call(name: &str, args: Vec<Expr>) -> Expr {
    match class_by_name(name) {
        Some(c) => functions::call(c, args),
        None => not_ported(format!("class {name}")),
    }
}

/// `hyper(ap, bq, z)`.
pub(super) fn hyper(ap: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    call(
        "hyper",
        vec![tuple(ap.to_vec()), tuple(bq.to_vec()), z.clone()],
    )
}

/// `meijerg(an, ap, bm, bq, z)`.
pub(super) fn meijerg(g: &GFunction, z: &Expr) -> Expr {
    let pair = |a: &[Expr], b: &[Expr]| tuple(vec![tuple(a.to_vec()), tuple(b.to_vec())]);
    call(
        "meijerg",
        vec![pair(&g.an, &g.ap), pair(&g.bm, &g.bq), z.clone()],
    )
}

/// `lerchphi(z, s, a)`.
pub(super) fn lerchphi(z: &Expr, s: &Expr, a: &Expr) -> Expr {
    call("lerchphi", vec![z.clone(), s.clone(), a.clone()])
}

/// `e.has(name)` for a class.
pub(super) fn has_class(e: &Expr, name: &str) -> bool {
    class_by_name(name).is_some_and(|c| e.has_cls(c))
}

/// `e.count(name)` for a class.
pub(super) fn count_class(e: &Expr, name: &str) -> usize {
    class_by_name(name).map_or(0, |c| e.count(&ReplaceQuery::Type(Pattern::Class(c))))
}

/// `e.replace(name, f)` for a class; `f` gets the args.
pub(super) fn replace_class(e: &Expr, name: &str, f: &dyn Fn(&[Expr]) -> Option<Expr>) -> Expr {
    match class_by_name(name) {
        Some(c) => e.replace(
            &ReplaceQuery::Type(Pattern::Class(c)),
            &ReplaceValue::Args(f),
        ),
        None => e.clone(),
    }
}

/// `c` or `c*x` for a rational `c` and a symbol `x`.
fn is_linear_term(t: &Expr) -> bool {
    let (c, r) = t.as_coeff_mul();
    c.is_Rational() && matches!(&r[..], [] | [_]) && r.iter().all(Expr::is_Symbol)
}

/// A linear combination of symbols, or a number.
fn is_linear(e: &Expr) -> bool {
    e.add_args().iter().all(is_linear_term)
}

/// `c*x` or `c*x**n` for a rational `c`, a symbol `x` and a linear `n`:
/// what `simplify` gives back as it is.
fn is_monomial(e: &Expr) -> bool {
    let (c, r) = e.as_coeff_mul();
    let power = |f: &Expr| f.is_Pow() && f.arg(0).is_Symbol() && is_linear(f.arg(1));
    c.is_Rational() && matches!(&r[..], [f] if f.is_Symbol() || power(f))
}

/// `simplify(e)`, for what it does not change.
pub fn simplify(e: &Expr) -> Expr {
    if e.args().is_empty() || is_monomial(e) {
        return e.clone();
    }
    not_ported("simplify")
}

/// Stands for `simplify(e)` where only a number in the answer matters: a
/// linear combination of symbols comes back as it is, since `simplify`
/// changes its form at most.
pub(super) fn simplify_to_number(e: &Expr) -> Expr {
    if is_linear(e) {
        return e.clone();
    }
    simplify(e)
}

/// `apart(e, x)`.
pub(super) fn apart(e: &Expr, x: &Expr) -> Expr {
    Apart {
        x: Some(Obj::Expr(x.clone())),
        full: false,
        options: vec![],
    }
    .apart(e)
}

/// `residue(e, x, x0)`.
pub(super) fn residue(_e: &Expr, _x: &Expr, _x0: &Expr) -> Expr {
    not_ported("residue (sympy.series)")
}

/// `powdenest(eq, polar=True)`.
pub(super) fn powdenest_polar(eq: &Expr) -> Expr {
    let (eq, rep) = polarify(eq, true, false);
    unpolarify_subs(
        &crate::powsimp::powdenest(&unpolarify(&eq, true)),
        rep.unwrap_or_default(),
    )
}

/// `make_simp(z)(expr)`: simplifies a rational function in `z`.
pub(super) fn simp_rational(expr: &Expr, z: &Expr) -> Expr {
    if expr.is_Rational() {
        // c*1/1, or 1*0/1
        return expr.clone();
    }
    let (numer, denom) = expr.as_numer_denom();
    let numer = numer.expand(true, &functions::Hints::default());
    // denom = denom.expand()  # is this needed?
    let opt = Options::with_gens(std::slice::from_ref(z));
    let (c, numer, denom) = poly(&numer, &opt).cancel(&poly(&denom, &opt));
    c * numer.as_expr() / denom.as_expr()
}

/// `e.subs(dict)`.
pub(super) fn subs_dict(e: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
    subs(e, SubsArgs::Unordered(pairs.to_vec()), false)
}

/// `Poly(e, x)`.
pub(super) fn poly_of(e: &Expr, x: &Expr) -> Poly {
    Poly::with_gens(e, std::slice::from_ref(x))
}

/// `Poly(coeffs, x)`.
pub(super) fn poly_from_list(coeffs: &[Expr], x: &Expr) -> Poly {
    let opt = Options::with_gens(std::slice::from_ref(x));
    let (dom, coeffs) = coefficients(coeffs.iter(), &opt);
    Poly::from_list(coeffs, &dom, &opt)
}

/// `f + e` and `f - e` for a `Poly` in one generator and an expression
/// without it.
pub(super) fn poly_plus(f: &Poly, e: &Expr) -> Poly {
    f.add(&poly_of(e, f.generator()))
}
