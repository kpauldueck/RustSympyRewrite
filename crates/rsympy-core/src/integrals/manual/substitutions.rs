//! `find_substitutions` of `sympy.integrals.manualintegrate`, with
//! `manual_diff` and `manual_subs`.

use crate::basic::{Pattern, SubsArgs, has_free, subs};
use crate::error::not_ported;
use crate::expr::{Expr, WildProperty};
use crate::functions::{call, exp};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceQuery, replace_where};
use crate::numbers::{number_gt, s};
use crate::py::PyDict;
use crate::symbol::wild_with;

use super::deps;

/// `inverse_trig_functions`.
pub(super) const INVERSE_TRIG: [C; 6] = [C::Atan, C::Asin, C::Acos, C::Acot, C::Acsc, C::Asec];

/// `isinstance(e, inverse_trig_functions)`.
pub(super) fn is_inverse_trig(e: &Expr) -> bool {
    INVERSE_TRIG.contains(&e.cls())
}

/// `isinstance(e, exp)`.
pub(super) fn is_exp(e: &Expr) -> bool {
    crate::functions::exponential::is_exp(e)
}

/// The orthogonal polynomials and which argument of each is the variable.
const ORTHOGONAL: [(&str, usize); 8] = [
    ("jacobi", 3),
    ("gegenbauer", 2),
    ("chebyshevt", 1),
    ("chebyshevu", 1),
    ("legendre", 1),
    ("hermite", 1),
    ("laguerre", 1),
    ("assoc_laguerre", 2),
];

/// `isinstance(e, OrthogonalPolynomial)`: the index of the argument that is
/// the variable.
pub(super) fn orthogonal_var_index(e: &Expr) -> Option<usize> {
    if e.is_a(Tag::AppliedUndef) || !e.is_a(Tag::Function) {
        return None;
    }
    let name = e.class_name();
    ORTHOGONAL.iter().find(|(n, _)| *n == name).map(|(_, i)| *i)
}

/// `manual_diff(f, symbol)`: derivative of f in form expected by
/// `find_substitutions`.
///
/// SymPy's derivatives for some trig functions (like cot) are not in a form
/// that works well with finding substitutions; this replaces the
/// derivatives for those particular forms with something that works better.
pub fn manual_diff(f: &Expr, symbol: &Expr) -> Expr {
    if let Some(arg) = f.args().first() {
        let f1 = |c: C| call(c, vec![arg.clone()]);
        let d = || arg.diff(symbol);
        match f.cls() {
            C::Tan => return d() * f1(C::Sec).powi(2),
            C::Cot => return -d() * f1(C::Csc).powi(2),
            C::Sec => return d() * f1(C::Sec) * f1(C::Tan),
            C::Csc => return -d() * f1(C::Csc) * f1(C::Cot),
            C::Add => {
                return f
                    .args()
                    .iter()
                    .fold(s::zero(), |acc, arg| acc + manual_diff(arg, symbol));
            }
            C::Mul => {
                if let [c, g] = f.args()
                    && c.is_a(Tag::Number)
                {
                    return c * &manual_diff(g, symbol);
                }
            }
            _ => {}
        }
    }
    f.diff(symbol)
}

/// `manual_subs(expr, *args)`: `expr.subs(*args)` with additional logic for
/// substitution of invertible functions. (`pairs` are the `(old, new)` of
/// the two arguments, of the dict or of the sequence, in its order.)
pub fn manual_subs(expr: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
    let mut expr = expr.clone();
    let mut sequence = pairs.to_vec();
    for (old, new) in pairs {
        if old.is_cls(C::Log) {
            // If log(x) = y, then exp(a*log(x)) = exp(a*y)
            // that is, x**a = exp(a*y). Replace nontrivial powers of x
            // before subs turns them into `exp(y)**a`, but
            // do not replace x itself yet, to avoid `log(exp(y))`.
            let x0 = old.arg(0);
            expr = replace_where(&expr, &|x| x.is_Pow() && x.arg(0) == x0, &|x| {
                exp(&(x.arg(1) * new))
            });
            sequence.push((x0.clone(), exp(new)));
        }
    }
    subs(&expr, SubsArgs::Sequence(sequence), false)
}

/// `manual_subs(expr, old, new)`.
pub(super) fn manual_subs1(expr: &Expr, old: &Expr, new: &Expr) -> Expr {
    manual_subs(expr, &[(old.clone(), new.clone())])
}

/// `max(degree(t, x) for t in f.as_numer_denom())`.
fn max_degree(f: &Expr, x: &Expr) -> Expr {
    let (n, d) = f.as_numer_denom();
    let (n, d) = (deps::degree(&n, x), deps::degree(&d, x));
    if number_gt(&d, &n) { d } else { n }
}

/// `test_subterm(u, u_diff)`: the constant and the new integrand.
fn test_subterm(
    integrand: &Expr,
    symbol: &Expr,
    u_var: &Expr,
    u: &Expr,
    u_diff: &Expr,
) -> Option<(Expr, Expr)> {
    if *u_diff == s::zero() {
        return None;
    }
    let substituted = deps::cancel(&manual_subs1(&(integrand / u_diff), u, u_var));
    if has_free(&substituted, &[Pattern::Expr(symbol.clone())]) {
        return None;
    }
    // avoid increasing the degree of a rational function
    let rational = |e: &Expr, x: &Expr| e.is_rational_function(std::slice::from_ref(x));
    if rational(integrand, symbol) == Some(true) && rational(&substituted, u_var) == Some(true) {
        let deg_before = max_degree(integrand, symbol);
        let deg_after = max_degree(&substituted, u_var);
        if number_gt(&deg_after, &deg_before) {
            return None;
        }
    }
    Some(substituted.as_independent(&[Pattern::Expr(u_var.clone())], Some(false)))
}

/// `exp_subterms(term)`: the terms that come from a set (see
/// `find_substitutions` for what depends on its order), and the last one.
fn exp_subterms(term: &Expr, symbol: &Expr) -> (Vec<Expr>, Option<Expr>) {
    let mut linear_coeffs = Vec::new();
    let mut terms = Vec::new();
    let integer = WildProperty::new("is_Integer", Expr::is_Integer);
    let n = wild_with("n", vec![], vec![integer], &[]);
    for exp_ in term.find(&ReplaceQuery::Type(Pattern::Class(C::Exp))) {
        let arg = crate::functions::exponential::exp_arg(&exp_).clone();
        if !arg.free_symbols().contains(symbol) {
            continue;
        }
        match arg.match_(&(&n * symbol)) {
            Some(m) if !m.is_empty() => {
                linear_coeffs.push(m.get(&n).expect("the only wild").clone());
            }
            _ => terms.push(exp_),
        }
    }
    let last = (!linear_coeffs.is_empty()).then(|| exp(&(deps::gcd_list(&linear_coeffs) * symbol)));
    (terms, last)
}

/// `possible_subterms(term)`.
fn possible_subterms(term: &Expr, symbol: &Expr) -> Vec<Expr> {
    if term.is_a(Tag::TrigonometricFunction)
        || term.is_a(Tag::HyperbolicFunction)
        || is_inverse_trig(term)
        || is_exp(term)
        || matches!(term.cls(), C::Log | C::Heaviside)
    {
        return vec![term.arg(0).clone()];
    }
    if let Some(i) = orthogonal_var_index(term) {
        return vec![term.arg(i).clone()];
    }
    match term.cls() {
        C::Mul | C::Add => {
            let mut r = Vec::new();
            for u in term.args() {
                r.push(u.clone());
                r.extend(possible_subterms(u, symbol));
            }
            r
        }
        C::Pow => {
            let mut r: Vec<Expr> = term
                .args()
                .iter()
                .filter(|a| a.has(symbol))
                .cloned()
                .collect();
            let (base, e) = (term.arg(0), term.arg(1));
            if e.is_Integer() {
                let bound = e.p().abs();
                let factors =
                    crate::ctx::with_nt(|nt| rsympy_ntheory::primefactors(nt, &e.p(), None));
                r.extend(
                    factors
                        .into_iter()
                        .filter(|d| rsympy_num::Int::ONE < *d && *d < bound)
                        .map(|d| base.pow(&Expr::integer(d))),
                );
                if base.is_Add() {
                    r.extend(
                        possible_subterms(base, symbol)
                            .into_iter()
                            .filter(Expr::is_Pow),
                    );
                }
            }
            r
        }
        _ => vec![],
    }
}

/// `find_substitutions(integrand, symbol, u_var)`: the `(u, constant,
/// new integrand)` of the substitutions `u = g(x)` that work.
///
/// Method based on that on SIN, described in "Symbolic Integration: The
/// Stormy Decade".
pub fn find_substitutions(
    integrand: &Expr,
    symbol: &Expr,
    u_var: &Expr,
) -> Vec<(Expr, Expr, Expr)> {
    let mut results: Vec<(Expr, Expr, Expr)> = Vec::new();
    // dict.fromkeys(possible_subterms(integrand) + exp_subterms(integrand))
    let mut us: PyDict<Expr, ()> = possible_subterms(integrand, symbol)
        .into_iter()
        .map(|u| (u, ()))
        .collect();
    let (exps, last) = exp_subterms(integrand, symbol);
    let ordered = us.len();
    for u in exps {
        us.insert(u, ());
    }
    let unordered = ordered..us.len();
    if let Some(u) = last {
        us.insert(u, ());
    }
    let mut from_set = 0;
    for (i, u) in us.keys().enumerate() {
        if u == symbol {
            continue;
        }
        let u_diff = manual_diff(u, symbol);
        let Some((constant, new_integrand)) = test_subterm(integrand, symbol, u_var, u, &u_diff)
        else {
            continue;
        };
        if new_integrand == integrand.subs(symbol, u_var) {
            continue;
        }
        let substitution = (u.clone(), constant, new_integrand);
        if !results.contains(&substitution) {
            results.push(substitution);
            from_set += usize::from(unordered.contains(&i));
        }
    }
    if from_set > 1 {
        not_ported("find_substitutions: exp terms whose order depends on the hash seed");
    }
    results
}
