//! The trigonometric rules of `sympy.integrals.manualintegrate`:
//! `trig_rule`, `trig_product_rule`, `hyperbolic_rule`, the rules for
//! products of powers and `trig_substitution_rule`.

use crate::basic::{Pattern, SubsArgs, subs};
use crate::error::not_ported;
use crate::expr::{Expr, WildProperty};
use crate::functions::misc::sqrt as sqrt_with;
use crate::functions::{call, cos, sin};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::and;
use crate::matching::ReplaceQuery;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::{dummy, wild_with};

use super::deps;
use super::rule::{Field, Rule, RuleClass as R, RuleRef};
use super::rules::{integral_steps, match_truthy, rewrite_step};
use super::substitutions::{manual_diff, manual_subs};
use super::{memo, with_state};

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

fn f1(c: C, x: &Expr) -> Expr {
    call(c, vec![x.clone()])
}

fn tan(x: &Expr) -> Expr {
    f1(C::Tan, x)
}

fn cot(x: &Expr) -> Expr {
    f1(C::Cot, x)
}

fn sec(x: &Expr) -> Expr {
    f1(C::Sec, x)
}

fn csc(x: &Expr) -> Expr {
    f1(C::Csc, x)
}

/// `trig_rule(integral)`.
pub(super) fn trig_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let atomic = |class| Some(Rule::new(class, integrand, symbol, vec![]));
    if *integrand == sin(symbol) {
        return atomic(R::SinRule);
    }
    if *integrand == cos(symbol) {
        return atomic(R::CosRule);
    }
    if *integrand == sec(symbol).powi(2) {
        return atomic(R::Sec2Rule);
    }
    if *integrand == csc(symbol).powi(2) {
        return atomic(R::Csc2Rule);
    }

    let arg = integrand.args().first()?;
    let rewritten = match integrand.cls() {
        C::Tan => sin(arg) / cos(arg),
        C::Cot => cos(arg) / sin(arg),
        C::Sec => (sec(arg).powi(2) + tan(arg) * sec(arg)) / (sec(arg) + tan(arg)),
        C::Csc => (csc(arg).powi(2) + cot(arg) * csc(arg)) / (csc(arg) + cot(arg)),
        _ => return None,
    };
    Some(rewrite_step(integrand, symbol, &rewritten))
}

/// `trig_product_rule(integral)`.
pub(super) fn trig_product_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    if *integrand == sec(symbol) * tan(symbol) {
        return Some(Rule::new(R::SecTanRule, integrand, symbol, vec![]));
    }
    if *integrand == csc(symbol) * cot(symbol) {
        return Some(Rule::new(R::CscCotRule, integrand, symbol, vec![]));
    }
    None
}

/// `hyperbolic_rule(integral)`.
pub(super) fn hyperbolic_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    if !integrand.is_a(Tag::HyperbolicFunction) || integrand.arg(0) != symbol {
        return None;
    }
    let atomic = |class| Some(Rule::new(class, integrand, symbol, vec![]));
    match integrand.cls() {
        C::Sinh => return atomic(R::SinhRule),
        C::Cosh => return atomic(R::CoshRule),
        _ => {}
    }
    let u = &dummy(Some("u"), &[]);
    let reciprocal = || Rule::new(R::ReciprocalRule, s::one() / u, u, vec![u.into()]);
    let step = |rewritten: Expr, u_func: Expr, substep: RuleRef| {
        let fields = vec![u.into(), u_func.into(), substep.into()];
        let step = Rule::new(R::URule, &rewritten, symbol, fields);
        let fields = vec![rewritten.into(), step.into()];
        Some(Rule::new(R::RewriteRule, integrand, symbol, fields))
    };
    let (sinh, cosh) = (f1(C::Sinh, symbol), f1(C::Cosh, symbol));
    match integrand.cls() {
        C::Tanh => step(&sinh / &cosh, cosh, reciprocal()),
        C::Coth => step(&cosh / &sinh, sinh, reciprocal()),
        cls => {
            let rewritten = integrand.rewrite("tanh");
            let half = f1(C::Tanh, &(symbol / &int(2)));
            match cls {
                C::Sech => {
                    let f = int(2) / (u.powi(2) + s::one());
                    let fields = vec![int(2).into(), s::one().into(), s::one().into()];
                    step(rewritten, half, Rule::new(R::ArctanRule, f, u, fields))
                }
                C::Csch => step(rewritten, half, reciprocal()),
                _ => None,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// products of powers

/// The values of the wilds `a`, `b`, `m`, `n` in `f(a*x)**m * g(b*x)**n`.
fn match_powers(integrand: &Expr, symbol: &Expr, f: C, g: C) -> Option<[Expr; 4]> {
    let exclude = || vec![Pattern::Expr(symbol.clone())];
    let wild = |name| wild_with(name, exclude(), vec![], &[]);
    let integer = |name| {
        let is_integer = WildProperty::new("isinstance(n, Integer)", |e| e.is_a(Tag::Integer));
        wild_with(name, exclude(), vec![is_integer], &[])
    };
    let (a, b, m, n) = (wild("a"), wild("b"), integer("m"), integer("n"));
    let pattern = f1(f, &(&a * symbol)).pow(&m) * f1(g, &(&b * symbol)).pow(&n);
    let found = match_truthy(integrand, &pattern)?;
    Some([a, b, m, n].map(|w| found.get(&w).cloned().unwrap_or_else(s::zero)))
}

/// `trig_rewriter(rewrite)`.
fn trig_rewriter(integrand: &Expr, symbol: &Expr, rewritten: Expr) -> Option<RuleRef> {
    (rewritten != *integrand).then(|| rewrite_step(integrand, symbol, &rewritten))
}

fn even(e: &Expr) -> bool {
    e.is_even() == Some(true)
}

fn odd(e: &Expr) -> bool {
    e.is_odd() == Some(true)
}

/// `e >= n`, for an Integer.
fn at_least(e: &Expr, n: i64) -> bool {
    ops::ge(e, &int(n)).truthy()
}

/// `(e - 1) / 2`.
fn half_less(e: &Expr) -> Expr {
    (e - &s::one()) / int(2)
}

/// `trig_sincos_rule(integral)`.
pub(super) fn trig_sincos_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    if !(integrand.has_cls(C::Sin) || integrand.has_cls(C::Cos)) {
        return None;
    }
    let [a, b, m, n] = &match_powers(integrand, symbol, C::Sin, C::Cos)?;
    let one = s::one();
    let two = int(2);
    let nonnegative = |e: &Expr| e.is_nonnegative() == Some(true);
    let rewritten = if even(m) && even(n) && nonnegative(m) && nonnegative(n) {
        // sincos_botheven
        ((&one - &cos(&(&two * a * symbol))) / &two).pow(&(m / &two))
            * ((&one + &cos(&(&two * b * symbol))) / &two).pow(&(n / &two))
    } else if odd(m) && at_least(m, 3) {
        // sincos_sinodd
        (one - cos(&(a * symbol)).powi(2)).pow(&half_less(m))
            * sin(&(a * symbol))
            * cos(&(b * symbol)).pow(n)
    } else if odd(n) && at_least(n, 3) {
        // sincos_cosodd
        (one - sin(&(b * symbol)).powi(2)).pow(&half_less(n))
            * cos(&(b * symbol))
            * sin(&(a * symbol)).pow(m)
    } else {
        return None;
    };
    trig_rewriter(integrand, symbol, rewritten)
}

/// `expr.subs({old: new, ...})`.
fn subs_dict(e: &Expr, pairs: Vec<(Expr, Expr)>) -> Expr {
    subs(e, SubsArgs::Unordered(pairs), false)
}

/// `trig_tansec_rule(integral)`.
pub(super) fn trig_tansec_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let one = s::one();
    let integrand = &subs_dict(integrand, vec![(&one / &cos(symbol), sec(symbol))]);
    if !(integrand.has_cls(C::Tan) || integrand.has_cls(C::Sec)) {
        return None;
    }
    let [a, b, m, n] = &match_powers(integrand, symbol, C::Tan, C::Sec)?;
    let rewritten = if odd(m) {
        // tansec_tanodd
        (sec(&(a * symbol)).powi(2) - one).pow(&half_less(m))
            * tan(&(a * symbol))
            * sec(&(b * symbol)).pow(n)
    } else if even(n) && at_least(n, 4) {
        // tansec_seceven
        (&one + &tan(&(b * symbol)).powi(2)).pow(&(n / &int(2) - &one))
            * sec(&(b * symbol)).powi(2)
            * tan(&(a * symbol)).pow(m)
    } else if *m == int(2) && *n == s::zero() {
        // tan_tansquared
        sec(&(a * symbol)).powi(2) - one
    } else {
        return None;
    };
    trig_rewriter(integrand, symbol, rewritten)
}

/// `trig_cotcsc_rule(integral)`.
pub(super) fn trig_cotcsc_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let one = s::one();
    let pairs = vec![
        (&one / &sin(symbol), csc(symbol)),
        (&one / &tan(symbol), cot(symbol)),
        (cos(symbol) / tan(symbol), cot(symbol)),
    ];
    let integrand = &subs_dict(integrand, pairs);
    if !(integrand.has_cls(C::Cot) || integrand.has_cls(C::Csc)) {
        return None;
    }
    let [a, b, m, n] = &match_powers(integrand, symbol, C::Cot, C::Csc)?;
    let rewritten = if odd(m) {
        // cotcsc_cotodd
        (csc(&(a * symbol)).powi(2) - one).pow(&half_less(m))
            * cot(&(a * symbol))
            * csc(&(b * symbol)).pow(n)
    } else if even(n) && at_least(n, 4) {
        // cotcsc_csceven
        (&one + &cot(&(b * symbol)).powi(2)).pow(&(n / &int(2) - &one))
            * csc(&(b * symbol)).powi(2)
            * cot(&(a * symbol)).pow(m)
    } else {
        return None;
    };
    trig_rewriter(integrand, symbol, rewritten)
}

/// `trig_sindouble_rule(integral)`.
pub(super) fn trig_sindouble_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let sin2 = sin(&(int(2) * symbol));
    let a = wild_with("a", vec![Pattern::Expr(sin2.clone())], vec![], &[]);
    match_truthy(integrand, &(&sin2 * &a))?;
    let sin_double = int(2) * sin(symbol) * cos(symbol) / sin2;
    Some(integral_steps(&(integrand * &sin_double), symbol))
}

/// `trig_powers_products_rule(integral)`.
pub(super) fn trig_powers_products_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    trig_sincos_rule(integrand, symbol)
        .or_else(|| trig_tansec_rule(integrand, symbol))
        .or_else(|| trig_cotcsc_rule(integrand, symbol))
        .or_else(|| trig_sindouble_rule(integrand, symbol))
}

// ---------------------------------------------------------------------------
// substitution

/// `trig_substitution_rule(integral)`.
pub(super) fn trig_substitution_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let exclude = || vec![Pattern::Expr(s::zero()), Pattern::Expr(symbol.clone())];
    let a = wild_with("a", exclude(), vec![], &[]);
    let b = wild_with("b", exclude(), vec![], &[]);
    let theta = dummy(Some("theta"), &[]);
    let target_pattern = &a + &(&b * &symbol.powi(2));

    let mut found: Option<RuleRef> = None;
    // The matches are a set, and the first that leads to an integral wins:
    // it has to be the only one.
    for expr in integrand.find(&ReplaceQuery::Expr(target_pattern.clone())) {
        let m = expr.match_(&target_pattern).expect("found by it");
        let get = |w: &Expr| m.get(w).cloned().unwrap_or_else(s::zero);
        let used = with_state(|s| s.parts_u_cache.clone());
        let step = try_trig_substitution(integrand, symbol, &theta, &get(&a), &get(&b));
        if found.is_some() {
            with_state(|s| s.parts_u_cache = used);
            memo::disturbed();
            if step.is_some() {
                not_ported("trig_substitution_rule: the match depends on the hash seed");
            }
        } else {
            found = step;
        }
    }
    found
}

/// The body of the loop in `trig_substitution_rule`.
fn try_trig_substitution(
    integrand: &Expr,
    symbol: &Expr,
    theta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Option<RuleRef> {
    let zero = s::zero();
    let positive =
        |e: &Expr| e.is_number() && ops::gt(e, &zero).truthy() || e.is_positive() == Some(true);
    let negative =
        |e: &Expr| e.is_number() && ops::lt(e, &zero).truthy() || e.is_negative() == Some(true);
    let (a_positive, b_positive) = (positive(a), positive(b));
    let (a_negative, b_negative) = (negative(a), negative(b));
    let between = |constant: &Expr| {
        let restriction = and(vec![ops::gt(symbol, &-constant), ops::lt(symbol, constant)]);
        Field::Expr(restriction)
    };
    let (x_func, restriction) = if a_positive && b_positive {
        // a**2 + b*x**2. Assume sec(theta) > 0, -pi/2 < theta < pi/2
        // Do not restrict the domain: tan(theta) takes on any real
        // value on the interval -pi/2 < theta < pi/2 so x takes on
        // any value
        (sqrt(a) / sqrt(b) * tan(theta), Field::Bool(true))
    } else if a_positive && b_negative {
        // a**2 - b*x**2. Assume cos(theta) > 0, -pi/2 < theta < pi/2
        let constant = sqrt(a) / sqrt(&-b);
        (&constant * &sin(theta), between(&constant))
    } else if a_negative && b_positive {
        // b*x**2 - a**2. Assume sin(theta) > 0, 0 < theta < pi
        let constant = sqrt(&-a) / sqrt(b);
        (&constant * &sec(theta), between(&constant))
    } else {
        return None;
    };
    if !x_func.truthy() {
        return None;
    }
    // Manually simplify sqrt(trig(theta)**2) to trig(theta)
    // Valid due to assumed domain restriction
    let one = s::one();
    let mut substitutions: PyDict<Expr, Expr> = PyDict::new();
    for f in [C::Sin, C::Cos, C::Tan, C::Sec, C::Csc, C::Cot] {
        let f = f1(f, theta);
        substitutions.insert(sqrt(&f.powi(2)), f.clone());
        substitutions.insert(sqrt(&f.powi(-2)), &one / &f);
    }
    let pairs: Vec<(Expr, Expr)> = substitutions.into_iter().collect();

    let replaced = deps::trigsimp(&integrand.subs(symbol, &x_func));
    let replaced = manual_subs(&replaced, &pairs);
    if replaced.has(symbol) {
        return None;
    }
    let mut replaced = deps::trigsimp(&(replaced * manual_diff(&x_func, theta)));
    let secant = &one / &cos(theta);
    if !replaced
        .find(&ReplaceQuery::Expr(secant.clone()))
        .is_empty()
    {
        replaced = replaced.xreplace(&[(secant, sec(theta))].into_iter().collect());
    }
    let substep = integral_steps(&replaced, theta);
    if substep.contains_dont_know() {
        return None;
    }
    let fields = vec![
        theta.into(),
        x_func.into(),
        replaced.into(),
        substep.into(),
        restriction,
    ];
    Some(Rule::new(
        R::TrigSubstitutionRule,
        integrand,
        symbol,
        fields,
    ))
}
