//! `integral_steps` of `sympy.integrals.manualintegrate` and its rules. A
//! rule takes the integrand and the symbol and gives a [`Rule`], or `None`
//! when it does not apply. (The trigonometric ones are in `trig`.)

use crate::add::add_with;
use crate::basic::{Pattern, SubsArgs, has_free, subs};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, WildProperty};
use crate::functions::misc::sqrt as sqrt_with;
use crate::functions::{call, call_with, cos, log};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::and;
use crate::matching::{Repl, ReplaceQuery};
use crate::mul::{mul, mul_with};
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;
use crate::py::PyDict;
use crate::relational::{equality, unequality};
use crate::symbol::{dummy, dummy_with_index, wild_with};

use super::deps;
use super::rule::{Field, Rule, RuleClass as R, RuleRef};
use super::substitutions::{
    find_substitutions, is_exp, is_inverse_trig, manual_subs1, orthogonal_var_index,
};
use super::trig::{
    hyperbolic_rule, trig_cotcsc_rule, trig_powers_products_rule, trig_product_rule, trig_rule,
    trig_sincos_rule, trig_sindouble_rule, trig_substitution_rule, trig_tansec_rule,
};
use super::{memo, with_state};

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

/// `Wild(name, exclude=exclude)`.
fn wild(name: &str, exclude: &[&Expr]) -> Expr {
    let exclude = exclude.iter().map(|e| Pattern::Expr((*e).clone()));
    wild_with(name, exclude.collect(), vec![], &[])
}

/// `match = expr.match(pattern)` followed by `if match:`, which an empty
/// dict fails like `None`.
pub(super) fn match_truthy(expr: &Expr, pattern: &Expr) -> Option<Repl> {
    expr.match_(pattern).filter(|m| !m.is_empty())
}

/// Whether `x` occurs in a function, an exponent or anything else than
/// sums, products and the bases of powers. A pattern made of these with
/// wilds free of `x` cannot match then, and matching finds that out slowly.
fn beyond_powers(e: &Expr, x: &Expr) -> bool {
    if e.is_Add() || e.is_Mul() {
        e.args().iter().any(|a| beyond_powers(a, x))
    } else if e.is_Pow() {
        e.arg(1).has(x) || beyond_powers(e.arg(0), x)
    } else {
        e != x && e.has(x)
    }
}

/// `match[w]`.
fn at(m: &Repl, w: &Expr) -> Expr {
    m.get(w)
        .cloned()
        .unwrap_or_else(|| raise(ErrorKind::KeyError, w.to_string()))
}

/// `cond is S.true`.
fn is_true(e: &Expr) -> bool {
    e.is_cls(C::BooleanTrue)
}

/// `cond is S.false`.
fn is_false(e: &Expr) -> bool {
    e.is_cls(C::BooleanFalse)
}

fn has_symbol(e: &Expr, symbol: &Expr) -> bool {
    e.free_symbols().contains(symbol)
}

/// `ConstantTimesRule(integrand, symbol, constant, other, substep)`.
fn constant_times(
    integrand: impl Into<Field>,
    symbol: &Expr,
    constant: impl Into<Field>,
    other: &Expr,
    substep: RuleRef,
) -> RuleRef {
    let fields = vec![constant.into(), other.into(), substep.into()];
    Rule::new(R::ConstantTimesRule, integrand, symbol, fields)
}

/// `URule(integrand, symbol, u_var, u_func, substep)`.
fn u_rule(integrand: &Expr, symbol: &Expr, u: &Expr, u_func: &Expr, substep: RuleRef) -> RuleRef {
    let fields = vec![u.into(), u_func.into(), substep.into()];
    Rule::new(R::URule, integrand, symbol, fields)
}

fn rewrite_rule(integrand: &Expr, symbol: &Expr, rewritten: &Expr, substep: RuleRef) -> RuleRef {
    let fields = vec![rewritten.into(), substep.into()];
    Rule::new(R::RewriteRule, integrand, symbol, fields)
}

/// `RewriteRule(integrand, symbol, rewritten, integral_steps(rewritten, symbol))`.
pub(super) fn rewrite_step(integrand: &Expr, symbol: &Expr, rewritten: &Expr) -> RuleRef {
    rewrite_rule(
        integrand,
        symbol,
        rewritten,
        integral_steps(rewritten, symbol),
    )
}

fn piecewise_rule(integrand: &Expr, symbol: &Expr, cases: Vec<(RuleRef, Field)>) -> RuleRef {
    Rule::new(
        R::PiecewiseRule,
        integrand,
        symbol,
        vec![Field::Cases(cases)],
    )
}

/// `ConstantRule(integrand, symbol)`.
fn constant_rule(integrand: impl Into<Field>, symbol: &Expr) -> RuleRef {
    Rule::new(R::ConstantRule, integrand, symbol, vec![])
}

fn dont_know(integrand: &Expr, symbol: &Expr) -> RuleRef {
    Rule::new(R::DontKnowRule, integrand, symbol, vec![])
}

// ---------------------------------------------------------------------------
// strategies

/// The strategy `rewriter` makes, once its condition holds.
fn rewriter(
    integrand: &Expr,
    symbol: &Expr,
    rewrite: impl FnOnce(&Expr, &Expr) -> Expr,
) -> Option<RuleRef> {
    let rewritten = rewrite(integrand, symbol);
    if rewritten == *integrand {
        return None;
    }
    let substep = integral_steps(&rewritten, symbol);
    (substep.class != R::DontKnowRule).then(|| rewrite_rule(integrand, symbol, &rewritten, substep))
}

type Strategy<'a> = &'a dyn Fn(&Expr, &Expr) -> Option<RuleRef>;

/// `alternatives(*rules)(integral)`: an AlternativeRule out of multiple
/// possible results.
fn alternatives(integrand: &Expr, symbol: &Expr, rules: &[Strategy<'_>]) -> Option<RuleRef> {
    let mut alts: Vec<RuleRef> = Vec::new();
    for rule in rules {
        if let Some(result) = rule(integrand, symbol)
            && result.class != R::DontKnowRule
            && !alts.contains(&result)
        {
            alts.push(result);
        }
    }
    if alts.len() <= 1 {
        return alts.pop();
    }
    let doable: Vec<RuleRef> = alts
        .iter()
        .filter(|r| !r.contains_dont_know())
        .cloned()
        .collect();
    let alts = if doable.is_empty() { alts } else { doable };
    Some(Rule::new(
        R::AlternativeRule,
        integrand,
        symbol,
        vec![Field::Rules(alts)],
    ))
}

// ---------------------------------------------------------------------------
// powers, exponentials and special functions

/// `power_rule(integral)`.
fn power_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let (base, expt) = integrand.as_base_exp();

    if !has_symbol(&expt, symbol) && base.is_a(Tag::Symbol) {
        if deps::simplifies_to_zero(&(&expt + &s::one())) {
            return Some(Rule::new(
                R::ReciprocalRule,
                integrand,
                symbol,
                vec![base.into()],
            ));
        }
        let fields = vec![base.into(), expt.into()];
        return Some(Rule::new(R::PowerRule, integrand, symbol, fields));
    }
    if !has_symbol(&base, symbol) && expt.is_a(Tag::Symbol) {
        let fields = vec![Field::from(&base), expt.into()];
        let rule = Rule::new(R::ExpRule, integrand, symbol, fields);
        let log_base = log(&base);
        return Some(match log_base.is_zero() {
            Some(false) => rule,
            Some(true) => constant_rule(Field::Int(1), symbol),
            None => piecewise_rule(
                integrand,
                symbol,
                vec![
                    (rule, unequality(&log_base, &s::zero()).into()),
                    (constant_rule(Field::Int(1), symbol), Field::Bool(true)),
                ],
            ),
        });
    }
    None
}

/// `exp_rule(integral)`.
fn exp_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let arg = integrand.arg(0);
    arg.is_a(Tag::Symbol).then(|| {
        let fields = vec![s::exp1().into(), arg.into()];
        Rule::new(R::ExpRule, integrand, symbol, fields)
    })
}

/// `orthogonal_poly_rule(integral)`.
fn orthogonal_poly_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let var_index = orthogonal_var_index(integrand)?;
    let class = match integrand.class_name() {
        "jacobi" => R::JacobiRule,
        "gegenbauer" => R::GegenbauerRule,
        "chebyshevt" => R::ChebyshevTRule,
        "chebyshevu" => R::ChebyshevURule,
        "legendre" => R::LegendreRule,
        "hermite" => R::HermiteRule,
        "laguerre" => R::LaguerreRule,
        _ => R::AssocLaguerreRule,
    };
    let (parameters, rest) = integrand.args().split_at(var_index);
    if rest[0] != *symbol || parameters.iter().any(|v| v.has(symbol)) {
        return None;
    }
    let fields = parameters.iter().map(Field::from).collect();
    Some(Rule::new(class, integrand, symbol, fields))
}

/// An entry of `_special_function_patterns`: the class the integrand must
/// have, the pattern, whether `a != d` is asked, and the rule.
type SpecialPattern = (C, Expr, bool, R);

/// `_symbol`, `_wilds` and `_special_function_patterns`.
struct SpecialPatterns {
    symbol: Expr,
    wilds: [Expr; 5],
    patterns: Vec<SpecialPattern>,
}

fn special_patterns() -> SpecialPatterns {
    // (made when SymPy is imported: before any other Dummy)
    let x = &dummy_with_index("x", 0, &[]);
    let nonzero = |name| WildProperty::new(name, |x| x.is_zero() != Some(true));
    let make =
        |name: &str, properties| wild_with(name, vec![Pattern::Expr(x.clone())], properties, &[]);
    let a = make("a", vec![nonzero("not a.is_zero")]);
    let b = make("b", vec![]);
    let c = make("c", vec![]);
    let d = make("d", vec![nonzero("not d.is_zero")]);
    let no_natural = WildProperty::new("not (e.is_nonnegative and e.is_integer)", |x| {
        !(x.is_nonnegative() == Some(true) && x.is_integer() == Some(true))
    });
    let e = make("e", vec![no_natural]);
    let linear = &a * x + &b;
    let quadratic = &a * &x.powi(2) + &b * x + &c;
    let one = &s::one();
    let f = |c: C, arg: &Expr| call_with(c, vec![arg.clone()], Some(false));
    let radicand = &a - &(&d * &f(C::Sin, x).powi(2));
    let mut patterns = vec![
        (C::Mul, f(C::Exp, &linear) / x, false, R::EiRule),
        (C::Mul, f(C::Cos, &linear) / x, false, R::CiRule),
        (C::Mul, f(C::Cosh, &linear) / x, false, R::ChiRule),
        (C::Mul, f(C::Sin, &linear) / x, false, R::SiRule),
        (C::Mul, f(C::Sinh, &linear) / x, false, R::ShiRule),
        (C::Pow, one / &f(C::Log, &linear), false, R::LiRule),
        (C::Exp, f(C::Exp, &quadratic), false, R::ErfRule),
        (C::Sin, f(C::Sin, &quadratic), false, R::FresnelSRule),
        (C::Cos, f(C::Cos, &quadratic), false, R::FresnelCRule),
        (
            C::Mul,
            x.pow(&e) * f(C::Exp, &(&a * x)),
            false,
            R::UpperGammaRule,
        ),
    ];
    // (without the class polylog there is no integrand this could match)
    if let Some(polylog) = crate::testing::class_by_name("polylog") {
        let p = call_with(polylog, vec![b.clone(), &a * x], Some(false));
        patterns.push((C::Mul, p / x, false, R::PolylogRule));
    }
    patterns.push((C::Pow, one / &sqrt(&radicand), true, R::EllipticFRule));
    patterns.push((C::Pow, sqrt(&radicand), true, R::EllipticERule));
    SpecialPatterns {
        symbol: x.clone(),
        wilds: [a, b, c, d, e],
        patterns,
    }
}

/// `special_function_rule(integral)`.
fn special_function_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    thread_local! {
        static PATTERNS: SpecialPatterns = special_patterns();
    }
    PATTERNS.with(|p| {
        let e = integrand.subs(symbol, &p.symbol);
        for (cls, pattern, unequal, rule) in &p.patterns {
            if !(e.is_cls(*cls) || *cls == C::Exp && is_exp(&e)) {
                continue;
            }
            let Some(m) = match_truthy(&e, pattern) else {
                continue;
            };
            let wild_vals: Vec<Expr> = p.wilds.iter().filter_map(|w| m.get(w).cloned()).collect();
            if *unequal && wild_vals[0] == wild_vals[1] {
                continue;
            }
            let fields = wild_vals.into_iter().map(Field::Expr).collect();
            return Some(Rule::new(*rule, integrand, symbol, fields));
        }
        None
    })
}

/// `_add_degenerate_step(generic_cond, generic_step, degenerate_step)`.
fn add_degenerate_step(
    generic_cond: &Expr,
    generic_step: RuleRef,
    degenerate_step: Option<RuleRef>,
) -> RuleRef {
    let Some(degenerate_step) = degenerate_step else {
        return generic_step;
    };
    let mut subfunctions: Vec<(RuleRef, Field)> = if generic_step.class == R::PiecewiseRule {
        generic_step
            .cases()
            .iter()
            .map(|(substep, cond)| {
                let cond = deps::simplify(&and(vec![cond.expr(), generic_cond.clone()]));
                (substep.clone(), cond.into())
            })
            .collect()
    } else {
        vec![(generic_step.clone(), generic_cond.into())]
    };
    if degenerate_step.class == R::PiecewiseRule {
        subfunctions.extend(degenerate_step.cases().iter().cloned());
    } else {
        subfunctions.push((degenerate_step, s::true_().into()));
    }
    Rule::new(
        R::PiecewiseRule,
        generic_step.integrand.clone(),
        generic_step.variable.clone(),
        vec![Field::Cases(subfunctions)],
    )
}

/// `_get_base_exp(expr)` in `nested_pow_rule`; `None` for its `NoMatch`.
fn nested_base_exp(expr: &Expr, x: &Expr, generic_cond: &mut Expr) -> Option<(Expr, Expr)> {
    if !has_free(expr, &[Pattern::Expr(x.clone())]) {
        return Some((s::one(), s::zero()));
    }
    if expr.is_Mul() {
        let (_, terms) = expr.as_coeff_mul();
        if terms.is_empty() {
            return Some((s::one(), s::zero()));
        }
        let mut bases: PyDict<Expr, ()> = PyDict::new();
        let mut exps = Vec::new();
        for term in &terms {
            let (b, e) = nested_base_exp(term, x, generic_cond)?;
            bases.insert(b, ());
            exps.push(e);
        }
        bases.remove(&s::one());
        if bases.len() != 1 {
            return None;
        }
        let (base, ()) = bases.popitem().expect("one base");
        return Some((base, crate::add::add(exps)));
    }
    if expr.is_Pow() {
        let (b, e) = (expr.arg(0), expr.arg(1));
        if has_free(e, &[Pattern::Expr(x.clone())]) {
            return None;
        }
        let (base, sub_exp) = nested_base_exp(b, x, generic_cond)?;
        return Some((base, &sub_exp * e));
    }
    let (a, b) = (wild("a", &[x]), wild("b", &[x, &s::zero()]));
    let m = match_truthy(expr, &(&a + &(&b * x)))?;
    let (a, b) = (at(&m, &a), at(&m, &b));
    let base = x + &(&a / &b);
    *generic_cond = unequality(&b, &s::zero());
    Some((base, s::one()))
}

/// `nested_pow_rule(integral)`: nested `(c*(a+b*x)**d)**e`.
fn nested_pow_rule(integrand: &Expr, x: &Expr) -> Option<RuleRef> {
    let mut generic_cond = s::true_();
    let (base, exp) = nested_base_exp(integrand, x, &mut generic_cond)?;
    // equivalent with subs(b, 0) but no need to find b
    let degenerate_step =
        (!is_true(&generic_cond)).then(|| constant_rule(integrand.subs(x, &s::zero()), x));
    let fields = vec![base.into(), exp.into()];
    let generic_step = Rule::new(R::NestedPowRule, integrand, x, fields);
    Some(add_degenerate_step(
        &generic_cond,
        generic_step,
        degenerate_step,
    ))
}

/// `make_inverse_trig(RuleClass, a, sign_a, c, sign_c, h)` in
/// `inverse_trig_rule`: `a > 0`, `c > 0`.
fn make_inverse_trig(
    (integrand, symbol): (&Expr, &Expr),
    class: R,
    (a, sign_a): (&Expr, i64),
    (c, sign_c): (&Expr, i64),
    h: &Expr,
) -> RuleRef {
    let one = &s::one();
    let u_var = dummy(Some("u"), &[]);
    let (sign_a, sign_c) = (&int(sign_a), &int(sign_c));
    let rewritten = one / &sqrt(&(sign_a * a + sign_c * c * (symbol - h).powi(2)));
    let mut quadratic_base = sqrt(&(c / a)) * (symbol - h);
    let constant = one / &sqrt(c);
    let mut u_func = None;
    if quadratic_base != *symbol {
        u_func = Some(quadratic_base);
        quadratic_base = u_var.clone();
    }
    let standard_form = one / &sqrt(&(sign_a + &(sign_c * &quadratic_base.powi(2))));
    let mut substep = Rule::new(class, &standard_form, quadratic_base, vec![]);
    if constant != *one {
        let e = &constant * &standard_form;
        substep = constant_times(e, symbol, constant, &standard_form, substep);
    }
    if let Some(u_func) = u_func {
        substep = u_rule(&rewritten, symbol, &u_var, &u_func, substep);
    }
    if *h != s::zero() {
        let fields = vec![rewritten.into(), substep.into()];
        substep = Rule::new(R::CompleteSquareRule, integrand, symbol, fields);
    }
    substep
}

/// `inverse_trig_rule(integral, degenerate)`: `degenerate` is false on a
/// recursive call where the coefficient of the quadratic term is assumed
/// non-zero.
pub(super) fn inverse_trig_rule(
    integrand: &Expr,
    symbol: &Expr,
    degenerate: bool,
) -> Option<RuleRef> {
    let zero = &s::zero();
    let (base, exp) = integrand.as_base_exp();
    let (a, b) = (wild("a", &[symbol]), wild("b", &[symbol]));
    let c = wild("c", &[symbol, zero]);
    let m = match_truthy(&base, &(&a + &(&b * symbol) + &c * &symbol.powi(2)))?;
    let [a, b, c] = &[a, b, c].map(|w| m.get(&w).cloned().unwrap_or_else(s::zero));

    let generic_cond = unequality(c, zero);
    let degenerate_step = if !degenerate || is_true(&generic_cond) {
        None
    } else if b.is_zero() == Some(true) {
        Some(constant_rule(a.pow(&exp), symbol))
    } else {
        sqrt_linear_rule(&(a + &(b * symbol)).pow(&exp), symbol)
    };

    let fields = || vec![a.into(), b.into(), c.into()];
    if deps::simplifies_to_zero(&(&int(2) * &exp + s::one())) {
        // rewrite base to k + c*(symbol-h)**2
        let h = &(-b / (&int(2) * c));
        let k = &(a - &(b.powi(2) / (&int(4) * c)));
        let non_square_cond = unequality(k, zero);
        let mut square_step = None;
        if !is_true(&non_square_cond) {
            let base = symbol - h;
            let e = s::one() / sqrt(&(c * &base.powi(2)));
            let fields = vec![base.into(), s::negative_one().into()];
            square_step = Some(Rule::new(R::NestedPowRule, e, symbol, fields));
        }
        if is_false(&non_square_cond) {
            return square_step;
        }
        let generic_step = Rule::new(R::ReciprocalSqrtQuadraticRule, integrand, symbol, fields());
        let mut step = add_degenerate_step(&non_square_cond, generic_step.clone(), square_step);
        if k.is_real() == Some(true) && c.is_real() == Some(true) {
            // list of ((rule, base_exp, a, sign_a, b, sign_b), condition)
            let mut rules: Vec<(RuleRef, Field)> = Vec::new();
            // don't apply ArccoshRule to x**2-1
            let k_positive = || ops::gt(k, zero);
            let candidates = [
                // 1-x**2
                (
                    R::ArcsinRule,
                    -c,
                    -1,
                    and(vec![k_positive(), ops::lt(c, zero)]),
                ),
                // 1+x**2
                (
                    R::ArcsinhRule,
                    c.clone(),
                    1,
                    and(vec![k_positive(), ops::gt(c, zero)]),
                ),
            ];
            for (class, c, sign_c, cond) in candidates {
                let make =
                    || make_inverse_trig((integrand, symbol), class, (k, 1), (&c, sign_c), h);
                if is_true(&cond) {
                    return Some(make());
                }
                if !is_false(&cond) {
                    rules.push((make(), cond.into()));
                }
            }
            step = if rules.is_empty() {
                generic_step
            } else {
                if k.is_positive() != Some(true) {
                    // conditions are not thorough, need fall back rule
                    rules.push((generic_step, s::true_().into()));
                }
                piecewise_rule(integrand, symbol, rules)
            };
        }
        return Some(add_degenerate_step(&generic_cond, step, degenerate_step));
    }
    if exp == s::half() {
        let step = Rule::new(R::SqrtQuadraticRule, integrand, symbol, fields());
        return Some(add_degenerate_step(&generic_cond, step, degenerate_step));
    }
    None
}

// ---------------------------------------------------------------------------
// sums, products and integration by parts

/// `add_rule(integral)`.
fn add_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let results = crate::compare::as_ordered_terms(integrand, None)
        .iter()
        .map(|g| integral_steps(g, symbol))
        .collect();
    let fields = vec![Field::Rules(results)];
    Some(Rule::new(R::AddRule, integrand, symbol, fields))
}

/// `mul_rule(integral)`.
fn mul_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    // Constant times function case
    let (coeff, f) = integrand.as_independent(&[Pattern::Expr(symbol.clone())], None);
    if coeff == s::one() {
        return None;
    }
    let next_step = integral_steps(&f, symbol);
    Some(constant_times(integrand, symbol, coeff, &f, next_step))
}

/// What `_parts_rule` finds: `(u, dv, v, du, v_step)`.
#[derive(Clone)]
pub struct Parts {
    pub u: Expr,
    pub dv: Expr,
    pub v: Expr,
    pub du: Expr,
    pub v_step: RuleRef,
}

/// The `liate_rules` of `_parts_rule`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Liate {
    Log,
    InverseTrig,
    Algebraic,
    SinCos,
    Exp,
}

const LIATE: [Liate; 5] = [
    Liate::Log,
    Liate::InverseTrig,
    Liate::Algebraic,
    Liate::SinCos,
    Liate::Exp,
];

impl Liate {
    /// The rule: `u` and `dv`.
    fn pull_out(self, integrand: &Expr, symbol: &Expr) -> Option<(Expr, Expr)> {
        let is_function = |e: &Expr| match self {
            Liate::Log => e.is_cls(C::Log),
            Liate::InverseTrig => is_inverse_trig(e),
            Liate::SinCos => matches!(e.cls(), C::Sin | C::Cos),
            Liate::Exp => is_exp(e),
            Liate::Algebraic => unreachable!("no function"),
        };
        if self == Liate::Algebraic {
            // pull_out_algebraic
            let integrand = deps::together(&deps::cancel(integrand));
            if !integrand.is_Mul() {
                return None;
            }
            let algebraic: Vec<Expr> = integrand
                .args()
                .iter()
                .filter(|arg| deps::is_algebraic_expr(arg, symbol) == Some(true))
                .cloned()
                .collect();
            if algebraic.is_empty() {
                return None;
            }
            let u = mul(algebraic);
            let dv = deps::cancel(&(&integrand / &u));
            return Some((u, dv));
        }
        // pull_out_u(*functions)
        let args: Vec<Expr> = integrand
            .args()
            .iter()
            .filter(|a| is_function(a))
            .cloned()
            .collect();
        if args.is_empty() {
            return None;
        }
        let u = mul(args);
        let dv = integrand / &u;
        Some((u, dv))
    }
}

/// `_parts_rule(integrand, symbol)`: the LIATE rule (log, inverse trig,
/// algebraic, trigonometric, exponential).
pub fn parts_rule_step(integrand: &Expr, symbol: &Expr) -> Option<Parts> {
    let one = s::one();
    let mut integrand = integrand.clone();
    let dummy = dummy(Some("temporary"), &[]);
    // we can integrate log(x) and atan(x) by setting dv = 1
    if integrand.is_cls(C::Log) || is_inverse_trig(&integrand) {
        integrand = &dummy * &integrand;
    }
    let symbols = std::slice::from_ref(symbol);

    for (index, rule) in LIATE.into_iter().enumerate() {
        let Some((u, dv)) = rule.pull_out(&integrand, symbol) else {
            continue;
        };
        // Don't pick u to be a constant if possible
        if !has_symbol(&u, symbol) && !u.has(&dummy) {
            return None;
        }
        let u = u.subs(&dummy, &one);
        let dv = dv.subs(&dummy, &one);

        // Don't pick a non-polynomial algebraic to be differentiated
        if rule == Liate::Algebraic && u.is_polynomial(symbols) != Some(true) {
            return None;
        }
        // Don't trade one logarithm for another
        if u.is_cls(C::Log) {
            let rec_dv = &one / &dv;
            if rec_dv.is_polynomial(symbols) == Some(true) && deps::degree(&rec_dv, symbol) == one {
                return None;
            }
        }

        // Can integrate a polynomial times OrthogonalPolynomial
        if rule == Liate::Algebraic
            && (dv.is_Derivative()
                || dv.has_a(Tag::TrigonometricFunction)
                || orthogonal_var_index(&dv).is_some())
        {
            let v_step = integral_steps(&dv, symbol);
            if v_step.contains_dont_know() {
                return None;
            }
            let du = u.diff(symbol);
            let v = v_step.eval();
            return Some(Parts {
                u,
                dv,
                v,
                du,
                v_step,
            });
        }

        // make sure dv is amenable to integration
        let elementary = |a: &Expr| matches!(a.cls(), C::Sin | C::Cos) || is_exp(a);
        let accept = if index < 2 {
            // log and inverse trig are usually worth trying
            true
        } else if rule == Liate::Algebraic
            && !dv.args().is_empty()
            && dv.args().iter().all(elementary)
        {
            true
        } else {
            LIATE[index + 1..].iter().any(|lrule| {
                lrule
                    .pull_out(&integrand, symbol)
                    .is_some_and(|(r, _)| deps::equals(&r.subs(&dummy, &one), &dv) == Some(true))
            })
        };

        if accept {
            let du = u.diff(symbol);
            let v_step = integral_steps(&deps::simplify(&dv), symbol);
            if !v_step.contains_dont_know() {
                let v = v_step.eval();
                return Some(Parts {
                    u,
                    dv,
                    v,
                    du,
                    v_step,
                });
            }
        }
    }
    None
}

/// `PartsRule(integrand, symbol, u, dv, v_step, second_step)`.
fn parts(integrand: Field, symbol: Field, p: &Parts, second_step: Field) -> RuleRef {
    let fields = vec![
        Field::from(&p.u),
        Field::from(&p.dv),
        p.v_step.clone().into(),
        second_step,
    ];
    Rule::new(R::PartsRule, integrand, symbol, fields)
}

/// `make_second_step(steps, integrand)` in `parts_rule`.
fn make_second_step(steps: &[Parts], integrand: &Expr, symbol: &Expr) -> RuleRef {
    match steps.split_first() {
        Some((p, rest)) => {
            let second = make_second_step(rest, &(&p.v * &p.du), symbol);
            parts(integrand.into(), symbol.into(), p, second.into())
        }
        None => integral_steps(integrand, symbol),
    }
}

/// `_cache_dummy`.
fn cache_dummy() -> Expr {
    dummy_with_index("z", 0, &[])
}

/// `e.xreplace({symbol: _cache_dummy})`.
fn cache_key(e: &Expr, symbol: &Expr) -> Expr {
    e.xreplace(&[(symbol.clone(), cache_dummy())].into_iter().collect())
}

/// `parts_rule(integral)`.
fn parts_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let (constant, integrand) = &integrand.as_coeff_Mul(false);
    let one = &s::one();
    let with_constant = |rule: RuleRef| {
        if constant == one {
            return rule;
        }
        constant_times(constant * integrand, symbol, constant, integrand, rule)
    };

    let first = parts_rule_step(integrand, symbol)?;
    if first.v.is_integral() {
        return None;
    }

    // Set a limit on the number of times u can be used
    let u = &first.u;
    if matches!(u.cls(), C::Sin | C::Cos | C::Sinh | C::Cosh) || is_exp(u) {
        let cachekey = cache_key(u, symbol);
        let used_up = with_state(|s| {
            let uses = s.parts_u_cache.entry(cachekey.clone()).or_insert(0);
            let used_up = *uses >= memo::MOST_USES;
            *uses += u32::from(!used_up);
            used_up
        });
        memo::used(&cachekey, used_up);
        if used_up {
            return None;
        }
    }
    let mut steps = vec![first];

    // Try cyclic integration by parts a few times
    for _ in 0..4 {
        let last = steps.last().expect("the first");
        let vdu = &last.v * &last.du;
        let coefficient = deps::cancel(&(&vdu / integrand));
        if coefficient == *one {
            break;
        }
        if !has_symbol(&coefficient, symbol) {
            let rules = steps
                .iter()
                .map(|p| parts(Field::None, Field::None, p, Field::None))
                .collect();
            let sign = if steps.len().is_multiple_of(2) { 1 } else { -1 };
            let fields = vec![Field::Rules(rules), (int(sign) * coefficient).into()];
            let rule = Rule::new(R::CyclicPartsRule, integrand, symbol, fields);
            return Some(with_constant(rule));
        }

        // _parts_rule is sensitive to constants, factor it out
        let (next_constant, next_integrand) = vdu.as_coeff_Mul(false);
        let Some(mut next) = parts_rule_step(&next_integrand, symbol) else {
            break;
        };
        next.u = next.u * &next_constant;
        next.du = next.du * &next_constant;
        steps.push(next);
    }

    let (p, rest) = steps.split_first().expect("the first");
    let second = make_second_step(rest, &(&p.v * &p.du), symbol);
    let rule = parts(integrand.into(), symbol.into(), p, second.into());
    Some(with_constant(rule))
}

// ---------------------------------------------------------------------------
// quadratics and radicals

/// `quadratic_denom_rule(integral)`.
fn quadratic_denom_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    if beyond_powers(integrand, symbol) {
        return None;
    }
    let one = &s::one();
    let zero = &s::zero();
    let two = &int(2);
    let w = |name| wild(name, &[symbol]);
    let (a, b, c) = (w("a"), w("b"), w("c"));
    let square = &symbol.powi(2);

    if let Some(m) = match_truthy(integrand, &(&a / &(&b * square + &c))) {
        let (a, b, c) = (&at(&m, &a), &at(&m, &b), &at(&m, &c));
        let fields = vec![a.into(), b.into(), c.into()];
        let general_rule = Rule::new(R::ArctanRule, integrand, symbol, fields);
        if b.is_extended_real() == Some(true) && c.is_extended_real() == Some(true) {
            let positive_cond = ops::gt(&(c / b), zero);
            if is_true(&positive_cond) {
                return Some(general_rule);
            }
            let coeff = a / &(two * &sqrt(&-c) * sqrt(b));
            let constant = &sqrt(&(-c / b));
            let (x1, x2) = (symbol - constant, symbol + constant);
            let r1 = one / &x1;
            let r2 = one / &x2;
            let reciprocal =
                |r: &Expr, x: Expr| Rule::new(R::ReciprocalRule, r, symbol, vec![x.into()]);
            let log_steps = vec![
                reciprocal(&r1, x1),
                constant_times(-&r2, symbol, Field::Int(-1), &r2, reciprocal(&r2, x2)),
            ];
            let sub = &r1 - &r2;
            let mut rewritten = sub.clone();
            let mut negative_step =
                Rule::new(R::AddRule, &sub, symbol, vec![Field::Rules(log_steps)]);
            if coeff != *one {
                rewritten = mul_with(vec![coeff.clone(), sub.clone()], false);
                negative_step = constant_times(&rewritten, symbol, coeff, &sub, negative_step);
            }
            negative_step = rewrite_rule(integrand, symbol, &rewritten, negative_step);
            if is_false(&positive_cond) {
                return Some(negative_step);
            }
            let cases = vec![
                (general_rule, positive_cond.into()),
                (negative_step, s::true_().into()),
            ];
            return Some(piecewise_rule(integrand, symbol, cases));
        }

        let fields = vec![symbol.into(), Field::Int(-2)];
        let mut power = Rule::new(R::PowerRule, integrand, symbol, fields);
        if b != one {
            power = constant_times(integrand, symbol, one / b, &symbol.powi(-2), power);
        }
        let cases = vec![
            (general_rule, unequality(c, zero).into()),
            (power, Field::Bool(true)),
        ];
        return Some(piecewise_rule(integrand, symbol, cases));
    }

    let d = w("d");
    if let Some(m) = match_truthy(integrand, &(&a / &(&b * square + &c * symbol + &d))) {
        let (b, c) = (&at(&m, &b), &at(&m, &c));
        if b.is_zero() == Some(true) {
            return None;
        }
        let u = &dummy(Some("u"), &[]);
        let shift = &(c / &(two * b));
        let integrand2 = integrand.subs(symbol, &(u - shift));
        let next_step = integral_steps(&integrand2, u);
        return Some(u_rule(&integrand2, symbol, u, &(symbol + shift), next_step));
    }

    let e = w("e");
    let pattern = (&a * symbol + &b) / (&c * square + &d * symbol + &e);
    if let Some(m) = match_truthy(integrand, &pattern) {
        let [a, b, c, d, e] = &[a, b, c, d, e].map(|w| at(&m, &w));
        if c.is_zero() == Some(true) {
            return None;
        }
        let denominator = &(c * square + d * symbol + e);
        let const_ = &(a / &(two * c));
        let numer1 = &(two * c * symbol + d);
        let numer2 = &(-const_ * d + b);
        let u = &dummy(Some("u"), &[]);
        let ratio = &(numer1 / denominator);
        let mut step1 = u_rule(
            integrand,
            symbol,
            u,
            denominator,
            integral_steps(&u.powi(-1), u),
        );
        let part1 = &(const_ * numer1 / denominator);
        if const_ != one {
            step1 = constant_times(part1, symbol, const_, ratio, step1);
        }
        if numer2.is_zero() == Some(true) {
            return Some(step1);
        }
        let part2 = &(numer2 / denominator);
        let step2 = integral_steps(part2, symbol);
        let fields = vec![Field::Rules(vec![step1, step2])];
        let substeps = Rule::new(R::AddRule, integrand, symbol, fields);
        return Some(rewrite_rule(integrand, symbol, &(part1 + part2), substeps));
    }
    None
}

/// `sqrt_linear_rule(integral)`: substitute common `(a+b*x)**(1/n)`.
fn sqrt_linear_rule(integrand: &Expr, x: &Expr) -> Option<RuleRef> {
    let zero = s::zero();
    let one = &s::one();
    let a = wild("a", &[x]);
    let b = wild("b", &[x, &zero]);
    let (mut a0, mut b0) = (zero.clone(), zero.clone());
    let mut found: Vec<(Expr, Expr, Expr)> = Vec::new(); // bases, bs, qs
    // collect all (a+b*x)**(p/q)
    // (a set; its order counts only where a comparison is undecided)
    let mut undecided = false;
    let mut failed = false;
    for pow_ in integrand.find(&ReplaceQuery::Type(Pattern::Class(C::Pow))) {
        let (base, exp) = (pow_.arg(0), pow_.arg(1));
        if exp.is_Integer() || !has_symbol(base, x) {
            // skip 1/x and sqrt(2)
            continue;
        }
        if !exp.is_Rational() {
            // exclude x**pi
            return None;
        }
        let Some(m) = match_truthy(base, &(&a + &(&b * x))) else {
            // for sqrt(x+sqrt(x)), although base is non-linear, we can
            // still substitute sqrt(x)
            continue;
        };
        if failed {
            continue;
        }
        let (a1, b1) = (at(&m, &a), at(&m, &b));
        let ratio = &b0 / &b1;
        if &a0 * &b1 != &a1 * &b0 || ratio.is_nonnegative() != Some(true) {
            // cannot transform sqrt(x) to sqrt(x+1) or sqrt(-x)
            failed = true;
            continue;
        }
        let greater = ops::gt(&ratio, one);
        if b0 == zero || is_true(&greater) {
            // choose the latter of sqrt(2*x) and sqrt(x) as representative
            (a0, b0) = (a1, b1.clone());
        } else if !is_false(&greater) {
            undecided = true;
        }
        found.push((base.clone(), b1, Expr::integer(exp.q())));
    }
    if failed {
        return None;
    }
    if b0 == zero {
        // no such pattern found
        return None;
    }
    if undecided {
        not_ported("sqrt_linear_rule: the radical chosen depends on the hash seed");
    }
    let qs: Vec<Expr> = found.iter().map(|(_, _, q)| q.clone()).collect();
    let q0 = &deps::lcm_list(&qs);
    let u_x = (&a0 + &(&b0 * x)).pow(&(one / q0));
    let u = &dummy(Some("u"), &[]);
    let pairs: PyDict<Expr, Expr> = found
        .iter()
        .map(|(base, b, q)| {
            let r = one / q;
            (base.pow(&r), (b / &b0).pow(&r) * u.pow(&(q0 / q)))
        })
        .collect();
    let substituted = subs(
        integrand,
        SubsArgs::Unordered(pairs.into_iter().collect()),
        false,
    )
    .subs(x, &((u.pow(q0) - &a0) / &b0));
    let e = substituted * u.pow(&(q0 - one)) * q0 / &b0;
    let substep = integral_steps(&e, u);
    if substep.contains_dont_know() {
        return None;
    }
    let mut step = u_rule(integrand, x, u, &u_x, substep);
    let generic_cond = unequality(&b0, &zero);
    if !is_true(&generic_cond) {
        // possible degenerate case
        let bs: PyDict<Expr, Expr> = found
            .iter()
            .map(|(_, b, _)| (b.clone(), zero.clone()))
            .collect();
        let bs = SubsArgs::Unordered(bs.into_iter().collect());
        let simplified = subs(integrand, bs, false);
        let degenerate_step = integral_steps(&simplified, x);
        let cases = vec![
            (step, generic_cond.into()),
            (degenerate_step, s::true_().into()),
        ];
        step = piecewise_rule(integrand, x, cases);
    }
    Some(step)
}

/// `sqrt_quadratic_denom_rule(numer_poly, integrand)` in
/// `sqrt_quadratic_rule`: `integrand` is `numer_poly/sqrt(a+b*x+c*x**2)`.
fn sqrt_quadratic_denom_rule(
    numer_poly: &Poly,
    integrand: &Expr,
    x: &Expr,
    [a, b, c]: &[Expr; 3],
) -> Option<RuleRef> {
    let zero = s::zero();
    let one = &s::one();
    let two = &int(2);
    let quadratic = &(a + &(b * x) + c * &x.powi(2));
    let denom = &sqrt(quadratic);
    if numer_poly.degree(0) > Some(1) {
        let coeffs = Field::Exprs(numer_poly.all_coeffs());
        let fields = vec![a.into(), b.into(), c.into(), coeffs];
        return Some(Rule::new(R::SqrtQuadraticDenomRule, integrand, x, fields));
    }
    // integrand == (d+e*x)/sqrt(a+b*x+c*x**2)
    let (e, d) = match numer_poly.all_coeffs().as_slice() {
        [e, d] => (e.clone(), d.clone()),
        [d] => (zero.clone(), d.clone()),
        _ => unreachable!("degree at most 1"),
    };
    // rewrite numerator to A*(2*c*x+b) + B
    let ca = &(&e / &(two * c));
    let cb = &(&d - &(ca * b));
    let pre_substitute = &((two * c * x + b) / denom);
    let mut constant_step = None;
    let mut linear_step = None;
    if *ca != zero {
        let u = &dummy(Some("u"), &[]);
        let fields = vec![u.into(), (-s::half()).into()];
        let pow_rule = Rule::new(R::PowerRule, one / &sqrt(u), u, fields);
        let mut step = u_rule(pre_substitute, x, u, quadratic, pow_rule);
        if ca != one {
            step = constant_times(ca * pre_substitute, x, ca, pre_substitute, step);
        }
        linear_step = Some(step);
    }
    if *cb != zero {
        let inverse = &(one / denom);
        constant_step = inverse_trig_rule(inverse, x, false);
        if cb != one {
            let Some(step) = constant_step else {
                // a ConstantTimesRule of None
                not_ported("sqrt_quadratic_rule: a ConstantTimesRule without a substep");
            };
            constant_step = Some(constant_times(cb / denom, x, cb, inverse, step));
        }
    }
    match (linear_step, constant_step) {
        (Some(linear), Some(constant)) => {
            let add = &add_with(vec![ca * pre_substitute, cb / denom], false);
            let fields = vec![Field::Rules(vec![linear, constant])];
            let step = Rule::new(R::AddRule, add, x, fields);
            Some(rewrite_rule(integrand, x, add, step))
        }
        (linear, constant) => linear.or(constant),
    }
}

/// `sqrt_quadratic_rule(integral, degenerate)`.
pub(super) fn sqrt_quadratic_rule(integrand: &Expr, x: &Expr, degenerate: bool) -> Option<RuleRef> {
    if beyond_powers(integrand, x) {
        // (all of it would be in f, which is then no polynomial)
        return None;
    }
    let zero = &s::zero();
    let one = &s::one();
    let (a, b) = (wild("a", &[x]), wild("b", &[x]));
    let c = wild("c", &[x, zero]);
    let f = wild("f", &[]);
    let odd = WildProperty::new("n.is_Integer and n.is_odd", |n| {
        n.is_Integer() && n.is_odd() == Some(true)
    });
    let n = wild_with("n", vec![], vec![odd], &[]);
    let square = &x.powi(2);
    let quadratic = &a + &(&b * x) + &c * square;
    let m = match_truthy(integrand, &(&f * &sqrt(&quadratic).pow(&n)))?;
    let [a, b, c, f, n] = [a, b, c, f, n].map(|w| at(&m, &w));
    let f_poly = deps::as_poly(&f, x)?;
    let abc = &[a, b, c];
    let [a, b, c] = abc;

    let generic_cond = unequality(c, zero);
    let degenerate_step = if !degenerate || is_true(&generic_cond) {
        None
    } else if b.is_zero() == Some(true) {
        Some(integral_steps(&(&f * &sqrt(a).pow(&n)), x))
    } else {
        sqrt_linear_rule(&(&f * &sqrt(&(a + &(b * x))).pow(&n)), x)
    };

    let quadratic = &(a + &(b * x) + c * square);
    let generic_step = if ops::gt(&n, zero).truthy() {
        // rewrite poly * sqrt(s)**(2*k-1) to poly*s**k / sqrt(s)
        let k = (&n + one) / int(2);
        let numer_poly = deps::poly_times(&f_poly, &quadratic.pow(&k));
        let rewritten = &(numer_poly.as_expr() / sqrt(quadratic));
        let Some(substep) = sqrt_quadratic_denom_rule(&numer_poly, rewritten, x, abc) else {
            not_ported("sqrt_quadratic_rule: a RewriteRule without a substep");
        };
        rewrite_rule(integrand, x, rewritten, substep)
    } else if n == s::negative_one() {
        sqrt_quadratic_denom_rule(&f_poly, integrand, x, abc)?
    } else {
        return None; // todo: handle n < -1 case
    };
    Some(add_degenerate_step(
        &generic_cond,
        generic_step,
        degenerate_step,
    ))
}

// ---------------------------------------------------------------------------
// distributions, derivatives and substitutions

/// `heaviside_rule(integral)`.
fn heaviside_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    if !integrand.has_cls(C::Heaviside) {
        return None;
    }
    let (m, b) = (wild("m", &[symbol]), wild("b", &[symbol]));
    let g = wild("g", &[]);
    let pattern = call(C::Heaviside, vec![&m * symbol + &b]) * &g;
    let found = match_truthy(integrand, &pattern)?;
    let g = at(&found, &g);
    if g == s::zero() {
        return None;
    }
    // f = Heaviside(m*x + b)*g
    let substep = integral_steps(&g, symbol);
    let (m, b) = (at(&found, &m), at(&found, &b));
    let fields = vec![(&m * symbol + &b).into(), (-&b / &m).into(), substep.into()];
    Some(Rule::new(R::HeavisideRule, integrand, symbol, fields))
}

/// `dirac_delta_rule(integral)`.
fn dirac_delta_rule(integrand: &Expr, x: &Expr) -> Option<RuleRef> {
    let zero = s::zero();
    let n = integrand.args().get(1).cloned().unwrap_or_else(s::zero);
    if !n.is_Integer() || n.p().is_negative() {
        return None;
    }
    let (a, b) = (wild("a", &[x]), wild("b", &[x, &zero]));
    let m = match_truthy(integrand.arg(0), &(&a + &(&b * x)))?;
    let (a, b) = (at(&m, &a), at(&m, &b));
    let generic_cond = unequality(&b, &zero);
    let degenerate_step = (!is_true(&generic_cond))
        .then(|| constant_rule(call(C::DiracDelta, vec![a.clone(), n.clone()]), x));
    let fields = vec![n.into(), a.into(), b.into()];
    let generic_step = Rule::new(R::DiracDeltaRule, integrand, x, fields);
    Some(add_degenerate_step(
        &generic_cond,
        generic_step,
        degenerate_step,
    ))
}

/// `substitution_rule(integral)`.
fn substitution_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let (zero, one) = (s::zero(), s::one());
    let u_var = &dummy(Some("u"), &[]);
    let mut ways = Vec::new();
    for (u_func, c, substituted) in find_substitutions(integrand, symbol, u_var) {
        let mut subrule = integral_steps(&substituted, u_var);
        if subrule.contains_dont_know() {
            continue;
        }

        if !deps::simplifies_to_zero(&(&c - &one)) {
            let (_, denom) = c.as_numer_denom();
            subrule = constant_times(&c * &substituted, u_var, &c, &substituted, subrule);

            if !denom.free_symbols().is_empty() {
                let mut piecewise: Vec<(RuleRef, Field)> = Vec::new();
                let could_be_zero = if denom.is_Mul() {
                    denom.args().to_vec()
                } else {
                    vec![denom]
                };
                for expr in could_be_zero {
                    if expr.is_zero() != Some(false) {
                        let at_zero = manual_subs1(integrand, &expr, &zero);
                        let substep = integral_steps(&at_zero, symbol);
                        piecewise.push((substep, equality(&expr, &zero).into()));
                    }
                }
                piecewise.push((subrule, Field::Bool(true)));
                subrule = piecewise_rule(&substituted, symbol, piecewise);
            }
        }

        ways.push(u_rule(integrand, symbol, u_var, &u_func, subrule));
    }
    if ways.len() > 1 {
        let fields = vec![Field::Rules(ways)];
        return Some(Rule::new(R::AlternativeRule, integrand, symbol, fields));
    }
    ways.pop()
}

/// `partial_fractions_rule(integral)`.
fn partial_fractions_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    (integrand.is_rational_function(&[]) == Some(true))
        .then(|| rewriter(integrand, symbol, deps::apart))?
}

/// `cancel_rule(integral)`.
fn cancel_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    rewriter(integrand, symbol, |e, _| deps::cancel(e))
}

/// `distribute_expand_rule(integral)`, for a Mul or a Pow.
fn distribute_expand_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    rewriter(integrand, symbol, |e, _| {
        e.expand(true, &Default::default())
    })
}

/// `trig_expand_rule(integral)`.
fn trig_expand_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    // If there are trig functions with different arguments, expand them
    let args: PyDict<Expr, ()> =
        crate::basic::atoms(integrand, &[Pattern::Tag(Tag::TrigonometricFunction)])
            .iter()
            .map(|a| (a.arg(0).clone(), ()))
            .collect();
    if args.len() <= 1 {
        return None;
    }
    rewriter(integrand, symbol, |e, _| {
        e.expand(true, &crate::functions::Hints::flags(&[("trig", true)]))
    })
}

/// `derivative_rule(integral)`.
fn derivative_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let diff_variables = crate::derivative::variables(integrand);
    if !has_symbol(integrand.arg(0), symbol) {
        return Some(constant_rule(integrand, symbol));
    }
    Some(if diff_variables.contains(symbol) {
        Rule::new(R::DerivativeRule, integrand, symbol, vec![])
    } else {
        dont_know(integrand, symbol)
    })
}

/// `rewrites_rule(integral)`. (A pattern without wilds gives an empty
/// match, which counts as none: the rule never applies.)
fn rewrites_rule(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let secant = s::one() / cos(symbol);
    match_truthy(integrand, &secant)?;
    let sec = call(C::Sec, vec![symbol.clone()]);
    Some(rewrite_step(
        integrand,
        symbol,
        &integrand.subs(&secant, &sec),
    ))
}

// ---------------------------------------------------------------------------
// integral_steps

/// The rule for the kind of `integrand`: `switch(key, {...})`.
fn switch(integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    // key(integral)
    if !has_symbol(integrand, symbol) {
        return Some(constant_rule(integrand, symbol));
    }
    if integrand.is_a(Tag::Symbol) {
        return power_rule(integrand, symbol);
    }
    if integrand.is_a(Tag::TrigonometricFunction) {
        return trig_rule(integrand, symbol);
    }
    if orthogonal_var_index(integrand).is_some() {
        return orthogonal_poly_rule(integrand, symbol);
    }
    match integrand.cls() {
        C::Pow => power_rule(integrand, symbol)
            .or_else(|| inverse_trig_rule(integrand, symbol, true))
            .or_else(|| sqrt_linear_rule(integrand, symbol))
            .or_else(|| quadratic_denom_rule(integrand, symbol)),
        C::Exp => exp_rule(integrand, symbol),
        C::Add => add_rule(integrand, symbol),
        C::Mul => mul_rule(integrand, symbol)
            .or_else(|| trig_product_rule(integrand, symbol))
            .or_else(|| heaviside_rule(integrand, symbol))
            .or_else(|| quadratic_denom_rule(integrand, symbol))
            .or_else(|| sqrt_linear_rule(integrand, symbol))
            .or_else(|| sqrt_quadratic_rule(integrand, symbol, true)),
        C::Derivative => derivative_rule(integrand, symbol),
        C::Heaviside => heaviside_rule(integrand, symbol),
        C::DiracDelta => dirac_delta_rule(integrand, symbol),
        _ => None,
    }
}

/// The rules that `integral_steps` tries one after the other.
fn first_rule(integrand: &Expr, symbol: &Expr) -> RuleRef {
    // key(integral), as far as integral_is_subclass(...) looks at it
    let constant = !has_symbol(integrand, symbol);
    let mul_or_pow = !constant && matches!(integrand.cls(), C::Mul | C::Pow);
    let by_parts =
        !constant && (matches!(integrand.cls(), C::Mul | C::Log) || is_inverse_trig(integrand));
    let when = |condition: bool, rule: fn(&Expr, &Expr) -> Option<RuleRef>| {
        move |e: &Expr, x: &Expr| if condition { rule(e, x) } else { None }
    };

    special_function_rule(integrand, symbol)
        .or_else(|| switch(integrand, symbol))
        .or_else(|| trig_rule(integrand, symbol))
        .or_else(|| hyperbolic_rule(integrand, symbol))
        .or_else(|| {
            alternatives(
                integrand,
                symbol,
                &[
                    &rewrites_rule,
                    &substitution_rule,
                    &when(mul_or_pow, partial_fractions_rule),
                    &when(mul_or_pow, cancel_rule),
                    &when(by_parts, parts_rule),
                    &when(mul_or_pow, distribute_expand_rule),
                    &trig_powers_products_rule,
                    &trig_expand_rule,
                ],
            )
        })
        .or_else(|| when(mul_or_pow, nested_pow_rule)(integrand, symbol))
        .or_else(|| trig_substitution_rule(integrand, symbol))
        .unwrap_or_else(|| dont_know(integrand, symbol))
}

/// `integral_steps(integrand, symbol)`.
pub(super) fn integral_steps(integrand: &Expr, symbol: &Expr) -> RuleRef {
    let cachekey = cache_key(integrand, symbol);
    if with_state(|s| s.integral_cache.contains(&cachekey)) {
        // Stop this attempt, because it leads around in a loop
        memo::refused(&cachekey);
        return dont_know(integrand, symbol);
    }
    if let Some(rule) = memo::answer(&cachekey, integrand, symbol) {
        return rule;
    }
    with_state(|s| s.integral_cache.insert(cachekey.clone()));
    let search = memo::Search::start(&cachekey);
    let result = first_rule(integrand, symbol);
    search.finish(integrand, symbol, &result);
    with_state(|s| s.integral_cache.remove(&cachekey));
    result
}

/// The function of SymPy's module called `name` that takes an integral and
/// gives its rule or None; `degenerate` is the second argument of those
/// which have one.
pub(super) fn by_name(name: &str) -> Option<RuleFunction> {
    Some(match name {
        "add_rule" => add_rule,
        "cancel_rule" => cancel_rule,
        "constant_rule" => |e, x| Some(constant_rule(e, x)),
        "derivative_rule" => derivative_rule,
        "dirac_delta_rule" => dirac_delta_rule,
        "distribute_expand_rule" => distribute_expand_rule,
        "exp_rule" => exp_rule,
        "fallback_rule" => |e, x| Some(dont_know(e, x)),
        "heaviside_rule" => heaviside_rule,
        "hyperbolic_rule" => hyperbolic_rule,
        "mul_rule" => mul_rule,
        "nested_pow_rule" => nested_pow_rule,
        "orthogonal_poly_rule" => orthogonal_poly_rule,
        "partial_fractions_rule" => partial_fractions_rule,
        "parts_rule" => parts_rule,
        "power_rule" => power_rule,
        "quadratic_denom_rule" => quadratic_denom_rule,
        "rewrites_rule" => rewrites_rule,
        "special_function_rule" => special_function_rule,
        "sqrt_linear_rule" => sqrt_linear_rule,
        "substitution_rule" => substitution_rule,
        "trig_cotcsc_rule" => trig_cotcsc_rule,
        "trig_expand_rule" => trig_expand_rule,
        "trig_powers_products_rule" => trig_powers_products_rule,
        "trig_product_rule" => trig_product_rule,
        "trig_rule" => trig_rule,
        "trig_sincos_rule" => trig_sincos_rule,
        "trig_sindouble_rule" => trig_sindouble_rule,
        "trig_substitution_rule" => trig_substitution_rule,
        "trig_tansec_rule" => trig_tansec_rule,
        _ => return None,
    })
}

/// A rule's function: the integrand and the symbol.
pub(super) type RuleFunction = fn(&Expr, &Expr) -> Option<RuleRef>;
