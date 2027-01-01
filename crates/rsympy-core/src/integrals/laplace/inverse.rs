//! `_inverse_laplace_transform` and what it calls.

use std::rc::Rc;

use crate::add::add;
use crate::basic::Pattern;
use crate::compare::{as_ordered_factors, py_sort_by};
use crate::derivative::{derivative, diff, pair};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expand::{expand_complex, expand_mul};
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::facts::Fact;
use crate::functions::lambda::lambda;
use crate::functions::{Hints, abs, call, exp, log, re};
use crate::generated::ClassId as C;
use crate::logic::boolalg::and;
use crate::matching::{Repl, ReplaceQuery, ReplaceValue};
use crate::numbers::s;
use crate::ops;
use crate::parsing::pyobj::Obj;
use crate::polys::rationaltools::together;
use crate::polys::rootoftools::{RootSum, root_sum};
use crate::relational::{gts, lts};
use crate::symbol::{dummy, dummy_with_index, symbol, wild};

use super::super::meijerint::{get_coeff_exp, meijerint_inversion};
use super::super::transforms::{
    Answer, TransformHints, doit, has_undefined_of, inverse_laplace, inverse_mellin, simplify_,
};
use super::super::{hooks, pyexpr};
use super::irrational::RULES;
use super::rules::INVERSE_RULES;
use super::{is, wild_without};

/// An inverse transform and its condition.
type Inverse = (Expr, Expr);

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn heaviside(x: Expr) -> Expr {
    call(C::Heaviside, vec![x])
}

fn delta(t: &Expr) -> Expr {
    call(C::DiracDelta, vec![t.clone()])
}

/// The match of `pattern`, unless it is empty (and so false).
fn matched(f: &Expr, pattern: &Expr) -> Option<Repl> {
    f.match_(pattern).filter(|m| !m.is_empty())
}

fn got<'a>(m: &'a Repl, w: &Expr) -> &'a Expr {
    m.get(w)
        .unwrap_or_else(|| raise(ErrorKind::KeyError, w.to_string()))
}

fn is_rational(f: &Expr, x: &Expr) -> bool {
    yes(f.is_rational_function(std::slice::from_ref(x)))
}

/// `_inverse_laplace_transform_integration(F, s, t_, plane,
/// simplify=simplify)`: the backend function for inverse Laplace
/// transforms.
fn transform_integration(f: &Expr, sv: &Expr, t_: &Expr, simplify: bool) -> Option<Inverse> {
    // There are two strategies we can try:
    // 1) Use inverse mellin transform, related by a simple change of variables.
    // 2) Use the inversion integral.
    let t = dummy(Some("t"), &[(Fact::Real, true)]);
    let mut big_f = f.clone();
    if is_rational(&big_f, sv) {
        big_f = hooks::apart(&big_f, sv);
    }
    if big_f.is_Add() {
        // (it calls itself with the keyword `simplify` given by position)
        raise(
            ErrorKind::TypeError,
            "_inverse_laplace_transform_integration() takes 4 positional arguments but 5 were given",
        );
    }

    let by_mellin = catch_kind(ErrorKind::IntegralTransformError, || {
        let x = exp(&-&t);
        let e = inverse_mellin(&big_f, sv, &x, (None, Some(&s::infinity())));
        let hints = TransformHints {
            needeval: Some(true),
            noconds: Some(false),
            ..TransformHints::default()
        };
        match doit(&e, hints) {
            Answer::Cond(f, cond) => (f, cond),
            // (an unevaluated transform cannot be unpacked in two)
            _ => raise(ErrorKind::ValueError, "too many values to unpack"),
        }
    });
    let (mut f, cond) = match by_mellin {
        Some(r) => r,
        None => {
            let f = meijerint_inversion(&big_f, sv, &t)?;
            let (f, cond) = if f.is_Piecewise() {
                let first = f.arg(0);
                if first.arg(0).has_integral() {
                    return None;
                }
                (first.arg(0).clone(), first.arg(1).clone())
            } else {
                (f, s::true_())
            };
            let f = f.replace(
                &ReplaceQuery::Type(Pattern::Class(C::Piecewise)),
                &ReplaceValue::Args(&|args| Some(pw_simp(args, &t))),
            );
            (f, cond)
        }
    };
    if f.is_Piecewise() {
        // many of the functions called below can't work with piecewise
        // (b/c it has a bool in args)
        return Some((f.subs(&t, t_), cond));
    }

    let u = dummy(Some("u"), &[]);
    let simp_heaviside = |args: &[Expr]| -> Option<Expr> {
        let h0 = args.get(1).cloned().unwrap_or_else(s::half);
        let step = |x: Expr| Some(call(C::Heaviside, vec![x, h0.clone()]));
        let a = args[0].subs(&exp(&-&t), &u);
        if a.has(&t) {
            return step(args[0].clone());
        }
        let rel = hooks::solve_inequality(&ops::gt(&a, &s::zero()), &u);
        if lts(&rel) == u {
            step(&t + log(&gts(&rel)))
        } else {
            step(-(&t + log(&lts(&rel))))
        }
    };
    f = f.replace(
        &ReplaceQuery::Type(Pattern::Class(C::Heaviside)),
        &ReplaceValue::Args(&simp_heaviside),
    );
    f = f.replace(
        &ReplaceQuery::Type(Pattern::Class(C::Exp)),
        &ReplaceValue::Args(&|a| Some(expand_complex(&exp(&a[0]), true))),
    );
    Some((simplify_(&f.subs(&t, t_), simplify), cond))
}

/// `pw_simp(*args)`: simplifies a piecewise expression from hyperexpand.
fn pw_simp(args: &[Expr], t: &Expr) -> Expr {
    if args.len() != 3 {
        return call(C::Piecewise, args.to_vec());
    }
    let g = args[2].arg(0);
    if !g.is_cls(C::Meijerg) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'argument'", g.class_name()),
        );
    }
    let (coeff, exponent) = get_coeff_exp(g.arg(2), t);
    let edge = s::one() / abs(&coeff);
    let tn = t.pow(&exponent);
    heaviside(&edge - &tn) * args[0].arg(0) + heaviside(tn - edge) * args[1].arg(0)
}

/// `_complete_the_square_in_denom(f, s)`. (Nothing in SymPy calls it.)
pub fn complete_the_square_in_denom(f: &Expr, sv: &Expr) -> Expr {
    let (n, mut d) = fraction(f, false);
    if yes(d.is_polynomial(std::slice::from_ref(sv)))
        && let Some(cf) = hooks::all_coeffs(&d, sv)
        && let [a, b, c] = &cf[..]
    {
        d = pyexpr::expr(
            "a*((s+b/(2*a))**2+c/a-(b/(2*a))**2)",
            &[("a", a), ("b", b), ("c", c), ("s", sv)],
        );
    }
    n / d
}

/// `_inverse_laplace_build_rules()`: the Dummies, the Wilds and the
/// patterns, made once.
struct Built {
    s: Expr,
    t: Expr,
    wilds: [Expr; 3],
    patterns: Vec<Expr>,
}

impl Built {
    fn vars(&self) -> [(&'static str, &Expr); 5] {
        let [a, b, c] = &self.wilds;
        [("s", &self.s), ("t", &self.t), ("a", a), ("b", b), ("c", c)]
    }
}

fn build_rules() -> Rc<Built> {
    thread_local! {
        static BUILT: Rc<Built> = {
            // (the indices only have to differ from every other Dummy's)
            let s = dummy_with_index("s", i64::MAX as u64 - 198, &[]);
            let t = dummy_with_index("t", i64::MAX as u64 - 197, &[]);
            let wilds = ["a", "b", "c"].map(|n| wild_without(n, &s));
            let mut built = Built { s, t, wilds, patterns: vec![] };
            built.patterns = INVERSE_RULES
                .iter()
                .map(|(s_dom, _)| pyexpr::expr(s_dom, &built.vars()))
                .collect();
            Rc::new(built)
        };
    }
    BUILT.with(Rc::clone)
}

/// `_inverse_laplace_apply_simple_rules(f, s, t)`.
fn apply_simple_rules(f: &Expr, sv: &Expr, t: &Expr) -> Option<Inverse> {
    if is(f, 1) {
        // rule: 1 o---o DiracDelta()
        return Some((delta(t), s::true_()));
    }
    let built = build_rules();
    let f = f.subs(sv, &built.s);
    INVERSE_RULES
        .iter()
        .zip(&built.patterns)
        .find_map(|((_, t_dom), pattern)| {
            let ma = matched(&f, pattern)?;
            let t_dom = pyexpr::expr(t_dom, &built.vars());
            let r = heaviside(t.clone()) * t_dom.xreplace(&ma).subs(&built.t, t);
            Some((r, s::true_()))
        })
}

/// `_inverse_laplace_diff(f, s, t, plane)`.
fn rule_diff(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    let (a, n) = (wild_without("a", sv), wild_without("n", sv));
    let g = wild("g", &[]);
    let ma = matched(f, &(&a * derivative(&g, &[pair(sv, &n)])))?;
    let n = got(&ma, &n);
    if !yes(n.is_integer()) {
        return None;
    }
    // rule: t**n*f(t) o---o (-1)**n*diff(F(s), s, n)
    // (the factor a is lost)
    let (r, c) = inverse_laplace_transform_(got(&ma, &g), sv, t, plane, false, false);
    Some(((-t).pow(n) * r, c))
}

/// `_inverse_laplace_time_shift(F, s, t, plane)`.
fn rule_time_shift(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    let a = wild_without("a", sv);
    let g = wild("g", &[]);
    if !f.has(sv) {
        return Some((f * delta(t), s::true_()));
    }
    if !f.has_cls(C::Exp) {
        return None;
    }
    let shift = exp(&(&a * sv));
    if let Some(ma) = matched(f, &shift) {
        let k = got(&ma, &a);
        if yes(k.is_negative()) {
            // rule: exp(-a*s) o---o DiracDelta(t-a)
            return Some((delta(&(t + k)), s::true_()));
        }
        return Some((inverse_laplace(f, sv, t, plane), s::true_()));
    }
    let ma = matched(f, &(shift * &g))?;
    let k = got(&ma, &a);
    if yes(k.is_negative()) {
        // rule: exp(-a*s)*F(s) o---o Heaviside(t-a)*f(t-a)
        return Some(inverse_laplace_transform_(
            got(&ma, &g),
            sv,
            &(t + k),
            plane,
            false,
            true,
        ));
    }
    Some((inverse_laplace(f, sv, t, plane), s::true_()))
}

/// `_inverse_laplace_freq_shift(F, s, t, plane)`.
fn rule_freq_shift(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    if !f.has(sv) {
        return Some((f * delta(t), s::true_()));
    }
    let [x] = f.args() else { return None };
    let a = wild_without("a", sv);
    let ma = matched(x, &(sv - &a))?;
    let k = got(&ma, &a);
    if !yes(re(k).is_positive()) {
        return None;
    }
    // rule: F(s-a) o---o exp(-a*t)*f(t)
    let shifted = inverse_laplace(&f.func(vec![sv.clone()]), sv, t, plane);
    Some((exp(&(-k * t)) * shifted, s::true_()))
}

/// `_inverse_laplace_time_diff(F, s, t, plane)`.
fn rule_time_diff(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    let n = wild_without("n", sv);
    let g = wild("g", &[]);
    let ma = matched(f, &(sv.pow(&n) * &g))?;
    let n = got(&ma, &n);
    if !yes(n.is_integer()) || !yes(n.is_positive()) {
        return None;
    }
    // rule: s**n*F(s) o---o diff(f(t), t, n)
    let (r, c) = inverse_laplace_transform_(got(&ma, &g), sv, t, plane, false, true);
    let step = heaviside(t.clone());
    let r = r.replace(
        &ReplaceQuery::Expr(step.clone()),
        &ReplaceValue::Expr(s::one()),
    );
    // (`diff(r, t, n)`: a symbolic n is one more variable, not the count)
    let d = diff(&r, &[t.clone(), n.clone()]);
    if r.has_cls(C::InverseLaplaceTransform) {
        Some((d, c))
    } else {
        Some((step * d, c))
    }
}

/// `eval(code)` as a condition.
fn holds(code: &'static str, vars: &[(&str, &Expr)]) -> bool {
    match pyexpr::eval(code, vars) {
        Obj::Bool(b) => b,
        Obj::Expr(e) => e.truthy(),
        _ => false,
    }
}

/// `_inverse_laplace_irrational(fn, s, t, plane)`: a product of powers
/// `(a*s**m+b)**n`.
fn rule_irrational(f: &Expr, sv: &Expr, t: &Expr, _plane: Option<&Expr>) -> Option<Inverse> {
    let [a, b, m, n] = ["a", "b", "m", "n"].map(|n| wild_without(n, sv));
    let pattern = (&a * sv.pow(&m) + &b).pow(&n);
    let ma: Vec<Option<Repl>> = as_ordered_factors(f, None)
        .iter()
        .map(|x| x.match_(&pattern))
        .collect();
    let ma: Vec<Repl> = ma.into_iter().collect::<Option<_>>()?;

    let (mut zeros, mut poles, mut rest) = (Vec::new(), Vec::new(), false);
    for term in ma {
        if is(got(&term, &a), 0) {
            // constants = constants*term
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for *: 'One' and 'dict'",
            );
        } else if yes(got(&term, &n).is_positive()) {
            zeros.push(term);
        } else if yes(got(&term, &n).is_negative()) {
            poles.push(term);
        } else {
            rest = true;
        }
    }
    // The code below assumes that the poles are sorted in a specific way:
    let less = |x: &Repl, y: &Repl| {
        let (nx, ny, bx, by) = (got(x, &n), got(y, &n), got(x, &b), got(y, &b));
        if nx != ny {
            return ops::lt(nx, ny).truthy();
        }
        match (!is(bx, 0), !is(by, 0)) {
            (x, y) if x != y => y,
            _ => bx != by && ops::lt(bx, by).truthy(),
        }
    };
    py_sort_by(&mut poles, less);
    py_sort_by(&mut zeros, less);
    if rest {
        return None;
    }

    let counts = (poles.len(), zeros.len());
    let constants = s::one();
    let mut vars: Vec<(String, Expr)> = vec![
        ("t".into(), t.clone()),
        ("constants".into(), constants.clone()),
    ];
    for (kind, terms) in [("p", &poles), ("z", &zeros)] {
        for (i, term) in terms.iter().enumerate() {
            for (letter, w) in [("a", &a), ("b", &b), ("m", &m), ("n", &n)] {
                vars.push((format!("{kind}{i}{letter}"), got(term, w).clone()));
            }
        }
    }
    fn view(vars: &[(String, Expr)]) -> Vec<(&str, &Expr)> {
        vars.iter().map(|(n, e)| (n.as_str(), e)).collect()
    }
    let rule = RULES
        .iter()
        .filter(|r| r.counts == counts)
        .find(|r| holds(r.when, &view(&vars)))?;
    for (name, code) in rule.defs {
        let value = pyexpr::expr(code, &view(&vars));
        vars.push((name.to_string(), value));
    }
    if !holds(rule.check, &view(&vars)) {
        return None;
    }
    for (name, code) in rule.then {
        let value = pyexpr::expr(code, &view(&vars));
        vars.push((name.to_string(), value));
    }
    let result = pyexpr::expr(rule.result, &view(&vars));
    Some((heaviside(t.clone()) * result, s::true_()))
}

/// `_inverse_laplace_apply_prog_rules(F, s, t, plane)`.
fn apply_prog_rules(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    [
        rule_time_shift,
        rule_freq_shift,
        rule_time_diff,
        rule_diff,
        rule_irrational,
    ]
    .iter()
    .find_map(|rule| rule(f, sv, t, plane))
}

/// `_inverse_laplace_expand(fn, s, t, plane)`.
fn expand_(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>) -> Option<Inverse> {
    if f.is_Add() {
        return None;
    }
    let all = Hints::default();
    let transform = |r: &Expr| Some(inverse_laplace_transform_(r, sv, t, plane, false, true));
    let r = f.expand(false, &all);
    if r.is_Add() {
        return transform(&r);
    }
    let r = expand_mul(f, true);
    if r.is_Add() {
        return transform(&r);
    }
    let r = f.expand(true, &all);
    if r.is_Add() {
        return transform(&r);
    }
    if is_rational(f, sv) {
        let r = hooks::apart(f, sv).doit(&all);
        if r.is_Add() {
            return transform(&r);
        }
    }
    None
}

/// The inverse transform of `(l*s + m)/(c*(s**2 + p*s + q)**k)` with numbers for
/// the letters, `k` from 2 on. (Not in SymPy: with
/// [`rsympy_num::fixes`] on, its own answer is compared with this one.)
///
/// With `S = s + a`, `a = p/2`, `B = q - a**2` the factor `exp(-a*t)` stands for
/// the shift, and `i_k`, `j_k` for the transforms of `1/(S**2 + B)**k` and
/// `S/(S**2 + B)**k`. A derivative by `S` is a factor `-t`, so
/// `j_k = t*i_(k-1)/(2*(k - 1))`; a factor `S` is a derivative by `t`, so
/// `i_(k-1) = j_k' + B*i_k`.
fn quadratic_power(term: &Expr, sv: &Expr, t: &Expr) -> Option<Expr> {
    let (n, d) = term.as_numer_denom();
    let (c, d) = d.as_independent(&[Pattern::Expr(sv.clone())], Some(false));
    if !d.is_Pow() || !term.free_symbols().iter().all(|v| v == sv) {
        return None;
    }
    let k = d
        .arg(1)
        .as_int()?
        .as_i64()
        .filter(|k| (2..=6).contains(k))?;
    let dc = hooks::all_coeffs(d.arg(0), sv)?;
    let nc = hooks::all_coeffs(&n, sv)?;
    let [d0, d1, d2] = &dc[..] else { return None };
    let (l, m) = match &nc[..] {
        [m] => (s::zero(), m.clone()),
        [l, m] => (l.clone(), m.clone()),
        _ => return None,
    };
    let a = d1 / d0 / 2;
    let big_b = hooks::simplify(&(d2 / d0 - a.powi(2)), true);
    let (even, odd, sign) = match big_b.is_positive() {
        Some(true) => (C::Cos, C::Sin, 1),
        _ if yes(big_b.is_negative()) => (C::Cosh, C::Sinh, -1),
        _ => return None,
    };
    let w = (Expr::integer(sign) * &big_b).pow(&s::half());
    // i_k = u*odd(w*t) + v*even(w*t), and the derivative of even has -sign
    let (mut u, mut v) = (s::one() / &w, s::zero());
    let (mut ju, mut jv) = (s::zero(), s::zero());
    let tidy = |e: Expr| expand_mul(&e, true);
    for k in 2..=k {
        let f = t / (2 * (k - 1));
        (ju, jv) = (tidy(&f * &u), tidy(&f * &v));
        let du = ju.diff(t) - Expr::integer(sign) * &w * &jv;
        let dv = jv.diff(t) + &w * &ju;
        (u, v) = (tidy((u - du) / &big_b), tidy((v - dv) / &big_b));
    }
    let m = m - &a * &l;
    let wave = |u: Expr, v: Expr| u * call(odd, vec![&w * t]) + v * call(even, vec![&w * t]);
    let sum = wave(&l * ju + &m * u, l * jv + m * v);
    Some(heaviside(t.clone()) * exp(&(-a * t)) * sum / (c * d0.powi(k)))
}

/// Whether two functions of `t` have different values, tried at a few places.
fn differ(f: &Expr, g: &Expr, t: &Expr) -> bool {
    let value = |e: &Expr, at: &Expr| {
        crate::error::catch(|| crate::rounding::py_complex(&e.subs(t, at))).ok()
    };
    [(7, 10), (19, 10), (43, 10)].iter().any(|(p, q)| {
        let at = Expr::rational(*p, *q);
        match (value(f, &at), value(g, &at)) {
            (Some(f), Some(g)) => (f.0 - g.0).hypot(f.1 - g.1) > 1e-8 * (g.0.abs() + 1e-3),
            _ => false,
        }
    })
}

/// `_inverse_laplace_rational(fn, s, t, plane, simplify=simplify)`.
fn rational(f: &Expr, sv: &Expr, t: &Expr, plane: Option<&Expr>, simplify: bool) -> Inverse {
    let x_ = symbol("x_");
    let f = hooks::apart(f, sv);
    let mut terms_t = Vec::new();
    let mut conditions = vec![s::true_()];
    let coeffs = |e: &Expr| {
        hooks::all_coeffs(e, sv).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'all_coeffs'",
            )
        })
    };
    for term in f.add_args() {
        let (n, d) = term.as_numer_denom();
        let dc = coeffs(&d);
        let lead = dc[0].clone();
        let monic = |v: Vec<Expr>| -> Vec<Expr> { v.iter().map(|x| x / &lead).collect() };
        let dc = monic(dc);
        let mut nc = monic(coeffs(&n));
        let step = || heaviside(t.clone());
        match &dc[..] {
            [_] => {
                let n = nc.len() as i64 - 1;
                for (c, i) in nc.iter().zip(0..) {
                    let args = vec![t.clone(), Expr::integer(n - i)];
                    terms_t.push(c * call(C::DiracDelta, args));
                }
            }
            [_, d1] => terms_t.push(step() * (&nc[0] * exp(&(-d1 * t)))),
            [_, d1, d2] => {
                let a = d1 / 2;
                let mut b = hooks::factor(&(d2 - a.powi(2)));
                if nc.len() == 1 {
                    nc.insert(0, s::zero());
                }
                let [l, m] = &nc[..] else {
                    raise(ErrorKind::ValueError, "too many values to unpack")
                };
                let decay = exp(&(-&a * t));
                let r = if is(&b, 0) {
                    (m * t + l * (s::one() - &a * t)) * decay
                } else {
                    let hyp = yes(b.is_negative());
                    if hyp {
                        b = -b;
                    }
                    let b2 = hooks::roots(&(x_.powi(2) - &b), &x_)[0].0.clone();
                    let bs = hooks::simplify(&b.pow(&s::half()), true);
                    let (x1, x2) = (vec![b2 * t], vec![&bs * t]);
                    let (even, odd) = if hyp {
                        (C::Cosh, C::Sinh)
                    } else {
                        (C::Cos, C::Sin)
                    };
                    l * &decay * call(even, x1) + (m - &a * l) / &bs * &decay * call(odd, x2)
                };
                terms_t.push(step() * r);
            }
            _ => {
                let (mut ft, cond) =
                    inverse_laplace_transform_(&term, sv, t, plane, simplify, false);
                if rsympy_num::fixes::on()
                    && let Some(right) = quadratic_power(&term, sv, t)
                    && differ(&ft, &right, t)
                {
                    ft = right;
                }
                terms_t.push(ft);
                conditions.push(cond);
            }
        }
    }
    let mut result = add(terms_t);
    if simplify {
        result = hooks::simplify(&result, false);
    }
    (result, and(conditions))
}

/// `_inverse_laplace_transform(fn, s_, t_, plane, simplify=simplify,
/// dorational=dorational)`: tries to apply all known rules recursively. If
/// everything else fails, it tries to integrate.
pub fn inverse_laplace_transform_(
    f: &Expr,
    s_: &Expr,
    t_: &Expr,
    plane: Option<&Expr>,
    simplify: bool,
    dorational: bool,
) -> Inverse {
    let (mut terms_t, mut conditions) = (Vec::new(), Vec::new());
    for mut term in f.add_args() {
        if term.has_cls(C::Exp) {
            // Simplify expressions with exp() such that time-shifted
            // expressions have negative exponents in the numerator instead of
            // positive exponents in the numerator and denominator; this is a
            // (necessary) trick. It will, for example, convert
            // (s**2*exp(2*s) + 4*exp(s) - 4)*exp(-2*s)/(s*(s**2 + 1)) into
            // (s**2 + 4*exp(-s) - 4*exp(-2*s))/(s*(s**2 + 1))
            let minus = -s_;
            term = hooks::together(&term.subs(s_, &minus)).subs(s_, &minus);
        }
        let (k, f) = term.as_independent(&[Pattern::Expr(s_.clone())], Some(false));
        let unevaluated = || (inverse_laplace(&f, s_, t_, plane), s::true_());
        let (ri, ci) = if dorational && is_rational(&term, s_) {
            rational(&f, s_, t_, plane, simplify)
        } else {
            apply_simple_rules(&f, s_, t_)
                .or_else(|| rule_irrational(&f, s_, t_, plane))
                .or_else(|| expand_(&f, s_, t_, plane))
                .or_else(|| apply_prog_rules(&f, s_, t_, plane))
                .or_else(|| {
                    // If there are undefined functions f(t) then integration is
                    // unlikely to do anything useful so we skip it and given an
                    // unevaluated LaplaceTransform.
                    if has_undefined_of(&f, s_) {
                        return None;
                    }
                    transform_integration(&f, s_, t_, simplify)
                })
                .unwrap_or_else(unevaluated)
        };
        terms_t.push(k * ri);
        conditions.push(ci);
    }
    let mut result = add(terms_t);
    if simplify {
        result = hooks::simplify(&result, false);
    }
    (result, and(conditions))
}

/// `_fast_inverse_laplace(e, s, t)`: the fast inverse Laplace transform of a
/// rational function, a RootSum in it included.
pub fn fast_inverse_laplace(e: &Expr, sv: &Expr, t: &Expr) -> Expr {
    fn fail() -> ! {
        raise(ErrorKind::NotImplementedError, "")
    }
    let ilt = |e: &Expr| fast_inverse_laplace(e, sv, t);
    if !e.has(sv) {
        return e.clone();
    }
    if e.is_Add() {
        return e.func(e.args().iter().map(ilt).collect());
    }
    if e.is_Mul() {
        let (coeff, e) = e.as_independent(&[Pattern::Expr(sv.clone())], None);
        if e.is_Mul() {
            fail()
        }
        return coeff * ilt(&e);
    }
    if e.is_Pow() {
        let [a, b, n] = ["a", "b", "n"].map(|n| wild_without(n, sv));
        if let Some(m) = e.match_(&(&a * sv + &b).pow(&n)) {
            let vars = [
                ("nm", got(&m, &n)),
                ("am", got(&m, &a)),
                ("bm", got(&m, &b)),
                ("t", t),
            ];
            if vars[0].1.is_Integer() && ops::lt(vars[0].1, &s::zero()).truthy() {
                return pyexpr::expr("t**(-nm-1)*exp(-(bm/am)*t)/(am**-nm*gamma(-nm))", &vars);
            }
            if is(vars[0].1, 1) {
                return pyexpr::expr("exp(-(bm/am)*t) / am", &vars);
            }
        }
        fail()
    }
    if let Some(r) = RootSum::of(e) {
        let [variables, expr] = r.fun.args() else {
            unreachable!("a Lambda has two args")
        };
        let answer = together(&ilt(expr), false, true);
        let fun = lambda(variables, &answer);
        return root_sum(&r.poly.expr(), Some(&|_| fun.clone()), None, true, false);
    }
    fail()
}
