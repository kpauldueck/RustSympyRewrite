//! `_laplace_transform` and what it calls.

use std::rc::Rc;

use crate::add::add;
use crate::basic::{Pattern, has};
use crate::compare::{ordered, py_sort_by};
use crate::concrete::Limit;
use crate::construct::raw;
use crate::derivative::{derivative, diff, pair};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::{expand_mul, expand_trig};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::application::{NargsArg, wild_function};
use crate::functions::minmax::{max, min};
use crate::functions::piecewise::piecewise_exclusive;
use crate::functions::{Hints, abs, call, exp, im, re};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, conjuncts, disjuncts, in_true_false, or, to_cnf};
use crate::matching::{Repl, ReplaceQuery, ReplaceValue};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::powsimp::{Combine, powsimp};
use crate::relational::{canonical, gts, lts, rel_op, reversed, reversedsign, unequality};
use crate::simptools::{collect, count_ops};
use crate::symbol::{dummy, dummy_with_index, wild};

use super::super::engine::{IntegrateHints, integrate};
use super::super::transforms::{has_undefined_of, key_less, replace_re, simplify_};
use super::super::{hooks, pyexpr};
use super::rules::LAPLACE_RULES;
use super::{Transform, is, laplace, wild_without};

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn only(x: &Expr) -> [Pattern; 1] {
    [Pattern::Expr(x.clone())]
}

fn collected(e: &Expr, x: &Expr) -> Expr {
    collect(e, std::slice::from_ref(x), None, false)
}

fn heaviside(x: Expr) -> Expr {
    call(C::Heaviside, vec![x])
}

fn has_any(e: &Expr, classes: &[C]) -> bool {
    let classes: Vec<Pattern> = classes.iter().map(|c| Pattern::Class(*c)).collect();
    has(e, &classes)
}

/// The value a match gives a wild.
fn got<'a>(m: &'a Repl, w: &Expr) -> &'a Expr {
    m.get(w).expect("a match has every wild of its pattern")
}

// ---------------------------------------------------------------------------
// by integration

/// `_simplifyconds(expr, s, a)`: naively simplifies some conditions
/// occurring in `expr`, given that Re(s) > a.
fn simplifyconds(expr: &Expr, sv: &Expr, a: &Expr) -> Expr {
    let power = |ex: &Expr| -> Option<Expr> {
        if ex == sv {
            return Some(s::one());
        }
        (ex.is_Pow() && ex.arg(0) == sv).then(|| ex.arg(1).clone())
    };
    let replie = |x: &Expr, y: &Expr| -> Expr {
        // simplify x < y
        let sized = |e: &Expr| yes(e.is_positive()) || e.is_cls(C::Abs);
        if sized(x)
            && sized(y)
            && let Some(r) = bigger(x, y, sv, a, &power)
        {
            return if r { s::false_() } else { s::true_() };
        }
        ops::lt(x, y)
    };
    let replace = |ex: Expr, cls: C, f: &dyn Fn(&[Expr]) -> Expr| -> Expr {
        if in_true_false(&ex) {
            return ex;
        }
        ex.replace(
            &ReplaceQuery::Type(Pattern::Class(cls)),
            &ReplaceValue::Args(&|a| Some(f(a))),
        )
    };
    let ex = hooks::collect_abs(expr);
    let ex = replace(ex, C::StrictLessThan, &|v| replie(&v[0], &v[1]));
    let ex = replace(ex, C::StrictGreaterThan, &|v| replie(&v[1], &v[0]));
    replace(
        ex,
        C::Unequality,
        &|v| match bigger(&v[0], &v[1], sv, a, &power) {
            Some(_) => s::true_(),
            None => unequality(&v[0], &v[1]),
        },
    )
}

/// `bigger(ex1, ex2)` in `_simplifyconds`: true only if |ex1| > |ex2|,
/// false only if |ex1| < |ex2|, else `None`.
fn bigger(
    ex1: &Expr,
    ex2: &Expr,
    sv: &Expr,
    a: &Expr,
    power: &dyn Fn(&Expr) -> Option<Expr>,
) -> Option<bool> {
    if ex1.has(sv) && ex2.has(sv) {
        return None;
    }
    let inner = |e: &Expr| {
        if e.is_cls(C::Abs) {
            e.arg(0).clone()
        } else {
            e.clone()
        }
    };
    let (ex1, ex2) = (inner(ex1), inner(ex2));
    if ex1.has(sv) {
        return bigger(&(s::one() / ex2), &(s::one() / ex1), sv, a, power);
    }
    let n = power(&ex2)?;
    catch_kind(ErrorKind::TypeError, || {
        let zero = s::zero();
        let bound = || abs(a).pow(&n);
        if ops::gt(&n, &zero).truthy() && ops::le(&abs(&ex1), &bound()) == s::true_() {
            return Some(false);
        }
        if ops::lt(&n, &zero).truthy() && ops::ge(&abs(&ex1), &bound()) == s::true_() {
            return Some(true);
        }
        None
    })
    .flatten()
}

/// `_laplace_transform_integration(f, t, s_, simplify=simplify)`: the
/// backend function for doing Laplace transforms by integration.
fn laplace_transform_integration(
    f: &Expr,
    t: &Expr,
    s_: &Expr,
    simplify: bool,
) -> Option<Transform> {
    let sd = dummy(Some("s"), &[]);
    if f.has_cls(C::DiracDelta) {
        return None;
    }
    let limits = raw(C::Tuple, vec![t.clone(), s::zero(), s::infinity()]);
    let big_f = integrate(
        &(f * exp(&(-&sd * t))),
        &[Limit::Expr(limits)],
        &IntegrateHints::default(),
    );
    if !big_f.has_cls(C::Integral) {
        return Some((
            simplify_(&big_f.subs(&sd, s_), simplify),
            s::negative_infinity(),
            s::true_(),
        ));
    }
    if !big_f.is_Piecewise() {
        return None;
    }
    let (big_f, cond) = (big_f.arg(0).arg(0).clone(), big_f.arg(0).arg(1));
    if big_f.has_cls(C::Integral) {
        return None;
    }

    // (`x[1] != S.false` cannot be asked of the None that process_conds
    // returns for the wrong half-plane)
    let conds: Vec<(Expr, Expr)> = disjuncts(cond)
        .iter()
        .map(|c| {
            process_conds(c, &sd, t).unwrap_or_else(|| {
                raise(
                    ErrorKind::TypeError,
                    "'NoneType' object is not subscriptable",
                )
            })
        })
        .collect();
    let possible = |x: &&(Expr, Expr)| x.1 != s::false_();
    let mut conds2: Vec<_> = conds
        .iter()
        .filter(possible)
        .filter(|x| !x.0.is_cls(C::NegativeInfinity))
        .cloned()
        .collect();
    if conds2.is_empty() {
        conds2 = conds.iter().filter(possible).cloned().collect();
    }
    // (Tuples sort as Python's tuples do here)
    let tuples = conds2.into_iter().map(|(a, b)| raw(C::Tuple, vec![a, b]));
    let mut keyed: Vec<((Expr, i64), Expr)> = ordered(tuples.collect())
        .into_iter()
        .map(|x| {
            let cnt = if in_true_false(x.arg(1)) {
                0
            } else {
                count_ops(x.arg(1))
            };
            ((-x.arg(0), cnt), x)
        })
        .collect();
    py_sort_by(&mut keyed, |a, b| key_less(&a.0, &b.0));
    let (_, first) = keyed.into_iter().next()?;
    let (a, mut aux) = (first.arg(0).clone(), first.arg(1).clone());

    let mut big_f = big_f;
    if simplify {
        big_f = simplifyconds(&big_f, &sd, &a);
        aux = simplifyconds(&aux, &sd, &a);
    }
    let sbs = |e: &Expr| e.subs(&sd, s_);
    let aux = sbs(&aux);
    if !aux.is_Relational() && !aux.is_a(Tag::BooleanAtom) {
        // `_canonical(cond)` of a condition that is no Relational
        let reps = canonical_relationals(&aux);
        return Some((simplify_(&sbs(&big_f), simplify), sbs(&a), reps));
    }
    let aux = if aux.is_Relational() {
        canonical(&aux)
    } else {
        aux
    };
    Some((simplify_(&sbs(&big_f), simplify), sbs(&a), aux))
}

/// `relational._canonical(cond)`.
fn canonical_relationals(cond: &Expr) -> Expr {
    crate::logic::simplify::canonical_relationals(cond)
}

/// `process_conds(conds)` in `_laplace_transform_integration`: turns
/// `conds` into a strip and auxiliary conditions.
fn process_conds(conds: &Expr, sd: &Expr, t: &Expr) -> Option<(Expr, Expr)> {
    let mut a = s::negative_infinity();
    let mut aux = s::true_();
    let vars = ["p", "q", "w1", "w2", "w3", "w4", "w5"];
    let wilds = vars.map(|n| wild_without(n, sd));
    let [p, q, w1, w2, w3, w4, w5] = &wilds;
    let mut names: Vec<(&str, &Expr)> = vars.into_iter().zip(&wilds).collect();
    names.push(("s", sd));
    let pattern = |code: &'static str| pyexpr::expr(code, &names);
    let patterns = [
        "p*Abs(arg((s + w3)*q)) < w2",
        "p*Abs(arg((s + w3)*q)) <= w2",
        "Abs(periodic_argument((s + w3)**p*q, w1)) < w2",
        "Abs(periodic_argument((s + w3)**p*q, w1)) <= w2",
        "Abs(periodic_argument((polar_lift(s + w3))**p*q, w1)) < w2",
        "Abs(periodic_argument((polar_lift(s + w3))**p*q, w1)) <= w2",
    ]
    .map(pattern);
    let positive = [
        "p - cos(w1*Abs(arg(s*w5))*w2)*Abs(s**w3)**w4 < 0",
        "cos(p - Abs(periodic_argument(s**w1*w5, q))*w2) * Abs(s**w3)**w4 < 0",
        "p - cos(Abs(periodic_argument(polar_lift(s)**w1*w5, q))*w2 )*Abs(s**w3)**w4 < 0",
    ]
    .map(pattern);
    for c in conjuncts(&to_cnf(conds, false, false)) {
        let mut a_ = s::infinity();
        let mut aux_ = Vec::new();
        for mut d in disjuncts(&c) {
            if d.is_Relational() && d.arg(1).free_symbols().contains(sd) {
                d = reversed(&d);
            }
            if matches!(d.cls(), C::GreaterThan | C::StrictGreaterThan) {
                d = reversedsign(&d);
            }
            // (an empty match is false)
            let first = patterns
                .iter()
                .find_map(|pat| d.match_(pat).filter(|m| !m.is_empty()));
            if let Some(m) = &first
                && yes(got(m, q).is_positive())
                && got(m, w2) / got(m, p) == s::pi() / 2
            {
                d = ops::lt(&-re(&(sd + got(m, w3))), &s::zero());
            }
            let m = positive
                .iter()
                .find_map(|pat| d.match_(pat).filter(|m| !m.is_empty()));
            if let Some(m) = &m
                && [w1, w2, w3, w4, w5]
                    .iter()
                    .all(|w| yes(got(m, w).is_positive()))
            {
                d = ops::gt(&re(sd), got(m, p));
            }
            let d_ = replace_re(&d, &|x| x.expand(true, &Hints::default()).as_real_imag().0)
                .subs(&re(sd), t);
            if !d.is_Relational() || matches!(rel_op(&d), "==" | "!=") || d_.has(sd) || !d_.has(t) {
                aux_.push(d);
                continue;
            }
            let soln = hooks::solve_inequality(&d_, t);
            if !soln.is_Relational() || matches!(rel_op(&soln), "==" | "!=") {
                aux_.push(d);
                continue;
            }
            if lts(&soln) == *t {
                return None;
            }
            a_ = min(vec![lts(&soln), a_]);
        }
        if a_.is_cls(C::Infinity) {
            aux = and(vec![aux, or(aux_)]);
        } else {
            a = max(vec![a_, a]);
        }
    }
    if aux.is_Relational() {
        aux = canonical(&aux);
    }
    Some((a, aux))
}

// ---------------------------------------------------------------------------
// the table

/// `_laplace_deep_collect(f, t)`: collects arguments, so that anything like
/// `f(w*t-1*t-c)` will be written as `f((w-1)*t-c)` and can match
/// `f(a*t+b)`.
pub fn laplace_deep_collect(f: &Expr, t: &Expr) -> Expr {
    if !f.is_a(Tag::Expr) {
        return f.clone();
    }
    if let Some(p) = hooks::as_poly_as_expr(f, t) {
        return p;
    }
    f.func(
        f.args()
            .iter()
            .map(|a| laplace_deep_collect(a, t))
            .collect(),
    )
}

/// The rules of `_laplace_build_rules()` with their patterns made. The
/// replacements are made when a rule applies.
struct Built {
    t: Expr,
    s: Expr,
    wilds: Vec<(&'static str, Expr)>,
    /// `t_dom`, unless it has a class that this crate does not have yet:
    /// then no expression can match it.
    patterns: Vec<Option<Expr>>,
}

impl Built {
    fn vars(&self) -> Vec<(&'static str, &Expr)> {
        self.wilds.iter().map(|(n, w)| (*n, w)).collect()
    }
}

/// The classes of the special functions in the patterns.
const SPECIAL: [&str; 5] = ["erf", "besselj", "besseli", "bessely", "besselk"];

/// `_laplace_build_rules()`, made once, as SymPy does.
fn build_rules() -> Rc<Built> {
    thread_local! {
        static BUILT: Rc<Built> = {
            // (the indices only have to differ from every other Dummy's)
            let t = dummy_with_index("t", i64::MAX as u64 - 200, &[]);
            let s = dummy_with_index("s", i64::MAX as u64 - 199, &[]);
            let mut wilds = vec![("t", t.clone()), ("s", s.clone())];
            for n in ["a", "b", "n", "tau", "omega"] {
                wilds.push((n, wild_without(n, &t)));
            }
            let mut built = Built { t, s, wilds, patterns: vec![] };
            built.patterns = LAPLACE_RULES
                .iter()
                .map(|r| {
                    let missing = SPECIAL
                        .iter()
                        .any(|c| r.t_dom.contains(c) && !hooks::has_class(c));
                    (!missing).then(|| pyexpr::expr(r.t_dom, &built.vars()))
                })
                .collect();
            Rc::new(built)
        };
    }
    BUILT.with(Rc::clone)
}

/// `_laplace_apply_simple_rules(f, t, s)`: applies all simple rules and
/// returns the result if one of them gives a result.
fn apply_simple_rules(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let built = build_rules();
    let vars = built.vars();
    let prep_f = laplace_deep_collect(&f.subs(t, &built.t), &built.t);
    for (rule, pattern) in LAPLACE_RULES.iter().zip(&built.patterns) {
        let Some(ma) = pattern.as_ref().and_then(|p| prep_f.match_(p)) else {
            continue;
        };
        // (`if ma:`; the pattern `t` has no wilds, so its match is empty
        // and the rule never applies)
        if ma.is_empty() {
            continue;
        }
        // This may happen if the time function has imaginary
        // numbers in it. Then we give up.
        let check = pyexpr::expr(rule.check, &vars);
        let Some(c) = catch_kind(ErrorKind::TypeError, || check.xreplace(&ma)) else {
            continue;
        };
        if c == s::true_() {
            if rule.s_dom == "0" {
                // (the table has Python's 0 there, not SymPy's)
                raise(
                    ErrorKind::AttributeError,
                    "'int' object has no attribute 'xreplace'",
                );
            }
            let s_dom = pyexpr::expr(rule.s_dom, &vars);
            let plane = pyexpr::expr(rule.plane, &vars);
            return Some((
                s_dom.xreplace(&ma).subs(&built.s, sv),
                plane.xreplace(&ma),
                s::true_(),
            ));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// the program rules

/// `_laplace_rule_timescale(f, t, s)`: `f(a*t)` for a positive `a`.
fn rule_timescale(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let a = wild_without("a", t);
    let g = wild_function("g", Some(NargsArg::Int(1)));
    let ma1 = f.match_(&g).filter(|m| !m.is_empty())?;
    let g = got(&ma1, &g);
    let ma2 = collected(g.arg(0), t).match_(&(&a * t))?;
    let k = got(&ma2, &a);
    if !yes(k.is_positive()) || is(k, 1) {
        return None;
    }
    // rule: time scaling (4.1.4)
    let scaled = s::one() / k * g.func(vec![t.clone()]);
    Some(laplace_transform_(&scaled, t, &(sv / k), false))
}

/// `_laplace_rule_heaviside(f, t, s)`: time-shifted Heaviside step
/// functions.
fn rule_heaviside(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let a = wild_without("a", t);
    let (y, g) = (wild("y", &[]), wild("g", &[]));
    let ma1 = f.match_(&(heaviside(y.clone()) * &g))?;
    let (y, g) = (got(&ma1, &y), got(&ma1, &g));
    if let Some(ma2) = y.match_(&(t - &a)) {
        let k = got(&ma2, &a);
        if yes(k.is_positive()) {
            // rule: time shift (4.1.4)
            let (r, pr, cr) = laplace_transform_(&g.subs(t, &(t + k)), t, sv, false);
            return Some((exp(&(-k * sv)) * r, pr, cr));
        }
        if yes(k.is_negative()) {
            // rule: Heaviside factor; negative time shift (4.1.4)
            return Some(laplace_transform_(g, t, sv, false));
        }
    }
    if let Some(ma2) = y.match_(&(&a - t)) {
        let k = got(&ma2, &a);
        if yes(k.is_positive()) {
            // rule: Heaviside window open
            let window = (s::one() - heaviside(t - k)) * g;
            return Some(laplace_transform_(&window, t, sv, false));
        }
        if yes(k.is_negative()) {
            // rule: Heaviside window closed
            return Some((s::zero(), s::zero(), s::true_()));
        }
    }
    None
}

/// `_laplace_rule_exp(f, t, s)`: a factor `exp(a*t)` shifts the frequency.
fn rule_exp(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let a = wild_without("a", t);
    let (y, z) = (wild("y", &[]), wild("z", &[]));
    let ma1 = f.match_(&(exp(&y) * &z))?;
    let ma2 = collected(got(&ma1, &y), t).match_(&(&a * t))?;
    // rule: multiply with exp (4.1.5)
    let k = got(&ma2, &a);
    let (r, pr, cr) = laplace_transform_(got(&ma1, &z), t, &(sv - k), false);
    Some((r, pr + re(k), cr))
}

/// `_laplace_rule_delta(f, t, s)`: the masking property of a factor
/// `DiracDelta(b*t-a)`.
fn rule_delta(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let (a, b) = (wild_without("a", t), wild_without("b", t));
    let (y, z) = (wild("y", &[]), wild("z", &[]));
    let ma1 = f.match_(&(call(C::DiracDelta, vec![y.clone()]) * &z))?;
    let (y, z) = (got(&ma1, &y), got(&ma1, &z));
    if z.has_cls(C::DiracDelta) {
        return None;
    }
    let everywhere = |r: Expr| Some((r, s::negative_infinity(), s::true_()));
    let zero = s::zero();
    if let Some(ma2) = collected(y, t).match_(&(&b * t - &a)) {
        // rule: multiply with DiracDelta
        let (a, b) = (got(&ma2, &a), got(&ma2, &b));
        let loc = a / b;
        if ops::ge(&re(&loc), &zero).truthy() && im(&loc) == zero {
            let mut f = exp(&(-a / b * sv)) * z;
            if has_any(&f, &[C::Sin, C::Cos]) {
                // Then it may be possible that a sinc() is present in the
                // term; let's try this:
                f = hooks::ratsimp(&f.rewrite("sinc"));
            }
            let (n, d) = f.as_numer_denom();
            let at = |e: Expr| e.subs(t, &(a / b));
            let (n, d) = (at(n), at(d));
            if d == zero {
                return None;
            }
            return everywhere(n / d / b);
        }
        return everywhere(zero);
    }
    if yes(y.is_polynomial(std::slice::from_ref(t))) {
        let ro = hooks::roots(y, t);
        if !ro.is_empty() && ro.iter().all(|(_, n)| *n == 1) {
            let slope = y.diff(t);
            let mut terms = Vec::new();
            for (x, _) in &ro {
                if im(x) == zero && ops::ge(&re(x), &zero).truthy() {
                    // (SymPy puts s, not x, for t in the other factor)
                    terms.push(exp(&(-x * sv)) * z.subs(t, sv) / slope.subs(t, x));
                }
            }
            return everywhere(add(terms));
        }
    }
    None
}

/// A term `k*exp(a*t)`, with the real and imaginary parts of `a`.
#[derive(Clone)]
struct Pole {
    k: Expr,
    a: Expr,
    re: Expr,
    im: Expr,
}

/// `_laplace_trig_split(fn)`: the product of the factors with trigonometric
/// and exponential functions, and the rest.
fn trig_split(f: &Expr) -> (Expr, Expr) {
    let mut trigs = vec![s::one()];
    let mut other = vec![s::one()];
    for term in f.mul_args() {
        if has_any(&term, &[C::Sin, C::Cos, C::Sinh, C::Cosh, C::Exp]) {
            trigs.push(term);
        } else {
            other.push(term);
        }
    }
    (mul(trigs), mul(other))
}

/// `_laplace_trig_expsum(f, t)`: `f` as terms `k*exp(a*t)`; `None` when
/// there are others.
fn trig_expsum(f: &Expr, t: &Expr) -> Option<Vec<Pole>> {
    let [c1, c0, p] = ["c1", "c0", "p"].map(|n| wild_without(n, t));
    let pattern = &p * exp(&(&c1 * t + &c0));
    let mut xm = Vec::new();
    let mut others = false;
    let x1 = f.rewrite("exp").expand(true, &Hints::default());
    for term in x1.add_args() {
        if !term.has(t) {
            let zero = s::zero;
            xm.push(Pole {
                k: term,
                a: zero(),
                re: zero(),
                im: zero(),
            });
            continue;
        }
        let term = laplace_deep_collect(&powsimp(&term, Combine::Exp), t);
        if let Some(r) = term.match_(&pattern) {
            let a = got(&r, &c1);
            xm.push(Pole {
                k: got(&r, &p) * exp(got(&r, &c0)),
                a: a.clone(),
                re: re(a),
                im: im(a),
            });
        } else {
            others = true;
        }
    }
    (!others).then_some(xm)
}

/// `n/d` for two polynomials in `s`, given by their coefficients (those of
/// `n` go through `_simpc` first).
fn ratio(nc: Vec<Expr>, dc: Vec<Expr>, sv: &Expr) -> Expr {
    // _simpc(coeffs)
    let nc: Vec<Expr> = nc
        .into_iter()
        .map(|c| {
            let (r, i) = c.as_real_imag();
            if r.has_cls(C::Im) {
                c.rewrite("cos")
            } else {
                (r + s::imaginary_unit() * i).rewrite("cos")
            }
        })
        .collect();
    let poly = |c: Vec<Expr>| {
        let n = c.len() as i64;
        add(c
            .into_iter()
            .zip(0..)
            .map(|(x, i)| x * sv.powi(n - 1 - i))
            .collect())
    };
    let n = poly(nc);
    n / poly(dc)
}

/// Evaluates coefficient formulas of the pole `t1` and the factors `k1`,
/// `k2`, `k3` of the poles that belong to it.
fn coeffs(codes: &[&'static str], t1: &Pole, k: &[(&str, &Expr)]) -> Vec<Expr> {
    let mut vars = vec![
        ("a", &t1.a),
        ("k0", &t1.k),
        ("a_r", &t1.re),
        ("a_i", &t1.im),
    ];
    vars.extend_from_slice(k);
    codes.iter().map(|c| pyexpr::expr(c, &vars)).collect()
}

fn quadpole(t1: &Pole, k1: &Expr, k2: &Expr, k3: &Expr, sv: &Expr) -> Expr {
    let k = [("k1", k1), ("k2", k2), ("k3", k3)];
    let nc = [
        "k0 + k1 + k2 + k3",
        "a*(k0 + k1 - k2 - k3) - 2*I*a_i*k1 + 2*I*a_i*k2",
        "a**2*(-k0 - k1 - k2 - k3) + a*(4*I*a_i*k0 + 4*I*a_i*k3) + 4*a_i**2*k0 + 4*a_i**2*k3",
        "a**3*(-k0 - k1 + k2 + k3) + \
         a**2*(4*I*a_i*k0 + 2*I*a_i*k1 - 2*I*a_i*k2 - 4*I*a_i*k3) + \
         a*(4*a_i**2*k0 - 4*a_i**2*k3)",
    ];
    let dc = [
        "S.One",
        "S.Zero",
        "2*a_i**2 - 2*a_r**2",
        "S.Zero",
        "a_i**4 + 2*a_i**2*a_r**2 + a_r**4",
    ];
    ratio(coeffs(&nc, t1, &k), coeffs(&dc, t1, &k), sv)
}

fn ccpole(t1: &Pole, k1: &Expr, sv: &Expr) -> Expr {
    let k = [("k1", k1)];
    let nc = ["k0 + k1", "-a*k0 - a*k1 + 2*I*a_i*k0"];
    let dc = ["S.One", "-2*a_r", "a_i**2 + a_r**2"];
    ratio(coeffs(&nc, t1, &k), coeffs(&dc, t1, &k), sv)
}

fn rspole(t1: &Pole, k2: &Expr, sv: &Expr) -> Expr {
    let k = [("k2", k2)];
    let nc = ["k0 + k2", "a*k0 - a*k2 - 2*I*a_i*k0"];
    let dc = ["S.One", "-2*I*a_i", "-a_i**2 - a_r**2"];
    ratio(coeffs(&nc, t1, &k), coeffs(&dc, t1, &k), sv)
}

fn sypole(t1: &Pole, k3: &Expr, sv: &Expr) -> Expr {
    let k = [("k3", k3)];
    let nc = ["k0 + k3", "a*(k0 - k3)"];
    let dc = ["S.One", "S.Zero", "-a**2"];
    ratio(coeffs(&nc, t1, &k), coeffs(&dc, t1, &k), sv)
}

/// `_laplace_trig_ltex(xm, t, s)`: the transform of the exponentials, with
/// complex conjugate and real symmetric poles taken together, and the
/// convergence plane.
fn trig_ltex(mut xm: Vec<Pole>, sv: &Expr) -> (Expr, Expr) {
    let mut results = Vec::new();
    let mut planes = Vec::new();
    while let Some(t1) = xm.pop() {
        let (mut i_imagsym, mut i_realsym, mut i_pointsym) = (None, None, None);
        // The following code checks all remaining poles. If t1 is a pole at
        // a+b*I, then we check for a-b*I, -a+b*I, and -a-b*I, and
        // assign the respective indices to i_imagsym, i_realsym, i_pointsym.
        // -a-b*I / i_pointsym only applies if both a and b are != 0.
        let (re_nonzero, im_nonzero) = (!is(&t1.re, 0), !is(&t1.im, 0));
        for (i, x) in xm.iter().enumerate() {
            let real_eq = t1.re == x.re;
            let realsym = t1.re == -&x.re;
            let imag_eq = t1.im == x.im;
            let imagsym = t1.im == -&x.im;
            if realsym && imagsym && re_nonzero && im_nonzero {
                i_pointsym = Some(i);
            } else if realsym && imag_eq && re_nonzero {
                i_realsym = Some(i);
            } else if real_eq && imagsym && im_nonzero {
                i_imagsym = Some(i);
            }
        }

        // The next part looks for four possible pole constellations:
        // quad:   a+b*I, a-b*I, -a+b*I, -a-b*I
        // cc:     a+b*I, a-b*I (a may be zero)
        // quad:   a+b*I, -a+b*I (b may be zero)
        // point:  a+b*I, -a-b*I (a!=0 and b!=0 is needed, but that has been
        //                        asserted when finding i_pointsym above.)
        // If none apply, then t1 is a simple pole.
        match (i_imagsym, i_realsym, i_pointsym) {
            (Some(i), Some(r), Some(p)) => {
                results.push(quadpole(&t1, &xm[i].k, &xm[r].k, &xm[p].k, sv));
                planes.push(abs(&re(&t1.a)));
                // The three additional poles have now been used; to pop them
                // easily we have to do it from the back.
                let mut indices = [i, r, p];
                indices.sort_by(|a, b| b.cmp(a));
                for i in indices {
                    xm.remove(i);
                }
            }
            (Some(i), _, _) => {
                results.push(ccpole(&t1, &xm.remove(i).k, sv));
                planes.push(t1.re);
            }
            (_, Some(i), _) => {
                results.push(rspole(&t1, &xm.remove(i).k, sv));
                planes.push(abs(&t1.re));
            }
            (_, _, Some(i)) => {
                results.push(sypole(&t1, &xm.remove(i).k, sv));
                planes.push(abs(&t1.re));
            }
            _ => {
                results.push(&t1.k / (sv - &t1.a));
                planes.push(t1.re);
            }
        }
    }
    (add(results), max(planes))
}

/// `_laplace_rule_trig(fn, t_, s)`: trigonometric factors, by splitting
/// everything into a sum of exponential functions.
fn rule_trig(f: &Expr, t_: &Expr, sv: &Expr) -> Option<Transform> {
    let t = dummy(Some("t"), &[(Fact::Real, true)]);
    if !has_any(f, &[C::Sin, C::Cos, C::Sinh, C::Cosh]) {
        return None;
    }
    let (f, g) = trig_split(&f.subs(t_, &t));
    // (terms that are no exponentials: not implemented in SymPy either)
    let xm = trig_expsum(&f, &t)?;
    if !g.has(&t) {
        let (r, p) = trig_ltex(xm, sv);
        return Some((g * r, p, s::true_()));
    }
    // Just transform `g` and make frequency-shifted copies
    let (big_g, g_plane, g_cond) = laplace_transform_(&g, &t, sv, false);
    let results = xm
        .iter()
        .map(|x| &x.k * big_g.subs(sv, &(sv - &x.a)))
        .collect();
    let planes = xm.iter().map(|x| &g_plane + re(&x.a)).collect();
    Some((add(results).subs(&t, t_), max(planes), g_cond))
}

/// `_laplace_rule_diff(f, t, s)`: derivatives in the time domain give
/// factors of `s` and initial conditions.
fn rule_diff(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let (a, n) = (wild_without("a", t), wild_without("n", t));
    let g = wild_function("g", None);
    let ma1 = f.match_(&(&a * derivative(&g, &[pair(t, &n)])))?;
    let (a, n, g) = (got(&ma1, &a), got(&ma1, &n), got(&ma1, &g));
    if !yes(n.is_integer()) || g.args().iter().filter(|z| z.has(t)).count() != 1 {
        return None;
    }
    // rule: time derivative (4.1.8)
    let Some(count) = n.as_int() else {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        )
    };
    let count = count
        .as_i64()
        .unwrap_or_else(|| not_ported("a derivative of a huge order"));
    let zero = s::zero();
    let d = (0..count)
        .map(|k| {
            let y = if k == 0 {
                g.subs(t, &zero)
            } else {
                derivative(g, &[pair(t, &Expr::integer(k))]).subs(t, &zero)
            };
            sv.pow(&(n - k - 1)) * y
        })
        .collect();
    let (r, pr, cr) = laplace_transform_(g, t, sv, false);
    Some((a * (sv.pow(n) * r - add(d)), pr, cr))
}

/// `_laplace_rule_sdiff(f, t, s)`: multiplications with polynomials in `t`
/// correspond to differentiation in the frequency domain.
fn rule_sdiff(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    if f.is_Mul() {
        let (pfac, ofac): (Vec<Expr>, Vec<Expr>) = f
            .mul_args()
            .into_iter()
            .partition(|x| yes(x.is_polynomial(std::slice::from_ref(t))));
        let prod = |v: Vec<Expr>| v.iter().fold(s::one(), |a, b| a * b);
        if !pfac.is_empty() {
            let pc = hooks::all_coeffs(&prod(pfac), t).expect("a polynomial");
            let n = pc.len();
            if n > 1 {
                let oex = prod(ofac);
                let (r_, p_, c_) = laplace_transform_(&oex, t, sv, false);
                let mut deri = vec![r_.clone()];
                let d1 = catch_kind(ErrorKind::ValueError, || -r_.diff(sv));
                let d1 = d1.filter(Expr::truthy);
                if r_.has_cls(C::LaplaceTransform) {
                    for k in 1..n as i64 {
                        let sign = if k % 2 == 0 { 1 } else { -1 };
                        let d = derivative(&r_, &[sv.clone(), Expr::integer(k)]);
                        deri.push(Expr::integer(sign) * d);
                    }
                } else if let Some(d1) = &d1 {
                    deri.push(d1.clone());
                    for _ in 2..n {
                        deri.push(-deri.last().expect("two").diff(sv));
                    }
                }
                if d1.is_some() {
                    let terms = (0..n).map(|k| &pc[n - k - 1] * &deri[k]).collect();
                    return Some((add(terms), p_, c_));
                }
            }
        }
    }
    // We still have to cover the possibility that there is a symbolic positive
    // integer exponent.
    let (n, g) = (wild_without("n", t), wild("g", &[]));
    let ma1 = f.match_(&(t.pow(&n) * &g))?;
    let n = got(&ma1, &n);
    if !yes(n.is_integer()) || !yes(n.is_positive()) {
        return None;
    }
    let (r_, p_, c_) = laplace_transform_(got(&ma1, &g), t, sv, false);
    let sign = s::negative_one().pow(n);
    Some((sign * diff(&r_, &[pair(sv, n)]), p_, c_))
}

/// `_laplace_expand(f, t, s)`: expands the argument with successively
/// stronger methods.
fn expand_(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    let all = Hints::default();
    let transform = |r: &Expr| Some(laplace_transform_(r, t, sv, false));
    let r = f.expand(false, &all);
    if r.is_Add() {
        return transform(&r);
    }
    let r = expand_mul(f, true);
    if r.is_Add() {
        return transform(&r);
    }
    let r = f.expand(true, &all);
    if r.is_Add() || r != *f {
        return transform(&r);
    }
    let r = expand_trig(f, true).expand(true, &all);
    if r.is_Add() {
        return transform(&r);
    }
    None
}

/// `_laplace_apply_prog_rules(f, t, s)`: applies all program rules and
/// returns the result if one of them gives a result.
fn apply_prog_rules(f: &Expr, t: &Expr, sv: &Expr) -> Option<Transform> {
    [
        rule_heaviside,
        rule_delta,
        rule_timescale,
        rule_exp,
        rule_trig,
        rule_diff,
        rule_sdiff,
    ]
    .iter()
    .find_map(|rule| rule(f, t, sv))
}

/// `_piecewise_to_heaviside(f, t)`: a Piecewise as an expression written
/// with Heaviside. It is not exact, but valid in the context of the Laplace
/// transform.
fn piecewise_to_heaviside(f: &Expr, t: &Expr) -> Expr {
    let one = |k: &Expr, v: &Expr| -> Repl { [(k.clone(), v.clone())].into_iter().collect() };
    if !yes(t.is_real()) {
        let r = dummy(Some("r"), &[(Fact::Real, true)]);
        return piecewise_to_heaviside(&f.xreplace(&one(t, &r)), &r).xreplace(&one(&r, t));
    }
    let x = piecewise_exclusive(f, false, true);
    let step = |c: &Expr| heaviside(gts(c) - lts(c));
    let lhs = |c: &Expr| crate::relational::lhs(c);
    let mut r = Vec::new();
    for pair in x.args() {
        let (f1, cond) = (pair.arg(0), pair.arg(1));
        // Here we do not need to do many checks because piecewise_exclusive
        // has a clearly predictable output. However, if any of the conditions
        // is not relative to t, this function just returns the input argument.
        if cond.is_Relational() && cond.args().contains(t) {
            if matches!(cond.cls(), C::Equality | C::Unequality) {
                // We do not cover this case; these would be single-point
                // exceptions that do not play a role in Laplace practice,
                // except if they contain Dirac impulses, and then we can
                // expect users to not try to use Piecewise for writing it.
                return f.clone();
            }
            r.push(step(cond) * f1);
        } else if cond.is_cls(C::Or) && cond.args().len() == 2 {
            // Or(t<2, t>4), Or(t>4, t<=2), ... in any order with any <= >=
            for c2 in cond.args() {
                if lhs(c2) != *t {
                    return f.clone();
                }
                r.push(step(c2) * f1);
            }
        } else if cond.is_cls(C::And) && cond.args().len() == 2 {
            // And(t>2, t<4), And(t>4, t<=2), ...  in any order with any <= >=
            let (mut c0, mut c1) = (cond.arg(0), cond.arg(1));
            if lhs(c0) != *t || lhs(c1) != *t {
                return f.clone();
            }
            if rel_op(c0).contains('>') {
                std::mem::swap(&mut c0, &mut c1);
            }
            r.push((step(c1) - heaviside(lts(c0) - gts(c0))) * f1);
        } else {
            return f.clone();
        }
    }
    add(r)
}

/// `_laplace_transform(fn, t_, s_, simplify=simplify)`: tries to apply all
/// known rules recursively, and if everything else fails, it tries to
/// integrate.
pub fn laplace_transform_(f: &Expr, t_: &Expr, s_: &Expr, simplify: bool) -> Transform {
    let delta_t = || call(C::DiracDelta, vec![t_.clone()]);
    let mut terms: Vec<(Expr, Expr)> = Vec::new();
    for ff in f.add_args() {
        let split = |e: &Expr| e.as_independent(&only(t_), Some(false));
        let (k, ft) = split(&ff);
        let rewritten = if hooks::has_named(&ft, "SingularityFunction") {
            ft.rewrite("Heaviside")
        } else if ft.is_cls(C::Piecewise) && !ft.has(&delta_t()) {
            piecewise_to_heaviside(&ft, t_)
        } else {
            terms.push((k, ft));
            continue;
        };
        for term in rewritten.add_args() {
            let (k1, f1) = split(&term);
            terms.push((&k * k1, f1));
        }
    }

    let unevaluated = |f: &Expr| (laplace(f, t_, s_), s::negative_infinity(), s::true_());
    let (mut terms_s, mut planes, mut conditions) = (Vec::new(), Vec::new(), Vec::new());
    for (k, mut ft) in terms {
        let (ri, pi, ci) = if hooks::has_named(&ft, "SingularityFunction") {
            unevaluated(&ft)
        } else {
            let step = heaviside(t_.clone());
            if ft.has(&step) && !ft.has(&delta_t()) {
                // For t>=0, Heaviside(t)=1 can be used, except if there is also
                // a DiracDelta(t) present, in which case removing Heaviside(t)
                // is unnecessary because _laplace_rule_delta can deal with it.
                ft = ft.subs(&step, &s::one());
            }
            let r = apply_simple_rules(&ft, t_, s_)
                .or_else(|| apply_prog_rules(&ft, t_, s_))
                .or_else(|| expand_(&ft, t_, s_));
            match r {
                Some(r) => r,
                // If there are undefined functions f(t) then integration is
                // unlikely to do anything useful so we skip it and given an
                // unevaluated LaplaceTransform.
                None if has_undefined_of(&ft, t_) => unevaluated(&ft),
                None => laplace_transform_integration(&ft, t_, s_, simplify)
                    .unwrap_or_else(|| unevaluated(&ft)),
            }
        };
        terms_s.push(k * ri);
        planes.push(pi);
        conditions.push(ci);
    }

    let mut result = add(terms_s);
    if simplify {
        result = hooks::simplify(&result, false);
    }
    (result, max(planes), and(conditions))
}
