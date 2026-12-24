//! `mpmath.quadts` and `quadgl`: tanh-sinh and Gauss-Legendre quadrature on
//! the `mp` context (`mpmath/calculus/quadrature.py`), for one interval; and
//! `quadosc`, for oscillating functions on an infinite one.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use rsympy_mpf::ctx::{self, Num, Value};
use rsympy_mpf::{FINF, FNINF, FONE, FZERO, Mpf, mpf_mul, mpf_pi, mpf_shift, mpf_sum};
use rsympy_num::Int;

use crate::error::{not_ported, raise_ctx};

type Nodes = Rc<Vec<(Value, Value)>>;

/// Nodes kept from earlier calls (`QuadratureRule.standard_cache`).
const CACHED_NODES: usize = 64;

thread_local! {
    static NODES: RefCell<HashMap<(Rule, i64, i64), Nodes>> = RefCell::new(HashMap::new());
}

/// The quadrature rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Rule {
    TanhSinh,
    GaussLegendre,
}

fn ok<T>(r: ctx::CtxResult<T>) -> T {
    r.unwrap_or_else(|e| raise_ctx(e))
}

fn int(n: i64) -> Value {
    ctx::convert_int(&Int::from(n))
}

fn div(a: &Value, b: &Value) -> Value {
    ok(ctx::div(a, b))
}

fn exp(x: &Value) -> Value {
    ok(ctx::builtin(ctx::Builtin::Exp, x))
}

fn square(x: &Value) -> Value {
    ok(ctx::pow_int(x, &Int::from(2)))
}

/// Whether `x` is the real number `y`.
fn is(x: &Value, y: &Mpf) -> bool {
    matches!(x, Value::Mpf(x) if x == y)
}

/// `quadts(f, [a, b], error=1)`: the integral and its estimated error.
pub fn quadts(f: &mut dyn FnMut(&Value) -> Value, a: &Value, b: &Value) -> (Value, Mpf) {
    quad(Rule::TanhSinh, f, a, b)
}

/// `quadgl(f, [a, b])`.
fn quadgl(f: &mut dyn FnMut(&Value) -> Value, a: &Value, b: &Value) -> Value {
    quad(Rule::GaussLegendre, f, a, b).0
}

/// `quadosc(f, [a, b], period=period)`.
pub fn quadosc(f: &mut dyn FnMut(&Value) -> Value, a: &Mpf, b: &Mpf, period: &Mpf) -> Value {
    if *a == FNINF && *b == FINF {
        let s1 = quadosc(f, a, &FZERO, period);
        let s2 = quadosc(f, &FZERO, b, period);
        return ctx::add(&s1, &s2);
    }
    if *a == FNINF {
        let mut g = |x: &Value| f(&ctx::neg(x));
        let low = ctx::neg(&Value::Mpf(b.clone())).real();
        return quadosc(&mut g, &low, &FINF, period);
    }
    if *b != FINF {
        crate::error::raise(
            crate::error::ErrorKind::ValueError,
            "quadosc requires an infinite integration interval",
        );
    }
    let period = Value::Mpf(period.clone());
    // zeros(n) = n*period/2
    let zero = |n: i64| div(&ctx::mul_int(&period, &Int::from(n)), &int(2));
    let s = quadgl(f, &Value::Mpf(a.clone()), &zero(1));
    let mut term = |k: i64| match quadgl(f, &zero(k + 1), &zero(k + 2)) {
        Value::Mpf(v) => v,
        Value::Mpc(_) => not_ported("quadosc of a complex function"),
    };
    let rest = crate::evalf::nsum(&mut term);
    ctx::add(&s, &Value::Mpf(rest))
}

/// `quad(f, [a, b], error=1, method=rule)`.
fn quad(rule: Rule, f: &mut dyn FnMut(&Value) -> Value, a: &Value, b: &Value) -> (Value, Mpf) {
    let prec = ctx::prec();
    // ctx.eps/8
    let epsilon = Value::Mpf(mpf_shift(&FONE, 1 - prec - 3));
    let max_degree = guess_degree(prec);
    let (v, err) = ctx::extraprec(20, || {
        summation(rule, f, a, b, prec, &epsilon, max_degree)
    });
    (ctx::pos(&v), err.real())
}

/// `QuadratureRule.guess_degree(prec)`.
fn guess_degree(prec: i64) -> i64 {
    let ratio = ok(ctx::convert(&Num::Float(prec as f64 / 30.0)));
    let g = ok(ctx::log(&ratio, Some(&int(2))));
    let g = if ok(ctx::gt(&g, &int(0))) { g } else { int(0) };
    // Expected degree, and a reasonable "worst case"
    truncate(&ctx::add(&int(4), &g)) + 2
}

/// `int(x)` for a small mpf.
fn truncate(x: &Value) -> i64 {
    rsympy_mpf::to_int(&x.real(), None)
        .ok()
        .and_then(|n| n.as_i64())
        .unwrap_or_else(|| not_ported("quadts: a degree or error out of range"))
}

/// `QuadratureRule.summation` for the points `[a, b]`.
fn summation(
    rule: Rule,
    f: &mut dyn FnMut(&Value) -> Value,
    a: &Value,
    b: &Value,
    prec: i64,
    epsilon: &Value,
    max_degree: i64,
) -> (Value, Value) {
    let zero = Value::Mpf(FZERO);
    if a == b {
        return (zero.clone(), zero);
    }
    // We get better accuracy by having 0 as an endpoint.
    let whole = is(a, &FNINF) && is(b, &FINF);
    let mut g = |x: &Value| {
        if whole {
            let left = f(&ctx::neg(x));
            ctx::add(&left, &f(x))
        } else {
            f(x)
        }
    };
    let a = if whole { zero.clone() } else { a.clone() };
    let mut results: Vec<Value> = Vec::new();
    let mut err = zero.clone();
    for degree in 1..=max_degree {
        let nodes = get_nodes(rule, &a, b, degree, prec);
        let result = match rule {
            Rule::TanhSinh => sum_next(&mut g, &nodes, degree, results.last()),
            Rule::GaussLegendre => fdot(&mut g, &nodes),
        };
        results.push(result);
        if degree > 1 {
            err = estimate_error(&results, prec, epsilon);
            if ok(ctx::le(&err, epsilon)) {
                break;
            }
        }
    }
    let result = results.last().expect("a degree");
    (ctx::add(&zero, result), ctx::add(&zero, &err))
}

/// `TanhSinh.sum_next`: half of the abscissas at degree `m` are precisely
/// the abscissas from degree `m-1`, whose sum is reused.
fn sum_next(
    f: &mut dyn FnMut(&Value) -> Value,
    nodes: &[(Value, Value)],
    degree: i64,
    previous: Option<&Value>,
) -> Value {
    let h = Value::Mpf(mpf_shift(&FONE, -degree));
    let s = match previous {
        Some(p) => div(p, &ctx::mul_int(&h, &Int::from(2))),
        None => Value::Mpf(FZERO),
    };
    ctx::mul(&h, &ctx::add(&s, &fdot(f, nodes)))
}

/// `ctx.fdot((w, f(x)) for (x, w) in nodes)`.
fn fdot(f: &mut dyn FnMut(&Value) -> Value, nodes: &[(Value, Value)]) -> Value {
    let (mut re, mut im) = (Vec::new(), Vec::new());
    let rnd = ctx::rounding();
    for (x, w) in nodes {
        let mul = |a: &Mpf, b: &Mpf| mpf_mul(a, b, 0, rnd);
        match (w, &f(x)) {
            (Value::Mpf(w), Value::Mpf(v)) => re.push(mul(w, v)),
            (Value::Mpf(w), Value::Mpc((r, i))) | (Value::Mpc((r, i)), Value::Mpf(w)) => {
                re.push(mul(w, r));
                im.push(mul(w, i));
            }
            (Value::Mpc((a, b)), Value::Mpc((r, i))) => {
                re.extend([mul(a, r), rsympy_mpf::mpf_neg(&mul(b, i), 0, rnd)]);
                im.extend([mul(a, i), mul(b, r)]);
            }
        }
    }
    let total = mpf_sum(&re, ctx::prec(), rnd, false);
    if im.is_empty() {
        Value::Mpf(total)
    } else {
        Value::Mpc((total, mpf_sum(&im, ctx::prec(), rnd, false)))
    }
}

/// `QuadratureRule.estimate_error(results, prec, epsilon)`. (`log(0)` is
/// `-inf`, not the `ValueError` the method prepares for.)
fn estimate_error(results: &[Value], prec: i64, _epsilon: &Value) -> Value {
    let last = |k: usize| &results[results.len() - k];
    if results.len() == 2 {
        return ctx::abs(&ctx::sub(&results[0], &results[1]));
    }
    if ctx::eq(last(1), last(2)) && ctx::eq(last(2), last(3)) {
        return Value::Mpf(FZERO);
    }
    let digits = |k: usize| {
        let d = ctx::abs(&ctx::sub(last(1), last(k)));
        ok(ctx::log(&d, Some(&int(10))))
    };
    let (d1, d2) = (digits(2), digits(3));
    // min(0, max(D1**2/D2, 2*D1, D3)), as Python picks from its arguments
    let mut d4 = div(&square(&d1), &d2);
    for v in [ctx::mul_int(&d1, &Int::from(2)), int(-prec)] {
        if ok(ctx::gt(&v, &d4)) {
            d4 = v;
        }
    }
    let d4 = if ok(ctx::lt(&d4, &int(0))) {
        truncate(&d4)
    } else {
        0
    };
    ok(ctx::pow_int(&int(10), &Int::from(d4)))
}

/// `QuadratureRule.get_nodes(a, b, degree, prec)`.
fn get_nodes(rule: Rule, a: &Value, b: &Value, degree: i64, prec: i64) -> Nodes {
    ctx::workprec(prec + 20, || {
        let cached = NODES.with_borrow(|n| n.get(&(rule, degree, prec)).cloned());
        let nodes = cached.unwrap_or_else(|| {
            let nodes = Rc::new(match rule {
                Rule::TanhSinh => calc_nodes(degree, prec),
                Rule::GaussLegendre => legendre_nodes(degree, prec),
            });
            NODES.with_borrow_mut(|n| {
                if n.len() >= CACHED_NODES {
                    n.clear();
                }
                n.insert((rule, degree, prec), nodes.clone());
            });
            nodes
        });
        transform_nodes(&nodes, a, b)
    })
}

/// `QuadratureRule.transform_nodes`: rescale nodes for `[-1, 1]` to a
/// general interval `[a, b]`.
fn transform_nodes(nodes: &Nodes, a: &Value, b: &Value) -> Nodes {
    let one = Value::Mpf(FONE);
    if is(a, &rsympy_mpf::FNONE) && is(b, &FONE) {
        return nodes.clone();
    }
    let half = Value::Mpf(rsympy_mpf::FHALF);
    let infinite = |x: &Value| is(x, &FINF) || is(x, &FNINF);
    let each = |g: &dyn Fn(&Value, &Value) -> (Value, Value)| -> Nodes {
        Rc::new(nodes.iter().map(|(x, w)| g(x, w)).collect())
    };
    if !infinite(a) && !infinite(b) {
        // Simple linear change of variables
        let c = div(&ctx::sub(b, a), &int(2));
        let d = div(&ctx::add(b, a), &int(2));
        return each(&|x, w| (ctx::add(&d, &ctx::mul(&c, x)), ctx::mul(&c, w)));
    }
    // w * (half*u**2)
    let weight = |u: &Value, w: &Value| ctx::mul(w, &ctx::mul(&half, &square(u)));
    let u = |x: &Value| div(&int(2), &ctx::add(x, &one));
    if is(a, &FNINF) && is(b, &FINF) {
        unreachable!("summation folds the whole line onto (0, inf)")
    } else if is(a, &FNINF) {
        let b1 = ctx::add(b, &one);
        each(&|x, w| {
            let u = u(x);
            (ctx::sub(&b1, &u), weight(&u, w))
        })
    } else if is(b, &FINF) {
        let a1 = ctx::sub(a, &one);
        each(&|x, w| {
            let u = u(x);
            (ctx::add(&a1, &u), weight(&u, w))
        })
    } else {
        // a == inf or b == -inf
        if is(a, &FINF) && is(b, &FNINF) {
            not_ported("quadts from oo to -oo");
        }
        let nodes = transform_nodes(nodes, b, a);
        Rc::new(
            nodes
                .iter()
                .map(|(x, w)| (x.clone(), ctx::neg(w)))
                .collect(),
        )
    }
}

/// `TanhSinh.calc_nodes(degree, prec)`.
fn calc_nodes(degree: i64, prec: i64) -> Vec<(Value, Value)> {
    ctx::extraprec(20, || {
        let one = Value::Mpf(FONE);
        let two = int(2);
        let tol = Value::Mpf(mpf_shift(&FONE, -prec - 10));
        let pi = Value::Mpf(mpf_pi(ctx::prec(), ctx::rounding()));
        let pi4 = div(&pi, &int(4));
        let mut nodes = Vec::new();
        // We work in steps h = 1/2^n, with the first point offset so that
        // we can reuse the sum from the previous degree
        let t0 = Value::Mpf(mpf_shift(&FONE, -degree));
        let h = if degree == 1 {
            nodes.push((Value::Mpf(FZERO), div(&pi, &two)));
            t0.clone()
        } else {
            ctx::mul_int(&t0, &Int::from(2))
        };
        // Since h is fixed, we can compute the next exponential
        // by simply multiplying by exp(h)
        let expt0 = exp(&t0);
        let mut a = ctx::mul(&pi4, &expt0);
        let mut b = div(&pi4, &expt0);
        let udelta = exp(&h);
        let urdelta = div(&one, &udelta);
        for _ in 0..=20 * (1i64 << degree) {
            // c = exp(pi/2 * sinh(t))
            let c = exp(&ctx::sub(&a, &b));
            let d = div(&one, &c);
            let co = div(&ctx::add(&c, &d), &two);
            let si = div(&ctx::sub(&c, &d), &two);
            let x = div(&si, &co);
            let w = div(&ctx::add(&a, &b), &square(&co));
            let diff = ctx::abs(&ctx::sub(&x, &one));
            if ok(ctx::le(&diff, &tol)) {
                break;
            }
            nodes.push((x.clone(), w.clone()));
            nodes.push((ctx::neg(&x), w));
            a = ctx::mul(&a, &udelta);
            b = ctx::mul(&b, &urdelta);
        }
        nodes
    })
}

/// `GaussLegendre.calc_nodes(degree, prec)`.
fn legendre_nodes(degree: i64, prec: i64) -> Vec<(Value, Value)> {
    // It is important that the epsilon is set lower than the
    // "real" epsilon
    let epsilon = Value::Mpf(mpf_shift(&FONE, -prec - 8));
    // Fairly high precision might be required for accurate
    // evaluation of the roots
    ctx::workprec(prec * 3 / 2, || {
        let zero = Value::Mpf(FZERO);
        let one = Value::Mpf(FONE);
        let by_int = |x: &Value, n: i64| ctx::mul_int(x, &Int::from(n));
        if degree == 1 {
            let x = ok(ctx::builtin(ctx::Builtin::Sqrt, &div(&int(3), &int(5))));
            let w = div(&int(5), &int(9));
            return vec![
                (ctx::neg(&x), w.clone()),
                (zero, div(&int(8), &int(9))),
                (x, w),
            ];
        }
        let mut nodes = Vec::new();
        let n = 3 * (1i64 << (degree - 1));
        for j in 1..n / 2 + 1 {
            // Asymptotic formula for the roots
            let start = (std::f64::consts::PI * (j as f64 - 0.25) / (n as f64 + 0.5)).cos();
            let mut r = ok(ctx::convert(&Num::Float(start)));
            // Newton iteration
            let t4 = loop {
                let (mut t1, mut t2) = (one.clone(), zero.clone());
                // Evaluates the Legendre polynomial using its defining
                // recurrence relation
                for j1 in 1..=n {
                    let up = ctx::mul(&by_int(&r, 2 * j1 - 1), &t1);
                    let up = ctx::sub(&up, &by_int(&t2, j1 - 1));
                    (t2, t1) = (t1, div(&up, &int(j1)));
                }
                let t4 = by_int(&ctx::sub(&ctx::mul(&r, &t1), &t2), n);
                let t4 = div(&t4, &ctx::sub(&square(&r), &one));
                let a = div(&t1, &t4);
                r = ctx::sub(&r, &a);
                if ok(ctx::lt(&ctx::abs(&a), &epsilon)) {
                    break t4;
                }
            };
            let w = div(
                &int(2),
                &ctx::mul(&ctx::sub(&one, &square(&r)), &square(&t4)),
            );
            nodes.push((r.clone(), w.clone()));
            nodes.push((ctx::neg(&r), w));
        }
        nodes
    })
}
