//! `mpmath.quadts`: tanh-sinh quadrature on the `mp` context
//! (`mpmath/calculus/quadrature.py`), for one interval.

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
    static NODES: RefCell<HashMap<(i64, i64), Nodes>> = RefCell::new(HashMap::new());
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

/// `quadts(f, [a, b], error=1)`: the integral and its estimated error.
pub fn quadts(f: &mut dyn FnMut(&Value) -> Value, a: &Mpf, b: &Mpf) -> (Value, Mpf) {
    let prec = ctx::prec();
    // ctx.eps/8
    let epsilon = Value::Mpf(mpf_shift(&FONE, 1 - prec - 3));
    let max_degree = guess_degree(prec);
    let (v, err) = ctx::extraprec(20, || summation(f, a, b, prec, &epsilon, max_degree));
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
    f: &mut dyn FnMut(&Value) -> Value,
    a: &Mpf,
    b: &Mpf,
    prec: i64,
    epsilon: &Value,
    max_degree: i64,
) -> (Value, Value) {
    let zero = Value::Mpf(FZERO);
    if a == b {
        return (zero.clone(), zero);
    }
    // We get better accuracy by having 0 as an endpoint.
    let whole = *a == FNINF && *b == FINF;
    let mut g = |x: &Value| {
        if whole {
            let left = f(&ctx::neg(x));
            ctx::add(&left, &f(x))
        } else {
            f(x)
        }
    };
    let a = if whole { FZERO } else { a.clone() };
    let mut results: Vec<Value> = Vec::new();
    let mut err = zero.clone();
    for degree in 1..=max_degree {
        let nodes = get_nodes(&a, b, degree, prec);
        let result = sum_next(&mut g, &nodes, degree, results.last());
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
    // ctx.fdot((w, f(x)) for (x, w) in nodes)
    let (mut re, mut im) = (Vec::new(), Vec::new());
    let rnd = ctx::rounding();
    for (x, w) in nodes {
        let w = w.real();
        match f(x) {
            Value::Mpf(v) => re.push(mpf_mul(&w, &v, 0, rnd)),
            Value::Mpc((r, i)) => {
                re.push(mpf_mul(&w, &r, 0, rnd));
                im.push(mpf_mul(&w, &i, 0, rnd));
            }
        }
    }
    let total = mpf_sum(&re, ctx::prec(), rnd, false);
    let total = if im.is_empty() {
        Value::Mpf(total)
    } else {
        Value::Mpc((total, mpf_sum(&im, ctx::prec(), rnd, false)))
    };
    ctx::mul(&h, &ctx::add(&s, &total))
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
fn get_nodes(a: &Mpf, b: &Mpf, degree: i64, prec: i64) -> Nodes {
    ctx::workprec(prec + 20, || {
        let cached = NODES.with_borrow(|n| n.get(&(degree, prec)).cloned());
        let nodes = cached.unwrap_or_else(|| {
            let nodes = Rc::new(calc_nodes(degree, prec));
            NODES.with_borrow_mut(|n| {
                if n.len() >= CACHED_NODES {
                    n.clear();
                }
                n.insert((degree, prec), nodes.clone());
            });
            nodes
        });
        transform_nodes(&nodes, a, b)
    })
}

/// `QuadratureRule.transform_nodes`: rescale nodes for `[-1, 1]` to a
/// general interval `[a, b]`.
fn transform_nodes(nodes: &Nodes, a: &Mpf, b: &Mpf) -> Nodes {
    let one = Value::Mpf(FONE);
    let (av, bv) = (Value::Mpf(a.clone()), Value::Mpf(b.clone()));
    if *a == rsympy_mpf::FNONE && *b == FONE {
        return nodes.clone();
    }
    let half = Value::Mpf(rsympy_mpf::FHALF);
    let infinite = |x: &Mpf| *x == FINF || *x == FNINF;
    let each = |g: &dyn Fn(&Value, &Value) -> (Value, Value)| -> Nodes {
        Rc::new(nodes.iter().map(|(x, w)| g(x, w)).collect())
    };
    if !infinite(a) && !infinite(b) {
        // Simple linear change of variables
        let c = div(&ctx::sub(&bv, &av), &int(2));
        let d = div(&ctx::add(&bv, &av), &int(2));
        return each(&|x, w| (ctx::add(&d, &ctx::mul(&c, x)), ctx::mul(&c, w)));
    }
    // w * (half*u**2)
    let weight = |u: &Value, w: &Value| ctx::mul(w, &ctx::mul(&half, &square(u)));
    let u = |x: &Value| div(&int(2), &ctx::add(x, &one));
    if *a == FNINF && *b == FINF {
        unreachable!("summation folds the whole line onto (0, inf)")
    } else if *a == FNINF {
        let b1 = ctx::add(&bv, &one);
        each(&|x, w| {
            let u = u(x);
            (ctx::sub(&b1, &u), weight(&u, w))
        })
    } else if *b == FINF {
        let a1 = ctx::sub(&av, &one);
        each(&|x, w| {
            let u = u(x);
            (ctx::add(&a1, &u), weight(&u, w))
        })
    } else {
        // a == inf or b == -inf
        if *a == FINF && *b == FNINF {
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
