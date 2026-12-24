//! `mpmath/calculus/quadrature.py`: the tanh-sinh `quad` and `quadsubdiv`,
//! and `sum_accurately` of `mpmath/ctx_base.py`.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ctx::{prec, set_prec, workprec};
use crate::pynum::*;

type Nodes = Rc<Vec<(N, N)>>;

thread_local! {
    /// `TanhSinh.standard_cache`: the nodes of a degree at a precision.
    static NODES: RefCell<HashMap<(i64, i64), Nodes>> = RefCell::new(HashMap::new());
}

/// `ctx.log1p(x)`.
pub fn log1p(x: &N) -> N {
    wrapped(|| {
        if !x.truthy() {
            return zero();
        }
        if mag(x) < -prec() {
            return x - 0.5 * x.pow(2);
        }
        ln(&fadd(&N::from(1), x, 2 * prec()))
    })
}

/// `ctx.expm1(x)`.
pub fn expm1(x: &N) -> N {
    wrapped(|| {
        if !x.truthy() {
            return zero();
        }
        if mag(x) < -prec() {
            return x + 0.5 * x.pow(2);
        }
        sum_accurately(|| [exp(x), N::from(-1)].into_iter(), 1)
    })
}

/// `ctx.powm1(x, y)`.
pub fn powm1(x: &N, y: &N) -> N {
    wrapped(|| {
        let w = x.pow(y) - one();
        if mag(&w) > -8 {
            return w;
        }
        if !w.truthy() {
            let unit = *x == 1 || *x == -1 || *x == j() || *x == -j();
            if !y.truthy() || (unit && isint(y)) {
                return w;
            }
        }
        let magy = mag(y);
        let lnx = ln(x);
        if magy + mag(&lnx) < -prec() {
            return &lnx * y + (&lnx * y).pow(2) / 2;
        }
        sum_accurately(|| [x.pow(y), N::from(-1)].into_iter(), 1)
    })
}

/// `ctx.log(x, b)`.
pub fn log(x: &N, b: i64) -> N {
    let (x, b) = workprec(prec() + 20, || (ln(x), ln(&N::from(b))));
    x / b
}

/// `ctx.sum_accurately(terms, check_step)`. (`terms` makes the generator.)
pub fn sum_accurately<I: Iterator<Item = N>>(terms: impl Fn() -> I, check_step: i64) -> N {
    let orig = prec();
    let mut extraprec = N::from(10);
    workprec(orig, || {
        loop {
            set_prec((orig + &extraprec + 5).small());
            let mut max_mag = ninf();
            let mut sum_mag = None;
            let mut s = zero();
            for (k, term) in terms().enumerate() {
                s = s + &term;
                if k as i64 % check_step == 0 && term.truthy() {
                    let term_mag = mag(&term);
                    max_mag = py_max(max_mag, term_mag.clone());
                    let m = mag(&s);
                    let stop = &m - &term_mag > prec();
                    sum_mag = Some(m);
                    if stop {
                        break;
                    }
                }
            }
            // (without a nonzero term, sum_mag has no value)
            let Some(sum_mag) = sum_mag else {
                not_ported("mpmath's sum_accurately without a nonzero term")
            };
            let cancellation = &max_mag - &sum_mag;
            if isnan(&cancellation) || cancellation < extraprec {
                return s;
            }
            extraprec = extraprec + py_min(N::from(prec()), cancellation);
        }
    })
}

/// Python's `min(a, b)`.
pub fn py_min(a: N, b: N) -> N {
    if b < a { b } else { a }
}

/// `TanhSinh.calc_nodes(degree, prec)`.
fn calc_nodes(degree: i64, wp: i64) -> Nodes {
    if let Some(v) = NODES.with(|c| c.borrow().get(&(degree, wp)).cloned()) {
        return v;
    }
    let v = workprec(wp + 40, || {
        let tol = ldexp(&N::from(1), -wp - 10);
        let pi4 = pi() / 4;
        // For simplicity, we work in steps h = 1/2^n, with the first point
        // offset so that we can reuse the sum from the previous degree
        let t0 = ldexp(&N::from(1), -degree);
        let mut nodes = vec![];
        let h = if degree == 1 {
            nodes.push((zero(), pi() / 2));
            t0.clone()
        } else {
            &t0 * 2
        };
        // exp(pi/4*exp(k*h)-pi/4*exp(-k*h)) by updating the inner exponentials
        let expt0 = exp(&t0);
        let mut a = &pi4 * &expt0;
        let mut b = &pi4 / &expt0;
        let udelta = exp(&h);
        let urdelta = 1 / &udelta;
        for _ in 0..=20 * (1i64 << degree) {
            let c = exp(&(&a - &b));
            let d = 1 / &c;
            let co = (&c + &d) / 2;
            let si = (&c - &d) / 2;
            let x = &si / &co;
            let w = (&a + &b) / co.pow(2);
            if (&x - 1).abs() <= tol {
                break;
            }
            nodes.push((x.clone(), w.clone()));
            nodes.push((-x, w));
            a = &a * &udelta;
            b = &b * &urdelta;
        }
        nodes
    });
    let v = Rc::new(v);
    NODES.with(|c| c.borrow_mut().insert((degree, wp), v.clone()));
    v
}

/// `get_nodes(a, b, degree, prec)`.
fn get_nodes(a: &N, b: &N, degree: i64, wp: i64) -> Vec<(N, N)> {
    workprec(wp + 20, || {
        let nodes = calc_nodes(degree, wp);
        let (a, b) = (a.conv(), b.conv());
        if a == -1 && b == 1 {
            return nodes.to_vec();
        }
        if isinf(&a) || isinf(&b) {
            // (summation() replaces -oo, oo, but not oo, -oo)
            let negative = a == ninf();
            if negative && b != inf() {
                let b1 = &b + 1;
                return (nodes.iter())
                    .map(|(x, w)| {
                        let u = 2 / (x + one());
                        (&b1 - &u, w * (0.5 * one() * u.pow(2)))
                    })
                    .collect();
            }
            if negative {
                return (nodes.iter())
                    .map(|(x, w)| {
                        let px1 = one() - x * x;
                        let spx1 = px1.pow(-N::V((0.5 * one()).value()));
                        (x * &spx1, w * (&spx1 / &px1))
                    })
                    .collect();
            }
            if a != inf() && b != inf() && b != ninf() {
                not_ported("mpmath's quad between these points");
            }
            if b != inf() {
                let nodes = get_nodes(&b, &a, degree, wp);
                return nodes.into_iter().map(|(x, w)| (x, -w)).collect();
            }
            let a1 = &a - 1;
            return nodes
                .iter()
                .map(|(x, w)| {
                    let u = 2 / (x + one());
                    (&a1 + &u, w * (0.5 * one() * u.pow(2)))
                })
                .collect();
        }
        let c = (&b - &a) / 2;
        let d = (&b + &a) / 2;
        nodes.iter().map(|(x, w)| (&d + &c * x, &c * w)).collect()
    })
}

/// `estimate_error(results, prec, epsilon)`.
fn estimate_error(results: &[N], wp: i64) -> N {
    let n = results.len();
    if n == 2 {
        return (&results[0] - &results[1]).abs();
    }
    let (r1, r2, r3) = (&results[n - 1], &results[n - 2], &results[n - 3]);
    if r1 == r2 && r2 == r3 {
        return zero();
    }
    let d1 = log(&(r1 - r2).abs(), 10);
    let d2 = log(&(r1 - r3).abs(), 10);
    let m = py_max(py_max(d1.pow(2) / &d2, 2 * &d1), N::from(-wp));
    mpf_int(10).pow(py_min(N::from(0), m).int())
}

/// `ctx.fdot(pairs)`.
pub fn fdot(pairs: &[(N, N)]) -> N {
    let (mut re, mut im) = (vec![], vec![]);
    let mut complex = false;
    for (a, b) in pairs {
        let (ar, br) = (a.is_real(), b.is_real());
        re.push(fmul(&a.re(), &b.re(), EXACT));
        if ar && br {
            continue;
        }
        complex = true;
        if ar {
            im.push(fmul(a, &b.im(), EXACT));
        } else if br {
            im.push(fmul(&a.im(), b, EXACT));
        } else {
            re.push(fneg(&fmul(&a.im(), &b.im(), EXACT), EXACT));
            im.push(fmul(&a.re(), &b.im(), EXACT));
            im.push(fmul(&a.im(), &b.re(), EXACT));
        }
    }
    let s = fsum(&re);
    if complex {
        N::from((s.raw_mpf(), fsum(&im).raw_mpf()))
    } else {
        s
    }
}

/// `rule.guess_degree(prec)`.
fn guess_degree(wp: i64) -> i64 {
    let g = log(&N::from(wp as f64 / 30.0), 2);
    (4 + py_max(N::from(0), g)).small() + 2
}

/// `rule.summation(f, points, prec, epsilon, max_degree)`.
fn summation(f: &dyn Fn(&N) -> N, points: &[N], wp: i64, epsilon: &N, m: i64) -> (N, N) {
    /// `f` after `f = lambda x: _f(-x) + _f(x)`, that many times.
    fn folded(f: &dyn Fn(&N) -> N, x: &N, times: usize) -> N {
        if times == 0 {
            return f(x);
        }
        folded(f, &-x, times - 1) + folded(f, x, times - 1)
    }
    let (mut total, mut total_err) = (zero(), zero());
    // (it stays for the intervals that follow)
    let mut folds = 0;
    for p in points.windows(2) {
        let (mut a, b) = (p[0].clone(), &p[1]);
        if a == *b {
            continue;
        }
        if a == ninf() && *b == inf() {
            folds += 1;
            a = zero();
        }
        let mut results: Vec<N> = vec![];
        let mut err = zero();
        for degree in 1..=m {
            let nodes = get_nodes(&a, b, degree, wp);
            // sum_next
            let h = mpf_int(2).pow(-degree);
            let s = match results.last() {
                Some(p) => p / (&h * 2),
                None => zero(),
            };
            let pairs: Vec<(N, N)> = (nodes.into_iter())
                .map(|(x, w)| (w, folded(f, &x, folds)))
                .collect();
            results.push(&h * (s + fdot(&pairs)));
            if degree > 1 {
                err = estimate_error(&results, wp);
                if err <= *epsilon {
                    break;
                }
            }
        }
        total = total + results.last().expect("a degree");
        total_err = total_err + err;
    }
    (total, total_err)
}

/// `ctx.quad(f, points, maxdegree=max_degree, error=True)`.
pub fn quad_error(f: &dyn Fn(&N) -> N, points: &[N], max_degree: Option<i64>) -> (N, N) {
    let wp = prec();
    let epsilon = eps() / 8;
    let m = max_degree.unwrap_or_else(|| guess_degree(wp));
    let (v, err) = workprec(wp + 20, || summation(f, points, wp, &epsilon, m));
    (v.pos(), err)
}

/// `ctx.quad(f, *points, maxdegree=max_degree)` in one, two or three variables.
pub fn quad_nd(f: &dyn Fn(&[N]) -> N, points: &[Vec<N>], max_degree: Option<i64>) -> N {
    let wp = prec();
    let epsilon = eps() / 8;
    let m = max_degree.unwrap_or_else(|| guess_degree(wp));
    fn inner(f: &dyn Fn(&[N]) -> N, fixed: &[N], points: &[Vec<N>], rule: (i64, &N, i64)) -> N {
        let Some((first, rest)) = points.split_first() else {
            return f(fixed);
        };
        let (wp, epsilon, m) = rule;
        let at = |x: &N| {
            let mut fixed = fixed.to_vec();
            fixed.push(x.clone());
            inner(f, &fixed, rest, rule)
        };
        summation(&at, first, wp, epsilon, m).0
    }
    workprec(wp + 20, || inner(f, &[], points, (wp, &epsilon, m))).pos()
}

/// `ctx.quad(f, points)`.
pub fn quad(f: &dyn Fn(&N) -> N, points: &[N]) -> N {
    quad_error(f, points, None).0
}

/// `ctx.quadsubdiv(f, interval)`.
pub fn quadsubdiv(f: &dyn Fn(&N) -> N, interval: &[N]) -> N {
    let mut queue: Vec<(N, N)> = interval
        .windows(2)
        .map(|p| (p[0].clone(), p[1].clone()))
        .collect();
    let maxintervals = 10 * prec();
    let mut count = 0;
    let tol = eps();
    workprec(prec() + 5, || {
        let mut total = zero();
        while let Some((a, b)) = queue.pop() {
            let (s, err) = quad_error(f, &[a.clone(), b.clone()], None);
            if err < tol || count > maxintervals {
                total = total + s;
                continue;
            }
            count += 1;
            let m = if b == inf() {
                py_max(&a + 1, 2 * &a)
            } else {
                &a + (&b - &a) / 2
            };
            queue.push((a, m.clone()));
            queue.push((m, b));
        }
        total
    })
    .pos()
}
