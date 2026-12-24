//! `sympy.concrete.guess`: guessing sequences and generating functions.

use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::{denom, py_lt};
use crate::functions::exp;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;

use super::{Limit, limit3};

fn zero() -> Rational {
    Rational::from(0)
}

fn div(a: &Rational, b: &Rational) -> Rational {
    a.div(b).expect("a nonzero divisor")
}

/// `l[i]`.
fn at(l: &[Rational], i: usize) -> &Rational {
    l.get(i)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `find_simple_recurrence_vector(l)`: the coefficients of a linear
/// recurrence of the numbers `l`; `[0]` when there is none that is short
/// enough.
pub fn find_simple_recurrence_vector(l: &[Rational]) -> Vec<Int> {
    let mut l = l.to_vec();
    let (mut q1, mut q2) = (vec![zero()], vec![Rational::from(1)]);
    let mut b = 0;
    let z = l.len() >> 1;
    while q2.len() <= z {
        while at(&l, b).is_zero() {
            b += 1;
            if b == l.len() {
                let mut c = q2.iter().fold(Int::ONE, |c, x| Int::lcm(&c, x.denom()));
                if q2[0].is_negative() {
                    c = -c;
                }
                let c = Rational::from_int(c);
                return q2.iter().map(|x| (x * &c).numer().clone()).collect();
            }
        }
        let a = div(&Rational::from(1), &l[b]);
        let mut m = vec![a.clone()];
        for k in b + 1..l.len() {
            let sum = (b..k).fold(zero(), |t, j| &t + &(&l[j + 1] * &m[k - j - 1]));
            m.push(&-&sum * &a);
        }
        l = m;
        let mut m = vec![zero(); q2.len().max(b + q1.len())];
        for (k, q) in q2.iter().enumerate() {
            m[k] = &a * q;
        }
        for (k, q) in q1.iter().enumerate() {
            m[k + b] = &m[k + b] + q;
        }
        while m.last().expect("a nonzero item").is_zero() {
            m.pop(); // because trailing zeros can occur
        }
        (q1, q2, b) = (q2, m, 1);
    }
    vec![Int::ZERO]
}

/// `find_simple_recurrence(v, A, N)`, with `a` for calling `A`.
pub fn find_simple_recurrence(v: &[Rational], a: &dyn Fn(Expr) -> Expr, n_: &Expr) -> Expr {
    let p = find_simple_recurrence_vector(v);
    let n = p.len() as i64;
    if n <= 1 {
        return s::zero();
    }
    crate::add::add(
        p.iter()
            .enumerate()
            .map(|(k, c)| a(n_ + n - 1 - k as i64) * Expr::integer(c.clone()))
            .collect(),
    )
}

/// `rationalize(x, maxcoeff)`: a rational number near `x`, from its
/// continued fraction.
pub fn rationalize(x: &Expr, maxcoeff: &Expr) -> Expr {
    let floor = |x: &Expr| crate::functions::call(C::Floor, vec![x.clone()]);
    let (mut p0, mut p1) = (s::zero(), s::one());
    let (mut q0, mut q1) = (s::one(), s::zero());
    let mut x = x.clone();
    let mut a = floor(&x);
    while py_lt(&a, maxcoeff) || py_eq(&q1, &s::zero()) {
        let p = &a * &p1 + p0;
        let q = &a * &q1 + q0;
        (p0, p1) = (p1, p);
        (q0, q1) = (q1, q);
        if py_eq(&x, &a) {
            break;
        }
        x = ops::reflected::div(&s::one(), &(x - &a));
        a = floor(&x);
    }
    p1 / q1
}

/// `sum(c[k]*X**k for k in range(len(c)))`.
fn power_sum(c: impl Iterator<Item = Expr>, x: &Expr) -> Expr {
    c.enumerate()
        .fold(s::zero(), |t, (k, c)| t + c * x.powi(k as i64))
}

/// `guess_generating_function_rational(v, X)`.
pub fn guess_generating_function_rational(v: &[Rational], x: &Expr) -> Option<Expr> {
    //   a) compute the denominator as q
    let q = find_simple_recurrence_vector(v);
    let n = q.len();
    if n <= 1 {
        return None;
    }
    //   b) compute the numerator as p
    let p = (0..v.len() >> 1).map(|i| {
        let sum = (0..n.min(i + 1)).fold(zero(), |t, k| {
            &t + &(&v[i - k] * &Rational::from_int(q[k].clone()))
        });
        Expr::from_rational(&sum)
    });
    Some(power_sum(p, x) / power_sum(q.iter().map(|c| Expr::integer(c.clone())), x))
}

/// The start of each kind of `guess_generating_function`: convolves `w`
/// with itself up to `maxsqrtn` times, until it has a rational generating
/// function `g`; then `g**Rational(1, d + 1)`.
fn guess_root(w: &[Rational], x: &Expr, maxsqrtn: i64) -> Option<Expr> {
    let mut t = vec![zero(); w.len()];
    if let Some(first) = t.first_mut() {
        *first = Rational::from(1);
    }
    for d in 0..maxsqrtn.max(1) {
        t = (0..w.len())
            .map(|n| (0..=n).fold(zero(), |s, i| &s + &(&t[n - i] * &w[i])))
            .collect();
        if let Some(g) = guess_generating_function_rational(&t, x).filter(Expr::truthy) {
            return Some(g.pow(&Expr::rational(1, d + 1)));
        }
    }
    None
}

/// The Taylor coefficients of `f'/f` for those of `f`.
fn log_derivative(v: &[Rational]) -> Vec<Rational> {
    let mut w: Vec<Rational> = Vec::new();
    for n in 0..v.len() - 1 {
        let sum = (0..n).fold(zero(), |t, i| &t + &(&w[n - i - 1] * &v[i + 1]));
        w.push(div(
            &(&(&v[n + 1] * &Rational::from(n as i64 + 1)) - &sum),
            &v[0],
        ));
    }
    w
}

/// `guess_generating_function(v, X, types, maxsqrtn)`: the generating
/// functions found, by their type.
pub fn guess_generating_function(
    v: &[Rational],
    x: &Expr,
    types: &[String],
    maxsqrtn: i64,
) -> PyDict<String, Expr> {
    let all = types.iter().any(|t| t == "all");
    let wanted = |t: &str| all || types.iter().any(|u| u == t);
    let mut result: PyDict<String, Expr> = PyDict::new();
    let keep = |result: &mut PyDict<String, Expr>, name: &str, w: &[Rational]| {
        if let Some(g) = guess_root(w, x, maxsqrtn) {
            result.insert(name.to_string(), g);
        }
    };
    let index = |i: usize| Rational::from(i as i64 + 1);
    // Transform sequence (division by factorial)
    let over_factorial = || -> Vec<Rational> {
        let mut f = Rational::from(1);
        v.iter()
            .enumerate()
            .map(|(i, k)| {
                f = &f * &Rational::from(i.max(1) as i64);
                div(k, &f)
            })
            .collect()
    };

    // Ordinary Generating Function (ogf)
    if wanted("ogf") {
        keep(&mut result, "ogf", v);
    }
    // Exponential Generating Function (egf)
    if wanted("egf") {
        keep(&mut result, "egf", &over_factorial());
    }
    // Logarithmic Generating Function (lgf)
    if wanted("lgf") {
        // Transform sequence (multiplication by (-1)^(n+1) / n)
        let w: Vec<Rational> = v
            .iter()
            .enumerate()
            .map(|(i, k)| {
                let w = div(k, &index(i));
                if i % 2 == 0 { w } else { -&w }
            })
            .collect();
        keep(&mut result, "lgf", &w);
    }
    // Hyperbolic logarithmic Generating Function (hlgf)
    if wanted("hlgf") {
        // Transform sequence (division by n+1)
        let w: Vec<Rational> = v
            .iter()
            .enumerate()
            .map(|(i, k)| div(k, &index(i)))
            .collect();
        keep(&mut result, "hlgf", &w);
    }
    // Logarithmic derivative of ordinary generating Function (lgdogf) and
    // of exponential generating Function (lgdegf)
    for (name, of) in [("lgdogf", "ogf"), ("lgdegf", "egf")] {
        let missing = |r: &PyDict<String, Expr>| r.get(of).is_none();
        if at(v, 0).is_zero() || !(wanted(name) || wanted(of) && missing(&result)) {
            continue;
        }
        // Transform sequence by computing f'(x)/f(x)
        // because log(f(x)) = integrate( f'(x)/f(x) )
        let w = if of == "ogf" {
            log_derivative(v)
        } else {
            log_derivative(&over_factorial())
        };
        keep(&mut result, name, &w);
        if let Some(g) = result.get(name).cloned()
            && missing(&result)
        {
            let integral = super::integral(&g, &[Limit::Expr(x.clone())]);
            result.insert(of.to_string(), exp(&integral.doit(&Default::default())));
        }
    }
    result
}

/// `rational_interpolate(data, degnum, X)` with `data` the pairs `(1, v[0])`,
/// `(2, v[1])`, ...
fn rational_interpolate(v: &[Rational], degnum: usize, x: &Expr) -> Expr {
    let data: Vec<(Expr, Expr)> = v
        .iter()
        .enumerate()
        .map(|(i, y)| (Expr::integer(i as i64 + 1), Expr::from_rational(y)))
        .collect();
    crate::polys::polyfuncs::rational_interpolate(&data, degnum, x)
}

/// `guess(l, all, evaluate, niter, variables)`.
pub fn guess(
    l: &[Rational],
    all: bool,
    evaluate: bool,
    niter: i64,
    variables: Option<&[Expr]>,
) -> Vec<Expr> {
    let count = l.len();
    if count > 0 && l[..count - 1].iter().any(Rational::is_zero) {
        return vec![];
    }
    let niter = niter.min(count as i64 - 1).max(0);
    let myprod = |f: &Expr, limit: Expr| {
        let limit = [Limit::Expr(limit)];
        if evaluate {
            super::products::product(f, &limit)
        } else {
            super::product(f, &limit)
        }
    };
    let symb: Vec<Expr> = match variables {
        Some(v) => v.to_vec(),
        None => (0..niter)
            .map(|i| crate::symbol::symbol(&format!("i{i}")))
            .collect(),
    };
    let mut l = l.to_vec();
    let mut g: Vec<Vec<Rational>> = Vec::new();
    let mut res = Vec::new();
    for (k, s_) in symb.iter().enumerate() {
        g.push(l.clone());
        let n = l.len();
        let last = l.last().expect("numbers");
        let mut r: Vec<Expr> = Vec::new();
        for i in (0..n.saturating_sub(2)).rev() {
            let ri = rational_interpolate(&l[..n - 1], i, s_);
            let at = |e: &Expr| e.subs(s_, &Expr::integer(n as i64));
            if !py_eq(&at(&denom(&ri)), &s::zero())
                && py_eq(&(at(&ri) - Expr::from_rational(last)), &s::zero())
                && !r.contains(&ri)
            {
                r.push(ri);
            }
        }
        if !r.is_empty() {
            for i in (0..k).rev() {
                r = r
                    .iter()
                    .map(|v| {
                        let limit = limit3(&symb[i + 1], &s::one(), &(&symb[i] - 1));
                        Expr::from_rational(&g[i][0]) * myprod(v, limit)
                    })
                    .collect();
            }
            if !all {
                return r;
            }
            res.extend(r);
        }
        l = (0..count - k - 1).map(|i| div(&l[i + 1], &l[i])).collect();
    }
    res
}
