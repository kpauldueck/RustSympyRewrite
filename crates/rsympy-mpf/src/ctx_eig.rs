//! `mpmath/matrices/eigen.py`: `mp.eig` of a square matrix, by a reduction
//! to Hessenberg form and shifted QR steps.

// The loops go over row and column numbers, as mpmath's do.
#![allow(clippy::needless_range_loop)]

use crate::ctx::{self, CtxError, CtxResult, Value};
use crate::mpf::{FZERO, mpf_hypot, mpf_mul, mpf_neg, mpf_sum};
use crate::pynum::{N, attempt, ok, py_max, raise, sqrt};

/// `ctx.matrix`: a zero is never stored, and reads as an mpf.
#[derive(Clone)]
struct M {
    rows: usize,
    cols: usize,
    data: Vec<N>,
}

impl M {
    fn zeros(rows: usize, cols: usize) -> M {
        M {
            rows,
            cols,
            data: vec![N::V(Value::Mpf(FZERO)); rows * cols],
        }
    }

    fn eye(n: usize) -> M {
        let mut m = M::zeros(n, n);
        for i in 0..n {
            m.set(i, i, N::from(1));
        }
        m
    }

    fn at(&self, i: usize, j: usize) -> N {
        self.data[i * self.cols + j].clone()
    }

    fn set(&mut self, i: usize, j: usize, x: impl Into<N>) {
        let x = x.into().conv();
        self.data[i * self.cols + j] = if x.truthy() {
            x
        } else {
            N::V(Value::Mpf(FZERO))
        };
    }

    fn mul(&self, o: &M) -> M {
        let mut new = M::zeros(self.rows, o.cols);
        for i in 0..self.rows {
            for j in 0..o.cols {
                new.set(i, j, fdot((0..o.rows).map(|k| (self.at(i, k), o.at(k, j)))));
            }
        }
        new
    }
}

/// `ctx.fdot(pairs)`.
fn fdot(pairs: impl Iterator<Item = (N, N)>) -> N {
    let (prec, rnd) = (ctx::prec(), ctx::rounding());
    let (mut real, mut imag) = (Vec::new(), Vec::new());
    let mul = |a: &_, b: &_| mpf_mul(a, b, 0, rnd);
    for (a, b) in pairs {
        match (a.value(), b.value()) {
            (Value::Mpf(a), Value::Mpf(b)) => real.push(mul(&a, &b)),
            (Value::Mpf(a), Value::Mpc((re, im))) => {
                real.push(mul(&a, &re));
                imag.push(mul(&a, &im));
            }
            (Value::Mpc((re, im)), Value::Mpf(b)) => {
                real.push(mul(&re, &b));
                imag.push(mul(&im, &b));
            }
            (Value::Mpc((ar, ai)), Value::Mpc((br, bi))) => {
                real.push(mul(&ar, &br));
                real.push(mpf_neg(&mul(&ai, &bi), 0, rnd));
                imag.push(mul(&ar, &bi));
                imag.push(mul(&ai, &br));
            }
        }
    }
    let s = mpf_sum(&real, prec, rnd, false);
    N::V(if imag.is_empty() {
        Value::Mpf(s)
    } else {
        Value::Mpc((s, mpf_sum(&imag, prec, rnd, false)))
    })
}

fn conj(x: &N) -> N {
    N::V(ctx::conj(&x.value()))
}

fn re(x: &N) -> N {
    N::V(ctx::re(&x.value()))
}

fn im(x: &N) -> N {
    N::V(ctx::im(&x.value()))
}

fn hypot(x: &N, y: &N) -> N {
    let (prec, rnd) = (ctx::prec(), ctx::rounding());
    let v = ok(mpf_hypot(&x.raw_mpf(), &y.raw_mpf(), prec, rnd));
    N::V(Value::Mpf(v))
}

/// `hypot(hypot(re(c), im(c)), hypot(re(s), im(s)))`.
fn hypot4(c: &N, s: &N) -> N {
    hypot(&hypot(&re(c), &im(c)), &hypot(&re(s), &im(s)))
}

/// `hessenberg_reduce_0(ctx, A, T)`.
fn hessenberg_reduce_0(a: &mut M, t: &mut M) {
    let n = a.rows;
    if n <= 2 {
        return;
    }
    for i in (2..n).rev() {
        // scale the vector
        let mut scale = N::from(0);
        for k in 0..i {
            let x = a.at(i, k);
            scale = scale + (re(&x).abs() + im(&x).abs());
        }
        let mut scale_inv = N::from(0);
        if scale != 0 {
            scale_inv = N::from(1) / &scale;
        }
        if scale == 0 || ctx::isinf(&scale_inv.value()) {
            t.set(i, 0, 0_i64);
            a.set(i, i - 1, 0_i64);
            continue;
        }
        // calculate parameters for housholder transformation
        let mut h = N::from(0);
        for k in 0..i {
            a.set(i, k, a.at(i, k) * &scale_inv);
            let x = a.at(i, k);
            let (rr, ii) = (re(&x), im(&x));
            h = h + (&rr * &rr + &ii * &ii);
        }
        let ff = a.at(i, i - 1);
        let f = ff.abs();
        let g = sqrt(&h);
        a.set(i, i - 1, -&g * &scale);
        if f == 0 {
            t.set(i, 0, &g);
        } else {
            let unit = &ff / &f;
            t.set(i, 0, &ff + &g * &unit);
            a.set(i, i - 1, a.at(i, i - 1) * &unit);
        }
        h = h + &g * &f;
        h = N::from(1) / sqrt(&h);
        t.set(i, 0, t.at(i, 0) * &h);
        for k in 0..i - 1 {
            a.set(i, k, a.at(i, k) * &h);
        }
        let ti = t.at(i, 0);
        for j in 0..i {
            // apply housholder transformation from the right
            let mut g = conj(&ti) * a.at(j, i - 1);
            for k in 0..i - 1 {
                g = g + conj(&a.at(i, k)) * a.at(j, k);
            }
            a.set(j, i - 1, a.at(j, i - 1) - &g * &ti);
            for k in 0..i - 1 {
                a.set(j, k, a.at(j, k) - &g * a.at(i, k));
            }
        }
        for j in 0..n {
            // apply housholder transformation from the left
            let mut g = &ti * a.at(i - 1, j);
            for k in 0..i - 1 {
                g = g + a.at(i, k) * a.at(k, j);
            }
            a.set(i - 1, j, a.at(i - 1, j) - &g * conj(&ti));
            for k in 0..i - 1 {
                a.set(k, j, a.at(k, j) - &g * conj(&a.at(i, k)));
            }
        }
    }
}

/// `hessenberg_reduce_1(ctx, A, T)`.
fn hessenberg_reduce_1(a: &mut M, t: &M) {
    let n = a.rows;
    if n == 1 {
        a.set(0, 0, 1_i64);
        return;
    }
    a.set(0, 0, 1_i64);
    a.set(1, 1, 1_i64);
    a.set(0, 1, 0_i64);
    a.set(1, 0, 0_i64);
    for i in 2..n {
        let ti = t.at(i, 0);
        if ti != 0 {
            for j in 0..i {
                let mut g = &ti * a.at(i - 1, j);
                for k in 0..i - 1 {
                    g = g + a.at(i, k) * a.at(k, j);
                }
                a.set(i - 1, j, a.at(i - 1, j) - &g * conj(&ti));
                for k in 0..i - 1 {
                    a.set(k, j, a.at(k, j) - &g * conj(&a.at(i, k)));
                }
            }
        }
        a.set(i, i, 1_i64);
        for j in 0..i {
            a.set(j, i, 0_i64);
            a.set(i, j, 0_i64);
        }
    }
}

/// A Givens rotation `c, s` and its conjugate.
struct Rotation {
    c: N,
    s: N,
    cc: N,
    cs: N,
}

impl Rotation {
    fn new(c: N, s: N) -> Rotation {
        let (cc, cs) = match (&c, &s) {
            // (after v == 0 they are Python's 1 and 0)
            (N::I(_), N::I(_)) => (c.conv(), s.conv()),
            _ => (conj(&c), conj(&s)),
        };
        Rotation { c, s, cc, cs }
    }

    /// Rows `i` and `i + 1`, in the columns `cols`.
    fn rows(&self, a: &mut M, i: usize, cols: std::ops::Range<usize>) {
        for k in cols {
            let (x, y) = (a.at(i, k), a.at(i + 1, k));
            a.set(i, k, &self.cc * &x + &self.cs * &y);
            a.set(i + 1, k, &self.c * &y - &self.s * &x);
        }
    }

    /// Columns `j` and `j + 1`, in the first `rows` rows.
    fn cols(&self, a: &mut M, j: usize, rows: usize) {
        for k in 0..rows {
            let (x, y) = (a.at(k, j), a.at(k, j + 1));
            a.set(k, j, &self.c * &x + &self.s * &y);
            a.set(k, j + 1, &self.cc * &y - &self.cs * &x);
        }
    }
}

/// `qr_step(ctx, n0, n1, A, Q, shift)`.
fn qr_step(n0: usize, n1: usize, a: &mut M, q: &mut M, shift: &N) {
    let n = a.rows;
    let mut c = a.at(n0, n0) - shift;
    let mut s = a.at(n0 + 1, n0);
    let v = hypot4(&c, &s);
    if v == 0 {
        c = N::from(1);
        s = N::from(0);
    } else {
        c = &c / &v;
        s = &s / &v;
    }
    let r = Rotation::new(c, s);
    r.rows(a, n0, n0..n);
    r.cols(a, n0, n1.min(n0 + 3));
    r.cols(q, n0, n);
    for j in n0..n1.saturating_sub(2).max(n0) {
        let mut c = a.at(j + 1, j);
        let mut s = a.at(j + 2, j);
        let v = hypot4(&c, &s);
        if v == 0 {
            a.set(j + 1, j, 0_i64);
            c = N::from(1);
            s = N::from(0);
        } else {
            a.set(j + 1, j, &v);
            c = &c / &v;
            s = &s / &v;
        }
        a.set(j + 2, j, 0_i64);
        let r = Rotation::new(c, s);
        r.rows(a, j + 1, j + 1..n);
        r.cols(a, j + 1, n1.min(j + 4));
        r.cols(q, j + 1, n);
    }
}

/// `hessenberg_qr(ctx, A, Q)`.
fn hessenberg_qr(a: &mut M, q: &mut M) {
    let n = a.rows;
    let mut norm = N::from(0);
    for x in 0..n {
        for y in 0..(x + 2).min(n) {
            let v = a.at(y, x);
            norm = norm + (re(&v).pow(2) + im(&v).pow(2));
        }
    }
    norm = sqrt(&norm) / n as i64;
    if norm == 0 {
        return;
    }
    let (mut n0, mut n1) = (0, n);
    let eps = crate::pynum::eps() / (100 * n as i64);
    let maxits = ctx::dps() * 4;
    let mut its = 0;
    loop {
        // kressner p.32 algo 3: the active submatrix is A[n0:n1,n0:n1]
        let mut k = n0;
        while k + 1 < n1 {
            let (x, y) = (a.at(k, k), a.at(k + 1, k + 1));
            let mut s = re(&x).abs() + im(&x).abs() + re(&y).abs() + im(&y).abs();
            if s < &eps * &norm {
                s = norm.clone();
            }
            if a.at(k + 1, k).abs() < &eps * &s {
                break;
            }
            k += 1;
        }
        if k + 1 < n1 {
            // deflation found at position (k+1, k)
            a.set(k + 1, k, 0_i64);
            n0 = k + 1;
            its = 0;
            if n0 + 1 >= n1 {
                // block of size at most two has converged
                n0 = 0;
                n1 = k + 1;
                if n1 < 2 {
                    return;
                }
            }
            continue;
        }
        let (p, r) = (a.at(n1 - 2, n1 - 2), a.at(n1 - 1, n1 - 1));
        let shift = match its % 30 {
            // exceptional shifts
            10 => a.at(n1 - 1, n1 - 2),
            20 => a.at(n1 - 1, n1 - 2).abs(),
            29 => norm.clone(),
            _ => {
                let t = &p + &r;
                let s = (&r - &p).pow(2)
                    + N::from(4) * a.at(n1 - 1, n1 - 2) * a.at(n1 - 2, n1 - 1);
                let s = if re(&s) > 0 {
                    sqrt(&s)
                } else {
                    sqrt(&-&s) * N::C(0.0, 1.0)
                };
                let x = (&t + &s) / 2;
                let y = (&t - &s) / 2;
                if (&r - &x).abs() > (&r - &y).abs() {
                    y
                } else {
                    x
                }
            }
        };
        its += 1;
        qr_step(n0, n1, a, q, &shift);
        if its > maxits {
            // (a RuntimeError)
            raise(CtxError::NotPorted("qr: failed to converge"));
        }
    }
}

/// `eig_tr_r(ctx, A)`: the right eigenvectors of a triangular matrix.
fn eig_tr_r(a: &M) -> M {
    let n = a.rows;
    let mut er = M::eye(n);
    let eps = crate::pynum::eps();
    let unfl = N::V(ok(ctx::ldexp(&ctx::one(), -ctx::prec() * 30)));
    // since mpmath effectively has no limits on the exponent, we simply
    // scale doubles up; original double has prec*20
    let smlnum = &unfl * (N::from(n as i64) / &eps);
    let simin = N::from(1) / sqrt(&eps);
    let mut rmax = N::from(1);
    for i in 1..n {
        let s = a.at(i, i);
        let smin = py_max(&eps * s.abs(), smlnum.clone());
        for j in (0..i).rev() {
            let mut r = N::from(0);
            for k in j + 1..=i {
                r = r + a.at(j, k) * er.at(k, i);
            }
            let mut t = a.at(j, j) - &s;
            if t.abs() < smin {
                t = smin.clone();
            }
            let r = -r / t;
            er.set(j, i, &r);
            rmax = py_max(rmax, r.abs());
            if rmax > simin {
                for k in j..=i {
                    er.set(k, i, er.at(k, i) / &rmax);
                }
                rmax = N::from(1);
            }
        }
        if rmax != 1 {
            for k in 0..=i {
                er.set(k, i, er.at(k, i) / &rmax);
            }
        }
    }
    er
}

/// `ctx.eig(A)`: the eigenvalues, and the rows of the matrix with the right
/// eigenvectors in its columns.
pub fn eig(a: &[Vec<Value>]) -> CtxResult<(Vec<Value>, Vec<Vec<Value>>)> {
    let n = a.len();
    attempt(|| {
        let mut m = M::zeros(n, n);
        for (i, row) in a.iter().enumerate() {
            for (j, x) in row.iter().enumerate() {
                m.set(i, j, x);
            }
        }
        if n == 1 {
            return (vec![m.at(0, 0).value()], vec![vec![N::from(1).value()]]);
        }
        let mut t = M::zeros(n, 1);
        hessenberg_reduce_0(&mut m, &mut t);
        let mut q = m.clone();
        hessenberg_reduce_1(&mut q, &t);
        for x in 0..n {
            for y in x + 2..n {
                m.set(y, x, 0_i64);
            }
        }
        hessenberg_qr(&mut m, &mut q);
        let er = q.mul(&eig_tr_r(&m));
        let values = (0..n).map(|i| m.at(i, i).value()).collect();
        let rows = |i| (0..n).map(|j| er.at(i, j).value()).collect();
        (values, (0..n).map(rows).collect())
    })
}
