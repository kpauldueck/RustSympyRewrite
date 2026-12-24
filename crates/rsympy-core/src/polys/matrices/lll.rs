//! `sympy.polys.matrices.lll`: the Lenstra-Lenstra-Lovász basis reduction.

// The indices are those of the published algorithms.
#![allow(clippy::needless_range_loop)]

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use super::{DDM, DomainMatrix};
use crate::error::{ErrorKind, raise};

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Int::from(n), Int::from(d)).expect("nonzero")
}

fn dependent() -> ! {
    raise(
        ErrorKind::DMRankError,
        "input matrix contains linearly dependent rows",
    )
}

/// The state of `_ddm_lll`.
struct Lll {
    delta: Rational,
    y: Vec<Vec<Int>>,
    mu: Vec<Vec<Rational>>,
    g_star: Vec<Rational>,
    /// The transformation, if it is asked for.
    t: Option<Vec<Vec<Int>>>,
}

impl Lll {
    fn lovasz_condition(&self, k: usize) -> bool {
        let m = &self.mu[k][k - 1];
        self.g_star[k] >= &(&self.delta - &(m * m)) * &self.g_star[k - 1]
    }

    fn mu_small(&self, k: usize, j: usize) -> bool {
        self.mu[k][j].abs() <= q(1, 2)
    }

    fn reduce_row(&mut self, a: usize, b: usize) {
        let r = (&self.mu[a][b] + &q(1, 2)).floor();
        let sub = |v: &mut [Vec<Int>]| {
            let row = v[b].clone();
            for (x, y) in v[a].iter_mut().zip(&row) {
                *x = &*x - &(&r * y);
            }
        };
        sub(&mut self.y);
        if let Some(t) = &mut self.t {
            sub(t);
        }
        let r = Rational::from_int(r.clone());
        let row = self.mu[b].clone();
        for z in 0..b {
            self.mu[a][z] = &self.mu[a][z] - &(&r * &row[z]);
        }
        self.mu[a][b] = &self.mu[a][b] - &r;
    }
}

/// `_ddm_lll(x, delta, return_transform)`.
fn ddm_lll(x: &DDM, delta: &Rational, transform: bool) -> (DDM, Option<DDM>) {
    if q(1, 4) >= *delta || *delta >= q(1, 1) {
        raise(ErrorKind::DMValueError, "delta must lie in range (0.25, 1)");
    }
    if x.rows > x.cols {
        raise(
            ErrorKind::DMShapeError,
            "input matrix must have shape (m, n) with m <= n",
        );
    }
    if !x.domain.is_zz() {
        raise(ErrorKind::DMDomainError, "input matrix domain must be ZZ");
    }
    let m = x.rows;
    let ints = |m: &DDM| -> Vec<Vec<Int>> {
        (m.list.iter())
            .map(|r| r.iter().map(|e| e.as_int().clone()).collect())
            .collect()
    };
    let mut s = Lll {
        delta: delta.clone(),
        y: ints(x),
        mu: vec![vec![Rational::ZERO; m]; m],
        g_star: vec![Rational::ZERO; m],
        t: transform.then(|| ints(&DDM::eye((m, m), &Dom::ZZ))),
    };
    let mut y_star: Vec<Vec<Rational>> = Vec::new();
    for i in 0..m {
        let yi: Vec<Rational> = (s.y[i].iter())
            .map(|z| Rational::from_int(z.clone()))
            .collect();
        let dot = |a: &[Rational], b: &[Rational]| {
            (a.iter().zip(b)).fold(Rational::ZERO, |t, (x, y)| &t + &(x * y))
        };
        let mut star = yi.clone();
        for j in 0..i {
            let mu = dot(&yi, &y_star[j])
                .div(&s.g_star[j])
                .unwrap_or_else(|_| dependent());
            for (x, y) in star.iter_mut().zip(&y_star[j]) {
                *x = &*x - &(&mu * y);
            }
            s.mu[i][j] = mu;
        }
        s.g_star[i] = dot(&star, &star);
        y_star.push(star);
    }
    let mut k = 1;
    while k < m {
        if !s.mu_small(k, k - 1) {
            s.reduce_row(k, k - 1);
        }
        if s.lovasz_condition(k) {
            for l in (0..k - 1).rev() {
                if !s.mu_small(k, l) {
                    s.reduce_row(k, l);
                }
            }
            k += 1;
            continue;
        }
        let nu = s.mu[k][k - 1].clone();
        let alpha = &s.g_star[k] + &(&(&nu * &nu) * &s.g_star[k - 1]);
        let beta = s.g_star[k - 1].div(&alpha).unwrap_or_else(|_| dependent());
        s.mu[k][k - 1] = &nu * &beta;
        s.g_star[k] = &s.g_star[k] * &beta;
        s.g_star[k - 1] = alpha;
        s.y.swap(k, k - 1);
        for z in 0..k - 1 {
            let t = std::mem::replace(&mut s.mu[k][z], Rational::ZERO);
            s.mu[k][z] = std::mem::replace(&mut s.mu[k - 1][z], t);
        }
        for i in k + 1..m {
            let xi = s.mu[i][k].clone();
            s.mu[i][k] = &s.mu[i][k - 1] - &(&nu * &xi);
            s.mu[i][k - 1] = &(&s.mu[k][k - 1] * &s.mu[i][k]) + &xi;
        }
        if let Some(t) = &mut s.t {
            t.swap(k, k - 1);
        }
        k = (k - 1).max(1);
    }
    let own = |v: Vec<Vec<Int>>, n: usize| {
        let v = v.into_iter().map(|r| r.into_iter().map(El::Int).collect());
        DDM::new(v.collect(), (m, n), &Dom::ZZ)
    };
    (own(s.y, x.cols), s.t.map(|t| own(t, m)))
}

impl DomainMatrix {
    /// `self.lll(delta)`.
    pub fn lll(&self, delta: &Rational) -> DomainMatrix {
        let (y, _) = ddm_lll(&self.to_ddm(), delta, false);
        DomainMatrix::dense(y).with_fmt(self.is_sparse())
    }

    /// `self.lll_transform(delta)`: the reduced matrix and the
    /// transformation.
    pub fn lll_transform(&self, delta: &Rational) -> (DomainMatrix, DomainMatrix) {
        let (y, t) = ddm_lll(&self.to_ddm(), delta, true);
        let own = |m| DomainMatrix::dense(m).with_fmt(self.is_sparse());
        (own(y), own(t.expect("asked for")))
    }
}
