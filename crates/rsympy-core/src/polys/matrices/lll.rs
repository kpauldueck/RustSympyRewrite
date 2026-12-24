//! `sympy/polys/matrices/lll.py`: the lattice reduction of Lenstra, Lenstra
//! and Lovasz.

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, raise};

use super::ddm::Ddm;

type Ints = Vec<Vec<Int>>;

fn dependent() -> ! {
    raise(
        ErrorKind::DMRankError,
        "input matrix contains linearly dependent rows",
    )
}

fn div(a: &Rational, b: &Rational) -> Rational {
    a.div(b).unwrap_or_else(|_| dependent())
}

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Int::from(n), Int::from(d)).expect("a denominator")
}

/// What the steps change.
struct State {
    y: Ints,
    t: Option<Ints>,
    mu: Vec<Vec<Rational>>,
    g_star: Vec<Rational>,
}

impl State {
    fn small(&self, k: usize, j: usize) -> bool {
        self.mu[k][j].abs() <= q(1, 2)
    }

    fn lovasz(&self, k: usize, delta: &Rational) -> bool {
        let m = &self.mu[k][k - 1];
        self.g_star[k] >= &(delta - &(m * m)) * &self.g_star[k - 1]
    }

    /// Row `k` minus a multiple of row `l`.
    fn reduce_row(&mut self, k: usize, l: usize) {
        let r = (&self.mu[k][l] + &q(1, 2)).floor();
        let minus = |m: &mut Ints| {
            let from = m[l].clone();
            for (a, b) in m[k].iter_mut().zip(&from) {
                *a = &*a - &(&r * b);
            }
        };
        minus(&mut self.y);
        if let Some(t) = &mut self.t {
            minus(t);
        }
        let r = Rational::from_int(r);
        for z in 0..l {
            self.mu[k][z] = &self.mu[k][z] - &(&r * &self.mu[l][z]);
        }
        self.mu[k][l] = &self.mu[k][l] - &r;
    }
}

/// `_ddm_lll(x, delta, return_transform)`.
pub fn reduce(x: &Ddm, delta: &Rational, transform: bool) -> (Ddm, Option<Ddm>) {
    if q(1, 4) >= *delta || *delta >= q(1, 1) {
        raise(ErrorKind::DMValueError, "delta must lie in range (0.25, 1)");
    }
    let (m, n) = x.shape;
    if m > n {
        raise(
            ErrorKind::DMShapeError,
            "input matrix must have shape (m, n) with m <= n",
        );
    }
    if x.domain != Dom::ZZ {
        raise(ErrorKind::DMDomainError, "input matrix domain must be ZZ");
    }
    let int = |e: &El| match e {
        El::Int(n) => n.clone(),
        _ => unreachable!("an int"),
    };
    let eye = |i: usize| (0..m).map(|j| Int::from(i64::from(i == j))).collect();
    let mut s = State {
        y: x.rows.iter().map(|r| r.iter().map(int).collect()).collect(),
        t: transform.then(|| (0..m).map(eye).collect()),
        mu: vec![vec![Rational::ZERO; m]; m],
        g_star: vec![Rational::ZERO; m],
    };
    let dot = |a: &[Rational], b: &[Rational]| {
        a.iter()
            .zip(b)
            .fold(Rational::ZERO, |s, (x, y)| &s + &(x * y))
    };
    let mut y_star: Vec<Vec<Rational>> = vec![];
    for i in 0..m {
        let row: Vec<Rational> = s.y[i].iter().cloned().map(Rational::from_int).collect();
        let mut star = row.clone();
        for j in 0..i {
            let mu = div(&dot(&row, &y_star[j]), &s.g_star[j]);
            for (a, b) in star.iter_mut().zip(&y_star[j]) {
                *a = &*a - &(&mu * b);
            }
            s.mu[i][j] = mu;
        }
        s.g_star[i] = dot(&star, &star);
        y_star.push(star);
    }
    let mut k = 1;
    while k < m {
        if !s.small(k, k - 1) {
            s.reduce_row(k, k - 1);
        }
        if s.lovasz(k, delta) {
            for l in (0..k - 1).rev() {
                if !s.small(k, l) {
                    s.reduce_row(k, l);
                }
            }
            k += 1;
            continue;
        }
        let nu = s.mu[k][k - 1].clone();
        let alpha = &s.g_star[k] + &(&(&nu * &nu) * &s.g_star[k - 1]);
        let beta = div(&s.g_star[k - 1], &alpha);
        s.mu[k][k - 1] = &nu * &beta;
        s.g_star[k] = &s.g_star[k] * &beta;
        s.g_star[k - 1] = alpha;
        s.y.swap(k, k - 1);
        let (above, below) = s.mu.split_at_mut(k);
        above[k - 1][..k - 1].swap_with_slice(&mut below[0][..k - 1]);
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
    let made = |rows: Ints, shape| {
        let rows = rows
            .into_iter()
            .map(|r| r.into_iter().map(El::Int).collect())
            .collect();
        Ddm::new(rows, shape, &Dom::ZZ)
    };
    (made(s.y, (m, n)), s.t.map(|t| made(t, (m, m))))
}
