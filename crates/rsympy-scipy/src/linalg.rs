//! The parts of LAPACK that the solvers need, for small full matrices kept by
//! columns: factors by reflections with LAPACK's signs, singular values, and
//! `P*L*U` of real and complex matrices.

#![allow(clippy::needless_range_loop)] // (the loops of SciPy's code)

use rsympy_num::limit::tick;

const EPS: f64 = f64::EPSILON;

/// A complex number.
pub type C = (f64, f64);

/// A matrix of `m` rows, by columns.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Matrix {
    pub m: usize,
    pub n: usize,
    pub data: Vec<f64>,
}

impl Matrix {
    pub fn zeros(m: usize, n: usize) -> Matrix {
        Matrix {
            m,
            n,
            data: vec![0.0; m * n],
        }
    }

    pub fn eye(n: usize) -> Matrix {
        let mut a = Matrix::zeros(n, n);
        for i in 0..n {
            a[(i, i)] = 1.0;
        }
        a
    }

    pub fn column(&self, j: usize) -> &[f64] {
        &self.data[j * self.m..][..self.m]
    }

    pub fn column_mut(&mut self, j: usize) -> &mut [f64] {
        &mut self.data[j * self.m..][..self.m]
    }

    pub fn t(&self) -> Matrix {
        let mut a = Matrix::zeros(self.n, self.m);
        for i in 0..self.m {
            for j in 0..self.n {
                a[(j, i)] = self[(i, j)];
            }
        }
        a
    }

    /// `self*x`, with the columns from `from` on.
    pub fn times(&self, from: usize, x: &[f64]) -> Vec<f64> {
        let mut y = vec![0.0; self.m];
        for (j, &x) in x.iter().enumerate() {
            for (y, a) in y.iter_mut().zip(self.column(from + j)) {
                *y += a * x;
            }
        }
        y
    }

    /// `transpose(self)*y`, for `n` columns from `from` on.
    pub fn transposed_times(&self, from: usize, n: usize, y: &[f64]) -> Vec<f64> {
        (from..from + n).map(|j| dot(self.column(j), y)).collect()
    }
}

impl std::ops::Index<(usize, usize)> for Matrix {
    type Output = f64;
    fn index(&self, (i, j): (usize, usize)) -> &f64 {
        &self.data[i + j * self.m]
    }
}

impl std::ops::IndexMut<(usize, usize)> for Matrix {
    fn index_mut(&mut self, (i, j): (usize, usize)) -> &mut f64 {
        &mut self.data[i + j * self.m]
    }
}

pub fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// The length of a vector, without overflow in between.
pub fn norm(x: &[f64]) -> f64 {
    let most = x.iter().fold(0.0, |a: f64, x| a.max(x.abs()));
    if x.iter().any(|x| x.is_nan()) {
        return f64::NAN;
    }
    if most == 0.0 || most.is_infinite() {
        return most;
    }
    if (1e-140..1e140).contains(&most) {
        return dot(x, x).sqrt();
    }
    most * x
        .iter()
        .map(|x| (x / most) * (x / most))
        .sum::<f64>()
        .sqrt()
}

/// `dlarfg`: the reflection `1 - tau*v*v**T` with `v = (1, x)` that turns
/// `(alpha, x)` into `(beta, 0)`; `(beta, tau)`.
pub(crate) fn reflector(alpha: f64, x: &mut [f64]) -> (f64, f64) {
    let size = norm(x);
    if size == 0.0 {
        return (alpha, 0.0);
    }
    let beta = -alpha.hypot(size).copysign(alpha);
    for x in x {
        *x /= alpha - beta;
    }
    (beta, (beta - alpha) / beta)
}

/// `dlarfgp`: the same with `beta >= 0`.
pub(crate) fn positive_reflector(alpha: f64, x: &mut [f64]) -> (f64, f64) {
    let size = norm(x);
    if size <= alpha.abs() * EPS / 2.0 {
        if alpha >= 0.0 {
            return (alpha, 0.0);
        }
        x.fill(0.0);
        return (-alpha, 2.0);
    }
    let mut beta = alpha.hypot(size).copysign(alpha);
    let mut head = alpha + beta;
    let tau;
    if beta < 0.0 {
        beta = -beta;
        tau = -head / beta;
    } else {
        head = size * (size / head);
        tau = head / beta;
        head = -head;
    }
    for x in x {
        *x /= head;
    }
    (beta, tau)
}

/// `c - tau*v*(v**T*c)`, where `v = (1, rest)`.
pub(crate) fn reflect(tau: f64, rest: &[f64], c: &mut [f64]) {
    if tau == 0.0 {
        return;
    }
    let s = tau * (c[0] + dot(rest, &c[1..]));
    c[0] -= s;
    for (c, v) in c[1..].iter_mut().zip(rest) {
        *c -= s * v;
    }
}

/// `a = q*r` by reflections, which are below the diagonal of `r`.
pub fn qr(a: &mut Matrix) -> Vec<f64> {
    let k = a.m.min(a.n);
    let mut taus = vec![0.0; k];
    for j in 0..k {
        tick();
        let (m, rest) = (a.m, a.data.split_at_mut((j + 1) * a.m));
        let here = &mut rest.0[j * m + j..];
        let (head, v) = here.split_at_mut(1);
        let (beta, tau) = reflector(head[0], v);
        head[0] = beta;
        for c in rest.1.chunks_exact_mut(m) {
            reflect(tau, v, &mut c[j..]);
        }
        taus[j] = tau;
    }
    taus
}

/// `q**T * b` (or `q*b`), with the reflections of [`qr`].
pub fn apply_q(a: &Matrix, taus: &[f64], transposed: bool, b: &mut [f64]) {
    let mut one = |j: usize| reflect(taus[j], &a.column(j)[j + 1..], &mut b[j..]);
    if transposed {
        (0..taus.len()).for_each(&mut one);
    } else {
        (0..taus.len()).rev().for_each(&mut one);
    }
}

/// `scipy.linalg.qr(a, mode="economic")`.
pub fn qr_economic(a: &Matrix) -> (Matrix, Matrix) {
    let mut f = a.clone();
    let taus = qr(&mut f);
    let k = taus.len();
    let (mut q, mut r) = (Matrix::zeros(a.m, k), Matrix::zeros(k, a.n));
    for j in 0..k {
        q[(j, j)] = 1.0;
        apply_q(&f, &taus, false, q.column_mut(j));
    }
    for j in 0..a.n {
        for i in 0..k.min(j + 1) {
            r[(i, j)] = f[(i, j)];
        }
    }
    (q, r)
}

/// Solves `r*x = b` (or `r**T*x = b`) with the upper triangle of `r`.
pub fn upper(r: &Matrix, from: usize, transposed: bool, b: &mut [f64]) {
    let at = |i: usize, j: usize| r[(i, from + j)];
    if transposed {
        for i in 0..b.len() {
            let s: f64 = (0..i).map(|k| at(k, i) * b[k]).sum();
            b[i] = (b[i] - s) / at(i, i);
        }
    } else {
        for i in (0..b.len()).rev() {
            b[i] /= at(i, i);
            for k in 0..i {
                b[k] -= b[i] * at(k, i);
            }
        }
    }
}

/// The singular values, the largest first, with `a = u*diag(s)*vt`; `u` has
/// as many columns as there are values, `vt` as many rows.
///
/// By turning pairs of columns until they are orthogonal (Jacobi), which
/// finds small values well; the signs need not be LAPACK's.
pub fn svd(a: &Matrix) -> (Matrix, Vec<f64>, Matrix) {
    if a.m < a.n {
        let (u, s, vt) = svd(&a.t());
        return (vt.t(), s, u.t());
    }
    let n = a.n;
    let mut u = a.clone();
    let mut v = Matrix::eye(n);
    if a.data.iter().any(|x| !x.is_finite()) {
        return (u, vec![f64::NAN; n], v);
    }
    let most = a.data.iter().fold(0.0, |m: f64, x| m.max(x.abs()));
    if most > 0.0 {
        u.data.iter_mut().for_each(|x| *x /= most);
    }
    for _ in 0..60 {
        let mut turned = false;
        for p in 0..n {
            for q in p + 1..n {
                tick();
                let (x, y) = (dot(u.column(p), u.column(p)), dot(u.column(q), u.column(q)));
                let xy = dot(u.column(p), u.column(q));
                if xy.abs() <= EPS * (x * y).sqrt() || xy == 0.0 {
                    continue;
                }
                turned = true;
                let zeta = (y - x) / (2.0 * xy);
                let t = 1f64.copysign(zeta) / (zeta.abs() + zeta.hypot(1.0));
                let c = 1.0 / t.hypot(1.0);
                for w in [&mut u, &mut v] {
                    for i in 0..w.m {
                        let (a, b) = (w[(i, p)], w[(i, q)]);
                        w[(i, p)] = c * a - c * t * b;
                        w[(i, q)] = c * t * a + c * b;
                    }
                }
            }
        }
        if !turned {
            break;
        }
    }
    let sizes: Vec<f64> = (0..n).map(|j| norm(u.column(j))).collect();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| sizes[j].total_cmp(&sizes[i]));
    let (mut left, mut vt) = (Matrix::zeros(a.m, n), Matrix::zeros(n, n));
    let mut free = 0;
    for (k, &j) in order.iter().enumerate() {
        for i in 0..n {
            vt[(k, i)] = v[(i, j)];
        }
        if sizes[j] > 0.0 {
            for i in 0..a.m {
                left[(i, k)] = u[(i, j)] / sizes[j];
            }
            continue;
        }
        // (any direction that is orthogonal to the others)
        while free < a.m {
            let mut e = vec![0.0; a.m];
            e[free] = 1.0;
            free += 1;
            for _ in 0..2 {
                for i in 0..k {
                    let s = dot(left.column(i), &e);
                    e.iter_mut()
                        .zip(left.column(i))
                        .for_each(|(e, u)| *e -= s * u);
                }
            }
            let size = norm(&e);
            if size > 1e-8 {
                let there = left.column_mut(k);
                there.iter_mut().zip(&e).for_each(|(u, e)| *u = e / size);
                break;
            }
        }
    }
    let values = order.iter().map(|&j| sizes[j] * most).collect();
    (left, values, vt)
}

/// The shortest of the best solutions of `a*x = b` for each column of `b`,
/// leaving singular values out that are at most `rcond` times the largest;
/// also how many there are, and all of them (`gelsd`).
pub fn least_squares(a: &Matrix, b: &Matrix, rcond: f64) -> (Matrix, usize, Vec<f64>) {
    let (u, s, vt) = svd(a);
    let least = rcond * s.first().copied().unwrap_or(0.0);
    let rank = s.iter().filter(|&&s| s > least).count();
    let mut x = Matrix::zeros(a.n, b.n);
    for j in 0..b.n {
        for k in 0..rank {
            let c = dot(u.column(k), b.column(j)) / s[k];
            for i in 0..a.n {
                x[(i, j)] += c * vt[(k, i)];
            }
        }
    }
    (x, rank, s)
}

/// `L` with `a = L*L**T`; the order of the first part that has none.
pub fn cholesky(a: &Matrix) -> Result<Matrix, usize> {
    let n = a.n;
    let mut l = Matrix::zeros(n, n);
    for j in 0..n {
        tick();
        for i in j..n {
            let s: f64 = (0..j).map(|k| l[(i, k)] * l[(j, k)]).sum();
            let x = a[(i, j)] - s;
            if i > j {
                l[(i, j)] = x / l[(j, j)];
            } else if x > 0.0 {
                l[(j, j)] = x.sqrt();
            } else {
                return Err(j + 1);
            }
        }
    }
    Ok(l)
}

/// What a matrix is made of.
pub trait Number: Copy + PartialEq {
    const ZERO: Self;
    fn times(self, other: Self) -> Self;
    fn less(self, other: Self) -> Self;
    fn over(self, other: Self) -> Self;
    /// `|re| + |im|`
    fn size(self) -> f64;
}

impl Number for f64 {
    const ZERO: f64 = 0.0;
    fn times(self, other: f64) -> f64 {
        self * other
    }
    fn less(self, other: f64) -> f64 {
        self - other
    }
    fn over(self, other: f64) -> f64 {
        self / other
    }
    fn size(self) -> f64 {
        self.abs()
    }
}

impl Number for C {
    const ZERO: C = (0.0, 0.0);
    fn times(self, (c, d): C) -> C {
        (self.0 * c - self.1 * d, self.0 * d + self.1 * c)
    }
    fn less(self, (c, d): C) -> C {
        (self.0 - c, self.1 - d)
    }
    fn over(self, (c, d): C) -> C {
        let (a, b) = self;
        if c.abs() >= d.abs() {
            let r = d / c;
            let s = c + d * r;
            ((a + b * r) / s, (b - a * r) / s)
        } else {
            let r = c / d;
            let s = c * r + d;
            ((a * r + b) / s, (b * r - a) / s)
        }
    }
    fn size(self) -> f64 {
        self.0.abs() + self.1.abs()
    }
}

/// `P*L*U` in place of a square matrix by columns: which row each was swapped
/// with. `false` if `U` has a zero on its diagonal.
pub fn lu<T: Number>(a: &mut [T], n: usize) -> (Vec<usize>, bool) {
    let mut swaps = vec![0; n];
    let mut regular = true;
    for k in 0..n {
        tick();
        let mut p = k;
        for i in k + 1..n {
            if a[i + k * n].size() > a[p + k * n].size() {
                p = i;
            }
        }
        swaps[k] = p;
        if a[p + k * n] == T::ZERO {
            regular = false;
            continue;
        }
        if p != k {
            for j in 0..n {
                a.swap(k + j * n, p + j * n);
            }
        }
        for i in k + 1..n {
            a[i + k * n] = a[i + k * n].over(a[k + k * n]);
        }
        for j in k + 1..n {
            let x = a[k + j * n];
            if x != T::ZERO {
                for i in k + 1..n {
                    a[i + j * n] = a[i + j * n].less(a[i + k * n].times(x));
                }
            }
        }
    }
    (swaps, regular)
}

/// Solves `a*x = b` (or with the transpose) from the factors of [`lu`].
pub fn lu_solve<T: Number>(a: &[T], swaps: &[usize], transposed: bool, b: &mut [T]) {
    let n = swaps.len();
    let at = |i: usize, j: usize| a[i + j * n];
    if transposed {
        for i in 0..n {
            for k in 0..i {
                b[i] = b[i].less(at(k, i).times(b[k]));
            }
            b[i] = b[i].over(at(i, i));
        }
        for i in (0..n).rev() {
            for k in i + 1..n {
                b[i] = b[i].less(at(k, i).times(b[k]));
            }
        }
        for i in (0..n).rev() {
            b.swap(i, swaps[i]);
        }
        return;
    }
    for (i, &p) in swaps.iter().enumerate() {
        b.swap(i, p);
    }
    for j in 0..n {
        for i in j + 1..n {
            b[i] = b[i].less(at(i, j).times(b[j]));
        }
    }
    for j in (0..n).rev() {
        b[j] = b[j].over(at(j, j));
        for i in 0..j {
            b[i] = b[i].less(at(i, j).times(b[j]));
        }
    }
}
