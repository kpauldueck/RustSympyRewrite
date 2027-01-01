//! MINPACK's solvers as SciPy has them (`scipy/optimize/src/minpack.c`):
//! Powell's hybrid method for equations ([`hybrid`], `fsolve`) and that of
//! Levenberg and Marquardt for least squares ([`least_squares`], `leastsq` and
//! `curve_fit`).
//!
//! Matrices are stored by columns.

#![allow(clippy::needless_range_loop)] // (the loops of SciPy's code)

use rsympy_num::limit;

const EPS: f64 = f64::EPSILON;

/// A function from `n` numbers to `m`, which it writes into the second slice.
pub type Function<'a> = &'a mut dyn FnMut(&[f64], &mut [f64]);

/// How the derivatives are found.
pub enum Jacobian<'a> {
    /// Differences of the function, with a relative error of the function as
    /// given (0 for that of the machine).
    Differences(f64),
    /// As [`Jacobian::Differences`], for a matrix that has only as many
    /// diagonals below and above the main one.
    Band(f64, usize, usize),
    /// A function that writes the matrix by columns.
    Exact(Function<'a>),
}

/// What the solvers stop at, as in SciPy.
#[derive(Clone, Debug)]
pub struct Options {
    /// Relative error of the sum of squares (least squares only).
    pub ftol: f64,
    /// Relative error of the solution.
    pub xtol: f64,
    /// Cosine between the residuals and the columns (least squares only).
    pub gtol: f64,
    /// The most evaluations of the function.
    pub evaluations: usize,
    /// The first step is at most this times the size of the start.
    pub factor: f64,
    /// Scales of the variables, instead of those that are found.
    pub scales: Option<Vec<f64>>,
}

/// Where a solver stopped.
#[derive(Clone, Debug)]
pub struct Solution {
    /// The solution.
    pub x: Vec<f64>,
    /// The function there.
    pub values: Vec<f64>,
    /// MINPACK's `info`: why it stopped; 0 for arguments that it refuses.
    pub info: i32,
    /// Evaluations of the function.
    pub evaluations: usize,
    /// Evaluations of the derivatives, if they were given.
    pub jacobians: usize,
    /// `q` of the last matrix (equations), or its factors as `qrfac` leaves
    /// them (least squares), by columns.
    pub factors: Vec<f64>,
    /// The triangle `r` by rows (equations only).
    pub r: Vec<f64>,
    /// `transpose(q)` times the values.
    pub qtf: Vec<f64>,
    /// The order of the columns, from 0 (least squares only).
    pub order: Vec<usize>,
}

impl Solution {
    fn refused(x: &[f64], m: usize) -> Solution {
        let n = x.len();
        Solution {
            x: x.to_vec(),
            values: vec![0.0; m],
            info: 0,
            evaluations: 0,
            jacobians: 0,
            factors: vec![0.0; m * n],
            r: vec![0.0; n * (n + 1) / 2],
            qtf: vec![0.0; n],
            order: vec![0; n],
        }
    }
}

fn square(x: f64) -> f64 {
    x * x
}

/// `HYBRD` and `HYBRJ`: a zero of `n` functions of `n` variables.
pub fn hybrid(f: Function, mut jacobian: Jacobian, x: &[f64], options: &Options) -> Solution {
    let n = x.len();
    let mut out = Solution::refused(x, n);
    let bad = |s: &Vec<f64>| s.iter().any(|d| *d <= 0.0);
    if n == 0
        || options.xtol < 0.0
        || options.evaluations == 0
        || options.factor <= 0.0
        || options.scales.as_ref().is_some_and(bad)
    {
        return out;
    }
    let mut x = x.to_vec();
    let (mut fvec, mut fjac) = (vec![0.0; n], vec![0.0; n * n]);
    let (mut wa1, mut wa2) = (vec![0.0; n], vec![0.0; n]);
    let (mut wa3, mut wa4) = (vec![0.0; n], vec![0.0; n]);
    let mut diag = options.scales.clone().unwrap_or_else(|| vec![1.0; n]);
    let (r, qtf) = (&mut out.r, &mut out.qtf);
    f(&x, &mut fvec);
    let mut nfev = 1;
    let mut njev = 0;
    let mut fnorm = enorm(&fvec);
    let (mut delta, mut xnorm) = (0.0, 0.0);
    let (mut first, mut ncsuc, mut ncfail) = (true, 0, 0);
    let (mut nslow1, mut nslow2) = (0, 0);
    let info = 'outer: loop {
        let mut jeval = true;
        match &mut jacobian {
            Jacobian::Exact(j) => {
                j(&x, &mut fjac);
                njev += 1;
            }
            Jacobian::Differences(e) => {
                differences(f, &mut x, &fvec, &mut fjac, *e, &mut wa1);
                nfev += n;
            }
            Jacobian::Band(e, below, above) if *below + *above + 1 >= n => {
                differences(f, &mut x, &fvec, &mut fjac, *e, &mut wa1);
                nfev += n;
            }
            Jacobian::Band(e, below, above) => {
                nfev += band(f, &mut x, &fvec, &mut fjac, *e, (*below, *above), &mut wa1);
            }
        }
        qrfac(n, &mut fjac, None, &mut wa1, &mut wa2, &mut wa3);
        if first {
            if options.scales.is_none() {
                for j in 0..n {
                    diag[j] = if wa2[j] == 0.0 { 1.0 } else { wa2[j] };
                }
            }
            (0..n).for_each(|j| wa3[j] = diag[j] * x[j]);
            xnorm = enorm(&wa3);
            delta = options.factor * xnorm;
            if delta == 0.0 {
                delta = options.factor;
            }
        }
        qtf.copy_from_slice(&fvec);
        reflect(n, &fjac, qtf);
        let mut sing = false;
        for j in 0..n {
            let mut l = j;
            for i in 0..j {
                r[l] = fjac[i + n * j];
                l += n - i - 1;
            }
            r[l] = wa1[j];
            sing |= wa1[j] == 0.0;
        }
        qform(n, &mut fjac, &mut wa1);
        if options.scales.is_none() {
            (0..n).for_each(|j| diag[j] = diag[j].max(wa2[j]));
        }
        loop {
            limit::tick();
            dogleg(r, &diag, qtf, delta, &mut wa1, &mut wa2, &mut wa3);
            for j in 0..n {
                wa1[j] = -wa1[j];
                wa2[j] = x[j] + wa1[j];
                wa3[j] = diag[j] * wa1[j];
            }
            let pnorm = enorm(&wa3);
            if first {
                delta = delta.min(pnorm);
            }
            f(&wa2, &mut wa4);
            nfev += 1;
            let fnorm1 = enorm(&wa4);
            let actred = if fnorm1 < fnorm {
                1.0 - square(fnorm1 / fnorm)
            } else {
                -1.0
            };
            let mut l = 0;
            for i in 0..n {
                let mut sum = 0.0;
                for w in &wa1[i..n] {
                    sum += r[l] * w;
                    l += 1;
                }
                wa3[i] = qtf[i] + sum;
            }
            let temp = enorm(&wa3);
            let prered = if temp < fnorm {
                1.0 - square(temp / fnorm)
            } else {
                0.0
            };
            let ratio = if prered > 0.0 { actred / prered } else { 0.0 };
            if ratio < 0.1 {
                ncsuc = 0;
                ncfail += 1;
                delta *= 0.5;
            } else {
                ncfail = 0;
                ncsuc += 1;
                if ratio >= 0.5 || ncsuc > 1 {
                    delta = delta.max(pnorm / 0.5);
                }
                if (ratio - 1.0).abs() <= 0.1 {
                    delta = pnorm / 0.5;
                }
            }
            if ratio >= 0.0001 {
                for j in 0..n {
                    x[j] = wa2[j];
                    wa2[j] = diag[j] * x[j];
                    fvec[j] = wa4[j];
                }
                xnorm = enorm(&wa2);
                fnorm = fnorm1;
                first = false;
            }
            nslow1 = if actred >= 0.001 { 0 } else { nslow1 + 1 };
            nslow2 += i32::from(jeval);
            if actred >= 0.1 {
                nslow2 = 0;
            }
            if delta <= options.xtol * xnorm || fnorm == 0.0 {
                break 'outer 1;
            }
            let mut info = 0;
            if nfev >= options.evaluations {
                info = 2;
            }
            if 0.1 * f64::max(0.1 * delta, pnorm) <= EPS * xnorm {
                info = 3;
            }
            if nslow2 == 5 {
                info = 4;
            }
            if nslow1 == 10 {
                info = 5;
            }
            if info != 0 {
                break 'outer info;
            }
            if ncfail == 2 {
                break;
            }
            for j in 0..n {
                let sum = dot(&fjac[n * j..n * (j + 1)], &wa4);
                wa2[j] = (sum - wa3[j]) / pnorm;
                wa1[j] = diag[j] * ((diag[j] * wa1[j]) / pnorm);
                if ratio >= 0.0001 {
                    qtf[j] = sum;
                }
            }
            r1updt(n, r, &wa1, &mut wa2, &mut wa3, &mut sing);
            r1mpyq(n, n, &mut fjac, &wa2, &wa3);
            r1mpyq(1, n, qtf, &wa2, &wa3);
            jeval = false;
        }
    };
    Solution {
        x,
        values: fvec,
        info,
        evaluations: nfev,
        jacobians: njev,
        factors: fjac,
        ..out
    }
}

/// `LMDIF` and `LMDER`: the least sum of squares of `m` functions of `n`
/// variables.
pub fn least_squares(
    f: Function,
    mut jacobian: Jacobian,
    x: &[f64],
    m: usize,
    options: &Options,
) -> Solution {
    let n = x.len();
    let mut out = Solution::refused(x, m);
    let bad = |s: &Vec<f64>| s.iter().any(|d| *d <= 0.0);
    if n == 0
        || m < n
        || options.ftol < 0.0
        || options.xtol < 0.0
        || options.gtol < 0.0
        || options.evaluations == 0
        || options.factor <= 0.0
        || options.scales.as_ref().is_some_and(bad)
    {
        return out;
    }
    let mut x = x.to_vec();
    let (mut fvec, mut fjac) = (vec![0.0; m], vec![0.0; m * n]);
    let (mut wa1, mut wa2, mut wa3) = (vec![0.0; n], vec![0.0; n], vec![0.0; n]);
    let mut wa4 = vec![0.0; m];
    let mut diag = options.scales.clone().unwrap_or_else(|| vec![1.0; n]);
    let mut order: Vec<usize> = (0..n).collect();
    let qtf = &mut out.qtf;
    f(&x, &mut fvec);
    let mut nfev = 1;
    let mut njev = 0;
    let mut fnorm = enorm(&fvec);
    let (mut par, mut delta, mut xnorm, mut first) = (0.0, 0.0, 0.0, true);
    let info = 'outer: loop {
        match &mut jacobian {
            Jacobian::Exact(j) => {
                j(&x, &mut fjac);
                njev += 1;
            }
            Jacobian::Differences(e) | Jacobian::Band(e, ..) => {
                differences(f, &mut x, &fvec, &mut fjac, *e, &mut wa4);
                nfev += n;
            }
        }
        qrfac(m, &mut fjac, Some(&mut order), &mut wa1, &mut wa2, &mut wa3);
        if first {
            if options.scales.is_none() {
                for j in 0..n {
                    diag[j] = if wa2[j] == 0.0 { 1.0 } else { wa2[j] };
                }
            }
            (0..n).for_each(|j| wa3[j] = diag[j] * x[j]);
            xnorm = enorm(&wa3);
            delta = options.factor * xnorm;
            if delta == 0.0 {
                delta = options.factor;
            }
        }
        wa4.copy_from_slice(&fvec);
        reflect(m, &fjac, &mut wa4);
        for j in 0..n {
            fjac[j + m * j] = wa1[j];
            qtf[j] = wa4[j];
        }
        let mut gnorm = 0.0f64;
        if fnorm != 0.0 {
            for j in 0..n {
                let size = wa2[order[j]];
                if size != 0.0 {
                    let mut sum = 0.0;
                    for i in 0..=j {
                        sum += fjac[i + m * j] * (qtf[i] / fnorm);
                    }
                    gnorm = gnorm.max((sum / size).abs());
                }
            }
        }
        if gnorm <= options.gtol {
            break 4;
        }
        if options.scales.is_none() {
            (0..n).for_each(|j| diag[j] = diag[j].max(wa2[j]));
        }
        loop {
            limit::tick();
            lmpar(
                &mut Triangle {
                    r: &mut fjac,
                    m,
                    order: &order,
                    diag: &diag,
                    qtb: qtf,
                },
                delta,
                &mut par,
                &mut wa1,
            );
            for j in 0..n {
                wa1[j] = -wa1[j];
                wa2[j] = x[j] + wa1[j];
                wa3[j] = diag[j] * wa1[j];
            }
            let pnorm = enorm(&wa3);
            if first {
                delta = delta.min(pnorm);
            }
            f(&wa2, &mut wa4);
            nfev += 1;
            let fnorm1 = enorm(&wa4);
            let actred = if 0.1 * fnorm1 < fnorm {
                1.0 - square(fnorm1 / fnorm)
            } else {
                -1.0
            };
            for j in 0..n {
                wa3[j] = 0.0;
                let temp = wa1[order[j]];
                for i in 0..=j {
                    wa3[i] += fjac[i + m * j] * temp;
                }
            }
            let temp1 = enorm(&wa3) / fnorm;
            let temp2 = (par.sqrt() * pnorm) / fnorm;
            let prered = temp1 * temp1 + temp2 * temp2 / 0.5;
            let dirder = -(temp1 * temp1 + temp2 * temp2);
            let ratio = if prered != 0.0 { actred / prered } else { 0.0 };
            if ratio <= 0.25 {
                let mut temp = if actred < 0.0 {
                    (0.5 * dirder) / (dirder + 0.5 * actred)
                } else {
                    0.5
                };
                if 0.1 * fnorm1 >= fnorm || temp < 0.1 {
                    temp = 0.1;
                }
                delta = temp * delta.min(pnorm / 0.1);
                par /= temp;
            } else if par == 0.0 || ratio >= 0.75 {
                delta = pnorm / 0.5;
                par *= 0.5;
            }
            if ratio >= 0.0001 {
                for j in 0..n {
                    x[j] = wa2[j];
                    wa2[j] = diag[j] * x[j];
                }
                fvec.copy_from_slice(&wa4);
                xnorm = enorm(&wa2);
                fnorm = fnorm1;
                first = false;
            }
            let small = |e: f64| actred.abs() <= e && prered <= e && 0.5 * ratio <= 1.0;
            match (small(options.ftol), delta <= options.xtol * xnorm) {
                (true, true) => break 'outer 3,
                (false, true) => break 'outer 2,
                (true, false) => break 'outer 1,
                _ => {}
            }
            let mut info = 0;
            if nfev >= options.evaluations {
                info = 5;
            }
            if small(EPS) {
                info = 6;
            }
            if delta <= EPS * xnorm {
                info = 7;
            }
            if gnorm <= EPS {
                info = 8;
            }
            if info != 0 {
                break 'outer info;
            }
            // (also when it is no number)
            if ratio.partial_cmp(&0.0001) != Some(std::cmp::Ordering::Less) {
                break;
            }
        }
    };
    Solution {
        x,
        values: fvec,
        info,
        evaluations: nfev,
        jacobians: njev,
        factors: fjac,
        order,
        ..out
    }
}

/// `sum(a*b)` from the first on.
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |s, (x, y)| s + x * y)
}

/// The length of a vector, without overflow in between.
fn enorm(x: &[f64]) -> f64 {
    const GIANT: f64 = 13_043_817_825_332_783_000.0; // 2**63.5
    let dwarf = 0.5 / GIANT;
    let (mut s1, mut s2, mut s3) = (0.0, 0.0, 0.0);
    let (mut x1max, mut x3max) = (0.0, 0.0);
    let giant = GIANT / x.len() as f64;
    for x in x {
        let size = x.abs();
        if size > dwarf && size < giant {
            s2 += size * size;
        } else if size > dwarf {
            if size > x1max {
                s1 = 1.0 + s1 * square(x1max / size);
                x1max = size;
            } else {
                s1 += square(size / x1max);
            }
        } else if size > x3max {
            s3 = 1.0 + s3 * square(x3max / size);
            x3max = size;
        } else if size != 0.0 {
            // (a value that is no number comes here too)
            s3 += square(size / x3max);
        }
    }
    if s1 != 0.0 {
        x1max * (s1 + (s2 / x1max) / x1max).sqrt()
    } else if s2 == 0.0 {
        x3max * s3.sqrt()
    } else if s2 >= x3max {
        (s2 * (1.0 + (x3max / s2) * (x3max * s3))).sqrt()
    } else {
        (x3max * ((s2 / x3max) + (x3max * s3))).sqrt()
    }
}

/// `fdjac2`, and `fdjac1` for a matrix that is full.
fn differences(
    f: Function,
    x: &mut [f64],
    values: &[f64],
    fjac: &mut [f64],
    error: f64,
    work: &mut [f64],
) {
    let (m, eps) = (values.len(), error.max(EPS).sqrt());
    for j in 0..x.len() {
        let temp = x[j];
        let h = step(eps, temp);
        x[j] = temp + h;
        f(x, work);
        x[j] = temp;
        for i in 0..m {
            fjac[i + m * j] = (work[i] - values[i]) / h;
        }
    }
}

fn step(eps: f64, x: f64) -> f64 {
    match eps * x.abs() {
        0.0 => eps,
        h => h,
    }
}

/// `fdjac1` for a matrix with few diagonals; how often it asked the function.
fn band(
    f: Function,
    x: &mut [f64],
    values: &[f64],
    fjac: &mut [f64],
    error: f64,
    (below, above): (usize, usize),
    work: &mut [f64],
) -> usize {
    let (n, eps) = (x.len(), error.max(EPS).sqrt());
    let together = below + above + 1;
    for k in 0..together {
        let before = x.to_vec();
        for j in (k..n).step_by(together) {
            x[j] = before[j] + step(eps, before[j]);
        }
        f(x, work);
        x.copy_from_slice(&before);
        for j in (k..n).step_by(together) {
            let h = step(eps, x[j]);
            for i in 0..n {
                let inside = i + above >= j && i <= j + below;
                fjac[i + n * j] = if inside {
                    (work[i] - values[i]) / h
                } else {
                    0.0
                };
            }
        }
    }
    together
}

/// `transpose(q)` times `v`, with the reflections that [`qrfac`] leaves.
fn reflect(m: usize, a: &[f64], v: &mut [f64]) {
    for j in 0..a.len() / m {
        let column = &a[m * j + j..m * (j + 1)];
        if column[0] != 0.0 {
            let temp = -dot(column, &v[j..]) / column[0];
            for (v, a) in v[j..].iter_mut().zip(column) {
                *v += a * temp;
            }
        }
    }
}

/// `a[:, order] = q*r`: the reflections in place of `a`, the diagonal of `r`
/// and the lengths of the columns.
fn qrfac(
    m: usize,
    a: &mut [f64],
    mut order: Option<&mut Vec<usize>>,
    rdiag: &mut [f64],
    acnorm: &mut [f64],
    wa: &mut [f64],
) {
    let n = rdiag.len();
    for j in 0..n {
        acnorm[j] = enorm(&a[j * m..(j + 1) * m]);
        rdiag[j] = acnorm[j];
        wa[j] = rdiag[j];
    }
    if let Some(order) = &mut order {
        **order = (0..n).collect();
    }
    for j in 0..m.min(n) {
        limit::tick();
        if let Some(order) = &mut order {
            let mut most = j;
            for k in j..n {
                if rdiag[k] > rdiag[most] {
                    most = k;
                }
            }
            if most != j {
                (0..m).for_each(|i| a.swap(i + m * j, i + m * most));
                rdiag[most] = rdiag[j];
                wa[most] = wa[j];
                order.swap(j, most);
            }
        }
        let mut size = enorm(&a[m * j + j..m * (j + 1)]);
        if size == 0.0 {
            rdiag[j] = -size;
            continue;
        }
        if a[m * j + j] < 0.0 {
            size = -size;
        }
        a[m * j + j..m * (j + 1)]
            .iter_mut()
            .for_each(|x| *x /= size);
        a[j + m * j] += 1.0;
        let (left, right) = a.split_at_mut(m * (j + 1));
        let column = &left[m * j + j..];
        for k in j + 1..n {
            let other = &mut right[m * (k - j - 1)..m * (k - j)];
            let temp = dot(column, &other[j..]) / column[0];
            for (x, c) in other[j..].iter_mut().zip(column) {
                *x -= temp * c;
            }
            if order.is_some() && rdiag[k] != 0.0 {
                let temp = other[j] / rdiag[k];
                rdiag[k] *= f64::max(0.0, 1.0 - temp * temp).sqrt();
                if 0.05 * square(rdiag[k] / wa[k]) <= EPS {
                    rdiag[k] = enorm(&other[j + 1..]);
                    wa[k] = rdiag[k];
                }
            }
        }
        rdiag[j] = -size;
    }
}

/// The square matrix `q` in place of its reflections.
fn qform(n: usize, q: &mut [f64], wa: &mut [f64]) {
    for j in 1..n {
        q[j * n..j * n + j].fill(0.0);
    }
    for k in (0..n).rev() {
        for i in k..n {
            wa[i] = q[i + n * k];
            q[i + n * k] = 0.0;
        }
        q[k + n * k] = 1.0;
        if wa[k] != 0.0 {
            for j in k..n {
                let column = &mut q[n * j + k..n * (j + 1)];
                let temp = dot(column, &wa[k..n]) / wa[k];
                for (x, w) in column.iter_mut().zip(&wa[k..n]) {
                    *x -= temp * w;
                }
            }
        }
    }
}

/// The step within `delta` that solves the equations best; `r` is a triangle
/// by rows.
fn dogleg(
    r: &[f64],
    diag: &[f64],
    qtb: &[f64],
    delta: f64,
    x: &mut [f64],
    wa1: &mut [f64],
    wa2: &mut [f64],
) {
    let n = x.len();
    let mut jj = (n * (n + 1)) / 2;
    for k in 0..n {
        let j = n - k - 1;
        jj -= k + 1;
        let sum = dot(&r[jj + 1..jj + 1 + k], &x[j + 1..]);
        let mut temp = r[jj];
        if temp == 0.0 {
            let mut l = j;
            for i in 0..=j {
                temp = temp.max(r[l].abs());
                l += n - i - 1;
            }
            temp *= EPS;
            if temp == 0.0 {
                temp = EPS;
            }
        }
        x[j] = (qtb[j] - sum) / temp;
    }
    for j in 0..n {
        wa1[j] = 0.0;
        wa2[j] = diag[j] * x[j];
    }
    let qnorm = enorm(wa2);
    if qnorm <= delta {
        return;
    }
    let mut l = 0;
    for j in 0..n {
        for w in &mut wa1[j..n] {
            *w += r[l] * qtb[j];
            l += 1;
        }
        wa1[j] /= diag[j];
    }
    let gnorm = enorm(wa1);
    let (mut sgnorm, mut alpha) = (0.0, delta / qnorm);
    if gnorm != 0.0 {
        for j in 0..n {
            wa1[j] /= gnorm;
            wa1[j] /= diag[j];
        }
        let mut l = 0;
        for j in 0..n {
            wa2[j] = dot(&r[l..l + n - j], &wa1[j..n]);
            l += n - j;
        }
        let temp = enorm(wa2);
        sgnorm = (gnorm / temp) / temp;
        alpha = 0.0;
        if sgnorm < delta {
            let bnorm = enorm(qtb);
            let temp = (bnorm / gnorm) * (bnorm / qnorm) * (sgnorm / delta);
            let under = square(temp - delta / qnorm)
                + (1.0 - square(delta / qnorm)) * (1.0 - square(sgnorm / delta));
            let temp = temp - (delta / qnorm) * square(sgnorm / delta) + under.sqrt();
            alpha = ((delta / qnorm) * (1.0 - square(sgnorm / delta))) / temp;
        }
    }
    let temp = (1.0 - alpha) * f64::min(sgnorm, delta);
    for j in 0..n {
        x[j] = temp * wa1[j] + alpha * x[j];
    }
}

/// `a[:, order] = q*r` and what else [`lmpar`] and [`qrsolv`] solve with.
struct Triangle<'a> {
    r: &'a mut [f64],
    /// The rows of `r`.
    m: usize,
    order: &'a [usize],
    diag: &'a [f64],
    qtb: &'a [f64],
}

/// The parameter `par` with which the step `x` has the length `delta`.
fn lmpar(t: &mut Triangle, delta: f64, par: &mut f64, x: &mut [f64]) {
    let (n, m) = (x.len(), t.m);
    let (mut wa1, mut wa2, mut sdiag) = (t.qtb.to_vec(), vec![0.0; n], vec![0.0; n]);
    let rank = (0..n).find(|j| t.r[j + j * m] == 0.0).unwrap_or(n);
    wa1[rank..].fill(0.0);
    for j in (0..rank).rev() {
        wa1[j] /= t.r[j + j * m];
        let temp = wa1[j];
        for i in 0..j {
            wa1[i] -= t.r[i + j * m] * temp;
        }
    }
    (0..n).for_each(|j| x[t.order[j]] = wa1[j]);
    (0..n).for_each(|j| wa2[j] = t.diag[j] * x[j]);
    let mut dxnorm = enorm(&wa2);
    let mut fp = dxnorm - delta;
    if fp <= 0.1 * delta {
        *par = 0.0;
        return;
    }
    let mut parl = 0.0;
    if rank == n {
        for j in 0..n {
            let l = t.order[j];
            wa1[j] = t.diag[l] * (wa2[l] / dxnorm);
        }
        for j in 0..n {
            let sum = dot(&t.r[j * m..j * m + j], &wa1);
            wa1[j] = (wa1[j] - sum) / t.r[j + j * m];
        }
        let temp = enorm(&wa1);
        parl = ((fp / delta) / temp) / temp;
    }
    for j in 0..n {
        let sum = dot(&t.r[j * m..=j * m + j], t.qtb);
        wa1[j] = sum / t.diag[t.order[j]];
    }
    let gnorm = enorm(&wa1);
    let mut paru = gnorm / delta;
    if paru == 0.0 {
        paru = f64::MIN_POSITIVE / delta.min(0.1);
    }
    *par = par.max(parl).min(paru);
    if *par == 0.0 {
        *par = gnorm / dxnorm;
    }
    for iteration in 1.. {
        if *par == 0.0 {
            *par = f64::max(f64::MIN_POSITIVE, paru * 0.001);
        }
        let temp = par.sqrt();
        (0..n).for_each(|j| wa1[j] = temp * t.diag[j]);
        qrsolv(t, &wa1, x, &mut sdiag, &mut wa2);
        (0..n).for_each(|j| wa2[j] = t.diag[j] * x[j]);
        dxnorm = enorm(&wa2);
        let temp = fp;
        fp = dxnorm - delta;
        if fp.abs() <= 0.1 * delta || (parl == 0.0 && fp <= temp && temp < 0.0) || iteration == 10 {
            return;
        }
        for j in 0..n {
            let l = t.order[j];
            wa1[j] = t.diag[l] * (wa2[l] / dxnorm);
        }
        for j in 0..n {
            wa1[j] /= sdiag[j];
            let temp = wa1[j];
            for i in j + 1..n {
                wa1[i] -= t.r[i + j * m] * temp;
            }
        }
        let temp = enorm(&wa1);
        let parc = ((fp / delta) / temp) / temp;
        if fp > 0.0 {
            parl = parl.max(*par);
        }
        if fp < 0.0 {
            paru = paru.min(*par);
        }
        *par = parl.max(*par + parc);
    }
}

/// Solves `a*x = b`, `d*x = 0` in the sense of least squares; the lower half
/// of `r` gets the triangle that does it, with the diagonal `sdiag`.
fn qrsolv(t: &mut Triangle, d: &[f64], x: &mut [f64], sdiag: &mut [f64], wa: &mut [f64]) {
    let (n, m) = (x.len(), t.m);
    let r = &mut *t.r;
    for j in 0..n {
        for i in j..n {
            r[i + j * m] = r[j + i * m];
        }
        x[j] = r[j + j * m];
        wa[j] = t.qtb[j];
    }
    for j in 0..n {
        let l = t.order[j];
        if d[l] != 0.0 {
            sdiag[j..n].fill(0.0);
            sdiag[j] = d[l];
            let mut qtbpj = 0.0;
            for k in j..n {
                if sdiag[k] == 0.0 {
                    continue;
                }
                let (sin, cos);
                if r[m * k + k].abs() < sdiag[k].abs() {
                    let cotan = r[m * k + k] / sdiag[k];
                    sin = 0.5 / (0.25 + 0.25 * square(cotan)).sqrt();
                    cos = sin * cotan;
                } else {
                    let tan = sdiag[k] / r[m * k + k];
                    cos = 0.5 / (0.25 + 0.25 * square(tan)).sqrt();
                    sin = cos * tan;
                }
                r[m * k + k] *= cos;
                r[m * k + k] += sin * sdiag[k];
                let temp = cos * wa[k] + sin * qtbpj;
                qtbpj = -sin * wa[k] + cos * qtbpj;
                wa[k] = temp;
                for i in k + 1..n {
                    let temp = cos * r[i + m * k] + sin * sdiag[i];
                    sdiag[i] = -sin * r[i + m * k] + cos * sdiag[i];
                    r[i + m * k] = temp;
                }
            }
        }
        sdiag[j] = r[m * j + j];
        r[m * j + j] = x[j];
    }
    let rank = (0..n).find(|j| sdiag[*j] == 0.0).unwrap_or(n);
    wa[rank..n].fill(0.0);
    for j in (0..rank).rev() {
        let sum = dot(&r[j * m + j + 1..j * m + rank], &wa[j + 1..rank]);
        wa[j] = (wa[j] - sum) / sdiag[j];
    }
    (0..n).for_each(|j| x[t.order[j]] = wa[j]);
}

/// The rotation that is stored in one number.
fn rotation(x: f64) -> (f64, f64) {
    if x.abs() > 1.0 {
        let cos = 1.0 / x;
        ((1.0 - cos * cos).sqrt(), cos)
    } else {
        (x, (1.0 - x * x).sqrt())
    }
}

/// `a*q`, where `q` is given by the rotations of [`r1updt`].
fn r1mpyq(m: usize, n: usize, a: &mut [f64], v: &[f64], w: &[f64]) {
    let last = (n - 1) * m;
    for j in (0..n - 1).rev() {
        let (sin, cos) = rotation(v[j]);
        for i in 0..m {
            let temp = cos * a[i + j * m] - sin * a[i + last];
            a[i + last] = sin * a[i + j * m] + cos * a[i + last];
            a[i + j * m] = temp;
        }
    }
    for j in 0..n - 1 {
        let (sin, cos) = rotation(w[j]);
        for i in 0..m {
            let temp = cos * a[i + j * m] + sin * a[i + last];
            a[i + last] = -sin * a[i + j * m] + cos * a[i + last];
            a[i + j * m] = temp;
        }
    }
}

/// `sin`, `cos` and the number that stands for them, to turn `(a, b)` so that
/// `b` becomes 0.
fn turn(a: f64, b: f64) -> (f64, f64, f64) {
    if a.abs() < b.abs() {
        let cotan = a / b;
        let sin = 0.5 / (0.25 + 0.25 * square(cotan)).sqrt();
        let cos = sin * cotan;
        let tau = if cos.abs() * f64::MAX > 1.0 {
            1.0 / cos
        } else {
            1.0
        };
        (sin, cos, tau)
    } else {
        let tan = b / a;
        let cos = 0.5 / (0.25 + 0.25 * square(tan)).sqrt();
        (cos * tan, cos, cos * tan)
    }
}

/// Makes the triangle `s` (by rows) plus `u*transpose(v)` a triangle again;
/// `v` and `w` get the rotations.
fn r1updt(n: usize, s: &mut [f64], u: &[f64], v: &mut [f64], w: &mut [f64], sing: &mut bool) {
    let mut jj = n * (n + 1) / 2 - 1;
    w[n - 1] = s[jj];
    for j in (0..n - 1).rev() {
        jj -= n - j;
        w[j] = 0.0;
        if v[j] != 0.0 {
            let (sin, cos, tau) = turn(v[n - 1], v[j]);
            v[n - 1] = sin * v[j] + cos * v[n - 1];
            v[j] = tau;
            for (s, w) in s[jj..].iter_mut().zip(&mut w[j..n]) {
                let temp = cos * *s - sin * *w;
                *w = sin * *s + cos * *w;
                *s = temp;
            }
        }
    }
    (0..n).for_each(|i| w[i] += v[n - 1] * u[i]);
    *sing = false;
    for j in 0..n - 1 {
        if w[j] != 0.0 {
            let (sin, cos, tau) = turn(s[jj], w[j]);
            for (s, w) in s[jj..].iter_mut().zip(&mut w[j..n]) {
                let temp = cos * *s + sin * *w;
                *w = -sin * *s + cos * *w;
                *s = temp;
            }
            w[j] = tau;
        }
        *sing |= s[jj] == 0.0;
        jj += n - j;
    }
    s[jj] = w[n - 1];
    *sing |= s[jj] == 0.0;
}
