//! SLSQP (`scipy/optimize/src/slsqp.c`, `nnls.c`): the least value of a
//! function under constraints, by quadratic models that Lawson and Hanson's
//! least squares with inequalities solves.
//!
//! The names follow the original's.

#![allow(clippy::needless_range_loop)] // (the loops of SciPy's code)

use rsympy_num::limit::tick;

use crate::linalg::{
    Matrix, apply_q, dot, norm, positive_reflector, qr, reflect, reflector, upper,
};

const EPS: f64 = f64::EPSILON;

/// The state between two evaluations.
pub struct Slsqp {
    n: usize,
    m: usize,
    equalities: usize,
    acc: f64,
    tol: f64,
    most: usize,
    alpha: f64,
    f0: f64,
    gs: f64,
    h1: f64,
    h2: f64,
    h3: f64,
    h4: f64,
    t0: f64,
    reset: usize,
    line: usize,
    badlin: bool,
    /// Iterations so far.
    pub iterations: usize,
    /// 0: solved; 1: needs the function and the constraints; -1: needs their
    /// gradients; anything else is why it failed, with SciPy's numbers.
    pub mode: i32,
    /// `L*D*L**T`, the lower half by columns, with `D` on the diagonal.
    bfgs: Vec<f64>,
    x0: Vec<f64>,
    mu: Vec<f64>,
    s: Vec<f64>,
    v: Vec<f64>,
    /// The multipliers of the constraints.
    pub multipliers: Vec<f64>,
}

/// The function and the constraints, `c(x) = 0` first and then `c(x) >= 0`.
pub struct Values<'a> {
    pub f: f64,
    pub gradient: &'a [f64],
    pub constraints: &'a [f64],
    /// The derivatives of a constraint are a row.
    pub normals: &'a Matrix,
}

enum Next {
    Reset,
    Iterate,
    Line,
}

impl Slsqp {
    /// `equalities` of the `m` constraints are equalities; ends after `most`
    /// iterations, or when the function changes less than `acc`.
    pub fn new(n: usize, m: usize, equalities: usize, acc: f64, most: usize) -> Slsqp {
        Slsqp {
            n,
            m,
            equalities,
            acc: acc.abs(),
            tol: 10.0 * acc.abs(),
            most,
            alpha: 0.0,
            f0: 0.0,
            gs: 0.0,
            h1: 0.0,
            h2: 0.0,
            h3: 0.0,
            h4: 0.0,
            t0: 0.0,
            reset: 0,
            line: 0,
            badlin: false,
            iterations: 0,
            mode: 0,
            bfgs: vec![0.0; n * (n + 1) / 2],
            x0: vec![0.0; n],
            mu: vec![0.0; m],
            s: vec![0.0; n + 1],
            v: vec![0.0; n + 1],
            multipliers: vec![0.0; m],
        }
    }

    /// The sum of what the constraints are violated by.
    fn violated(&self, d: &[f64], weights: Option<&[f64]>) -> f64 {
        let mut sum = 0.0;
        for (j, &d) in d.iter().enumerate() {
            let one = f64::max(-d, if j < self.equalities { d } else { 0.0 });
            sum += weights.map_or(1.0, |w| w[j]) * one;
        }
        sum
    }

    fn ends(&self, f: f64, d: &[f64], tolerance: f64) -> bool {
        let small = (f - self.f0).abs() < tolerance || norm(&self.s[..self.n]) < tolerance;
        small && self.violated(d, None) < tolerance && !self.badlin && !f.is_nan()
    }

    /// Goes on until the next evaluation at `x`, or the end; see `mode`. A
    /// bound is NaN where there is none.
    pub fn advance(&mut self, x: &mut [f64], values: &Values, lower: &[f64], upper: &[f64]) {
        let d = values.constraints;
        let mut next = match self.mode {
            0 => Next::Reset,
            -1 => self.update(values),
            _ => {
                let t = values.f + self.violated(d, Some(&self.mu));
                self.h1 = t - self.t0;
                if self.h1 <= self.h3 / 10.0 || self.line > 10 {
                    self.mode = if self.ends(values.f, d, self.acc) {
                        0
                    } else {
                        -1
                    };
                    return;
                }
                self.alpha = f64::max(self.h3 / (2.0 * (self.h3 - self.h1)), 0.1);
                Next::Line
            }
        };
        loop {
            tick();
            next = match next {
                Next::Reset => {
                    self.reset += 1;
                    if self.reset > 5 {
                        self.mode = if self.ends(values.f, d, self.tol) {
                            0
                        } else {
                            8
                        };
                        return;
                    }
                    self.bfgs.fill(0.0);
                    let mut j = 0;
                    for i in 0..self.n {
                        self.bfgs[j] = 1.0;
                        j += self.n - i;
                    }
                    Next::Iterate
                }
                Next::Iterate => match self.iterate(x, values, lower, upper) {
                    Some(next) => next,
                    None => return,
                },
                Next::Line => {
                    self.line += 1;
                    self.h3 *= self.alpha;
                    for i in 0..self.n {
                        self.s[i] *= self.alpha;
                        x[i] = self.x0[i] + self.s[i];
                    }
                    self.mode = 1;
                    return;
                }
            };
        }
    }

    /// Solves the quadratic model; None at an end.
    fn iterate(
        &mut self,
        x: &[f64],
        values: &Values,
        lower: &[f64],
        upper: &[f64],
    ) -> Option<Next> {
        let (n, d) = (self.n, values.constraints);
        self.mode = 9;
        if self.iterations >= self.most {
            return None;
        }
        self.iterations += 1;
        let low: Vec<f64> = x.iter().zip(lower).map(|(x, l)| -x + l).collect();
        let high: Vec<f64> = x.iter().zip(upper).map(|(x, u)| -x + u).collect();
        self.h4 = 1.0;
        self.mode = self.model(values, &low, &high, None);
        self.badlin = false;
        if self.mode == 6 && n == self.equalities {
            self.mode = 4;
        }
        if self.mode == 4 {
            // (the linear constraints contradict each other)
            self.badlin = true;
            let mut rho = 100.0;
            for tries in 0.. {
                self.mode = self.model(values, &low, &high, Some(rho));
                self.h4 = 1.0 - self.s[n];
                if self.mode != 4 || tries == 5 {
                    break;
                }
                rho *= 10.0;
            }
        }
        if self.mode != 1 {
            return None;
        }
        let of = values.normals.transposed_times(0, n, &self.multipliers);
        for i in 0..n {
            self.v[i] = values.gradient[i] - of[i];
        }
        self.f0 = values.f;
        self.x0.copy_from_slice(x);
        self.gs = dot(values.gradient, &self.s);
        self.h1 = self.gs.abs();
        self.h2 = self.violated(d, None);
        for j in 0..self.m {
            let size = self.multipliers[j].abs();
            self.mu[j] = f64::max(size, (self.mu[j] + size) / 2.0);
            self.h1 += size * d[j].abs();
        }
        self.mode = 0;
        if self.h1 < self.acc && self.h2 < self.acc && !self.badlin && !values.f.is_nan() {
            return None;
        }
        self.h1 = self.violated(d, Some(&self.mu));
        self.t0 = values.f + self.h1;
        self.h3 = self.gs - self.h1 * self.h4;
        self.mode = 8;
        if self.h3 >= 0.0 {
            return Some(Next::Reset);
        }
        self.line = 0;
        self.alpha = 1.0;
        Some(Next::Line)
    }

    /// The update of the matrix after a step.
    fn update(&mut self, values: &Values) -> Next {
        let n = self.n;
        let of = values.normals.transposed_times(0, n, &self.multipliers);
        let mut u: Vec<f64> = (0..n)
            .map(|i| values.gradient[i] - of[i] - self.v[i])
            .collect();
        // `v = L*D*L**T*s`
        let l = &self.bfgs;
        let mut v = self.s[..n].to_vec();
        let mut start = 0;
        for i in 0..n {
            for j in i + 1..n {
                v[i] += l[start + j - i] * v[j];
            }
            v[i] *= l[start];
            start += n - i;
        }
        for i in (0..n).rev() {
            start -= n - i;
            for j in i + 1..n {
                v[j] += l[start + j - i] * v[i];
            }
        }
        self.h1 = dot(&self.s, &u);
        self.h2 = dot(&self.s, &v);
        self.h3 = 0.2 * self.h2;
        if self.h1 < self.h3 {
            self.h4 = (self.h2 - self.h3) / (self.h2 - self.h1);
            self.h1 = self.h3;
            for (u, v) in u.iter_mut().zip(&v) {
                *u = self.h4 * *u + (1.0 - self.h4) * v;
            }
        }
        if self.h1 == 0.0 || self.h2 == 0.0 {
            return Next::Reset;
        }
        ldl_update(&mut self.bfgs, &mut u, 1.0 / self.h1);
        ldl_update(&mut self.bfgs, &mut v, -1.0 / self.h2);
        Next::Iterate
    }

    /// `lsq`: the step `s` and the multipliers of the quadratic model, with a
    /// further variable of this weight that makes the constraints agree.
    fn model(&mut self, values: &Values, low: &[f64], high: &[f64], weight: Option<f64>) -> i32 {
        let (orign, m, meq) = (self.n, self.m, self.equalities);
        let n = orign + usize::from(weight.is_some());
        let (mut low, mut high) = (low.to_vec(), high.to_vec());
        if weight.is_some() {
            self.s[orign] = 1.0;
            low.push(0.0);
            high.push(1.0);
        }
        let mut a = Matrix::zeros(n, n);
        let mut b = vec![0.0; n];
        b[..orign].copy_from_slice(values.gradient);
        let mut at = 0;
        for j in 0..orign {
            let diagonal = self.bfgs[at].sqrt();
            a[(j, j)] = diagonal;
            at += 1;
            for i in j + 1..orign {
                a[(j, i)] = self.bfgs[at] * diagonal;
                b[i] -= b[j] * self.bfgs[at];
                at += 1;
            }
        }
        at = 0;
        for (i, b) in b.iter_mut().enumerate().take(orign) {
            *b /= -self.bfgs[at].sqrt();
            at += orign - i;
        }
        if let Some(weight) = weight {
            a[(orign, orign)] = weight;
        }
        let d = values.constraints;
        let mut e = Matrix::zeros(meq, n);
        for j in 0..orign {
            e.column_mut(j)
                .copy_from_slice(&values.normals.column(j)[..meq]);
        }
        if weight.is_some() {
            for i in 0..meq {
                e[(i, orign)] = -d[i];
            }
        }
        let f: Vec<f64> = d[..meq].iter().map(|d| -d).collect();
        let mut h: Vec<f64> = d[meq..].iter().map(|d| -d).collect();
        let has_low: Vec<usize> = (0..n).filter(|&i| !low[i].is_nan()).collect();
        let has_high: Vec<usize> = (0..n).filter(|&i| !high[i].is_nan()).collect();
        h.extend(has_low.iter().map(|&i| low[i]));
        h.extend(has_high.iter().map(|&i| -high[i]));
        let mut g = Matrix::zeros(h.len(), n);
        for j in 0..orign {
            let normals = &values.normals.column(j)[meq..m];
            g.column_mut(j)[..m - meq].copy_from_slice(normals);
        }
        if weight.is_some() {
            for i in 0..m - meq {
                g[(i, orign)] = f64::max(-d[meq + i], 0.0);
            }
        }
        for (k, &i) in has_low.iter().enumerate() {
            g[(m - meq + k, i)] = 1.0;
        }
        for (k, &i) in has_high.iter().enumerate() {
            g[(m - meq + has_low.len() + k, i)] = -1.0;
        }
        let x = &mut self.s[..n];
        let mode = match lsei(a, b, e, f, g, h, x) {
            Ok((equal, unequal)) => {
                self.multipliers[..meq].copy_from_slice(&equal);
                self.multipliers[meq..].copy_from_slice(&unequal[..m - meq]);
                1
            }
            Err(mode) => mode,
        };
        for i in 0..n {
            if x[i] < low[i] {
                x[i] = low[i];
            } else if x[i] > high[i] {
                x[i] = high[i];
            }
        }
        mode
    }
}

/// Least `|a*x - b|` with `e*x = f` and `g*x >= h`: the multipliers of both.
fn lsei(
    mut a: Matrix,
    mut b: Vec<f64>,
    mut e: Matrix,
    mut f: Vec<f64>,
    mut g: Matrix,
    mut h: Vec<f64>,
    x: &mut [f64],
) -> Result<(Vec<f64>, Vec<f64>), i32> {
    let (me, mg, n) = (e.m, g.m, e.n);
    x.fill(0.0);
    if me > n {
        return Err(2);
    }
    let free = n - me;
    // `e = (0 r)*q` by reflections of the rows, from the last on (`dgerq2`)
    let mut taus = vec![0.0; me];
    let mut rows = vec![vec![]; me];
    for i in (0..me).rev() {
        let last = free + i;
        let mut row: Vec<f64> = (0..last).map(|j| e[(i, j)]).collect();
        let (beta, tau) = reflector(e[(i, last)], &mut row);
        e[(i, last)] = beta;
        reflect_rows(&mut e, i, last, &row, tau);
        (taus[i], rows[i]) = (tau, row);
    }
    for i in (0..me).rev() {
        let (last, rows_of_a, rows_of_g) = (free + i, a.m, mg);
        reflect_rows(&mut a, rows_of_a, last, &rows[i], taus[i]);
        reflect_rows(&mut g, rows_of_g, last, &rows[i], taus[i]);
    }
    for i in 0..me {
        let d = e[(i, free + i)].abs();
        if d < EPS || d.is_nan() {
            return Err(6);
        }
    }
    x[free..].copy_from_slice(&f);
    upper(&e, free, false, &mut x[free..]);
    let mut unequal = vec![0.0; mg];
    if me < n {
        let fixed = a.times(free, &x[free..]);
        let rest: Vec<f64> = b.iter().zip(fixed).map(|(b, a)| b - a).collect();
        let part = |a: &Matrix| Matrix {
            m: a.m,
            n: free,
            data: a.data[..a.m * free].to_vec(),
        };
        if mg == 0 {
            full_rank(part(&a), rest, &mut x[..free])?;
        } else {
            let fixed = g.times(free, &x[free..]);
            h.iter_mut().zip(fixed).for_each(|(h, g)| *h -= g);
            let solved = lsi(part(&a), rest, part(&g), h, &mut x[..free]);
            // (without equations the original stops here in any case)
            unequal = solved?;
            if me == 0 {
                return Ok((vec![], unequal));
            }
        }
    }
    let ax = a.times(0, x);
    b.iter_mut().zip(ax).for_each(|(b, a)| *b = a - *b);
    let (one, two) = (
        a.transposed_times(free, me, &b),
        g.transposed_times(free, me, &unequal),
    );
    for i in 0..me {
        f[i] = one[i] - two[i];
    }
    for i in 0..me {
        let last = free + i;
        let s = taus[i] * (dot(&rows[i], x) + x[last]);
        x.iter_mut().zip(&rows[i]).for_each(|(x, v)| *x -= s * v);
        x[last] -= s;
    }
    upper(&e, free, true, &mut f);
    Ok((f, unequal))
}

/// `a[:rows] * (1 - tau*v*v**T)` for `v = (row, 1)`.
fn reflect_rows(a: &mut Matrix, rows: usize, last: usize, row: &[f64], tau: f64) {
    for k in 0..rows {
        let mut s = a[(k, last)];
        for (j, v) in row.iter().enumerate() {
            s += a[(k, j)] * v;
        }
        s *= tau;
        a[(k, last)] -= s;
        for (j, v) in row.iter().enumerate() {
            a[(k, j)] -= s * v;
        }
    }
}

/// Least `|a*x - b|` where nothing else is asked (`dgelsy`).
fn full_rank(mut a: Matrix, mut b: Vec<f64>, x: &mut [f64]) -> Result<(), i32> {
    let mut order: Vec<usize> = (0..a.n).collect();
    for j in 0..a.n {
        let size = |a: &Matrix, k: usize| norm(&a.column(k)[j..]);
        let k = (j..a.n).fold(j, |m, k| if size(&a, k) > size(&a, m) { k } else { m });
        for i in 0..a.m {
            let (p, q) = (i + j * a.m, i + k * a.m);
            a.data.swap(p, q);
        }
        order.swap(j, k);
        let mut v = a.column(j)[j + 1..].to_vec();
        let (beta, tau) = reflector(a[(j, j)], &mut v);
        a[(j, j)] = beta;
        for k in j + 1..a.n {
            reflect(tau, &v, &mut a.column_mut(k)[j..]);
        }
        reflect(tau, &v, &mut b[j..]);
        if beta.abs() <= EPS.sqrt() * a[(0, 0)].abs() {
            return Err(7);
        }
    }
    b.truncate(a.n);
    upper(&a, 0, false, &mut b);
    for (b, &j) in b.iter().zip(&order) {
        x[j] = *b;
    }
    Ok(())
}

/// Least `|a*x - b|` with `g*x >= h`: the multipliers.
fn lsi(
    mut a: Matrix,
    mut b: Vec<f64>,
    mut g: Matrix,
    mut h: Vec<f64>,
    x: &mut [f64],
) -> Result<Vec<f64>, i32> {
    let n = a.n;
    let taus = qr(&mut a);
    apply_q(&a, &taus, true, &mut b);
    if (0..n.min(a.m)).any(|i| a[(i, i)].abs() < EPS || a[(i, i)].is_nan()) {
        return Err(5);
    }
    // `g = g/r`
    for j in 0..n {
        for k in 0..j {
            let r = a[(k, j)];
            if r != 0.0 {
                for i in 0..g.m {
                    g[(i, j)] -= r * g[(i, k)];
                }
            }
        }
        let r = a[(j, j)];
        g.column_mut(j).iter_mut().for_each(|g| *g /= r);
    }
    let gb = g.times(0, &b[..n]);
    h.iter_mut().zip(gb).for_each(|(h, g)| *h -= g);
    let multipliers = ldp(&g, &h, x)?;
    x.iter_mut().zip(&b).for_each(|(x, b)| *x += b);
    upper(&a, 0, false, x);
    Ok(multipliers)
}

/// The shortest `x` with `g*x >= h`: the multipliers.
fn ldp(g: &Matrix, h: &[f64], x: &mut [f64]) -> Result<Vec<f64>, i32> {
    let (m, n) = (g.m, g.n);
    x.fill(0.0);
    if n == 0 {
        return Err(2);
    }
    if m == 0 {
        return Ok(vec![]);
    }
    let mut a = Matrix::zeros(n + 1, m);
    for j in 0..m {
        for i in 0..n {
            a[(i, j)] = g[(j, i)];
        }
        a[(n, j)] = h[j];
    }
    let mut b = vec![0.0; n + 1];
    b[n] = 1.0;
    let (mut y, rest) = nnls(a, b, 3 * m).ok_or(3)?;
    if rest <= 0.0 {
        return Err(4);
    }
    let left = 1.0 - dot(h, &y);
    if (1.0 + left) - 1.0 <= 0.0 || left.is_nan() {
        return Err(4);
    }
    let factor = 1.0 / left;
    for (x, s) in x.iter_mut().zip(g.transposed_times(0, n, &y)) {
        *x = factor * s;
    }
    y.iter_mut().for_each(|y| *y *= factor);
    Ok(y)
}

/// Least `|a*x - b|` with `x >= 0`, and how far it is; None if that takes
/// more iterations than allowed.
pub fn nnls(mut a: Matrix, mut b: Vec<f64>, most: usize) -> Option<(Vec<f64>, f64)> {
    let (m, n) = (a.m, a.n);
    let mut order: Vec<usize> = (0..n).collect();
    let (mut x, mut w) = (vec![0.0; n], vec![0.0; n]);
    let mut used = 0;
    let mut iterations = 0;
    while used < m.min(n) {
        tick();
        for &j in &order[used..] {
            w[j] = dot(&a.column(j)[used..], &b[used..]);
        }
        // the next variable that may be above 0
        let found = loop {
            let mut best = (0.0, used);
            for (k, &j) in order.iter().enumerate().skip(used) {
                if w[j] > best.0 {
                    best = (w[j], k);
                }
            }
            if best.0 <= 0.0 {
                break None;
            }
            let j = order[best.1];
            let size = if used > 0 {
                norm(&a.column(j)[..used])
            } else {
                0.0
            };
            let spacing = if size > 0.0 {
                size.next_up() - size
            } else {
                0.0
            };
            let head = a[(used, j)];
            let (pivot, tau) = positive_reflector(head, &mut a.column_mut(j)[used + 1..]);
            if pivot.abs() > 100.0 * spacing {
                let mut z = b.clone();
                reflect(tau, &a.column(j)[used + 1..], &mut z[used..]);
                if z[used] / pivot > 0.0 {
                    break Some((best.1, j, pivot, tau, z));
                }
            }
            w[j] = 0.0;
        };
        let Some((k, j, pivot, tau, mut z)) = found else {
            break;
        };
        b.copy_from_slice(&z);
        order[k] = order[used];
        order[used] = j;
        used += 1;
        let v = a.column(j)[used..].to_vec();
        for &k in &order[used..] {
            reflect(tau, &v, &mut a.column_mut(k)[used - 1..]);
        }
        a[(used - 1, j)] = pivot;
        a.column_mut(j)[used..].fill(0.0);
        w[j] = 0.0;
        let solve = |a: &Matrix, order: &[usize], z: &mut [f64]| {
            for i in (0..order.len()).rev() {
                let column = a.column(order[i]);
                z[i] /= column[i];
                let x = z[i];
                z[..i].iter_mut().zip(column).for_each(|(z, a)| *z -= a * x);
            }
        };
        solve(&a, &order[..used], &mut z);
        loop {
            tick();
            iterations += 1;
            if iterations >= most {
                return None;
            }
            let mut alpha = 2.0;
            let mut out = 0;
            for (i, &k) in order[..used].iter().enumerate() {
                if z[i] <= 0.0 {
                    let t = -x[k] / (z[i] - x[k]);
                    if alpha > t {
                        (alpha, out) = (t, i);
                    }
                }
            }
            if alpha == 2.0 {
                break;
            }
            for (i, &k) in order[..used].iter().enumerate() {
                x[k] += alpha * (z[i] - x[k]);
            }
            // the variables that came to 0 go out
            loop {
                let gone = order[out];
                x[gone] = 0.0;
                for j in out + 1..used {
                    let k = order[j];
                    order[j - 1] = k;
                    let (c, s, r) = positive_turn(a[(j - 1, k)], a[(j, k)]);
                    a[(j - 1, k)] = r;
                    a[(j, k)] = 0.0;
                    for l in (0..n).filter(|&l| l != k) {
                        let (p, q) = (a[(j - 1, l)], a[(j, l)]);
                        a[(j - 1, l)] = c * p + s * q;
                        a[(j, l)] = -s * p + c * q;
                    }
                    let (p, q) = (b[j - 1], b[j]);
                    b[j - 1] = c * p + s * q;
                    b[j] = -s * p + c * q;
                }
                used -= 1;
                order[used] = gone;
                match order[..used].iter().position(|&k| x[k] <= 0.0) {
                    Some(k) => out = k,
                    None => break,
                }
            }
            z.copy_from_slice(&b);
            solve(&a, &order[..used], &mut z);
        }
        for (i, &k) in order[..used].iter().enumerate() {
            x[k] = z[i];
        }
    }
    let rest = if used < m { norm(&b[used..]) } else { 0.0 };
    Some((x, rest))
}

/// `dlartgp`: `(c, s, r)` with `r >= 0`.
fn positive_turn(f: f64, g: f64) -> (f64, f64, f64) {
    if g == 0.0 {
        (1f64.copysign(f), 0.0, f.abs())
    } else if f == 0.0 {
        (0.0, 1f64.copysign(g), g.abs())
    } else {
        let r = f.hypot(g);
        (f / r, g / r, r)
    }
}

/// `a + sigma*z*z**T` for `a = L*D*L**T`.
fn ldl_update(a: &mut [f64], z: &mut [f64], sigma: f64) {
    if sigma == 0.0 {
        return;
    }
    let n = z.len();
    let mut w = z.to_vec();
    let mut t = 1.0 / sigma;
    let mut ij = 0;
    if sigma <= 0.0 {
        for i in 0..n {
            let v = w[i];
            t += v * v / a[ij];
            for w in &mut w[i + 1..n] {
                ij += 1;
                *w -= v * a[ij];
            }
            ij += 1;
        }
        if t >= 0.0 {
            t = EPS / sigma;
        }
        for i in 0..n {
            ij -= i + 1;
            let u = w[n - i - 1];
            w[n - i - 1] = t;
            t -= u * u / a[ij];
        }
    }
    for i in 0..n {
        let v = z[i];
        let delta = v / a[ij];
        let tp = if sigma < 0.0 { w[i] } else { t + delta * v };
        let alpha = tp / t;
        a[ij] *= alpha;
        let beta = delta / tp;
        for z in &mut z[i + 1..n] {
            ij += 1;
            if alpha <= 4.0 {
                *z -= v * a[ij];
                a[ij] += beta * *z;
            } else {
                let u = a[ij];
                a[ij] = t / tp * u + beta * *z;
                *z -= v * u;
            }
        }
        ij += 1;
        t = tp;
    }
}
