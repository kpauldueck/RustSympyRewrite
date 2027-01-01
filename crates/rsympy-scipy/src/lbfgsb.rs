//! L-BFGS-B 3.0 (`scipy/optimize/src/lbfgsb.c`): the least value of a smooth
//! function of many variables that may have bounds.
//!
//! The names follow the original's; matrices are kept by columns.

#![allow(clippy::needless_range_loop)] // (the loops of SciPy's code)

use rsympy_num::limit::tick;

const EPS: f64 = f64::EPSILON;

/// What [`Lbfgsb::advance`] needs next, or why it ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Task {
    /// The function and its gradient at `x`.
    Evaluate,
    /// Nothing: one more iteration is done.
    Iterated,
    /// The projected gradient is small enough.
    SmallGradient,
    /// The function became only a little less.
    SmallChange,
    /// No lower value was found along the last direction.
    Abnormal,
    /// A lower bound is above the upper one.
    NotFeasible,
}

enum Place {
    Start,
    First,
    Search,
    Iterated,
}

/// The state between two evaluations.
pub struct Lbfgsb {
    n: usize,
    m: usize,
    lower: Vec<f64>,
    upper: Vec<f64>,
    /// Which bounds each variable has: 0 none, 1 lower, 2 both, 3 upper.
    nbd: Vec<u8>,
    pgtol: f64,
    tol: f64,
    maxls: usize,
    place: Place,
    /// The last steps, `n` numbers for each, in a ring.
    pub ws: Vec<f64>,
    /// The changes of the gradient in them.
    pub wy: Vec<f64>,
    /// How many steps were remembered so far.
    pub updates: usize,
    sy: Vec<f64>,
    ss: Vec<f64>,
    wt: Vec<f64>,
    wn: Vec<f64>,
    wn1: Vec<f64>,
    z: Vec<f64>,
    r: Vec<f64>,
    d: Vec<f64>,
    t: Vec<f64>,
    p: Vec<f64>,
    c: Vec<f64>,
    wbp: Vec<f64>,
    v: Vec<f64>,
    index: Vec<usize>,
    iwhere: Vec<i8>,
    indx2: Vec<usize>,
    constrained: bool,
    boxed: bool,
    updated: bool,
    col: usize,
    head: usize,
    tail: usize,
    iter: usize,
    nfree: usize,
    nenter: usize,
    ileave: usize,
    theta: f64,
    fold: f64,
    gd: f64,
    gdold: f64,
    stp: f64,
    stpmx: f64,
    dtd: f64,
    sbgnrm: f64,
    ifun: usize,
    search: Option<Search>,
    last: Option<Search>,
}

/// A matrix could not be factored; the memory must be cleared.
struct Singular;

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// `y += a*x`
fn add(a: f64, x: &[f64], y: &mut [f64]) {
    for (y, x) in y.iter_mut().zip(x) {
        *y += a * x;
    }
}

/// `U**T * U` in place of the upper half of a matrix of `n` columns, with
/// `lda` numbers between two of them.
fn cholesky(a: &mut [f64], lda: usize, n: usize) -> Result<(), Singular> {
    for j in 0..n {
        for i in 0..j {
            let s: f64 = (0..i).map(|k| a[k + lda * i] * a[k + lda * j]).sum();
            a[i + lda * j] = (a[i + lda * j] - s) / a[i + lda * i];
        }
        let s: f64 = (0..j).map(|k| a[k + lda * j] * a[k + lda * j]).sum();
        let d = a[j + lda * j] - s;
        if d <= 0.0 || d.is_nan() {
            return Err(Singular);
        }
        a[j + lda * j] = d.sqrt();
    }
    Ok(())
}

/// Solves with the triangle `U`, or with its transpose.
fn triangle(
    u: &[f64],
    lda: usize,
    n: usize,
    transposed: bool,
    b: &mut [f64],
) -> Result<(), Singular> {
    if (0..n).any(|i| u[i + lda * i] == 0.0) {
        return Err(Singular);
    }
    if transposed {
        for i in 0..n {
            let s: f64 = (0..i).map(|k| u[k + lda * i] * b[k]).sum();
            b[i] = (b[i] - s) / u[i + lda * i];
        }
    } else {
        for i in (0..n).rev() {
            b[i] /= u[i + lda * i];
            for k in 0..i {
                b[k] -= b[i] * u[k + lda * i];
            }
        }
    }
    Ok(())
}

/// The product of the middle matrix of the compact formula with `v`.
fn bmv(
    m: usize,
    sy: &[f64],
    wt: &[f64],
    col: usize,
    v: &[f64],
    p: &mut [f64],
) -> Result<(), Singular> {
    if col == 0 {
        return Ok(());
    }
    p[col] = v[col];
    for i in 1..col {
        let mut s = 0.0;
        for k in 0..i {
            s += sy[i + m * k] * v[k] / sy[k + m * k];
        }
        p[col + i] = v[col + i] + s;
    }
    triangle(wt, m, col, true, &mut p[col..])?;
    for i in 0..col {
        p[i] = v[i] / sy[i + m * i].sqrt();
    }
    triangle(wt, m, col, false, &mut p[col..])?;
    for i in 0..col {
        p[i] = -p[i] / sy[i + m * i].sqrt();
    }
    for i in 0..col {
        let mut s = 0.0;
        for k in i + 1..col {
            s += sy[k + m * i] * p[col + k] / sy[i + m * i];
        }
        p[i] += s;
    }
    Ok(())
}

/// Moves the least of `t[..=n]` to the end, and keeps the rest a heap; makes
/// it one first if `!heap`.
fn least_last(n: usize, t: &mut [f64], order: &mut [usize], heap: bool) {
    if !heap {
        for k in 2..=n + 1 {
            let (x, place) = (t[k - 1], order[k - 1]);
            let mut i = k;
            while i > 1 {
                let j = i / 2;
                if x >= t[j - 1] || x.is_nan() {
                    break;
                }
                t[i - 1] = t[j - 1];
                order[i - 1] = order[j - 1];
                i = j;
            }
            (t[i - 1], order[i - 1]) = (x, place);
        }
    }
    if n > 0 {
        let mut i = 1;
        let out = (t[0], order[0]);
        let (x, place) = (t[n], order[n]);
        loop {
            let mut j = i + i;
            if j > n {
                break;
            }
            if t[j] < t[j - 1] {
                j += 1;
            }
            if t[j - 1] >= x || t[j - 1].is_nan() || x.is_nan() {
                break;
            }
            t[i - 1] = t[j - 1];
            order[i - 1] = order[j - 1];
            i = j;
        }
        (t[i - 1], order[i - 1]) = (x, place);
        (t[n], order[n]) = out;
    }
}

impl Lbfgsb {
    /// `memory` is how many steps are remembered, `factr*eps` the relative
    /// change of the function and `pgtol` the projected gradient at which it
    /// ends, `maxls` the most evaluations along one direction. Bounds are
    /// infinite where there are none.
    pub fn new(
        lower: &[f64],
        upper: &[f64],
        memory: usize,
        factr: f64,
        pgtol: f64,
        maxls: usize,
    ) -> Lbfgsb {
        let (n, m) = (lower.len(), memory);
        let nbd = lower.iter().zip(upper);
        let nbd = nbd.map(|(l, u)| match (l.is_infinite(), u.is_infinite()) {
            (true, true) => 0,
            (false, true) => 1,
            (false, false) => 2,
            (true, false) => 3,
        });
        Lbfgsb {
            n,
            m,
            lower: lower.to_vec(),
            upper: upper.to_vec(),
            nbd: nbd.collect(),
            pgtol,
            tol: factr * EPS,
            maxls,
            place: Place::Start,
            ws: vec![0.0; n * m],
            wy: vec![0.0; n * m],
            updates: 0,
            sy: vec![0.0; m * m],
            ss: vec![0.0; m * m],
            wt: vec![0.0; m * m],
            wn: vec![0.0; 4 * m * m],
            wn1: vec![0.0; 4 * m * m],
            z: vec![0.0; n],
            r: vec![0.0; n],
            d: vec![0.0; n],
            t: vec![0.0; n],
            p: vec![0.0; 2 * m],
            c: vec![0.0; 2 * m],
            wbp: vec![0.0; 2 * m],
            v: vec![0.0; 2 * m],
            index: vec![0; n],
            iwhere: vec![0; n],
            indx2: vec![0; n],
            constrained: false,
            boxed: false,
            updated: false,
            col: 0,
            head: 0,
            tail: 0,
            iter: 0,
            nfree: n,
            nenter: 0,
            ileave: 0,
            theta: 1.0,
            fold: 0.0,
            gd: 0.0,
            gdold: 0.0,
            stp: 0.0,
            stpmx: 0.0,
            dtd: 0.0,
            sbgnrm: 0.0,
            ifun: 0,
            search: None,
            last: None,
        }
    }

    /// Goes on with the value `f` and the gradient `g` at `x`; `x` becomes
    /// the next point. The first call only moves `x` between the bounds.
    pub fn advance(&mut self, x: &mut [f64], f: &mut f64, g: &mut [f64]) -> Task {
        tick();
        match self.place {
            Place::Start => {
                for i in 0..self.n {
                    if self.nbd[i] == 2 && self.lower[i] > self.upper[i] {
                        return Task::NotFeasible;
                    }
                }
                self.active(x);
                self.place = Place::First;
                return Task::Evaluate;
            }
            Place::First => {
                self.projected(x, g);
                if self.sbgnrm <= self.pgtol {
                    return Task::SmallGradient;
                }
            }
            Place::Search => {}
            Place::Iterated => {
                if let Some(end) = self.iterated(*f, g) {
                    return end;
                }
            }
        }
        let mut searching = matches!(self.place, Place::Search);
        loop {
            if !searching && self.direction(x, g).is_err() {
                self.clear();
                continue;
            }
            let ok = self.line_search(x, *f, g, !searching);
            searching = false;
            if ok.is_err() || self.ifun.saturating_sub(1) >= self.maxls {
                x.copy_from_slice(&self.t);
                g.copy_from_slice(&self.r);
                *f = self.fold;
                if self.col == 0 {
                    self.iter += 1;
                    return Task::Abnormal;
                }
                self.clear();
            } else if self.search.is_some() {
                self.place = Place::Search;
                return Task::Evaluate;
            } else {
                self.iter += 1;
                self.projected(x, g);
                self.place = Place::Iterated;
                return Task::Iterated;
            }
        }
    }

    /// Forgets the steps so far.
    fn clear(&mut self) {
        (self.col, self.head, self.updates) = (0, 0, 0);
        self.theta = 1.0;
        self.updated = false;
        self.search = None;
    }

    /// The tests after an iteration, and the update of the matrices.
    fn iterated(&mut self, f: f64, g: &[f64]) -> Option<Task> {
        if self.sbgnrm <= self.pgtol {
            return Some(Task::SmallGradient);
        }
        let size = self.fold.abs().max(f.abs()).max(1.0);
        if self.fold - f <= self.tol * size {
            return Some(Task::SmallChange);
        }
        for (r, g) in self.r.iter_mut().zip(g) {
            *r = g - *r;
        }
        let rr = dot(&self.r, &self.r).sqrt().powi(2);
        let (dr, least);
        if self.stp == 1.0 {
            dr = self.gd - self.gdold;
            least = -self.gdold;
        } else {
            dr = (self.gd - self.gdold) * self.stp;
            for d in &mut self.d {
                *d *= self.stp;
            }
            least = -self.gdold * self.stp;
        }
        if dr <= EPS * least {
            self.updated = false;
            return None;
        }
        self.updated = true;
        self.updates += 1;
        self.remember(rr, dr);
        if self.formt().is_err() {
            self.clear();
        }
        None
    }

    fn active(&mut self, x: &mut [f64]) {
        self.boxed = true;
        for i in 0..self.n {
            let (l, u, nbd) = (self.lower[i], self.upper[i], self.nbd[i]);
            if (nbd == 1 || nbd == 2) && x[i] <= l {
                x[i] = l;
            } else if nbd >= 2 && x[i] >= u {
                x[i] = u;
            }
            self.boxed &= nbd == 2;
            self.constrained |= nbd != 0;
            self.iwhere[i] = match nbd {
                0 => -1,
                2 if u - l <= 0.0 => 3,
                _ => 0,
            };
        }
    }

    /// The largest part of the projected gradient.
    fn projected(&mut self, x: &[f64], g: &[f64]) {
        self.sbgnrm = 0.0;
        for i in 0..self.n {
            let mut gi = g[i];
            if gi.is_nan() {
                self.sbgnrm = gi;
                return;
            }
            if self.nbd[i] != 0 {
                if gi < 0.0 {
                    if self.nbd[i] >= 2 {
                        gi = f64::max(x[i] - self.upper[i], gi);
                    }
                } else if self.nbd[i] <= 2 {
                    gi = f64::min(x[i] - self.lower[i], gi);
                }
            }
            self.sbgnrm = self.sbgnrm.max(gi.abs());
        }
    }

    /// The direction `d` from `x` to the least value of the model.
    fn direction(&mut self, x: &[f64], g: &[f64]) -> Result<(), Singular> {
        let form = if self.constrained || self.col == 0 {
            self.cauchy(x, g)?;
            self.free()
        } else {
            self.z.copy_from_slice(x);
            self.updated
        };
        if self.nfree != 0 && self.col != 0 {
            if form {
                self.formk()?;
            }
            self.cmprlb(x, g)?;
            self.subspace(x, g)?;
        }
        for i in 0..self.n {
            self.d[i] = self.z[i] - x[i];
        }
        Ok(())
    }

    /// The first least value along the projected gradient, in `z`.
    fn cauchy(&mut self, x: &[f64], g: &[f64]) -> Result<(), Singular> {
        let (n, m, col) = (self.n, self.m, self.col);
        if self.sbgnrm <= 0.0 {
            self.z.copy_from_slice(x);
            return Ok(());
        }
        let theta = self.theta;
        let mut bounded = true;
        let mut nfree = n;
        // (the times when a variable meets its bound are `t[..breaks]`)
        let mut breaks = 0;
        let (mut least, mut least_at) = (0.0, 0);
        let mut f1 = 0.0;
        let (p, c, wbp, v) = (&mut self.p, &mut self.c, &mut self.wbp, &mut self.v);
        let (t, d, order) = (&mut self.t, &mut self.d, &mut self.indx2);
        p[..2 * col].fill(0.0);
        for i in 0..n {
            let neggi = -g[i];
            let nbd = self.nbd[i];
            let (tl, tu) = (x[i] - self.lower[i], self.upper[i] - x[i]);
            if self.iwhere[i] != 3 && self.iwhere[i] != -1 {
                self.iwhere[i] = if nbd <= 2 && tl <= 0.0 {
                    i8::from(neggi <= 0.0)
                } else if nbd >= 2 && tu <= 0.0 {
                    if neggi >= 0.0 { 2 } else { 0 }
                } else if neggi.abs() <= 0.0 {
                    -3
                } else {
                    0
                };
            }
            if self.iwhere[i] != 0 && self.iwhere[i] != -1 {
                d[i] = 0.0;
                continue;
            }
            d[i] = neggi;
            f1 -= neggi * neggi;
            for j in 0..col {
                let k = i + n * ((self.head + j) % m);
                p[j] += self.wy[k] * neggi;
                p[col + j] += self.ws[k] * neggi;
            }
            let time = if nbd <= 2 && nbd != 0 && neggi < 0.0 {
                tl / -neggi
            } else if nbd >= 2 && neggi > 0.0 {
                tu / neggi
            } else {
                nfree -= 1;
                order[nfree] = i;
                bounded &= neggi.abs() <= 0.0;
                continue;
            };
            order[breaks] = i;
            t[breaks] = time;
            if breaks == 0 || time < least {
                (least, least_at) = (time, breaks);
            }
            breaks += 1;
        }
        if theta != 1.0 {
            for x in &mut p[col..2 * col] {
                *x *= theta;
            }
        }
        self.z.copy_from_slice(x);
        if breaks == 0 && nfree == n {
            return Ok(());
        }
        c[..2 * col].fill(0.0);
        let mut f2 = -theta * f1;
        let f2_first = f2;
        if col > 0 {
            bmv(m, &self.sy, &self.wt, col, p, v)?;
            f2 -= dot(&v[..2 * col], &p[..2 * col]);
        }
        let mut dtm = -f1 / f2;
        let (mut sum, mut tj) = (0.0, 0.0);
        for iter in 0..breaks {
            let last = breaks - 1 - iter;
            let before = tj;
            let at = if iter == 0 {
                tj = least;
                order[least_at]
            } else {
                if iter == 1 && least_at != breaks - 1 {
                    t[least_at] = t[breaks - 1];
                    order[least_at] = order[breaks - 1];
                }
                least_last(last, t, order, iter > 1);
                tj = t[last];
                order[last]
            };
            let dt = tj - before;
            if dtm < dt {
                break;
            }
            sum += dt;
            let step = d[at];
            d[at] = 0.0;
            let bound = if step > 0.0 {
                self.iwhere[at] = 2;
                self.upper[at]
            } else {
                self.iwhere[at] = 1;
                self.lower[at]
            };
            self.z[at] = bound;
            let far = bound - x[at];
            let square = step * step;
            f1 = f1 + dt * f2 + square - theta * step * far;
            f2 -= theta * square;
            if col > 0 {
                add(dt, &p[..2 * col], c);
                for j in 0..col {
                    let k = at + n * ((self.head + j) % m);
                    wbp[j] = self.wy[k];
                    wbp[col + j] = theta * self.ws[k];
                }
                bmv(m, &self.sy, &self.wt, col, wbp, v)?;
                let v = &v[..2 * col];
                let (wmc, wmp, wmw) = (dot(v, c), dot(v, p), dot(v, wbp));
                add(-step, &wbp[..2 * col], p);
                f1 += step * wmc;
                f2 = f2 + step * 2.0 * wmp - square * wmw;
            }
            f2 = f64::max(EPS * f2_first, f2);
            dtm = if last == 0 && bounded { 0.0 } else { -f1 / f2 };
        }
        if dtm <= 0.0 {
            dtm = 0.0;
        }
        sum += dtm;
        add(sum, d, &mut self.z);
        add(dtm, &p[..2 * col], c);
        Ok(())
    }

    /// Which variables are free at the point of [`Lbfgsb::cauchy`]; whether
    /// the matrix must be formed again.
    fn free(&mut self) -> bool {
        self.nenter = 0;
        self.ileave = self.n;
        if self.iter > 0 && self.constrained {
            for i in 0..self.n {
                let k = self.index[i];
                if i < self.nfree {
                    if self.iwhere[k] > 0 {
                        self.ileave -= 1;
                        self.indx2[self.ileave] = k;
                    }
                } else if self.iwhere[k] <= 0 {
                    self.indx2[self.nenter] = k;
                    self.nenter += 1;
                }
            }
        }
        let form = self.ileave < self.n || self.nenter > 0 || self.updated;
        self.nfree = 0;
        let mut last = self.n;
        for i in 0..self.n {
            if self.iwhere[i] <= 0 {
                self.index[self.nfree] = i;
                self.nfree += 1;
            } else {
                last -= 1;
                self.index[last] = i;
            }
        }
        form
    }

    /// The factors of the matrix of the free variables.
    fn formk(&mut self) -> Result<(), Singular> {
        let (n, m, col, head) = (self.n, self.m, self.col, self.head);
        let m2 = 2 * m;
        let (ws, wy, wn1) = (&self.ws, &self.wy, &mut self.wn1);
        // (the product of two rows of a memory over some of the variables)
        let over = |a: &[f64], i: usize, b: &[f64], j: usize, some: &[usize]| -> f64 {
            some.iter().map(|&k| a[k + n * i] * b[k + n * j]).sum()
        };
        let ring = |i: usize| (head + i) % m;
        let mut old = col;
        if self.updated {
            if self.updates > m {
                for jy in 0..m - 1 {
                    let js = m + jy;
                    let from = jy + 1 + m2 * (jy + 1);
                    wn1.copy_within(from..from + m - jy - 1, jy + m2 * jy);
                    let from = js + 1 + m2 * (js + 1);
                    wn1.copy_within(from..from + m - jy - 1, js + m2 * js);
                    let from = m + 1 + m2 * (jy + 1);
                    wn1.copy_within(from..from + m - 1, m + m2 * jy);
                }
            }
            let (free, bound) = self.index.split_at(self.nfree);
            let (iy, is, i) = (col - 1, m + col - 1, ring(col - 1));
            for jy in 0..col {
                let (js, j) = (m + jy, ring(jy));
                wn1[iy + m2 * jy] = over(wy, i, wy, j, free);
                wn1[is + m2 * js] = over(ws, i, ws, j, bound);
                wn1[is + m2 * jy] = over(ws, i, wy, j, bound);
            }
            for iy in 0..col {
                wn1[m + iy + m2 * (col - 1)] = over(ws, ring(iy), wy, i, free);
            }
            old = col - 1;
        }
        let enter = &self.indx2[..self.nenter];
        let leave = &self.indx2[self.ileave..];
        for iy in 0..old {
            let (is, i) = (m + iy, ring(iy));
            for jy in 0..=iy {
                let (js, j) = (m + jy, ring(jy));
                let (a, b) = (over(wy, i, wy, j, enter), over(ws, i, ws, j, enter));
                let (c, d) = (over(wy, i, wy, j, leave), over(ws, i, ws, j, leave));
                wn1[iy + m2 * jy] = wn1[iy + m2 * jy] + a - c;
                wn1[is + m2 * js] = wn1[is + m2 * js] - b + d;
            }
        }
        for iy in 0..old {
            let (is, i) = (m + iy, ring(iy));
            for jy in 0..old {
                let j = ring(jy);
                let (a, c) = (over(ws, i, wy, j, enter), over(ws, i, wy, j, leave));
                let x = &mut wn1[is + m2 * jy];
                *x = if iy <= jy { *x + a - c } else { *x - a + c };
            }
        }
        let (wn, wn1) = (&mut self.wn, &self.wn1);
        for iy in 0..col {
            let (is, is1) = (col + iy, m + iy);
            for jy in 0..=iy {
                wn[jy + m2 * iy] = wn1[iy + m2 * jy] / self.theta;
                wn[col + jy + m2 * is] = wn1[is1 + m2 * (m + jy)] * self.theta;
            }
            for jy in 0..col {
                let x = wn1[is1 + m2 * jy];
                wn[jy + m2 * is] = if jy < iy { -x } else { x };
            }
            wn[iy + m2 * iy] += self.sy[iy + m * iy];
        }
        cholesky(wn, m2, col)?;
        let (first, rest) = wn.split_at_mut(m2 * col);
        for is in 0..col {
            triangle(first, m2, col, true, &mut rest[m2 * is..])?;
        }
        for is in 0..col {
            for js in is..col {
                let s = dot(&rest[m2 * is..m2 * is + col], &rest[m2 * js..m2 * js + col]);
                rest[col + is + m2 * js] += s;
            }
        }
        cholesky(&mut rest[col..], m2, col)
    }

    /// The negative gradient of the model for the free variables, in `r`.
    fn cmprlb(&mut self, x: &[f64], g: &[f64]) -> Result<(), Singular> {
        if !self.constrained && self.col > 0 {
            for (r, g) in self.r.iter_mut().zip(g) {
                *r = -g;
            }
            return Ok(());
        }
        let free = &self.index[..self.nfree];
        for (r, &k) in self.r.iter_mut().zip(free) {
            *r = -self.theta * (self.z[k] - x[k]) - g[k];
        }
        bmv(self.m, &self.sy, &self.wt, self.col, &self.c, &mut self.p)?;
        for j in 0..self.col {
            let from = self.n * ((self.head + j) % self.m);
            let (a1, a2) = (self.p[j], self.theta * self.p[self.col + j]);
            for (r, &k) in self.r.iter_mut().zip(free) {
                *r = *r + self.wy[k + from] * a1 + self.ws[k + from] * a2;
            }
        }
        Ok(())
    }

    /// The least value of the model for the free variables, in `z`.
    fn subspace(&mut self, xx: &[f64], g: &[f64]) -> Result<(), Singular> {
        let (n, m, col, theta) = (self.n, self.m, self.col, self.theta);
        let free = &self.index[..self.nfree];
        let (x, d, wv) = (&mut self.z, &mut self.r, &mut self.p);
        for i in 0..col {
            let from = n * ((self.head + i) % m);
            let (mut a, mut b) = (0.0, 0.0);
            for (d, &k) in d.iter().zip(free) {
                a += self.wy[k + from] * d;
                b += self.ws[k + from] * d;
            }
            wv[i] = a;
            wv[col + i] = theta * b;
        }
        triangle(&self.wn, 2 * m, 2 * col, true, wv)?;
        for x in &mut wv[..col] {
            *x = -*x;
        }
        triangle(&self.wn, 2 * m, 2 * col, false, wv)?;
        for j in 0..col {
            let from = n * ((self.head + j) % m);
            for (d, &k) in d.iter_mut().zip(free) {
                *d = *d + self.wy[k + from] * wv[j] / theta + self.ws[k + from] * wv[col + j];
            }
        }
        let scale = 1.0 / theta;
        for d in &mut d[..free.len()] {
            *d *= scale;
        }
        let before = x.clone();
        let mut at_bound = false;
        for (d, &k) in d.iter().zip(free) {
            x[k] += d;
            let nbd = self.nbd[k];
            if nbd == 1 || nbd == 2 {
                x[k] = f64::max(self.lower[k], x[k]);
            }
            if nbd >= 2 {
                x[k] = f64::min(self.upper[k], x[k]);
            }
            at_bound |= (nbd == 1 || nbd == 2) && x[k] == self.lower[k];
            at_bound |= nbd >= 2 && x[k] == self.upper[k];
        }
        if !at_bound {
            return Ok(());
        }
        let mut slope = 0.0;
        for i in 0..n {
            slope += (x[i] - xx[i]) * g[i];
        }
        if slope <= 0.0 || slope.is_nan() {
            return Ok(());
        }
        x.copy_from_slice(&before);
        let (mut alpha, mut most, mut at) = (1.0, 1.0, 0);
        for (i, (&d, &k)) in d.iter().zip(free).enumerate() {
            let nbd = self.nbd[k];
            if nbd == 0 {
                continue;
            }
            if d < 0.0 && nbd <= 2 {
                let far = self.lower[k] - x[k];
                if far >= 0.0 {
                    most = 0.0;
                } else if d * alpha < far {
                    most = far / d;
                }
            } else if d > 0.0 && nbd >= 2 {
                let far = self.upper[k] - x[k];
                if far <= 0.0 {
                    most = 0.0;
                } else if d * alpha > far {
                    most = far / d;
                }
            }
            if most < alpha {
                (alpha, at) = (most, i);
            }
        }
        if alpha < 1.0 {
            let k = free[at];
            if d[at] > 0.0 {
                x[k] = self.upper[k];
                d[at] = 0.0;
            } else if d[at] < 0.0 {
                x[k] = self.lower[k];
                d[at] = 0.0;
            }
        }
        for (d, &k) in d.iter().zip(free) {
            x[k] += alpha * d;
        }
        Ok(())
    }

    /// The next point along `d`; `search` is `None` once it was good enough.
    fn line_search(&mut self, x: &mut [f64], f: f64, g: &[f64], new: bool) -> Result<(), Singular> {
        if new {
            let size = dot(&self.d, &self.d).sqrt();
            self.dtd = size.powi(2);
            self.stpmx = 1e10;
            if self.constrained && self.iter == 0 {
                self.stpmx = 1.0;
            } else if self.constrained {
                for i in 0..self.n {
                    let (d, nbd) = (self.d[i], self.nbd[i]);
                    if nbd == 0 {
                        continue;
                    }
                    if d < 0.0 && nbd <= 2 {
                        let far = self.lower[i] - x[i];
                        if far >= 0.0 {
                            self.stpmx = 0.0;
                        } else if d * self.stpmx < far {
                            self.stpmx = far / d;
                        }
                    } else if d > 0.0 && nbd >= 2 {
                        let far = self.upper[i] - x[i];
                        if far <= 0.0 {
                            self.stpmx = 0.0;
                        } else if d * self.stpmx > far {
                            self.stpmx = far / d;
                        }
                    }
                }
            }
            self.stp = if self.iter == 0 && !self.boxed {
                f64::min(1.0 / size, self.stpmx)
            } else {
                1.0
            };
            self.t.copy_from_slice(x);
            self.r.copy_from_slice(g);
            self.fold = f;
            self.ifun = 0;
            self.search = None;
        }
        self.gd = dot(g, &self.d);
        if self.ifun == 0 {
            self.gdold = self.gd;
            if self.gd >= 0.0 {
                return Err(Singular);
            }
        }
        match &mut self.search {
            None => {
                // (the original goes on with what it has of the last search if
                // the step is too long, by a rounding error or so)
                let wrong = self.stp > self.stpmx;
                let old = self.last.take().filter(|_| wrong);
                let new = Search::new(f, self.gd, self.stp, self.stpmx);
                self.search = Some(match (old, wrong) {
                    (Some(old), _) => Search {
                        stpmax: self.stpmx,
                        ..old
                    },
                    (None, true) => Search::nothing(self.stpmx),
                    (None, false) => new,
                });
            }
            Some(s) => {
                if s.advance(f, self.gd, &mut self.stp) {
                    self.last = self.search.take();
                    return Ok(());
                }
            }
        }
        self.ifun += 1;
        if self.stp == 1.0 {
            x.copy_from_slice(&self.z);
        } else {
            for i in 0..self.n {
                x[i] = self.stp * self.d[i] + self.t[i];
                if self.nbd[i] == 1 || self.nbd[i] == 2 {
                    x[i] = x[i].max(self.lower[i]);
                }
                if self.nbd[i] >= 2 {
                    x[i] = x[i].min(self.upper[i]);
                }
            }
        }
        Ok(())
    }

    /// Puts the step `d` and the change `r` of the gradient into the memory.
    fn remember(&mut self, rr: f64, dr: f64) {
        let (n, m) = (self.n, self.m);
        let full = self.updates > m;
        if full {
            self.tail = (self.tail + 1) % m;
            self.head = (self.head + 1) % m;
        } else {
            self.col = self.updates;
            self.tail = (self.head + self.updates - 1) % m;
        }
        let col = self.col;
        let at = self.tail * n;
        self.ws[at..at + n].copy_from_slice(&self.d);
        self.wy[at..at + n].copy_from_slice(&self.r);
        self.theta = rr / dr;
        if full {
            for j in 1..col {
                let from = 1 + m * j;
                self.ss.copy_within(from..from + j, m * (j - 1));
                let from = j + m * j;
                self.sy
                    .copy_within(from..from + col - j, j - 1 + m * (j - 1));
            }
        }
        for j in 0..col - 1 {
            let from = n * ((self.head + j) % m);
            self.sy[col - 1 + m * j] = dot(&self.d, &self.wy[from..from + n]);
            self.ss[j + m * (col - 1)] = dot(&self.ws[from..from + n], &self.d);
        }
        let last = col - 1 + m * (col - 1);
        self.ss[last] = if self.stp == 1.0 {
            self.dtd
        } else {
            self.stp * self.stp * self.dtd
        };
        self.sy[last] = dr;
    }

    fn formt(&mut self) -> Result<(), Singular> {
        let (m, sy) = (self.m, &self.sy);
        for i in 0..self.col {
            for j in i..self.col {
                let mut s = 0.0;
                for k in 0..i {
                    s += sy[i + m * k] * sy[j + m * k] / sy[k + m * k];
                }
                self.wt[i + m * j] = s + self.theta * self.ss[i + m * j];
            }
        }
        cholesky(&mut self.wt, m, self.col)
    }
}

/// Moré and Thuente's search along a line (`dcsrch`).
struct Search {
    bracket: bool,
    first: bool,
    ginit: f64,
    gtest: f64,
    finit: f64,
    x: Point,
    y: Point,
    stmin: f64,
    stmax: f64,
    stpmax: f64,
    width: f64,
    width1: f64,
}

/// A step with the value and the slope there.
#[derive(Clone, Copy)]
struct Point {
    at: f64,
    f: f64,
    g: f64,
}

const FTOL: f64 = 1e-3;
const GTOL: f64 = 0.9;
const XTOL: f64 = 0.1;

impl Search {
    fn new(f: f64, g: f64, stp: f64, stpmax: f64) -> Search {
        let start = Point { at: 0.0, f, g };
        Search {
            bracket: false,
            first: true,
            ginit: g,
            gtest: FTOL * g,
            finit: f,
            x: start,
            y: start,
            stmin: 0.0,
            stmax: stp + 4.0 * stp,
            stpmax,
            width: stpmax,
            width1: stpmax / 0.5,
        }
    }

    fn nothing(stpmax: f64) -> Search {
        let start = Search::new(0.0, 0.0, 0.0, 0.0);
        Search {
            first: false,
            stpmax,
            ..start
        }
    }

    /// The next step from the value and slope at the last one; `true` if the
    /// last one is good enough, or no better one can be found.
    fn advance(&mut self, f: f64, g: f64, stp: &mut f64) -> bool {
        let ftest = self.finit + *stp * self.gtest;
        if self.first && f <= ftest && g >= 0.0 {
            self.first = false;
        }
        let narrow = |s: &Search| s.stmax - s.stmin <= XTOL * s.stmax;
        let outside = |s: &Search, stp: f64| stp <= s.stmin || stp >= s.stmax;
        if self.bracket && (outside(self, *stp) || narrow(self))
            || *stp == self.stpmax && f <= ftest && g <= self.gtest
            || *stp == 0.0 && (f > ftest || g >= self.gtest)
            || f <= ftest && g.abs() <= GTOL * -self.ginit
        {
            return true;
        }
        let here = Point { at: *stp, f, g };
        if self.first && f <= self.x.f && f > ftest {
            let gtest = self.gtest;
            let less = |p: Point| Point {
                f: p.f - p.at * gtest,
                g: p.g - gtest,
                ..p
            };
            let (mut x, mut y) = (less(self.x), less(self.y));
            *stp = step(
                &mut x,
                &mut y,
                less(here),
                &mut self.bracket,
                self.stmin,
                self.stmax,
            );
            let more = |p: Point| Point {
                f: p.f + p.at * gtest,
                g: p.g + gtest,
                ..p
            };
            (self.x, self.y) = (more(x), more(y));
        } else {
            let bracket = &mut self.bracket;
            *stp = step(
                &mut self.x,
                &mut self.y,
                here,
                bracket,
                self.stmin,
                self.stmax,
            );
        }
        let (x, y) = (self.x.at, self.y.at);
        if self.bracket {
            if (y - x).abs() >= 0.66 * self.width1 {
                *stp = x + 0.5 * (y - x);
            }
            self.width1 = self.width;
            self.width = (y - x).abs();
            self.stmin = x.min(y);
            self.stmax = x.max(y);
        } else {
            self.stmin = *stp + 1.1 * (*stp - x);
            self.stmax = *stp + 4.0 * (*stp - x);
        }
        *stp = stp.max(0.0).min(self.stpmax);
        if self.bracket && (outside(self, *stp) || narrow(self)) {
            *stp = x;
        }
        false
    }
}

/// `dcstep`: the next step, and the interval that has the least value.
fn step(x: &mut Point, y: &mut Point, p: Point, bracket: &mut bool, least: f64, most: f64) -> f64 {
    let sign = p.g * (x.g / x.g.abs());
    // (the cubic through two points; the root is not negative for the last)
    let cubic = |a: Point, b: Point, theta: f64, clip: bool| {
        let s = theta.abs().max(a.g.abs().max(b.g.abs()));
        let q = (theta / s).powi(2) - (a.g / s) * (b.g / s);
        s * if clip { q.max(0.0) } else { q }.sqrt()
    };
    let near = |x: &Point| 3.0 * (x.f - p.f) / (p.at - x.at) + x.g + p.g;
    let secant = p.at + (p.g / (p.g - x.g)) * (x.at - p.at);
    let next;
    if p.f > x.f {
        let theta = near(x);
        let mut gamma = cubic(*x, p, theta, false);
        if p.at < x.at {
            gamma = -gamma;
        }
        let r = ((gamma - x.g) + theta) / (((gamma - x.g) + gamma) + p.g);
        let c = x.at + r * (p.at - x.at);
        let q = x.at + ((x.g / ((x.f - p.f) / (p.at - x.at) + x.g)) / 2.0) * (p.at - x.at);
        next = if (c - x.at).abs() < (q - x.at).abs() {
            c
        } else {
            c + (q - c) / 2.0
        };
        *bracket = true;
    } else if sign < 0.0 {
        let theta = near(x);
        let mut gamma = cubic(*x, p, theta, false);
        if p.at > x.at {
            gamma = -gamma;
        }
        let r = ((gamma - p.g) + theta) / (((gamma - p.g) + gamma) + x.g);
        let c = p.at + r * (x.at - p.at);
        next = if (c - p.at).abs() > (secant - p.at).abs() {
            c
        } else {
            secant
        };
        *bracket = true;
    } else if p.g.abs() < x.g.abs() {
        let theta = near(x);
        let mut gamma = cubic(*x, p, theta, true);
        if p.at > x.at {
            gamma = -gamma;
        }
        let r = ((gamma - p.g) + theta) / ((gamma + (x.g - p.g)) + gamma);
        let c = if r < 0.0 && gamma != 0.0 {
            p.at + r * (x.at - p.at)
        } else if p.at > x.at {
            most
        } else {
            least
        };
        let c_is_near = (c - p.at).abs() < (secant - p.at).abs();
        if *bracket {
            let s = if c_is_near { c } else { secant };
            let limit = p.at + 0.66 * (y.at - p.at);
            next = if p.at > x.at {
                limit.min(s)
            } else {
                limit.max(s)
            };
        } else {
            let c_is_far = (c - p.at).abs() > (secant - p.at).abs();
            let s = if c_is_far { c } else { secant };
            next = least.max(most.min(s));
        }
    } else if *bracket {
        let theta = 3.0 * (p.f - y.f) / (y.at - p.at) + y.g + p.g;
        let mut gamma = cubic(*y, p, theta, false);
        if p.at > y.at {
            gamma = -gamma;
        }
        let r = ((gamma - p.g) + theta) / (((gamma - p.g) + gamma) + y.g);
        next = p.at + r * (y.at - p.at);
    } else if p.at > x.at {
        next = most;
    } else {
        next = least;
    }
    if p.f > x.f {
        *y = p;
    } else {
        if sign < 0.0 {
            *y = *x;
        }
        *x = p;
    }
    next
}
