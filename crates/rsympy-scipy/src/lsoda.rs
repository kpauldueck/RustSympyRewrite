//! LSODA of ODEPACK as SciPy has it (`scipy/integrate/src/lsoda.c`): solves
//! `dy/dt = f(t, y)` with Adams' methods, and with backward differences where
//! the equations are stiff. It is what `odeint` and `solve_ivp(method='LSODA')`
//! run.
//!
//! A matrix of derivatives with few diagonals is kept as a full one here.

#![allow(clippy::needless_range_loop)] // (the loops of SciPy's code)

use rsympy_num::limit;

/// Writes the derivatives at `(t, y)` into the last slice.
pub type Function<'a> = &'a mut dyn FnMut(f64, &[f64], &mut [f64]);

/// Where the matrix `df/dy` comes from.
pub enum Jacobian<'a> {
    /// Differences of the function.
    Differences,
    /// The same, for a matrix with only so many diagonals below and above.
    Band(usize, usize),
    /// A function that writes the full matrix by columns.
    Exact(Function<'a>),
}

/// How far one call goes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Task {
    /// To this time; the last step may go beyond it.
    To(f64),
    /// To the first time, with no step beyond the second.
    ToBefore(f64, f64),
    /// One step, not beyond this time.
    StepBefore(f64),
}

/// Why the solution stopped early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// More steps than allowed between two times.
    Steps = -1,
    /// The tolerances are too small for this machine.
    Accuracy = -2,
    /// The input makes no sense.
    Input = -3,
    /// The error stayed too large, however small the step.
    Error = -4,
    /// The equations of a step could not be solved, however small it was.
    Convergence = -5,
    /// A tolerance for a value became 0.
    Weight = -6,
}

/// The shortest step that is really kept to. `lsoda()` in SciPy 1.18.1 reads the asked one into a
/// local variable and never stores it in `S->hmin`, so that `min_step` and `hmin` change nothing.
const IN_FORCE: f64 = 0.0;

/// What a solution is asked for.
#[derive(Clone, Debug)]
pub struct Settings {
    /// Relative tolerance: one number, or one for each variable.
    pub rtol: Vec<f64>,
    /// Absolute tolerance, in the same way.
    pub atol: Vec<f64>,
    /// The first step (0: found by itself).
    pub first: f64,
    /// The longest step (0: any).
    pub longest: f64,
    /// The shortest step: SciPy's `lsoda.c` checks its sign and then forgets it, see [`IN_FORCE`].
    pub shortest: f64,
    /// The most steps in one call (0: 500).
    pub steps: usize,
    /// The highest order of Adams' methods (0: 12).
    pub adams: usize,
    /// The highest order of the methods for stiff equations (0: 5).
    pub stiff: usize,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            rtol: vec![1.490_116_119_384_765_6e-8],
            atol: vec![1.490_116_119_384_765_6e-8],
            first: 0.0,
            longest: 0.0,
            shortest: 0.0,
            steps: 0,
            adams: 0,
            stiff: 0,
        }
    }
}

const EPS: f64 = f64::EPSILON;
/// The radii of stability of Adams' methods.
const RADII: [f64; 12] = [
    0.5, 0.575, 0.55, 0.45, 0.35, 0.25, 0.20, 0.15, 0.10, 0.075, 0.050, 0.025,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Method {
    Adams,
    Stiff,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Start {
    First,
    Go,
    /// The method changed.
    Method,
    /// The step was changed from outside.
    Step,
}

/// The state of a solution between two calls.
pub struct Lsoda {
    settings: Settings,
    n: usize,
    begun: bool,
    /// The time that was reached.
    pub t: f64,
    /// The time of the solver, which can be later.
    pub tn: f64,
    /// The next step.
    pub h: f64,
    /// The last step.
    pub hu: f64,
    /// The time when the method last changed.
    pub changed: f64,
    /// By how much the tolerances are too small, after [`Stop::Accuracy`].
    pub scale: f64,
    /// Steps so far.
    pub steps: usize,
    /// Evaluations of the function.
    pub evaluations: usize,
    /// Evaluations of the derivatives' matrix.
    pub jacobians: usize,
    /// The order of the last step.
    pub order: usize,
    /// The order of the next step.
    pub nq: usize,
    /// The variable with the largest error after a failure, from 1.
    pub worst: usize,
    /// The scaled derivatives (Nordsieck), `n` numbers for each order from 0.
    pub history: Vec<f64>,
    method: Method,
    used: Option<Method>,
    /// Whether the steps are solved by Newton's method.
    newton: bool,
    start: Start,
    most: usize,
    ialth: usize,
    rmax: f64,
    rc: f64,
    el0: f64,
    crate_: f64,
    hold: f64,
    nslp: usize,
    update: bool,
    icount: i32,
    limited: bool,
    pdest: f64,
    pdlast: f64,
    pdnorm: f64,
    conit: f64,
    fresh: bool,
    hmxi: f64,
    el: [f64; 13],
    elco: [[f64; 13]; 12],
    tesco: [[f64; 3]; 12],
    cm1: [f64; 12],
    cm2: [f64; 5],
    weights: Vec<f64>,
    savf: Vec<f64>,
    acor: Vec<f64>,
    matrix: Vec<f64>,
    pivots: Vec<usize>,
}

enum Corrected {
    Done { turns: usize, size: f64 },
    Again,
    Failed,
}

/// The coefficients of the methods and of their error tests.
fn coefficients(method: Method) -> ([[f64; 13]; 12], [[f64; 3]; 12]) {
    let (mut elco, mut tesco) = ([[0.0; 13]; 12], [[0.0; 3]; 12]);
    let mut pc = [0.0; 12];
    pc[0] = 1.0;
    if method == Method::Adams {
        elco[0][0] = 1.0;
        elco[0][1] = 1.0;
        tesco[0] = [0.0, 2.0, 0.0];
        tesco[1][0] = 1.0;
        let mut factor = 1.0;
        for nq in 1..12 {
            let before = factor;
            factor /= (nq + 1) as f64;
            pc[nq] = 0.0;
            for i in (1..=nq).rev() {
                pc[i] = pc[i - 1] + nq as f64 * pc[i];
            }
            pc[0] *= nq as f64;
            let (mut pint, mut xpin, mut sign) = (pc[0], pc[0] * 0.5, 1.0);
            for (i, &c) in pc.iter().enumerate().take(nq + 1).skip(1) {
                sign = -sign;
                pint += sign * c / (i + 1) as f64;
                xpin += sign * c / (i + 2) as f64;
            }
            elco[nq][0] = pint * before;
            elco[nq][1] = 1.0;
            for i in 1..=nq {
                elco[nq][i + 1] = before * pc[i] / (i + 1) as f64;
            }
            let ragq = 1.0 / (factor * xpin);
            tesco[nq][1] = ragq;
            if nq < 11 {
                tesco[nq + 1][0] = ragq * factor / (nq + 2) as f64;
            }
            tesco[nq - 1][2] = ragq;
        }
        return (elco, tesco);
    }
    let mut factor = 1.0;
    for nq in 0..5 {
        pc[nq + 1] = 0.0;
        for i in (1..=nq + 1).rev() {
            pc[i] = pc[i - 1] + (nq + 1) as f64 * pc[i];
        }
        pc[0] *= (nq + 1) as f64;
        for i in 0..=nq + 1 {
            elco[nq][i] = pc[i] / pc[1];
        }
        elco[nq][1] = 1.0;
        tesco[nq] = [
            factor,
            (nq + 2) as f64 / elco[nq][0],
            (nq + 3) as f64 / elco[nq][0],
        ];
        factor /= (nq + 1) as f64;
    }
    (elco, tesco)
}

/// The largest weighted size.
fn norm(v: &[f64], w: &[f64]) -> f64 {
    v.iter().zip(w).fold(0.0, |m, (v, w)| m.max(v.abs() * w))
}

/// How much longer a step may be, from the error with the given exponent.
fn growth((bias, least): (f64, f64), error: f64, exponent: f64) -> f64 {
    1.0 / (bias * error.powf(exponent) + least)
}

/// The safety factors for a lower, the same, and a higher order.
const DOWN: (f64, f64) = (1.3, 0.000_001_3);
const SAME: (f64, f64) = (1.2, 0.000_001_2);
const UP: (f64, f64) = (1.4, 0.000_001_4);

impl Lsoda {
    /// A solution that starts at the time `t`.
    pub fn new(n: usize, t: f64, settings: Settings) -> Lsoda {
        Lsoda {
            settings,
            n,
            begun: false,
            t,
            tn: t,
            h: 0.0,
            hu: 0.0,
            changed: t,
            scale: 0.0,
            steps: 0,
            evaluations: 0,
            jacobians: 0,
            order: 0,
            nq: 1,
            worst: 0,
            history: Vec::new(),
            method: Method::Adams,
            used: None,
            newton: false,
            start: Start::First,
            most: 12,
            ialth: 2,
            rmax: 0.0,
            rc: 0.0,
            el0: 1.0,
            crate_: 0.7,
            hold: 0.0,
            nslp: 0,
            update: false,
            icount: 20,
            limited: false,
            pdest: 0.0,
            pdlast: 0.0,
            pdnorm: 0.0,
            conit: 0.0,
            fresh: false,
            hmxi: 0.0,
            el: [0.0; 13],
            elco: [[0.0; 13]; 12],
            tesco: [[0.0; 3]; 12],
            cm1: [0.0; 12],
            cm2: [0.0; 5],
            weights: vec![0.0; n],
            savf: vec![0.0; n],
            acor: vec![0.0; n],
            matrix: Vec::new(),
            pivots: vec![0; n],
        }
    }

    /// How many variables there are.
    pub fn size(&self) -> usize {
        self.n
    }

    /// Whether the last step was made with the method for stiff equations.
    pub fn is_stiff(&self) -> bool {
        self.used == Some(Method::Stiff)
    }

    /// Whether the next step will be.
    pub fn becomes_stiff(&self) -> bool {
        self.method == Method::Stiff
    }

    fn orders(&self) -> (usize, usize) {
        let or = |n: usize, most: usize| if n == 0 { most } else { n.min(most) };
        (or(self.settings.adams, 12), or(self.settings.stiff, 5))
    }

    /// Goes on with the solution; `y` is where it starts at the first call,
    /// and gets the values at the time `self.t`.
    pub fn advance(
        &mut self,
        f: Function,
        jacobian: &mut Jacobian,
        y: &mut [f64],
        task: Task,
    ) -> Result<(), Stop> {
        let (tout, bound) = match task {
            Task::To(t) => (t, None),
            Task::ToBefore(t, bound) => (t, Some(bound)),
            Task::StepBefore(bound) => (bound, Some(bound)),
        };
        let mut hit = false;
        let steps_before;
        let mut first = !self.begun;
        if first {
            steps_before = 0;
            if self.t == tout {
                return Ok(());
            }
            self.begin(f, y, tout, bound)?;
        } else {
            steps_before = self.steps;
            if let Some(bound) = bound
                && ((self.tn - bound) * self.h > 0.0 || (bound - tout) * self.h < 0.0)
            {
                return Err(Stop::Input);
            }
            let there = (self.tn - tout) * self.h >= 0.0;
            if there && !matches!(task, Task::StepBefore(_)) {
                self.between(tout, y)?;
                self.t = tout;
                return Ok(());
            }
            if let Some(bound) = bound
                && self.shorten(bound)
            {
                self.values(y);
                self.t = bound;
                return Ok(());
            }
        }
        loop {
            limit::tick();
            if !std::mem::take(&mut first) {
                let most = match self.settings.steps {
                    0 => 500,
                    n => n,
                };
                if self.steps - steps_before >= most {
                    return self.stop(y, Stop::Steps);
                }
                if !self.weigh() {
                    return self.stop(y, Stop::Weight);
                }
            }
            let small = EPS * norm(&self.history[..self.n], &self.weights);
            if small > 0.01 {
                self.scale = small * 200.0;
                if self.steps == 0 {
                    return Err(Stop::Input);
                }
                return self.stop(y, Stop::Accuracy);
            }
            if let Err(stop) = self.step(f, jacobian, y) {
                let mut big = 0.0;
                self.worst = 0;
                for i in 0..self.n {
                    let size = (self.acor[i] * self.weights[i]).abs();
                    if size > big {
                        (big, self.worst) = (size, i + 1);
                    }
                }
                return self.stop(y, stop);
            }
            if Some(self.method) != self.used {
                self.changed = self.tn;
                let (adams, stiff) = self.orders();
                self.most = match self.method {
                    Method::Adams => adams,
                    Method::Stiff => stiff,
                };
                self.start = Start::Method;
            }
            if let Task::StepBefore(bound) = task {
                hit |= self.reached(bound);
                self.values(y);
                self.t = if hit { bound } else { self.tn };
                return Ok(());
            }
            if (self.tn - tout) * self.h >= 0.0 {
                self.between(tout, y)?;
                self.t = tout;
                return Ok(());
            }
            if let Some(bound) = bound
                && self.shorten(bound)
            {
                self.values(y);
                self.t = bound;
                return Ok(());
            }
        }
    }

    fn stop(&mut self, y: &mut [f64], why: Stop) -> Result<(), Stop> {
        self.values(y);
        self.t = self.tn;
        Err(why)
    }

    fn values(&self, y: &mut [f64]) {
        y.copy_from_slice(&self.history[..self.n]);
    }

    fn reached(&self, bound: f64) -> bool {
        (self.tn - bound).abs() <= 100.0 * EPS * (self.tn.abs() + self.h.abs())
    }

    /// Whether the time is at the bound; if not, makes the next step short
    /// enough for it.
    fn shorten(&mut self, bound: f64) -> bool {
        if self.reached(bound) {
            return true;
        }
        let next = self.tn + self.h * (1.0 + 4.0 * EPS);
        if (next - bound) * self.h > 0.0 {
            self.h = (bound - self.tn) * (1.0 - 4.0 * EPS);
            if self.start != Start::Method {
                self.start = Start::Step;
            }
        }
        false
    }

    /// The weights of the errors; `false` if one of them has no size.
    fn weigh(&mut self) -> bool {
        let of = |v: &[f64], i: usize| if v.len() == 1 { v[0] } else { v[i] };
        for i in 0..self.n {
            let size = self.history[i].abs();
            let w = of(&self.settings.rtol, i) * size + of(&self.settings.atol, i);
            if w <= 0.0 {
                return false;
            }
            self.weights[i] = 1.0 / w;
        }
        true
    }

    /// Checks the input, and finds the first step.
    fn begin(&mut self, f: Function, y: &[f64], tout: f64, bound: Option<f64>) -> Result<(), Stop> {
        let (n, t) = (self.n, self.t);
        let s = &self.settings;
        let negative = |v: &[f64]| v.iter().any(|x| *x < 0.0);
        let mut h0 = s.first;
        if n == 0
            || (tout - t) * h0 < 0.0
            || s.longest < 0.0
            || s.shortest < 0.0
            || negative(&s.rtol)
            || negative(&s.atol)
        {
            return Err(Stop::Input);
        }
        self.hmxi = if s.longest > 0.0 {
            1.0 / s.longest
        } else {
            0.0
        };
        (self.most, _) = self.orders();
        if let Some(bound) = bound {
            if (bound - tout) * (tout - t) < 0.0 {
                return Err(Stop::Input);
            }
            if h0 != 0.0 && (t + h0 - bound) * h0 > 0.0 {
                h0 = bound - t;
            }
        }
        self.history = vec![0.0; n * 14];
        let (values, slopes) = self.history.split_at_mut(n);
        values.copy_from_slice(y);
        f(t, y, &mut slopes[..n]);
        self.evaluations = 1;
        if !self.weigh() {
            return Err(Stop::Input);
        }
        if h0 == 0.0 {
            let distance = (tout - t).abs();
            let w0 = t.abs().max(tout.abs());
            if distance < 2.0 * EPS * w0 {
                return Err(Stop::Input);
            }
            let s = &self.settings;
            let mut tol = s.rtol.iter().fold(s.rtol[0], |m, x| m.max(*x));
            if tol <= 0.0 {
                for (i, y) in y.iter().enumerate().filter(|(_, y)| y.abs() != 0.0) {
                    let atol = s.atol[if s.atol.len() == 1 { 0 } else { i }];
                    tol = tol.max(atol / y.abs());
                }
            }
            // (what is not a number becomes the least)
            let tol = tol.max(100.0 * EPS);
            let tol = tol.min(0.001);
            let slope = norm(&self.history[n..2 * n], &self.weights);
            let sum = 1.0 / (tol * w0 * w0) + (tol * slope * slope);
            h0 = (1.0 / sum.sqrt()).min(distance).copysign(tout - t);
        }
        let rh = h0.abs() * self.hmxi;
        if rh > 1.0 {
            h0 /= rh;
        }
        self.h = h0;
        self.history[n..2 * n].iter_mut().for_each(|x| *x *= h0);
        self.begun = true;
        Ok(())
    }

    /// The values at a time within the last step.
    fn between(&self, t: f64, y: &mut [f64]) -> Result<(), Stop> {
        let before = self.tn - self.hu - 100.0 * EPS * (self.tn + self.hu);
        if (t - before) * (t - self.tn) > 0.0 {
            return Err(Stop::Input);
        }
        let s = (t - self.tn) / self.h;
        for (i, y) in y.iter_mut().enumerate() {
            let row = |j: usize| self.history[i + j * self.n];
            *y = (0..self.nq)
                .rev()
                .fold(row(self.nq), |sum, j| row(j) + s * sum);
        }
        Ok(())
    }

    fn setup(&mut self) {
        self.nq = 1;
        self.ialth = 2;
        self.rmax = 10000.0;
        self.rc = 0.0;
        self.el0 = 1.0;
        self.crate_ = 0.7;
        self.hold = self.h;
        self.nslp = 0;
        self.update = self.newton;
        self.icount = 20;
        self.limited = false;
        self.pdest = 0.0;
        self.pdlast = 0.0;
        let (elco, tesco) = coefficients(Method::Stiff);
        (0..5).for_each(|i| self.cm2[i] = tesco[i][1] * elco[i][i + 1]);
        (self.elco, self.tesco) = coefficients(Method::Adams);
        (0..12).for_each(|i| self.cm1[i] = self.tesco[i][1] * self.elco[i][i + 1]);
        self.take_order();
    }

    /// The coefficients of the order `nq`.
    fn take_order(&mut self) {
        let l = self.nq + 1;
        self.el[..l].copy_from_slice(&self.elco[self.nq - 1][..l]);
        self.rc = self.rc * self.el[0] / self.el0;
        self.el0 = self.el[0];
        self.conit = 0.5 / (self.nq + 2) as f64;
    }

    /// Makes the step longer by the factor `rh`, as far as it may be.
    fn resize(&mut self, rh: f64) {
        let mut rh = rh.min(self.rmax);
        rh /= f64::max(1.0, self.h.abs() * self.hmxi * rh);
        if self.method == Method::Adams {
            self.limited = false;
            let pdh = f64::max(self.h.abs() * self.pdlast, 0.000_001);
            let radius = RADII[self.nq - 1];
            if rh * pdh * 1.00001 >= radius {
                rh = radius / pdh;
                self.limited = true;
            }
        }
        let mut r = 1.0;
        for row in self
            .history
            .chunks_exact_mut(self.n)
            .take(self.nq + 1)
            .skip(1)
        {
            r *= rh;
            row.iter_mut().for_each(|x| *x *= r);
        }
        self.h *= rh;
        self.rc *= rh;
        self.ialth = self.nq + 1;
    }

    fn at_least(&self, rh: f64) -> f64 {
        rh.max(IN_FORCE / self.h.abs())
    }

    /// Predicts the values after the step; their size.
    fn predict(&mut self) -> f64 {
        if (self.rc - 1.0).abs() > 0.3 || self.steps >= self.nslp + 20 {
            self.update = self.newton;
        }
        self.tn += self.h;
        let (n, end) = (self.n, self.nq * self.n);
        for from in (0..self.nq).rev() {
            for i in from * n..end {
                self.history[i] += self.history[i + n];
            }
        }
        norm(&self.history[..n], &self.weights)
    }

    /// Takes the prediction back.
    fn take_back(&mut self, told: f64) {
        self.rmax = 2.0;
        self.tn = told;
        let (n, end) = (self.n, self.nq * self.n);
        for from in (0..self.nq).rev() {
            for i in from * n..end {
                self.history[i] -= self.history[i + n];
            }
        }
    }

    /// The matrix `1 - h*el0*J` and its factors; whether it has an inverse.
    fn linearize(&mut self, f: Function, jacobian: &mut Jacobian, y: &mut [f64]) -> bool {
        let n = self.n;
        self.jacobians += 1;
        self.fresh = true;
        let hl0 = self.h * self.el0;
        self.matrix.clear();
        self.matrix.resize(n * n, 0.0);
        let band = match jacobian {
            Jacobian::Exact(j) => {
                j(self.tn, y, &mut self.matrix);
                self.matrix.iter_mut().for_each(|x| *x *= -hl0);
                None
            }
            Jacobian::Differences => Some((n, n, n)),
            Jacobian::Band(below, above) => Some((*below, *above, (*below + *above + 1).min(n))),
        };
        if let Some((below, above, together)) = band {
            let fac = norm(&self.savf, &self.weights);
            let mut r0 = 1000.0 * self.h.abs() * EPS * n as f64 * fac;
            if r0 == 0.0 {
                r0 = 1.0;
            }
            let root = EPS.sqrt();
            let step = |y: f64, w: f64| f64::max(root * y.abs(), r0 / w);
            for first in 0..together {
                limit::tick();
                for j in (first..n).step_by(together) {
                    y[j] += step(y[j], self.weights[j]);
                }
                f(self.tn, y, &mut self.acor);
                for j in (first..n).step_by(together) {
                    y[j] = self.history[j];
                    let fac = -hl0 / step(y[j], self.weights[j]);
                    let rows = j.saturating_sub(above)..(j + below + 1).min(n);
                    for i in rows {
                        self.matrix[i + n * j] = (self.acor[i] - self.savf[i]) * fac;
                    }
                }
            }
            self.evaluations += together;
        }
        let row = |i: usize| {
            let sum = (0..n).fold(0.0, |s, j| {
                s + self.matrix[i + n * j].abs() / self.weights[j]
            });
            sum * self.weights[i]
        };
        self.pdnorm = (0..n).fold(0.0, |m: f64, i| m.max(row(i))) / hl0.abs();
        (0..n).for_each(|i| self.matrix[i * (n + 1)] += 1.0);
        factor(&mut self.matrix, &mut self.pivots)
    }

    /// Solves the equations of the step, from the prediction on.
    fn correct(
        &mut self,
        f: Function,
        jacobian: &mut Jacobian,
        y: &mut [f64],
        pnorm: f64,
    ) -> Corrected {
        let n = self.n;
        let (mut rate, mut before) = (0.0, 0.0);
        self.values(y);
        f(self.tn, y, &mut self.savf);
        self.evaluations += 1;
        if self.update {
            let regular = self.linearize(f, jacobian, y);
            self.update = false;
            self.rc = 1.0;
            self.nslp = self.steps;
            self.crate_ = 0.7;
            if !regular {
                return Corrected::Failed;
            }
        }
        self.acor.fill(0.0);
        let mut turns = 0;
        loop {
            let slopes = &self.history[n..2 * n];
            let del;
            if self.newton {
                for i in 0..n {
                    y[i] = self.h * self.savf[i] - (slopes[i] + self.acor[i]);
                }
                solve(&self.matrix, &self.pivots, y);
                del = norm(y, &self.weights);
                for i in 0..n {
                    self.acor[i] += y[i];
                    y[i] = self.history[i] + self.el[0] * self.acor[i];
                }
            } else {
                for i in 0..n {
                    self.savf[i] = self.h * self.savf[i] - slopes[i];
                    y[i] = self.savf[i] - self.acor[i];
                }
                del = norm(y, &self.weights);
                for i in 0..n {
                    y[i] = self.history[i] + self.el[0] * self.savf[i];
                    self.acor[i] = self.savf[i];
                }
            }
            let done = Corrected::Done { turns, size: del };
            if del <= 100.0 * pnorm * EPS {
                self.fresh = false;
                return done;
            }
            if turns != 0 || self.method == Method::Stiff {
                if turns != 0 {
                    let rm = if del <= 1024.0 * before {
                        del / before
                    } else {
                        1024.0
                    };
                    rate = f64::max(rate, rm);
                    self.crate_ = f64::max(0.2 * self.crate_, rm);
                }
                let dcon = del * f64::min(1.0, 1.5 * self.crate_)
                    / (self.tesco[self.nq - 1][1] * self.conit);
                if dcon <= 1.0 {
                    self.pdest = self.pdest.max(rate / (self.h * self.el[0]).abs());
                    if self.pdest != 0.0 {
                        self.pdlast = self.pdest;
                    }
                    self.fresh = false;
                    return done;
                }
            }
            turns += 1;
            if turns == 3 || (turns >= 2 && del > 2.0 * before) {
                if self.newton && !self.fresh {
                    self.update = true;
                    return Corrected::Again;
                }
                return Corrected::Failed;
            }
            before = del;
            f(self.tn, y, &mut self.savf);
            self.evaluations += 1;
        }
    }

    /// One step (`stoda`).
    fn step(&mut self, f: Function, jacobian: &mut Jacobian, y: &mut [f64]) -> Result<(), Stop> {
        let done = self.try_step(f, jacobian, y);
        self.hold = self.h;
        self.start = Start::Go;
        done
    }

    fn try_step(
        &mut self,
        f: Function,
        jacobian: &mut Jacobian,
        y: &mut [f64],
    ) -> Result<(), Stop> {
        let n = self.n;
        let told = self.tn;
        let (mut failures, mut kflag) = (0, 0);
        self.fresh = false;
        match self.start {
            Start::First => self.setup(),
            Start::Go => {}
            Start::Method | Start::Step => {
                let method = self.start == Start::Method;
                if method {
                    self.update = self.newton;
                    if self.ialth == 1 {
                        self.ialth = 2;
                    }
                    if Some(self.method) != self.used {
                        (self.elco, self.tesco) = coefficients(self.method);
                        self.ialth = self.nq + 1;
                        self.take_order();
                    }
                }
                if self.h != self.hold {
                    let mut rh = self.h / self.hold;
                    self.h = self.hold;
                    if method {
                        rh = self.at_least(rh);
                    }
                    self.resize(rh);
                }
            }
        }
        let highest = self.most + 1;
        let mut pnorm = self.predict();
        // (whether `rmax` becomes 10 again)
        let grown = loop {
            limit::tick();
            let (turns, size) = match self.correct(f, jacobian, y, pnorm) {
                Corrected::Done { turns, size } => (turns, size),
                Corrected::Again => continue,
                Corrected::Failed => {
                    failures += 1;
                    self.take_back(told);
                    if self.h.abs() <= IN_FORCE * 1.00001 || failures == 10 {
                        return Err(Stop::Convergence);
                    }
                    self.update = self.newton;
                    self.resize(self.at_least(0.25));
                    pnorm = self.predict();
                    continue;
                }
            };
            let error = if turns == 0 {
                size
            } else {
                norm(&self.acor, &self.weights)
            };
            let dsm = error / self.tesco[self.nq - 1][1];
            let mut rhup = 0.0;
            if dsm > 1.0 {
                kflag -= 1;
                self.take_back(told);
                if self.h.abs() <= IN_FORCE * 1.00001 || kflag == -10 {
                    return Err(Stop::Error);
                }
                if kflag <= -3 {
                    // (three failures: the higher derivatives are worthless)
                    self.h *= f64::max(IN_FORCE / self.h.abs(), 0.1);
                    self.values(y);
                    f(self.tn, y, &mut self.savf);
                    self.evaluations += 1;
                    for i in 0..n {
                        self.history[i + n] = self.h * self.savf[i];
                    }
                    self.update = self.newton;
                    self.ialth = 5;
                    if self.nq != 1 {
                        self.nq = 1;
                        self.take_order();
                    }
                    pnorm = self.predict();
                    continue;
                }
            } else {
                kflag = 0;
                self.steps += 1;
                self.hu = self.h;
                self.order = self.nq;
                self.used = Some(self.method);
                for (row, el) in self.history.chunks_exact_mut(n).zip(&self.el[..=self.nq]) {
                    for (x, a) in row.iter_mut().zip(&self.acor) {
                        *x += el * a;
                    }
                }
                self.icount -= 1;
                if self.icount < 0
                    && let Some((method, order, rh)) = self.other_method(dsm, pnorm)
                {
                    self.icount = 20;
                    self.method = method;
                    self.newton = method == Method::Stiff;
                    self.pdlast = 0.0;
                    self.nq = order;
                    self.resize(self.at_least(rh));
                    break true;
                }
                self.ialth -= 1;
                let last = (highest - 1) * n;
                if self.ialth != 0 {
                    if self.ialth == 1 && self.nq + 1 != highest {
                        self.history[last..last + n].copy_from_slice(&self.acor);
                    }
                    break false;
                }
                if self.nq + 1 != highest {
                    for i in 0..n {
                        self.savf[i] = self.acor[i] - self.history[i + last];
                    }
                    let dup = norm(&self.savf, &self.weights) / self.tesco[self.nq - 1][2];
                    rhup = growth(UP, dup, 1.0 / (self.nq as f64 + 2.0));
                }
            }
            // The order with the longest next step.
            let l = self.nq + 1;
            let mut rhsm = growth(SAME, dsm, 1.0 / l as f64);
            let mut rhdn = 0.0;
            if self.nq != 1 {
                let row = &self.history[self.nq * n..l * n];
                let ddn = norm(row, &self.weights) / self.tesco[self.nq - 1][0];
                rhdn = growth(DOWN, ddn, 1.0 / self.nq as f64);
            }
            let mut pdh = 0.0;
            if self.method == Method::Adams {
                pdh = f64::max(self.h.abs() * self.pdlast, 0.000_001);
                if l < highest {
                    rhup = f64::min(rhup, RADII[l - 1] / pdh);
                }
                rhsm = rhsm.min(RADII[self.nq - 1] / pdh);
                if self.nq > 1 {
                    rhdn = rhdn.min(RADII[self.nq - 2] / pdh);
                }
                self.pdest = 0.0;
            }
            let (order, mut rh);
            if rhsm >= rhup && rhsm >= rhdn {
                (order, rh) = (self.nq, rhsm);
            } else if rhsm < rhup && rhup > rhdn {
                if rhup < 1.1 {
                    self.ialth = 3;
                    break false;
                }
                let r = self.el[self.nq] / l as f64;
                for i in 0..n {
                    self.history[i + l * n] = self.acor[i] * r;
                }
                self.nq = l;
                self.take_order();
                self.resize(self.at_least(rhup));
                break true;
            } else {
                (order, rh) = (self.nq - 1, rhdn);
                if kflag < 0 && rh > 1.0 {
                    rh = 1.0;
                }
            }
            let bypass = self.method == Method::Adams && rh * pdh * 1.00001 >= RADII[order - 1];
            if !bypass && kflag == 0 && rh < 1.1 {
                self.ialth = 3;
                break false;
            }
            if kflag <= -2 {
                rh = rh.min(0.2);
            }
            if order != self.nq {
                self.nq = order;
                self.take_order();
            }
            self.resize(self.at_least(rh));
            if kflag == 0 {
                break true;
            }
            pnorm = self.predict();
        };
        if grown {
            self.rmax = 10.0;
        }
        let r = 1.0 / self.tesco[self.order - 1][1];
        self.acor.iter_mut().for_each(|x| *x *= r);
        Ok(())
    }

    /// The other method with its order and growth, if it is worth a change.
    fn other_method(&self, dsm: f64, pnorm: f64) -> Option<(Method, usize, f64)> {
        let (adams, stiff) = self.orders();
        let (n, nq) = (self.n, self.nq);
        let exsm = 1.0 / (nq + 1) as f64;
        let row = |j: usize| norm(&self.history[j * n..(j + 1) * n], &self.weights);
        if self.method == Method::Adams {
            if nq > 5 {
                return None;
            }
            if !(dsm > 100.0 * pnorm * EPS && self.pdest != 0.0) {
                return self.limited.then(|| (Method::Stiff, nq.min(stiff), 2.0));
            }
            let mut rh1 = growth(SAME, dsm, exsm);
            let pdh = self.pdlast * self.h.abs();
            let most = if pdh * rh1 > 0.00001 {
                RADII[nq - 1] / pdh
            } else {
                2.0 * rh1
            };
            rh1 = rh1.min(most);
            let (order, rh2) = if nq > stiff {
                let dm2 = row(stiff + 1) / self.cm2[stiff - 1];
                (stiff, growth(SAME, dm2, 1.0 / (stiff + 1) as f64))
            } else {
                let dm2 = dsm * (self.cm1[nq - 1] / self.cm2[nq - 1]);
                (nq, growth(SAME, dm2, exsm))
            };
            return (rh2 >= 5.0 * rh1).then_some((Method::Stiff, order, rh2));
        }
        let (order, exm1, dm1) = if adams >= nq {
            (nq, exsm, dsm * (self.cm2[nq - 1] / self.cm1[nq - 1]))
        } else {
            let dm1 = row(adams + 1) / self.cm1[adams - 1];
            (adams, 1.0 / (adams + 1) as f64, dm1)
        };
        let mut rh1 = growth(SAME, dm1, exm1);
        let pdh = self.pdnorm * self.h.abs();
        let most = if pdh * rh1 > 0.00001 {
            RADII[order - 1] / pdh
        } else {
            2.0 * rh1
        };
        rh1 = rh1.min(most);
        let rh2 = growth(SAME, dsm, exsm);
        let worth =
            rh1 * 5.0 >= 5.0 * rh2 && f64::max(0.001, rh1).powf(exm1) * dm1 > 1000.0 * EPS * pnorm;
        worth.then_some((Method::Adams, order, rh1))
    }
}

/// `P*L*U` in place of a matrix by columns; whether it has an inverse.
fn factor(a: &mut [f64], pivots: &mut [usize]) -> bool {
    let n = pivots.len();
    let mut regular = true;
    for k in 0..n {
        limit::tick();
        let mut p = k;
        for i in k + 1..n {
            if a[i + n * k].abs() > a[p + n * k].abs() {
                p = i;
            }
        }
        pivots[k] = p;
        if a[p + n * k] == 0.0 {
            regular = false;
            continue;
        }
        if p != k {
            (0..n).for_each(|j| a.swap(k + n * j, p + n * j));
        }
        let inverse = 1.0 / a[k + n * k];
        let (left, right) = a.split_at_mut(n * (k + 1));
        let column = &mut left[n * k + k + 1..];
        column.iter_mut().for_each(|x| *x *= inverse);
        for other in right.chunks_exact_mut(n) {
            let top = other[k];
            if top != 0.0 {
                for (x, c) in other[k + 1..].iter_mut().zip(&*column) {
                    *x -= c * top;
                }
            }
        }
    }
    regular
}

/// Solves with the factors of [`factor`].
fn solve(a: &[f64], pivots: &[usize], b: &mut [f64]) {
    let n = pivots.len();
    (0..n).for_each(|k| b.swap(k, pivots[k]));
    for k in 0..n {
        let top = b[k];
        for i in k + 1..n {
            b[i] -= a[i + n * k] * top;
        }
    }
    for k in (0..n).rev() {
        b[k] /= a[k + n * k];
        let top = b[k];
        for i in 0..k {
            b[i] -= a[i + n * k] * top;
        }
    }
}
