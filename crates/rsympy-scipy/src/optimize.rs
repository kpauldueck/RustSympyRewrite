//! `scipy.optimize`'s roots of a function between two numbers
//! (`scipy/optimize/Zeros/*.c`), and least values of functions of several
//! variables.

/// How a root is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Bisect,
    Ridder,
    /// Brent's method, with inverse quadratic extrapolation.
    Brentq,
    /// Brent's method, with hyperbolic extrapolation.
    Brenth,
}

/// A root, or the last number if the iterations were used up.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Root {
    pub x: f64,
    pub evaluations: usize,
    pub iterations: usize,
    pub converged: bool,
}

/// A root of `f` between `a` and `b`; None if `f` has the same sign at both.
pub fn root(
    method: Method,
    f: &mut dyn FnMut(f64) -> f64,
    a: f64,
    b: f64,
    xtol: f64,
    rtol: f64,
    iterations: usize,
) -> Option<Root> {
    let mut count = 0;
    let mut f = |x| {
        rsympy_num::limit::tick();
        count += 1;
        f(x)
    };
    let (fa, fb) = (f(a), f(b));
    let (x, iterations, converged) = if fa == 0.0 {
        (a, 0, true)
    } else if fb == 0.0 {
        (b, 0, true)
    } else if !different(fa, fb) {
        return None;
    } else {
        let tolerance = |x: f64| xtol + rtol * x;
        match method {
            Method::Bisect => bisect(&mut f, (a, fa), b, &tolerance, iterations),
            Method::Ridder => ridder(&mut f, (a, fa), (b, fb), &tolerance, iterations),
            _ => brent(method, &mut f, (a, fa), (b, fb), &tolerance, iterations),
        }
    };
    Some(Root {
        x,
        evaluations: count,
        iterations,
        converged,
    })
}

fn different(a: f64, b: f64) -> bool {
    a.is_sign_negative() != b.is_sign_negative()
}

type Found = (f64, usize, bool);

fn bisect(
    f: &mut dyn FnMut(f64) -> f64,
    (mut xa, fa): (f64, f64),
    xb: f64,
    tolerance: &dyn Fn(f64) -> f64,
    iterations: usize,
) -> Found {
    let mut dm = xb - xa;
    for i in 1..=iterations {
        dm *= 0.5;
        let xm = xa + dm;
        let fm = f(xm);
        if !different(fm, fa) {
            xa = xm;
        }
        if fm == 0.0 || dm.abs() < tolerance(xm.abs()) {
            return (xm, i, true);
        }
    }
    (xa, iterations, false)
}

fn ridder(
    f: &mut dyn FnMut(f64) -> f64,
    (mut xa, mut fa): (f64, f64),
    (mut xb, mut fb): (f64, f64),
    tolerance: &dyn Fn(f64) -> f64,
    iterations: usize,
) -> Found {
    let mut tol = tolerance(xa.abs().min(xb.abs()));
    let mut xn = 0.0;
    for i in 1..=iterations {
        let dm = 0.5 * (xb - xa);
        let xm = xa + dm;
        let fm = f(xm);
        if fm == 0.0 {
            return (xm, i, true);
        }
        let ratio = fm / fa;
        let dn = dm * ratio / (ratio * ratio - fb / fa).sqrt();
        let sign = if dn > 0.0 { 1.0 } else { -1.0 };
        let most = dm.abs() - 0.5 * tol;
        xn = xm + sign * if dn.abs() < most { dn.abs() } else { most };
        let fnew = f(xn);
        if different(fnew, fm) {
            (xa, fa, xb, fb) = (xn, fnew, xm, fm);
        } else if different(fnew, fa) {
            (xb, fb) = (xn, fnew);
        } else {
            (xa, fa) = (xn, fnew);
        }
        tol = tolerance(xn);
        if fnew == 0.0 || (xb - xa).abs() < tol {
            return (xn, i, true);
        }
    }
    (xn, iterations, false)
}

fn brent(
    method: Method,
    f: &mut dyn FnMut(f64) -> f64,
    (mut xpre, mut fpre): (f64, f64),
    (mut xcur, mut fcur): (f64, f64),
    tolerance: &dyn Fn(f64) -> f64,
    iterations: usize,
) -> Found {
    let (mut xblk, mut fblk, mut spre, mut scur) = (0.0, 0.0, 0.0, 0.0);
    for i in 1..=iterations {
        if fpre != 0.0 && fcur != 0.0 && different(fpre, fcur) {
            (xblk, fblk) = (xpre, fpre);
            scur = xcur - xpre;
            spre = scur;
        }
        if f64::abs(fblk) < fcur.abs() {
            (xpre, xcur) = (xcur, xblk);
            xblk = xpre;
            (fpre, fcur) = (fcur, fblk);
            fblk = fpre;
        }
        let delta = tolerance(xcur.abs()) / 2.0;
        let sbis = (xblk - xcur) / 2.0;
        if fcur == 0.0 || f64::abs(sbis) < delta {
            return (xcur, i, true);
        }
        let mut step = None;
        if f64::abs(spre) > delta && fcur.abs() < fpre.abs() {
            let stry = if xpre == xblk {
                -fcur * (xcur - xpre) / (fcur - fpre)
            } else {
                let dpre = (fpre - fcur) / (xpre - xcur);
                let dblk = (fblk - fcur) / (xblk - xcur);
                if method == Method::Brenth {
                    -fcur * (fblk - fpre) / (fblk * dpre - fpre * dblk)
                } else {
                    -fcur * (fblk * dblk - fpre * dpre) / (dblk * dpre * (fblk - fpre))
                }
            };
            let most = f64::min(f64::abs(spre), 3.0 * f64::abs(sbis) - delta);
            step = (2.0 * f64::abs(stry) < most).then_some(stry);
        }
        (spre, scur) = match step {
            Some(stry) => (scur, stry),
            None => (sbis, sbis),
        };
        (xpre, fpre) = (xcur, fcur);
        xcur += if f64::abs(scur) > delta {
            scur
        } else if sbis > 0.0 {
            delta
        } else {
            -delta
        };
        fcur = f(xcur);
    }
    (xcur, iterations, false)
}
