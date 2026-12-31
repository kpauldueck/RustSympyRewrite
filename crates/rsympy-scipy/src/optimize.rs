//! `scipy.optimize.brentq` (`scipy/optimize/Zeros/brentq.c`).

/// Why there is no root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoRoot {
    /// "f(a) and f(b) must have different signs"
    SameSign,
    /// The iterations were used up; the last number is not worth much.
    NoConvergence,
}

/// A root of `f` between `a` and `b`, by Brent's method.
pub fn brentq(
    f: &mut dyn FnMut(f64) -> f64,
    a: f64,
    b: f64,
    xtol: f64,
    rtol: f64,
    iterations: usize,
) -> Result<f64, NoRoot> {
    let (mut xpre, mut xcur) = (a, b);
    let (mut xblk, mut fblk, mut spre, mut scur) = (0.0, 0.0, 0.0, 0.0);
    let (mut fpre, mut fcur) = (f(xpre), f(xcur));
    if fpre == 0.0 {
        return Ok(xpre);
    }
    if fcur == 0.0 {
        return Ok(xcur);
    }
    let different = |a: f64, b: f64| a.is_sign_negative() != b.is_sign_negative();
    if !different(fpre, fcur) {
        return Err(NoRoot::SameSign);
    }
    for _ in 0..iterations {
        rsympy_num::limit::tick();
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
        let delta = (xtol + rtol * xcur.abs()) / 2.0;
        let sbis = (xblk - xcur) / 2.0;
        if fcur == 0.0 || f64::abs(sbis) < delta {
            return Ok(xcur);
        }
        let mut step = None;
        if f64::abs(spre) > delta && fcur.abs() < fpre.abs() {
            let stry = if xpre == xblk {
                -fcur * (xcur - xpre) / (fcur - fpre)
            } else {
                let dpre = (fpre - fcur) / (xpre - xcur);
                let dblk = (fblk - fcur) / (xblk - xcur);
                -fcur * (fblk * dblk - fpre * dpre) / (dblk * dpre * (fblk - fpre))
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
    Err(NoRoot::NoConvergence)
}
