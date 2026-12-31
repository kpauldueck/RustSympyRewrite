//! Values that scipy has from AMOS or Boost, worked out here to 53 digits and
//! more by the port of mpmath and rounded to a double. They are the nearest
//! double, from which scipy's own values can differ in the last digit or two.

use rsympy_mpf::MpfError;
use rsympy_mpf::ctx::{self, CtxError, Value};
use rsympy_mpf::pynum::{self, N, to_f64};
use rsympy_mpf::special::call;

use super::NAN;

pub(super) const PRECISION: i64 = 120;

/// What a function unwinds with whose value cannot be worked out here, though
/// scipy has one: the name of the function.
#[derive(Debug)]
pub struct NoValue(pub String);

/// `mpmath.<name>(*args)` as a double; NaN where mpmath raises an error or the
/// value is not real.
fn nearest(name: &str, args: &[f64]) -> f64 {
    worked_out(name, args).unwrap_or_else(|| {
        std::panic::panic_any(NoValue(format!("scipy.special.{name} of such numbers")))
    })
}

/// The same; `None` if mpmath's series is too long.
fn worked_out(name: &str, args: &[f64]) -> Option<f64> {
    let args: Vec<N> = args.iter().map(|x| N::from(*x).conv()).collect();
    ctx::workprec(PRECISION, || {
        Some(match call(name, &args) {
            Some(Ok(Value::Mpf(v))) => to_f64(&v),
            Some(Err(CtxError::NoConvergence(_))) => return None,
            Some(Err(CtxError::Mpf(MpfError::Value(e)))) if e.starts_with("hypsum()") => {
                return None;
            }
            // (what is left of an imaginary part that cancels)
            Some(Ok(v @ Value::Mpc(_))) => {
                let (re, im) = (to_f64(&v.real()), to_f64(&v.imag()));
                if im.abs() <= re.abs() * 1e-20 {
                    re
                } else {
                    NAN
                }
            }
            _ => NAN,
        })
    })
}

pub fn powm1(x: f64, y: f64) -> f64 {
    nearest("powm1", &[x, y])
}
pub fn besselj(v: f64, x: f64) -> f64 {
    nearest("besselj", &[v, x])
}
pub fn bessely(v: f64, x: f64) -> f64 {
    nearest("bessely", &[v, x])
}
pub fn besseli(v: f64, x: f64) -> f64 {
    nearest("besseli", &[v, x])
}
pub fn besselk(v: f64, x: f64) -> f64 {
    nearest("besselk", &[v, x])
}
/// `Ai(x)`, or its derivative.
pub fn airyai(x: f64, derivative: bool) -> f64 {
    nearest("airyai", &[x, f64::from(u8::from(derivative))])
}
/// `Bi(x)`, or its derivative.
pub fn airybi(x: f64, derivative: bool) -> f64 {
    nearest("airybi", &[x, f64::from(u8::from(derivative))])
}
pub fn hyp2f1(a: f64, b: f64, c: f64, x: f64) -> f64 {
    nearest("hyp2f1", &[a, b, c, x])
}
pub fn hyp1f1(a: f64, b: f64, x: f64) -> f64 {
    nearest("hyp1f1", &[a, b, x])
}
/// The regularized incomplete beta function.
pub fn betainc(a: f64, b: f64, x: f64) -> f64 {
    if a.is_nan() || b.is_nan() || !(0.0..=1.0).contains(&x) || a < 0.0 || b < 0.0 {
        return NAN;
    }
    worked_out("betainc_regularized", &[a, b, 0.0, x]).unwrap_or_else(|| {
        // (rounding errors add up in the fraction: 1e-12 here)
        if a.max(b) > 1e7 {
            return nearest("betainc_regularized", &[a, b, 0.0, x]);
        }
        // (from the side on which the fraction converges fast)
        if x <= (a + 1.0) / (a + b + 2.0) {
            beta_fraction(a, b, x, 1.0 - x)
        } else {
            1.0 - beta_fraction(b, a, 1.0 - x, x)
        }
    })
}

/// `betainc(a, b, x)` with `y = 1 - x` by its continued fraction (DLMF
/// 8.17.22, worked out as Lentz does), which takes about `sqrt(max(a, b))`
/// steps where the series of mpmath takes `max(a, b)`.
fn beta_fraction(a: f64, b: f64, x: f64, y: f64) -> f64 {
    // x**a * y**b / (a * B(a, b))
    let front = ctx::workprec(PRECISION + 80, || {
        let of = |x: f64| N::from(x).conv();
        let (big_a, big_b) = (of(a), of(b));
        // (one of `x` and `y` is rounded)
        let (log_x, log_y) = if x < y {
            (pynum::ln(&of(x)), pynum::ln(&(pynum::one() - of(x))))
        } else {
            (pynum::ln(&(pynum::one() - of(y))), pynum::ln(&of(y)))
        };
        let log = &big_a * &log_x + &big_b * &log_y + pynum::loggamma(&(&big_a + &big_b))
            - pynum::loggamma(&big_a)
            - pynum::loggamma(&big_b)
            - pynum::ln(&big_a);
        to_f64(&pynum::exp(&log).raw_mpf())
    });
    let not_zero = |x: f64| if x == 0.0 { 1e-300 } else { x };
    let (mut c, mut d) = (1.0, 1.0 / not_zero(1.0 - (a + b) * x / (a + 1.0)));
    let mut fraction = d;
    let mut m = 0.0;
    loop {
        rsympy_num::limit::tick();
        m += 1.0;
        let twice = a + 2.0 * m;
        let even = m * (b - m) * x / ((twice - 1.0) * twice);
        let odd = -(a + m) * (a + b + m) * x / (twice * (twice + 1.0));
        let before = fraction;
        for step in [even, odd] {
            d = 1.0 / not_zero(1.0 + step * d);
            c = not_zero(1.0 + step / c);
            fraction *= c * d;
        }
        if (fraction - before).abs() <= f64::EPSILON * fraction.abs() {
            return front * fraction;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::betainc;

    /// Where mpmath's series does not converge; the values are scipy's.
    #[test]
    fn betainc_of_large_arguments() {
        for (a, b, x, want) in [
            (1e4, 1e4, 0.5, 0.4999999999999989),
            (1e5, 2e5, 0.334, 0.7807618138321535),
            (3e4, 0.5, 0.9999, 0.014303851262393618),
            (0.5, 3e6, 1e-7, 0.5614219662880952),
        ] {
            let got = betainc(a, b, x);
            assert!((got / want - 1.0).abs() < 1e-10, "{a} {b} {x}: {got}");
        }
    }
}
