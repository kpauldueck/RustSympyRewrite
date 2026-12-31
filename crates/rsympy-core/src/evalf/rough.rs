//! A look at the size of an expression in machine floats.
//!
//! SymPy's `evalf_mul` evaluates every factor twice. The first time only
//! tells whether one of them is zero, infinite or no number. [`look`] tells
//! the same for most real expressions at a thousandth of the cost, and
//! refuses the rest: whatever is complex, close to a zero or a pole, or loses
//! digits.

use rsympy_mpf::to_float;

use super::{Chop, Expr, Options, ROUND_FAST, evalf_symbol, int_log2};
use crate::generated::ClassId as C;

/// The lowest precision at which a number that [`Walk::value`] accepts is
/// sure to be evaluated without surprises.
const LEAST_PREC: i64 = 45;
/// The relative error a value may have at that precision, in units of
/// `2**-LEAST_PREC`.
const MOST_ERROR: f64 = (1u64 << 24) as f64;

/// A real number that is not zero.
#[derive(Clone, Copy)]
struct Rough {
    v: f64,
    /// A bound of the relative error that an evaluation at `LEAST_PREC` has,
    /// in units of `2**-LEAST_PREC`.
    err: f64,
}

/// What else the evaluation would do.
struct Walk<'a> {
    options: &'a Options,
    /// The symbol, and the highest precision it is asked for.
    symbol: Option<(Expr, i64)>,
    /// `evalf_add` ran, which leaves a value in `options['maxprec']`.
    added: bool,
}

/// Whether `evalf(x, prec, options)` is certainly a finite real number that
/// is not zero. If so, `options` are left as that call leaves them.
pub(super) fn look(x: &Expr, prec: i64, options: &mut Options) -> bool {
    if prec < LEAST_PREC || options.strict || options.quadosc || options.chop != Chop::No {
        return false;
    }
    if let Some(subs) = &options.subs
        && (!options.mpf_subs || subs.len() != 1 || !options.text_subs.is_empty())
    {
        return false;
    }
    if options.value.is_none()
        && let Some(point) = &options.point
    {
        options.value = to_float(&point.value, true, ROUND_FAST);
    } else if options.value.is_none()
        && let Some(subs) = &options.subs
    {
        let value = subs.iter().next().and_then(|(_, v)| v.as_float());
        options.value = value.and_then(|v| to_float(v.0, true, ROUND_FAST));
    }
    let mut walk = Walk {
        options,
        symbol: None,
        added: false,
    };
    if walk.value(x, prec).is_none() {
        return false;
    }
    let Walk { symbol, added, .. } = walk;
    if added {
        options.maxprec = Some(options.maxprec());
    }
    if let Some((x, prec)) = symbol {
        // (it is kept with the highest precision so far)
        evalf_symbol(&x, prec, options);
    }
    true
}

impl Walk<'_> {
    /// The size of `x` if `evalf(x, prec)` evaluates every part of it once.
    fn value(&mut self, x: &Expr, prec: i64) -> Option<Rough> {
        if x.python().is_some() {
            return None;
        }
        let exact = |v: f64| Rough { v, err: 1.0 };
        let r = match x.cls() {
            C::One => exact(1.0),
            C::NegativeOne => exact(-1.0),
            C::Half => exact(0.5),
            C::Integer => exact(x.as_int()?.to_f64()?),
            C::Rational => exact(x.p().to_f64()? / x.q().to_f64()?),
            C::Pi => exact(std::f64::consts::PI),
            C::Exp1 => exact(std::f64::consts::E),
            C::Float => exact(to_float(x.as_float()?.0, true, ROUND_FAST)?),
            C::Symbol | C::Dummy => {
                let v = self.options.value?;
                match &mut self.symbol {
                    Some((same, most)) if same == x => *most = prec.max(*most),
                    None if self.options.subs.as_ref()?.get(x).is_some() => {
                        self.symbol = Some((x.clone(), prec));
                    }
                    _ => return None,
                }
                exact(v)
            }
            C::Add => self.sum(x.args(), prec)?,
            C::Mul => {
                let mut r = Rough { v: 1.0, err: 1.0 };
                for a in x.args() {
                    let a = self.value(a, prec + x.args().len() as i64 + 5)?;
                    r.v *= a.v;
                    r.err += a.err + 1.0;
                }
                r
            }
            C::Pow => self.power(x.arg(0), x.arg(1), prec)?,
            C::Exp => self.power(&crate::numbers::s::exp1(), x.arg(0), prec)?,
            C::Sin | C::Cos | C::Tan => {
                let a = self.value(x.arg(0), prec + 20)?;
                let (sin, cos) = a.v.sin_cos();
                let (v, slope) = match x.cls() {
                    C::Sin => (sin, cos),
                    C::Cos => (cos, sin),
                    _ => (sin / cos, 1.0 / (cos * cos)),
                };
                // (beyond 1 SymPy looks how close to a zero it is, and may
                // evaluate the arg again)
                let once = a.v.abs() < 0.99 || (a.v.abs() < 500.0 && v.abs() > 0.01);
                if !once || v.abs() > 100.0 {
                    return None;
                }
                Rough {
                    v,
                    err: a.err * (a.v * slope / v).abs() + 1.0,
                }
            }
            C::Cot | C::Sec | C::Csc => {
                // (`subs` puts the value in, `options` stay as they are)
                let (symbol, added) = (self.symbol.take(), self.added);
                let a = is_linear(x.arg(0)).then(|| self.value(x.arg(0), prec));
                (self.symbol, self.added) = (symbol, added);
                let a = a.flatten()?;
                let (sin, cos) = a.v.sin_cos();
                if a.v.abs() > 500.0 || sin.abs() < 0.01 || cos.abs() < 0.01 {
                    return None;
                }
                let (v, slope) = match x.cls() {
                    C::Cot => (cos / sin, 1.0 / (sin * sin)),
                    C::Sec => (1.0 / cos, sin / (cos * cos)),
                    _ => (1.0 / sin, cos / (sin * sin)),
                };
                Rough {
                    v,
                    err: a.err * (a.v * slope / v).abs() + 1.0,
                }
            }
            C::Log if x.args().len() == 1 => {
                let a = self.value(x.arg(0), prec + 10)?;
                let v = a.v.ln();
                if a.v <= 0.0 || v.abs() < 0.01 {
                    return None;
                }
                Rough {
                    v,
                    err: a.err / v.abs() + 1.0,
                }
            }
            C::Atan => {
                let a = self.value(x.arg(0), prec + 5)?;
                Rough {
                    v: a.v.atan(),
                    err: a.err + 1.0,
                }
            }
            _ => return None,
        };
        // (a NaN fails as well)
        let good = (1e-200..1e200).contains(&r.v.abs()) && r.err < MOST_ERROR;
        good.then_some(r)
    }

    fn sum(&mut self, args: &[Expr], prec: i64) -> Option<Rough> {
        self.added = true;
        let (mut v, mut most, mut err) = (0.0, 0f64, 0.0);
        for a in args {
            let a = self.value(a, prec + 10)?;
            v += a.v;
            most = most.max(a.v.abs());
            err += a.v.abs() * a.err;
        }
        // The terms have 10 more bits. If the sum loses fewer, they are not
        // evaluated again.
        (f64::abs(v) * 100.0 > most).then(|| Rough {
            v,
            err: err / v.abs() + 1.0,
        })
    }

    fn power(&mut self, base: &Expr, exp: &Expr, prec: i64) -> Option<Rough> {
        if let Some(p) = exp.as_int() {
            let n = i32::try_from(p.as_i64()?).ok()?;
            if n == 0 {
                return None;
            }
            let b = self.value(base, prec + int_log2(p) + 5)?;
            return Some(Rough {
                v: b.v.powi(n),
                err: b.err * f64::from(n).abs() + 1.0,
            });
        }
        if exp.is_cls(C::Half) {
            let b = self.value(base, prec + 5)?;
            return (b.v > 0.0).then(|| Rough {
                v: b.v.sqrt(),
                err: b.err + 1.0,
            });
        }
        let e = self.value(exp, prec + 10)?;
        if e.v.abs() > 30.0 {
            return None;
        }
        if base.is_cls(C::Exp1) {
            return Some(Rough {
                v: e.v.exp(),
                err: e.v.abs() * e.err + 1.0,
            });
        }
        let b = self.value(base, prec + 15)?;
        (b.v > 0.0).then(|| Rough {
            v: b.v.powf(e.v),
            err: e.v.abs() * (b.err + e.err * b.v.ln().abs()) + 1.0,
        })
    }
}

/// Whether `x` with a Float for its symbol is a Float.
fn is_linear(x: &Expr) -> bool {
    match x.cls() {
        C::Symbol | C::Dummy => true,
        C::Add | C::Mul => (x.args().iter()).all(|a| a.is_Rational() || is_linear(a)),
        _ => false,
    }
}
