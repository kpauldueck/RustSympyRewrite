//! `expm1` and `log1p` of mpmath's `functions/functions.py`, with the
//! `ctx.sum_accurately` of `ctx_base.py` that `expm1` sums with.

use rsympy_num::Int;

use crate::ctx::*;
use crate::mpf::*;

fn int(n: i64) -> Value {
    convert_int(&Int::from(n))
}

/// `0.5*x**2`.
fn half_square(x: &Value) -> CtxResult<Value> {
    let half = Value::Mpf(from_float(0.5, 0, ROUND_FAST));
    Ok(mul(&half, &pow_int(x, &Int::from(2))?))
}

/// `ctx.mag(x) < -ctx.prec`.
fn tiny(x: &Value) -> bool {
    match mag(x) {
        Mag::Finite(m) => m < -prec(),
        Mag::NegInf => true,
        _ => false,
    }
}

/// `ctx.sum_accurately(terms)` for a finite sum: at more and more
/// precision until what cancels is less than the guard bits.
fn sum_accurately(terms: impl Fn() -> CtxResult<Vec<Value>>) -> CtxResult<Value> {
    let start = prec();
    let mut extra = 10;
    loop {
        let (s, more) = workprec(start + extra + 5, || -> CtxResult<(Value, Option<i64>)> {
            let mut max_mag: Option<i64> = None;
            let mut s = int(0);
            let mut sum_mag = Mag::NegInf;
            for term in terms()? {
                s = add(&s, &term);
                if !truthy(&term) {
                    continue;
                }
                let Mag::Finite(m) = mag(&term) else {
                    // an infinite magnitude: `cancellation` is inf - inf or
                    // nan, or the sum itself is infinite
                    return Ok((terms()?.iter().fold(int(0), |a, b| add(&a, b)), None));
                };
                max_mag = Some(max_mag.map_or(m, |x| x.max(m)));
                sum_mag = mag(&s);
                if matches!(sum_mag, Mag::Finite(x) if x - m > prec()) {
                    break;
                }
            }
            let more = match (max_mag, sum_mag) {
                (Some(m), Mag::Finite(x)) if m - x >= extra => Some((m - x).min(prec())),
                (Some(_), Mag::NegInf) => Some(prec()),
                _ => None,
            };
            Ok((s, more))
        })?;
        match more {
            None => return Ok(s),
            Some(n) => extra += n,
        }
    }
}

/// `ctx.expm1(x)`.
pub fn expm1(x: &Value) -> CtxResult<Value> {
    defun_wrapped(|| {
        if !truthy(x) {
            return Ok(int(0));
        }
        // exp(x) - 1 ~ x
        if tiny(x) {
            return Ok(add(x, &half_square(x)?));
        }
        sum_accurately(|| Ok(vec![builtin(Builtin::Exp, x)?, int(-1)]))
    })
}

/// `ctx.log1p(x)`.
pub fn log1p(x: &Value) -> CtxResult<Value> {
    defun_wrapped(|| {
        if !truthy(x) {
            return Ok(int(0));
        }
        if tiny(x) {
            return Ok(sub(x, &half_square(x)?));
        }
        let y = workprec(2 * prec(), || add(&int(1), x));
        log(&y, None)
    })
}
