//! `mpmath.calculus.differentiation`: `diff` with its default method and
//! step, for functions of one variable.

use rsympy_num::Int;

use crate::ctx::{self, CtxResult, Value};

/// `ctx.difference(s, n)`: the `n`-th forward difference of the `n + 1`
/// numbers `s`.
fn difference(s: &[Value], n: i64) -> Value {
    let mut d = ctx::convert_int(&Int::ZERO);
    let mut b = Int::from(if n % 2 == 0 { 1 } else { -1 });
    for (k, x) in (0..=n).zip(s) {
        d = ctx::add(&d, &ctx::mul_int(x, &b));
        b = (&b * &Int::from(k - n))
            .floor_div(&Int::from(k + 1))
            .expect("not zero");
    }
    d
}

/// `ctx.diff(f, x, n)`: the `n`-th derivative of `f` at `x`, from the values
/// of `f` at `n + 1` points around it. `f` is called at a higher working
/// precision.
pub fn diff(mut f: impl FnMut(&Value) -> CtxResult<Value>, x: &Value, n: u32) -> CtxResult<Value> {
    if n == 0 {
        return f(x);
    }
    let n = i64::from(n);
    let prec = ctx::prec();
    let addprec = 10;
    let v = ctx::workprec((prec + 2 * addprec) * (n + 1), || {
        let h = ctx::ldexp(&ctx::one(), -prec - addprec)?;
        // Central: steps x-n*h, x-(n-2)*h ..., x, ..., x+(n-2)*h, x+n*h
        let values = (0..=n)
            .map(|k| f(&ctx::add(x, &ctx::mul_int(&h, &Int::from(2 * k - n)))))
            .collect::<CtxResult<Vec<_>>>()?;
        let norm = ctx::mul_int(&h, &Int::from(2));
        ctx::div(
            &difference(&values, n),
            &ctx::pow_int(&norm, &Int::from(n))?,
        )
    })?;
    Ok(ctx::pos(&v))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derivatives_of_a_cube() {
        let x = ctx::convert_int(&Int::from(2));
        let cube = |x: &Value| ctx::pow_int(x, &Int::from(3));
        for (n, want) in [(0, 8), (1, 12), (2, 12), (3, 6), (4, 0)] {
            let got = diff(cube, &x, n).unwrap();
            let error = ctx::abs(&ctx::sub(&got, &ctx::convert_int(&Int::from(want))));
            let small = ctx::ldexp(&ctx::one(), -40).unwrap();
            assert!(ctx::lt(&error, &small).unwrap(), "order {n}: {got:?}");
        }
    }
}
