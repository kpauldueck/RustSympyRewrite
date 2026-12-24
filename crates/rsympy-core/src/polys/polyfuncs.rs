//! `sympy.polys.polyfuncs`, the part that `sympy.concrete` uses.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::matrices::reductions::ISZERO;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;

/// `rational_interpolate(data, degnum, X)`: a quotient of polynomials, the
/// first of degree `degnum`, through the points `data`.
pub fn rational_interpolate(data: &[(Expr, Expr)], degnum: usize, x: &Expr) -> Expr {
    if data.is_empty() {
        // xdata, ydata = list(zip(*data))
        raise(ErrorKind::ValueError, "not enough values to unpack");
    }
    if data.len() < degnum + 1 {
        raise(
            ErrorKind::OptionError,
            "Too few values for the required degree.",
        );
    }
    let k = data.len() - degnum - 1;
    let (rows, cols) = (degnum + k + 1, degnum + k + 2);
    let mut c = vec![vec![s::one(); cols]; rows];
    for j in 0..degnum.max(k) {
        for (row, (xi, _)) in c.iter_mut().zip(data) {
            row[j + 1] = &row[j] * xi;
        }
    }
    for j in 0..=k {
        for (row, (_, yi)) in c.iter_mut().zip(data) {
            row[degnum + k + 1 - j] = -&row[k - j] * yi;
        }
    }
    let m = Mat::new(MatClass::Dense, rows, cols, c.concat());
    let r = m.nullspace(ISZERO).swap_remove(0);
    let sum = |from: usize, count: usize| {
        (0..count).fold(s::zero(), |t, i| {
            t + r.nth(i + from) * ops::pow(x, &Expr::integer(i as i64))
        })
    };
    sum(0, degnum + 1) / sum(degnum + 1, k + 1)
}
