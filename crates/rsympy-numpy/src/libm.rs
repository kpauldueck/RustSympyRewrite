//! The C library's functions that Rust computes with formulas of its own.
//!
//! `f64::exp`, `ln`, `sin`, ... call the C library, so on the same machine they
//! give what Python and numpy get. `f64::atanh` does not: it differs in the last
//! digit for more than a quarter of the numbers. `asinh` and `acosh` depend on
//! the Rust version (1.97 calls the library, older ones had formulas). These are
//! the formulas of Sun's fdlibm (`s_asinh.c`, `e_acosh.c`, `e_atanh.c`; freely
//! usable, see LICENSE-NUMPY), from which the C libraries have theirs: the same
//! values as the library's for 100000 numbers each.

use std::f64::consts::LN_2;

/// The sign, exponent and first 20 bits, by which fdlibm tells sizes apart.
fn high_word(x: f64) -> u64 {
    x.to_bits() >> 32
}

/// 2**28
const LARGE: f64 = 268_435_456.0;

pub fn asinh(x: f64) -> f64 {
    let a = x.abs();
    let word = high_word(a);
    if !x.is_finite() || word < high_word(1.0 / LARGE) {
        return x;
    }
    let w = if word > high_word(LARGE) {
        a.ln() + LN_2
    } else if word > high_word(2.0) {
        (2.0 * a + 1.0 / ((a * a + 1.0).sqrt() + a)).ln()
    } else {
        let t = a * a;
        (a + t / (1.0 + (1.0 + t).sqrt())).ln_1p()
    };
    w.copysign(x)
}

pub fn acosh(x: f64) -> f64 {
    if x.is_nan() || x < 1.0 {
        f64::NAN
    } else if x == f64::INFINITY {
        x
    } else if x >= LARGE {
        x.ln() + LN_2
    } else if x > 2.0 {
        let t = x * x;
        (2.0 * x - 1.0 / (x + (t - 1.0).sqrt())).ln()
    } else {
        // (0 for 1)
        let t = x - 1.0;
        (t + (2.0 * t + t * t).sqrt()).ln_1p()
    }
}

pub fn atanh(x: f64) -> f64 {
    let a = x.abs();
    let t = if a < 1.0 / LARGE {
        return x;
    } else if a < 0.5 {
        let t = a + a;
        0.5 * (t + t * a / (1.0 - a)).ln_1p()
    } else if a < 1.0 {
        0.5 * ((a + a) / (1.0 - a)).ln_1p()
    } else if a == 1.0 {
        f64::INFINITY
    } else {
        return f64::NAN;
    };
    t.copysign(x)
}
