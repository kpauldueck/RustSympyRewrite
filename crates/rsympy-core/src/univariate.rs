//! What `_monotonic_sign` needs of `diff` and `real_roots` for a
//! polynomial in one symbol.
//!
//! | Rust | Python |
//! |---|---|
//! | [`diff`] | `expr.diff(x)`: `_eval_derivative(_n_times)` of Add, Mul and Pow |
//! | [`has_root_beyond`] | `real_roots(d)`, but only the comparison of the roots with `x0` |
//!
//! SymPy builds every real root of the derivative and asks each for the
//! sign of `r - x0`. The roots of a polynomial with rational coefficients
//! always have a definite answer there, so counting the roots on one side
//! of `x0` (Sturm's theorem) gives the same result without `CRootOf`.
//! Coefficients that are not rational (or Floats that `RR.to_rational`
//! would round) are not ported.

use rsympy_num::{Int, Rational};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::ops;
use crate::numbers::s;

/// Degrees above this are not worth the coefficient lists.
const MAX_DEGREE: usize = 256;

/// `e.diff(x)` for a polynomial `e` in the symbol `x`.
pub(crate) fn diff(e: &Expr, x: &Expr) -> Expr {
    if e == x {
        return s::one();
    }
    // `Derivative.__new__` leaves early if `x` is not free in `e`
    if !e.free_symbols().contains(x) {
        return s::zero();
    }
    if e.is_cls(C::Add) {
        // Add._eval_derivative
        crate::add::add(e.args().iter().map(|a| diff(a, x)).collect())
    } else if e.is_cls(C::Mul) {
        // Mul._eval_derivative_n_times with n = 1
        let args = e.args();
        let term = |i: usize| {
            let mut factors = args.to_vec();
            factors[i] = diff(&args[i], x);
            crate::mul::mul(factors)
        };
        crate::add::add((0..args.len()).map(term).collect())
    } else if e.is_cls(C::Pow) && !e.arg(1).free_symbols().contains(x) {
        // Pow._eval_derivative: `self*(dexp*log(base) + dbase*exp/base)`,
        // where `dexp` is 0 and drops out unless the logarithm is infinite
        let (base, exp) = (e.arg(0), e.arg(1));
        if base.is_zero() == Some(true) {
            return s::nan();
        }
        ops::mul(e, &ops::div(&ops::mul(&diff(base, x), exp), base))
    } else {
        not_ported("diff of something else than a polynomial");
    }
}

/// Whether a real root of `d`, a polynomial in `x`, is greater than `x0`
/// (with `above`) or less than it.
pub(crate) fn has_root_beyond(d: &Expr, x: &Expr, x0: &Expr, above: bool) -> bool {
    let Some(x0) = x0.as_rational() else {
        not_ported("real_roots compared with a number that is not rational");
    };
    let mut p = coefficients(d, x);
    trim(&mut p);
    if p.len() < 2 {
        not_ported("real_roots of a polynomial that expands to a number");
    }
    // p(x0 + t) or p(x0 - t), by Horner's scheme
    let step = if above { 1 } else { -1 };
    let linear = [x0, Rational::from(step)];
    let mut shifted: Vec<Rational> = Vec::new();
    for c in p.iter().rev() {
        shifted = poly_mul(&shifted, &linear);
        shifted = poly_add(&shifted, std::slice::from_ref(c));
    }
    has_positive_root(shifted)
}

/// The coefficients of `e` as a polynomial in `x`, the constant first.
fn coefficients(e: &Expr, x: &Expr) -> Vec<Rational> {
    let zero_one = || vec![Rational::from(0), Rational::from(1)];
    if e == x {
        zero_one()
    } else if let Some(r) = e.as_rational() {
        vec![r]
    } else if e.is_Float() {
        let r = crate::numbers::float_to_rational(e);
        match r.as_rational() {
            // RR.to_rational keeps denominators up to `2**53 // 200`
            Some(r) if *r.denom() <= Int::from(1i64 << 45) => vec![r],
            _ => not_ported("RR.to_rational of a Float with a large denominator"),
        }
    } else if e.is_cls(C::Add) {
        e.args().iter().fold(Vec::new(), |acc, a| {
            poly_add(&acc, &coefficients(a, x))
        })
    } else if e.is_cls(C::Mul) {
        e.args().iter().fold(vec![Rational::from(1)], |acc, a| {
            poly_mul(&acc, &coefficients(a, x))
        })
    } else if e.is_cls(C::Pow)
        && let Some(n) = e.arg(1).as_int().and_then(|n| n.as_i64())
        && (0..=MAX_DEGREE as i64).contains(&n)
    {
        let base = coefficients(e.arg(0), x);
        (0..n).fold(vec![Rational::from(1)], |acc, _| poly_mul(&acc, &base))
    } else {
        not_ported("real_roots of a polynomial with coefficients that are not rational");
    }
}

fn trim(p: &mut Vec<Rational>) {
    while p.last().is_some_and(Rational::is_zero) {
        p.pop();
    }
}

fn poly_add(a: &[Rational], b: &[Rational]) -> Vec<Rational> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = long.to_vec();
    for (o, c) in out.iter_mut().zip(short) {
        *o = &*o + c;
    }
    out
}

fn poly_mul(a: &[Rational], b: &[Rational]) -> Vec<Rational> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    if a.len() + b.len() > MAX_DEGREE {
        not_ported("real_roots of a polynomial of high degree");
    }
    let mut out = vec![Rational::from(0); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] = &out[i + j] + &(x * y);
        }
    }
    out
}

/// Whether the polynomial has a root in `(0, oo)`: the sign changes of its
/// Sturm sequence at 0 less those at infinity.
fn has_positive_root(mut p: Vec<Rational>) -> bool {
    trim(&mut p);
    // a root at 0 itself does not count
    let zeros = p.iter().take_while(|c| c.is_zero()).count();
    p.drain(..zeros);
    // no sign change among the coefficients: no positive root (Descartes)
    if sign_changes(p.iter()) == 0 {
        return false;
    }
    let derivative = p
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * &Rational::from(i as i64))
        .collect();
    let mut seq = vec![p, derivative];
    loop {
        let [.., a, b] = seq.as_slice() else {
            unreachable!("the sequence starts with two polynomials")
        };
        let mut r = remainder(a.clone(), b);
        if r.is_empty() {
            break;
        }
        for c in &mut r {
            *c = -&*c;
        }
        seq.push(r);
    }
    let at_zero = sign_changes(seq.iter().map(|q| &q[0]));
    let at_infinity = sign_changes(seq.iter().map(|q| &q[q.len() - 1]));
    at_zero > at_infinity
}

/// The number of sign changes, leaving out zeros.
fn sign_changes<'a>(cs: impl Iterator<Item = &'a Rational>) -> usize {
    let signs: Vec<i32> = cs.map(Rational::signum).filter(|s| *s != 0).collect();
    signs.windows(2).filter(|w| w[0] != w[1]).count()
}

/// `a % b`, scaled by a positive number to keep the coefficients small.
fn remainder(mut a: Vec<Rational>, b: &[Rational]) -> Vec<Rational> {
    let lead = &b[b.len() - 1];
    while a.len() >= b.len() {
        let q = a[a.len() - 1].div(lead).expect("trimmed");
        let shift = a.len() - b.len();
        for (i, c) in b.iter().enumerate() {
            a[shift + i] = &a[shift + i] - &(&q * c);
        }
        trim(&mut a);
        if a.is_empty() {
            return a;
        }
    }
    let scale = a[a.len() - 1].abs();
    a.iter()
        .map(|c| c.div(&scale).expect("trimmed"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn positive_root(cs: &[i64]) -> bool {
        has_positive_root(cs.iter().map(|c| Rational::from(*c)).collect())
    }

    #[test]
    fn positive_roots() {
        assert!(positive_root(&[-1, 1])); // t - 1
        assert!(!positive_root(&[1, 1]));
        assert!(!positive_root(&[0, 0, 1])); // only 0
        assert!(positive_root(&[1, -2, 1])); // (t - 1)**2
        assert!(!positive_root(&[1, -1, 1])); // complex roots
        assert!(positive_root(&[-2, 0, 1])); // sqrt(2)
        assert!(positive_root(&[4, 0, -4, 0, 1])); // (t**2 - 2)**2
        assert!(!positive_root(&[2, 3, 1]));
    }
}
