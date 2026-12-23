//! What `core.exprtools._monotonic_sign` needs of `polys.real_roots` for a
//! univariate polynomial with rational coefficients: on which side of a
//! rational point every real root of it lies, decided exactly with a Sturm
//! sequence (SymPy isolates the roots and asks for the sign of each
//! `r - x0`).

use rsympy_num::{Int, Rational};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;

/// The coefficients of a univariate polynomial, constant term first, with
/// no zero leading coefficient (empty for 0).
pub(crate) type Coeffs = Vec<Rational>;

fn trim(mut p: Coeffs) -> Coeffs {
    while p.last().is_some_and(Rational::is_zero) {
        p.pop();
    }
    p
}

fn mul_coeffs(a: &Coeffs, b: &Coeffs) -> Coeffs {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![Rational::from(0); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] = &out[i + j] + &(x * y);
        }
    }
    trim(out)
}

/// The value of a Float that `RealField.to_rational` converts exactly: a
/// denominator of at most 1000000 and a numerator far from the domain's 53
/// bits, so that the coefficients SymPy adds and multiplies stay exact too.
fn float_coeff(e: &Expr) -> Option<Rational> {
    let (m, _) = e.as_float()?;
    let (p, q) = rsympy_mpf::to_rational(m).ok()?;
    (q <= Int::from(1_000_000) && p.bit_length() <= 32)
        .then(|| Rational::new(p, q).expect("a nonzero denominator"))
}

/// The coefficients of `e` as a polynomial in `x`, if they are rational.
pub(crate) fn coeffs(e: &Expr, x: &Expr) -> Option<Coeffs> {
    if e == x {
        return Some(vec![Rational::from(0), Rational::from(1)]);
    }
    if e.is_Rational() {
        return Some(trim(vec![
            Rational::new(e.p(), e.q()).expect("a nonzero denominator"),
        ]));
    }
    match e.cls() {
        C::Float => Some(trim(vec![float_coeff(e)?])),
        C::Add => {
            let mut out: Coeffs = vec![];
            for a in e.args() {
                let c = coeffs(a, x)?;
                if out.len() < c.len() {
                    out.resize(c.len(), Rational::from(0));
                }
                for (o, v) in out.iter_mut().zip(&c) {
                    *o = &*o + v;
                }
            }
            Some(trim(out))
        }
        C::Mul => e.args().iter().try_fold(vec![Rational::from(1)], |acc, a| {
            Some(mul_coeffs(&acc, &coeffs(a, x)?))
        }),
        C::Pow if e.arg(1).is_Integer() => {
            let n = e.arg(1).p().as_u64().filter(|&n| n <= 100)?;
            let base = coeffs(e.arg(0), x)?;
            Some((0..n).fold(vec![Rational::from(1)], |acc, _| mul_coeffs(&acc, &base)))
        }
        _ => None,
    }
}

fn derivative(p: &Coeffs) -> Coeffs {
    p.iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * &Rational::from(i as i64))
        .collect()
}

/// Quotient and remainder of `a` by the nonzero `b`.
fn div_rem(a: &Coeffs, b: &Coeffs) -> (Coeffs, Coeffs) {
    let lead = b.last().expect("a nonzero divisor");
    let mut r = a.clone();
    let mut q = vec![Rational::from(0); (a.len() + 1).saturating_sub(b.len())];
    while r.len() >= b.len() {
        let shift = r.len() - b.len();
        let c = r
            .last()
            .expect("nonempty")
            .div(lead)
            .expect("a nonzero divisor");
        for (i, v) in b.iter().enumerate() {
            r[shift + i] = &r[shift + i] - &(&c * v);
        }
        q[shift] = c;
        r = trim(r);
    }
    (trim(q), r)
}

/// The Sturm sequence of the square-free part of the nonzero `p`.
fn sturm(p: &Coeffs) -> Vec<Coeffs> {
    let (mut a, mut b) = (p.clone(), derivative(p));
    while !b.is_empty() {
        let r = div_rem(&a, &b).1;
        (a, b) = (b, r);
    }
    let p = div_rem(p, &a).0;
    let mut seq = vec![p.clone()];
    let mut next = derivative(&p);
    while !next.is_empty() {
        seq.push(next);
        let n = seq.len();
        next = div_rem(&seq[n - 2], &seq[n - 1])
            .1
            .iter()
            .map(|c| -c)
            .collect();
    }
    seq
}

/// The number of sign changes, zeros left out.
fn sign_changes(signs: impl Iterator<Item = i32>) -> usize {
    let signs: Vec<i32> = signs.filter(|&v| v != 0).collect();
    signs.windows(2).filter(|w| w[0] != w[1]).count()
}

fn sign_at(p: &Coeffs, at: &Rational) -> i32 {
    p.iter()
        .rev()
        .fold(Rational::from(0), |acc, c| &(&acc * at) + c)
        .signum()
}

/// Where the real roots of a polynomial lie relative to a point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootSides {
    /// No root is greater than the point.
    pub none_above: bool,
    /// No root is less than the point.
    pub none_below: bool,
}

/// For `real_roots(d)`, `d` a nonconstant polynomial in the Symbol `x`:
/// whether `(r - x0).is_nonpositive` holds for every root `r`, and whether
/// `(r - x0).is_nonnegative` does.
pub fn root_sides(d: &Expr, x: &Expr, x0: &Expr) -> RootSides {
    let Some(p) = coeffs(d, x) else {
        not_ported("real_roots of a polynomial with coefficients that are not rational");
    };
    if p.len() < 2 || !x0.is_Rational() {
        not_ported("real_roots of a constant, or about a point that is not rational");
    }
    let x0 = Rational::new(x0.p(), x0.q()).expect("a nonzero denominator");
    let seq = sturm(&p);
    let lead = |p: &Coeffs| p.last().map_or(0, Rational::signum);
    let at_inf = sign_changes(seq.iter().map(lead));
    let at_neg_inf = sign_changes(
        seq.iter()
            .map(|p| if p.len() % 2 == 0 { -lead(p) } else { lead(p) }),
    );
    let at_x0 = sign_changes(seq.iter().map(|p| sign_at(p, &x0)));
    let is_root = usize::from(sign_at(&seq[0], &x0) == 0);
    // roots in (x0, oo) and in (-oo, x0]
    RootSides {
        none_above: at_x0 == at_inf,
        none_below: at_neg_inf - at_x0 == is_root,
    }
}

/// Whether the nonzero `p` has no real root `r` with `a < r < b`; `None`
/// is the infinity on that side.
pub(crate) fn no_root_between(p: &Coeffs, a: Option<&Rational>, b: Option<&Rational>) -> bool {
    if p.is_empty() {
        return false;
    }
    let seq = sturm(p);
    let lead = |p: &Coeffs| p.last().map_or(0, Rational::signum);
    let from = match a {
        Some(a) => sign_changes(seq.iter().map(|p| sign_at(p, a))),
        None => sign_changes(
            seq.iter()
                .map(|p| if p.len() % 2 == 0 { -lead(p) } else { lead(p) }),
        ),
    };
    // the roots in (a, b]
    let count = from
        - match b {
            Some(b) => sign_changes(seq.iter().map(|p| sign_at(p, b))),
            None => sign_changes(seq.iter().map(lead)),
        };
    count == usize::from(b.is_some_and(|b| sign_at(&seq[0], b) == 0))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(c: &[i64]) -> Coeffs {
        c.iter().map(|&v| Rational::from(v)).collect()
    }

    #[test]
    fn sturm_counts_roots() {
        // (x - 1)**2*(x + 2)
        let seq = sturm(&poly(&[2, -3, 0, 1]));
        let at = |v: i64| sign_changes(seq.iter().map(|p| sign_at(p, &Rational::from(v))));
        assert_eq!(at(-3) - at(3), 2);
        assert_eq!(at(0) - at(3), 1);
        assert_eq!(at(1) - at(3), 0);
        let none = |a: Option<i64>, b: Option<i64>| {
            let (a, b) = (a.map(Rational::from), b.map(Rational::from));
            no_root_between(&poly(&[2, -3, 0, 1]), a.as_ref(), b.as_ref())
        };
        assert!(none(Some(-2), Some(1)) && none(Some(1), None) && none(None, Some(-2)));
        assert!(!none(Some(-3), Some(1)) && !none(None, None) && !none(Some(0), Some(2)));
        // x**2 + 1
        let seq = sturm(&poly(&[1, 0, 1]));
        let at = |v: i64| sign_changes(seq.iter().map(|p| sign_at(p, &Rational::from(v))));
        assert_eq!(at(-9), at(9));
    }
}
