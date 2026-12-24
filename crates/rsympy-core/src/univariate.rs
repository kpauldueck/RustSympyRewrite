//! What `core.exprtools._monotonic_sign` needs of `polys.real_roots` for a
//! univariate polynomial with rational coefficients: on which side of a
//! rational point every real root of it lies, decided exactly with a Sturm
//! sequence (SymPy isolates the roots and asks for the sign of each
//! `r - x0`).

use rsympy_num::{Int, Rational};
use rsympy_poly::Dom;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;

/// The coefficients of a univariate polynomial, constant term first, with
/// no zero leading coefficient (empty for 0).
pub(crate) type Coeffs = Vec<Rational>;

pub(crate) fn trim(mut p: Coeffs) -> Coeffs {
    while p.last().is_some_and(Rational::is_zero) {
        p.pop();
    }
    p
}

pub(crate) fn mul_coeffs(a: &Coeffs, b: &Coeffs) -> Coeffs {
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

/// Why [`poly_coeffs`] has no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NoCoeffs {
    /// `PolynomialError`: `x` occurs in what is no power of it.
    NotPolynomial,
    /// A polynomial whose coefficients are not all rational.
    Domain,
}

/// The coefficients of `poly(e, x)`.
pub(crate) fn poly_coeffs(e: &Expr, x: &Expr) -> Result<Coeffs, NoCoeffs> {
    let (coeffs, rational) = poly_terms(e, x)?;
    if rational {
        Ok(coeffs)
    } else {
        Err(NoCoeffs::Domain)
    }
}

/// [`poly_coeffs`] with a 1 for a coefficient that is not rational, and
/// whether there was none of these.
fn poly_terms(e: &Expr, x: &Expr) -> Result<(Coeffs, bool), NoCoeffs> {
    let mut rational = true;
    let mut out: Coeffs = vec![];
    for term in e.add_args() {
        let mut product: Coeffs = vec![Rational::from(1)];
        for factor in term.mul_args() {
            let (base, exp) = crate::exprtools::decompose_power_int(&factor);
            let next = if factor.is_Rational() {
                trim(vec![
                    Rational::new(factor.p(), factor.q()).expect("a nonzero denominator"),
                ])
            } else if factor.is_Add() {
                let (c, r) = poly_terms(&factor, x)?;
                rational &= r;
                c
            } else if factor.is_Pow()
                && factor.arg(0).is_Add()
                && factor.arg(1).is_Integer()
                && !factor.arg(1).p().is_negative()
            {
                let (c, r) = poly_terms(factor.arg(0), x)?;
                rational &= r;
                power(&c, &exp)
            } else if base == *x && exp.is_positive() {
                power(&vec![Rational::from(0), Rational::from(1)], &exp)
            } else if factor.free_symbols().contains(x) {
                return Err(NoCoeffs::NotPolynomial);
            } else {
                rational = false;
                vec![Rational::from(1)]
            };
            product = mul_coeffs(&product, &next);
        }
        if out.len() < product.len() {
            out.resize(product.len(), Rational::from(0));
        }
        for (o, v) in out.iter_mut().zip(&product) {
            *o = &*o + v;
        }
    }
    Ok((trim(out), rational))
}

/// `base**n`.
fn power(base: &Coeffs, n: &Int) -> Coeffs {
    let n = n
        .as_u64()
        .filter(|&n| n <= 1000)
        .unwrap_or_else(|| not_ported("a polynomial of a large degree"));
    (0..n).fold(vec![Rational::from(1)], |acc, _| mul_coeffs(&acc, base))
}

fn derivative(p: &Coeffs) -> Coeffs {
    p.iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * &Rational::from(i as i64))
        .collect()
}

/// Quotient and remainder of `a` by the nonzero `b`.
pub(crate) fn div_rem(a: &Coeffs, b: &Coeffs) -> (Coeffs, Coeffs) {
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

/// `p` over its leading coefficient.
pub(crate) fn monic(p: &Coeffs) -> Coeffs {
    let lead = p.last().expect("a nonzero polynomial");
    p.iter()
        .map(|c| c.div(lead).expect("a nonzero divisor"))
        .collect()
}

/// The monic greatest common divisor; not both are zero.
pub(crate) fn gcd(a: &Coeffs, b: &Coeffs) -> Coeffs {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_empty() {
        let r = div_rem(&a, &b).1;
        (a, b) = (b, r);
    }
    monic(&a)
}

/// `p(x + h)`.
pub(crate) fn shift(p: &Coeffs, h: i64) -> Coeffs {
    let step = vec![Rational::from(h), Rational::from(1)];
    p.iter().rev().fold(vec![], |acc, c| {
        let mut out = mul_coeffs(&acc, &step);
        match out.first_mut() {
            Some(c0) => *c0 = &*c0 + c,
            None => out.push(c.clone()),
        }
        trim(out)
    })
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

/// The number of distinct real roots of the nonzero `p`.
pub(crate) fn count_real_roots(p: &Coeffs) -> usize {
    let seq = sturm(p);
    let lead = |p: &Coeffs| p.last().map_or(0, Rational::signum);
    let at_neg_inf = sign_changes(
        seq.iter()
            .map(|p| if p.len() % 2 == 0 { -lead(p) } else { lead(p) }),
    );
    at_neg_inf - sign_changes(seq.iter().map(lead))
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
    let p = match coeffs(d, x) {
        Some(p) if x0.is_Rational() => p,
        _ => {
            let roots = real_roots_or_roots(d, x);
            let all = |fact: fn(&Expr) -> Option<bool>| {
                let mut roots = roots.iter();
                roots.all(|r| fact(&crate::ops::sub(r, x0)) == Some(true))
            };
            return RootSides {
                none_above: all(Expr::is_nonpositive),
                none_below: all(Expr::is_nonnegative),
            };
        }
    };
    if p.len() < 2 {
        not_ported("real_roots of a constant");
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

/// The distinct items of
///
/// ```text
/// try:
///     currentroots = real_roots(d)
/// except (PolynomialError, NotImplementedError):
///     currentroots = [r for r in roots(d, x) if r.is_extended_real]
/// ```
fn real_roots_or_roots(d: &Expr, x: &Expr) -> Vec<Expr> {
    use crate::polys::{options::Options, polyroots, polytools};
    let options = Options {
        greedy: Some(false),
        ..Options::default()
    };
    let sorted_roots = || {
        let (f, _) = polytools::poly_from_expr(d, &options).ok()?;
        if f.gens != [x.clone()] {
            return None; // multivariate
        }
        let f = match f.dom() {
            Dom::RR(_) => f.to_exact(),
            Dom::ZZI | Dom::QQI | Dom::CC(_) | Dom::Alg(_) | Dom::FF(_) => {
                not_ported("real_roots over this domain")
            }
            _ => f,
        };
        let (coeff, f) = polyroots::preprocess_roots(&f);
        if *f.dom() != Dom::ZZ {
            return None; // sorted roots not supported
        }
        let mut roots = Vec::new();
        for (f, _) in f.factor_list().1 {
            roots.extend(match f.degree(0) {
                Some(1) => polyroots::roots_linear(&f),
                Some(2) => polyroots::roots_quadratic(&f),
                _ => not_ported("real_roots with a CRootOf"),
            });
        }
        roots.retain(|r| r.is_extended_real() == Some(true));
        Some(roots.iter().map(|r| crate::ops::mul(&coeff, r)).collect())
    };
    sorted_roots().unwrap_or_else(|| {
        let gens = [crate::parsing::Obj::Expr(x.clone())];
        let roots = polyroots::roots(d, &gens, &polyroots::RootsOptions::default());
        let real = |r: &&Expr| r.is_extended_real() == Some(true);
        roots.iter().map(|(r, _)| r).filter(real).cloned().collect()
    })
}

/// `Poly(e, x)`'s coefficients in ascending order, for an expression whose
/// other factors are symbols, functions and numbers: `None` when it is no
/// polynomial in `x` (`PolynomialError`), empty for 0.
pub(crate) fn symbolic_coeffs(e: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    let mut coeffs: Vec<Vec<Expr>> = Vec::new();
    let e = e.expand(true, &crate::functions::Hints::default());
    if e.is_commutative() != Some(true) {
        return None;
    }
    for term in e.add_args() {
        let (mut n, mut rest) = (0, Vec::new());
        for f in term.mul_args() {
            if f == *x {
                n += 1;
            } else if f.is_Pow() && f.arg(0) == x && f.arg(1).is_Integer() {
                n += f.arg(1).p().as_i64().filter(|n| *n > 0)? as usize;
            } else if f.free_symbols().contains(x) || f.args().contains(x) {
                return None;
            } else {
                rest.push(f);
            }
        }
        if n > 10_000 {
            not_ported("a Poly of a huge degree");
        }
        while coeffs.len() <= n {
            coeffs.push(Vec::new());
        }
        coeffs[n].push(crate::mul::mul(rest));
    }
    let mut coeffs: Vec<Expr> = coeffs.into_iter().map(crate::add::add).collect();
    while coeffs.last().is_some_and(|c| c.is_zero() == Some(true)) {
        coeffs.pop();
    }
    Some(coeffs)
}

/// The roots of a polynomial with rational coefficients and their
/// multiplicities, if they are all rational and small enough to search.
pub(crate) fn rational_roots(p: &Coeffs) -> Option<Vec<(Rational, usize)>> {
    let mut p = p.clone();
    let mut roots: Vec<(Rational, usize)> = Vec::new();
    let mut add = |r: Rational| match roots.iter_mut().find(|x| x.0 == r) {
        Some(x) => x.1 += 1,
        None => roots.push((r, 1)),
    };
    while p.len() > 1 {
        if p[0].is_zero() {
            p.remove(0);
            add(Rational::from(0));
            continue;
        }
        if p.len() == 2 {
            add(-(p[0].div(&p[1]).ok()?));
            break;
        }
        let r = find_root(&p)?;
        // p / (x - r), from the top
        let mut q = vec![Rational::from(0); p.len() - 1];
        let mut carry = Rational::from(0);
        for i in (1..p.len()).rev() {
            carry = &p[i] + &(&carry * &r);
            q[i - 1] = carry.clone();
        }
        add(r);
        p = q;
    }
    Some(roots)
}

/// A rational root of a polynomial with a nonzero constant term.
fn find_root(p: &Coeffs) -> Option<Rational> {
    let den = p.iter().fold(Int::ONE, |a, c| Int::lcm(&a, c.denom()));
    let int = |c: &Rational| (c * &Rational::from_int(den.clone())).numer().clone();
    let small = |c: &Rational| int(c).abs().as_i64().filter(|n| *n <= 1_000_000);
    let (first, last) = (small(&p[0])?, small(p.last()?)?);
    let divisors = |n: i64| (1..=n).filter(move |d| n % d == 0);
    for q in divisors(last) {
        for a in divisors(first) {
            for a in [a, -a] {
                let r = Rational::new(Int::from(a), Int::from(q)).ok()?;
                let value = p
                    .iter()
                    .rev()
                    .fold(Rational::from(0), |v, c| &(&v * &r) + c);
                if value.is_zero() {
                    return Some(r);
                }
            }
        }
    }
    None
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
