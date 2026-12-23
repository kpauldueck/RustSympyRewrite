//! `sympy.polys.polytools.gcd(p, q)` for `Mod.eval`, in the cases that
//! need no polynomial algorithms: polynomials with rational coefficients
//! in symbols, constants and applied functions, where one is a monomial,
//! where one is linear, or where they share no generator. Anything else
//! goes to [`crate::polyhooks::gcd`].

use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;

/// A polynomial as its terms: a coefficient and the exponent of each
/// generator (by index; missing ones are 0).
type Terms = Vec<(Rational, Vec<u64>)>;

fn unknown() -> ! {
    not_ported("Mod.eval: gcd(p, q) (sympy.polys)")
}

/// The terms of `e.expand()` (`_parallel_dict_from_expr`), adding its
/// generators to `gens`.
fn terms(e: &Expr, gens: &mut Vec<Expr>) -> Terms {
    let mut out: Terms = Vec::new();
    for term in e.add_args() {
        let mut coeff = Rational::from_int(Int::ONE);
        let mut monom = vec![0; gens.len()];
        for factor in term.mul_args() {
            if factor.is_Rational() {
                coeff = &coeff * &factor.as_rational().expect("a Rational");
                continue;
            }
            let (base, exp) = if factor.is_Pow() {
                (factor.arg(0).clone(), factor.arg(1).clone())
            } else {
                (factor.clone(), s::one())
            };
            let generator = base.is_Symbol()
                || matches!(
                    base.cls(),
                    C::Pi | C::EulerGamma | C::GoldenRatio | C::Catalan
                )
                || base.is_a(Tag::Function) && !matches!(base.cls(), C::Exp | C::ExpPolar);
            let exp = exp.is_Integer().then(|| exp.p()).and_then(|p| p.as_i64());
            let Some(exp) = exp.filter(|k| generator && *k > 0) else {
                unknown()
            };
            let i = gens.iter().position(|g| g == &base).unwrap_or_else(|| {
                gens.push(base);
                gens.len() - 1
            });
            if monom.len() <= i {
                monom.resize(i + 1, 0);
            }
            monom[i] += exp as u64;
        }
        out.push((coeff, monom));
    }
    out
}

fn exponent(m: &[u64], i: usize) -> u64 {
    m.get(i).copied().unwrap_or(0)
}

/// The smallest exponent of generator `i` in the terms.
fn min_exponent(p: &Terms, i: usize) -> u64 {
    p.iter().map(|(_, m)| exponent(m, i)).min().unwrap_or(0)
}

fn uses(p: &Terms, i: usize) -> bool {
    p.iter().any(|(_, m)| exponent(m, i) > 0)
}

/// Whether `linear`, a primitive polynomial of total degree 1 using
/// generator `v` and so irreducible, is shown not to divide `p`: at a point
/// where `linear` is zero, `p` is not.
fn does_not_divide(linear: &Terms, v: usize, p: &Terms, n: usize) -> bool {
    [3i64, 7, 20].iter().any(|start| {
        let mut point: Vec<Rational> = (0..n as i64)
            .map(|i| Rational::from_int(Int::from(start + 11 * i + i * i)))
            .collect();
        let mut c = Rational::from_int(Int::ZERO);
        let mut rest = Rational::from_int(Int::ZERO);
        for (k, m) in linear {
            if exponent(m, v) == 1 {
                c = &c + k;
            } else {
                let i = m.iter().position(|e| *e > 0);
                let x = i.map_or(Rational::from_int(Int::ONE), |i| point[i].clone());
                rest = &rest + &(k * &x);
            }
        }
        let Ok(root) = (-&rest).div(&c) else {
            return false;
        };
        point[v] = root;
        let value = p.iter().fold(Rational::from_int(Int::ZERO), |a, (k, m)| {
            let t = m.iter().zip(&point).fold(k.clone(), |t, (e, x)| {
                &t * &x.pow(*e as i64).expect("a nonnegative power")
            });
            &a + &t
        });
        !value.is_zero()
    })
}

/// `gcd(p, q)`.
pub(crate) fn polys_gcd(p: &Expr, q: &Expr) -> Expr {
    catch_kind(ErrorKind::NotPortedYet, || small_gcd(p, q))
        .unwrap_or_else(|| crate::polyhooks::gcd(p, q))
}

/// `gcd(p, q)`, or `NotPortedYet` (see the module docs). A
/// noncommutative argument is a `PolynomialError`.
fn small_gcd(p: &Expr, q: &Expr) -> Expr {
    let both = [p, q].map(|e| e.expand(true, &Hints::default()));
    if both.iter().any(|e| e.is_commutative() == Some(false)) {
        raise(
            ErrorKind::PolynomialError,
            "non-commutative expressions are not supported",
        );
    }
    let algebraic = |e: &Expr| e.is_algebraic() == Some(true) && e.is_irrational() == Some(true);
    if algebraic(p) && algebraic(q) {
        unknown();
    }
    let mut gens = Vec::new();
    let [a, b] = both.map(|e| terms(&e, &mut gens));
    if a.iter().chain(&b).any(|(c, _)| c.is_zero()) || gens.is_empty() {
        unknown();
    }
    let n = gens.len();
    let shared: Vec<u64> = (0..n)
        .map(|i| min_exponent(&a, i).min(min_exponent(&b, i)))
        .collect();
    let disjoint = (0..n).all(|i| !(uses(&a, i) && uses(&b, i)));
    let coprime_by = |l: &Terms, p: &Terms| {
        l.iter().all(|(_, m)| m.iter().sum::<u64>() <= 1)
            && (0..n)
                .find(|v| uses(l, *v))
                .is_some_and(|v| does_not_divide(l, v, p, n))
    };
    // the gcd is the gcd of the contents times that of the primitive parts,
    // which is a monomial in each of these cases
    if !(a.len() == 1 || b.len() == 1 || disjoint || coprime_by(&a, &b) || coprime_by(&b, &a)) {
        unknown();
    }
    // over ZZ, or over QQ (a field: the gcd is monic)
    let coeffs = || a.iter().chain(&b).map(|(c, _)| c);
    let content = if coeffs().all(|c| c.denom().is_one()) {
        coeffs().fold(Int::ZERO, |g, c| g.gcd(c.numer()))
    } else {
        Int::ONE
    };
    let mut factors = vec![Expr::integer(content)];
    for (g, e) in gens.iter().zip(shared) {
        if e > 0 {
            factors.push(ops::pow(g, &Expr::integer(e as i64)));
        }
    }
    mul(factors)
}
