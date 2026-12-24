//! `Poly.nroots`: numerical roots.

use rsympy_mpf::ctx as mp;
use rsympy_mpf::polynomials::{polyroots, sort_by_lt};
use rsympy_mpf::pynum::{self, N};
use rsympy_num::Int;

use super::poly::Poly;
use crate::error::{ErrorKind, catch, raise, raise_ctx, reraise};
use crate::evalf::{evalf, from_mpmath};
use crate::expr::Expr;
use crate::functions::special::mpmath_args;

/// The key of the real roots first, then the complex ones.
fn before(a: &N, b: &N) -> bool {
    let kind = |r: &N| i64::from(r.im().truthy());
    if kind(a) != kind(b) {
        return kind(a) < kind(b);
    }
    let sign = |x: &N| pynum::sign(&x.im());
    let keys = [
        (a.re(), b.re()),
        (a.im().abs(), b.im().abs()),
        (sign(a), sign(b)),
    ];
    match keys.iter().find(|(x, y)| x != y) {
        Some((x, y)) => x < y,
        None => false,
    }
}

/// `f.nroots(n=n, maxsteps=maxsteps, cleanup=cleanup)`.
pub fn nroots(f: &Poly, n: i64, maxsteps: i64, cleanup: bool) -> Vec<Expr> {
    if f.gens.len() != 1 {
        raise(
            ErrorKind::MultivariatePolynomialError,
            format!("Cannot compute numerical roots of {}", f.expr()),
        );
    }
    let degree = match f.degree(0) {
        Some(d) if d > 0 => d,
        _ => return vec![],
    };
    // For integer and rational coefficients, convert them to integers only
    // (for accuracy). Otherwise just try to convert the coefficients to
    // mpmath.mpc and raise an exception if the conversion fails.
    let all = f.all_coeffs();
    let coeffs: Vec<N> = if f.dom().is_zz() || f.dom().is_qq() {
        let fac = all.iter().fold(Int::ONE, |l, c| l.lcm(&c.q()));
        all.iter()
            .map(|c| {
                let q = fac.floor_div(&c.q()).expect("a denominator");
                N::I(&c.p() * &q)
            })
            .collect()
    } else {
        let parts: Vec<(Expr, Expr)> = all.iter().map(|c| evalf(c, n).as_real_imag()).collect();
        if parts.iter().any(|(a, b)| !a.is_Number() || !b.is_Number()) {
            raise(
                ErrorKind::DomainError,
                format!("Numerical domain expected, got {:?}", f.dom()),
            );
        }
        mp::workdps(n, || {
            let part = |x: &Expr| {
                let v = mpmath_args(std::slice::from_ref(x), mp::prec()).remove(0);
                v.value().real()
            };
            parts
                .iter()
                .map(|(a, b)| (part(a), part(b)).into())
                .collect()
        })
    };
    mp::workdps(n, || {
        // We need to add extra precision to guard against losing accuracy.
        // 10 times the degree of the polynomial seems to work well.
        let run = |extra: i64| {
            catch(|| {
                pynum::attempt(|| polyroots(&coeffs, maxsteps, cleanup, degree * extra))
                    .unwrap_or_else(|e| raise_ctx(e))
            })
        };
        // If roots did not converge try again with more extra precision.
        let roots = run(10).or_else(|e| match e.kind {
            ErrorKind::NoConvergence => run(15),
            _ => Err(e),
        });
        let mut roots = match roots {
            Ok(v) => v,
            Err(e) if e.kind == ErrorKind::NoConvergence => raise(
                ErrorKind::NoConvergence,
                format!("convergence to root failed; try n < {n} or maxsteps > {maxsteps}"),
            ),
            Err(e) => reraise(e),
        };
        // Mpmath puts real roots first, then complex ones (as does
        // all_roots) so we make sure this convention holds here, too.
        sort_by_lt(&mut roots, before);
        roots
            .iter()
            .map(|r| from_mpmath(&r.value(), mp::prec()))
            .collect()
    })
}
