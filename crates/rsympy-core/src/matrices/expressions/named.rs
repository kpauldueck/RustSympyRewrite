//! Matrices that a name or another object says all of: `DFT` and `IDFT`
//! (`fourier.py`), the factors of a matrix (`factorizations.py`) and
//! `CompanionMatrix` (`companion.py`).

use super::*;
use crate::functions::exp;
use crate::polys::poly::Poly;

/// `DFT(n)` and `IDFT(n)`.
pub(super) fn fourier(cls: C, n: &Expr) -> Expr {
    check_dim(n);
    raw(cls, vec![n.clone()])
}

/// `DFT._entry(i, j)` and `IDFT._entry(i, j)`.
pub(super) fn fourier_entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    let n = e.arg(0);
    // -2*S.Pi*I/self.n
    let turn = ops::mul(
        &ops::mul(&Expr::integer(-2), &s::pi()),
        &s::imaginary_unit(),
    );
    let w = exp(&ops::div(&turn, n));
    let i = if e.is_cls(C::IDFT) {
        ops::neg(i)
    } else {
        i.clone()
    };
    let root = crate::functions::misc::sqrt(n, None);
    ops::div(&ops::pow(&w, &ops::mul(&i, j)), &root)
}

/// The classes of `factorizations.py`, and the predicate of each.
const FACTORS: [(C, C); 11] = [
    (C::LofLU, C::LowerTriangularPredicate),
    (C::UofLU, C::UpperTriangularPredicate),
    (C::LofCholesky, C::LowerTriangularPredicate),
    (C::UofCholesky, C::UpperTriangularPredicate),
    (C::QofQR, C::OrthogonalPredicate),
    (C::RofQR, C::UpperTriangularPredicate),
    (C::EigenVectors, C::OrthogonalPredicate),
    (C::EigenValues, C::DiagonalPredicate),
    (C::UofSVD, C::OrthogonalPredicate),
    (C::SofSVD, C::DiagonalPredicate),
    (C::VofSVD, C::OrthogonalPredicate),
];

/// `isinstance(e, Factorization)`.
pub(crate) fn is_factorization(cls: C) -> bool {
    cls == C::Factorization || factor_predicate(cls).is_some()
}

/// The one predicate in `e.predicates`, of a `Factorization`.
pub(crate) fn factor_predicate(cls: C) -> Option<C> {
    let found = FACTORS.iter().find(|(c, _)| *c == cls);
    found.map(|(_, p)| *p)
}

/// `lu(e)`, `qr(e)`, `eig(e)` and `svd(e)`.
pub(crate) fn factors(name: &str, e: &Expr) -> Option<Vec<Expr>> {
    let classes: &[C] = match name {
        "lu" => &[C::LofLU, C::UofLU],
        "qr" => &[C::QofQR, C::RofQR],
        "eig" => &[C::EigenValues, C::EigenVectors],
        "svd" => &[C::UofSVD, C::SofSVD, C::VofSVD],
        _ => return None,
    };
    let one = |c: &C| raw(*c, vec![e.clone()]);
    Some(classes.iter().map(one).collect())
}

/// The polynomial `CompanionMatrix(p)` and `Matrix.companion(p)` take.
fn monic(p: &Expr) -> &Poly {
    let must = |what: &str| -> ! { raise(ErrorKind::ValueError, format!("{p} must {what}")) };
    let Some(poly) = Poly::of(p) else {
        must("be a Poly instance.");
    };
    if !poly.rep.is_monic() {
        must("be a monic polynomial.");
    }
    if !poly.is_univariate() {
        must("be a univariate polynomial.");
    }
    if poly.degree(0).is_none_or(|n| n < 1) {
        must("have degree not less than 1.");
    }
    poly
}

/// `CompanionMatrix(poly)`.
pub(super) fn companion(p: &Expr) -> Expr {
    monic(p);
    raw(C::CompanionMatrix, vec![p.clone()])
}

fn poly(e: &Expr) -> &Poly {
    Poly::of(e.arg(0)).expect("a Poly")
}

/// `self.args[0].degree()`.
pub(super) fn companion_size(e: &Expr) -> usize {
    poly(e).degree(0).expect("a degree") as usize
}

/// `CompanionMatrix._entry(i, j)`.
pub(super) fn companion_entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    if *j == number(companion_size(e) - 1) {
        let coeffs = poly(e).all_coeffs();
        // self.args[0].all_coeffs()[-1 - i]
        let at = |i: i64| usize::try_from(coeffs.len() as i64 - 1 - i).ok();
        let Some(i) = i.is_Integer().then(|| i.p().as_i64()).flatten() else {
            raise(
                ErrorKind::TypeError,
                "list indices must be integers or slices",
            );
        };
        let c = at(i).map(|k| {
            if k >= coeffs.len() {
                k - coeffs.len()
            } else {
                k
            }
        });
        return match c.and_then(|k| coeffs.get(k)) {
            Some(c) => ops::neg(c),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        };
    }
    if *i == ops::add(j, &s::one()) {
        return s::one();
    }
    s::zero()
}

/// `cls.companion(poly)` of an explicit matrix class.
pub(crate) fn companion_matrix(cls: MatClass, p: &Expr) -> Mat {
    let coeffs = monic(p).all_coeffs();
    let size = coeffs.len() - 1;
    Mat::from_fn(cls, size, size, |i, j| {
        if j == size - 1 {
            ops::neg(&coeffs[size - i])
        } else if i == j + 1 {
            s::one()
        } else {
            s::zero()
        }
    })
}
