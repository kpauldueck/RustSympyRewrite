//! `factorizations.py`: the factors of a matrix, by name only.

use super::*;

/// Whether the class is a `Factorization`.
pub(crate) fn is_factorization(cls: C) -> bool {
    cls == C::Factorization || predicate(cls).is_some()
}

/// `e.predicates`, which is always one; `None` for a class without them.
pub(crate) fn predicate(cls: C) -> Option<C> {
    Some(match cls {
        C::LofLU | C::LofCholesky => C::LowerTriangularPredicate,
        C::UofLU | C::UofCholesky | C::RofQR => C::UpperTriangularPredicate,
        C::QofQR | C::EigenVectors | C::UofSVD | C::VofSVD => C::OrthogonalPredicate,
        C::EigenValues | C::SofSVD => C::DiagonalPredicate,
        _ => return None,
    })
}

/// `lu(expr)`, `qr(expr)`, `eig(expr)` and `svd(expr)` by name.
pub fn factor(name: &str, e: &Expr) -> Option<Vec<Expr>> {
    let classes: &[C] = match name {
        "lu" => &[C::LofLU, C::UofLU],
        "qr" => &[C::QofQR, C::RofQR],
        "eig" => &[C::EigenValues, C::EigenVectors],
        "svd" => &[C::UofSVD, C::SofSVD, C::VofSVD],
        _ => return None,
    };
    Some(classes.iter().map(|c| raw(*c, vec![e.clone()])).collect())
}
