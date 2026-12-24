//! `fourier.py`: `DFT` and `IDFT`.

use super::*;

/// Whether the class is `DFT` or `IDFT`.
pub(crate) fn is_dft(cls: C) -> bool {
    matches!(cls, C::DFT | C::IDFT)
}

/// `DFT(n)` or `IDFT(n)`.
pub fn dft(cls: C, n: &Expr) -> Expr {
    check_dim(n);
    raw(cls, vec![n.clone()])
}

/// `DFT._entry(i, j)` and `IDFT._entry(i, j)`.
pub(crate) fn entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    let n = e.arg(0);
    let turn = ops::mul(
        &ops::mul(&Expr::integer(-2), &s::pi()),
        &s::imaginary_unit(),
    );
    let w = crate::functions::call(C::Exp, vec![ops::div(&turn, n)]);
    let i = if e.is_cls(C::IDFT) {
        ops::neg(i)
    } else {
        i.clone()
    };
    ops::div(&ops::pow(&w, &ops::mul(&i, j)), &ops::pow(n, &s::half()))
}
