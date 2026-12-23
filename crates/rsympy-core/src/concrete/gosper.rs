//! `sympy.concrete.gosper`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

use super::hooks;

/// `gosper_term(f, n)`: the rational function `g` with
/// `f(n) = g(n + 1)*f(n + 1) - g(n)*f(n)`; `None` when there is none.
pub fn gosper_term(f: &Expr, n: &Expr) -> Option<Expr> {
    // (None: 'f' is *not* a hypergeometric term)
    hooks::hypersimp_ratio(f, n)?;
    not_ported("gosper_term: gosper_normal (sympy.polys)")
}

/// `gosper_sum(f, k)` with `k = (k, a, b)`, or a Symbol for the indefinite
/// sum; `None` when not summable.
pub fn gosper_sum(f: &Expr, k: &Expr) -> Option<Expr> {
    if !k.is_cls(C::Tuple) {
        return Some(hooks::factor(&(f * gosper_term(f, k)?)));
    }
    let (k, a, b) = (k.arg(0), k.arg(1), k.arg(2));
    let g = gosper_term(f, k)?;
    let mut result = (f * (&g + s::one())).subs(k, b) - (f * &g).subs(k, a);
    if result.is_cls(C::NaN) {
        // (factor(None) is None)
        result = crate::error::catch_kind(crate::ErrorKind::NotImplementedError, || {
            hooks::limit(&(f * (&g + s::one())), k, b) - hooks::limit(&(f * &g), k, a)
        })?;
    }
    Some(hooks::factor(&result))
}
