//! `sympy.series.limits.Limit`, unevaluated. Computing limits is not
//! ported: `doit` only gives the answers that need none.

use crate::basic::{Pattern, has};
use crate::derivative::is_deep;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Hints, abs, sign};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::symbol::symbol;

/// `Limit(e, z, z0, dir)` with `dir` one of `"+"`, `"-"`, `"+-"`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    new(e, z, z0, &symbol(dir))
}

/// `Limit(e, z, z0, dir)` with `dir` a Symbol, as the args hold it.
pub fn new(e: &Expr, z: &Expr, z0: &Expr, dir: &Expr) -> Expr {
    let times_i = |x: &Expr| ops::mul(&s::imaginary_unit(), x);
    let mut dir = dir.clone();
    if *z0 == s::infinity() || *z0 == times_i(&s::infinity()) {
        dir = symbol("-");
    } else if *z0 == s::negative_infinity() || *z0 == times_i(&s::negative_infinity()) {
        dir = symbol("+");
    }

    if has(z0, &[Pattern::Expr(z.clone())]) {
        raise(
            ErrorKind::NotImplementedError,
            format!("Limits approaching a variable point are not supported ({z} -> {z0})"),
        );
    }
    if !dir.is_Symbol() {
        raise(
            ErrorKind::TypeError,
            format!(
                "direction must be of type basestring or Symbol, not {}",
                dir.class_name()
            ),
        );
    }
    if !matches!(dir.to_string().as_str(), "+" | "-" | "+-") {
        raise(
            ErrorKind::ValueError,
            format!("direction must be one of '+', '-' or '+-', not {dir}"),
        );
    }
    crate::construct::raw(C::Limit, vec![e.clone(), z.clone(), z0.clone(), dir])
}

/// `limit(e, z, z0, dir)`: the limit of `e` for `z -> z0`, or a `Limit`
/// when it is not found.
pub fn compute_limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    crate::polyhooks::limit(e, z, z0, dir)
}

/// `Limit.doit(**hints)`: only what is known without computing a limit.
pub(crate) fn doit(slf: &Expr, hints: &Hints) -> Expr {
    let [e, z, z0, dir] = slf.args() else {
        raise(ErrorKind::ValueError, "not enough values to unpack")
    };
    let (mut e, mut z, mut z0) = (e.clone(), z.clone(), z0.clone());
    if dir.to_string() == "+-" {
        not_ported("Limit.doit: a limit from both sides");
    }
    if z0.is_cls(C::ComplexInfinity) {
        raise(
            ErrorKind::NotImplementedError,
            "Limits at complex infinity are not implemented",
        );
    }
    if z0.is_infinite() == Some(true) {
        let cdir = sign(&z0);
        let cdir = ops::div(&cdir, &abs(&cdir));
        e = e.subs(&z, &ops::mul(&cdir, &z));
        z0 = s::infinity();
    }
    if is_deep(hints) {
        e = e.doit(hints);
        z = z.doit(hints);
        z0 = z0.doit(hints);
    }
    if e == z {
        return z0;
    }
    if !has(&e, &[Pattern::Expr(z)]) {
        return e;
    }
    if z0.is_cls(C::NaN) {
        return z0;
    }
    if [C::NaN, C::Infinity, C::NegativeInfinity, C::ComplexInfinity]
        .iter()
        .any(|c| e.has_cls(*c))
    {
        return slf.clone();
    }
    not_ported("Limit.doit")
}
