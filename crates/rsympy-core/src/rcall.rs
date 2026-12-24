//! `Basic.rcall`: calling an expression by calling what is callable in it.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// `callable(e)`: whether the class of `e` has a `__call__`.
pub fn is_callable(e: &Expr) -> bool {
    matches!(e.cls(), C::Lambda | C::IdentityFunction)
        || e.is_a(Tag::Predicate)
        || e.info().area && e.info().own.binary_search(&"__call__").is_ok()
}

/// `e(*args)`. An argument that is Python's `None` is `None` here.
pub fn call(e: &Expr, args: &[Option<Expr>]) -> Expr {
    if !is_callable(e) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not callable", e.class_name()),
        );
    }
    match e.cls() {
        C::Lambda | C::IdentityFunction => {
            let args: Option<Vec<Expr>> = args.iter().cloned().collect();
            let args = args.unwrap_or_else(|| not_ported("Lambda called with None"));
            crate::functions::lambda::call(e, &args)
        }
        _ if e.is_a(Tag::Predicate) => {
            let args: Option<Vec<Expr>> = args.iter().cloned().collect();
            let args = args.unwrap_or_else(|| not_ported("a predicate called with None"));
            crate::assumptions::apply(e, args)
        }
        C::BaseScalarField => crate::diffgeom::call(e, args),
        _ if crate::diffgeom::is_operator(e) => crate::diffgeom::call(e, args),
        _ => not_ported(format!("{}.__call__", e.class_name())),
    }
}

/// `e.rcall(*args)`: applies on the argument recursively through the
/// expression tree.
pub fn rcall(e: &Expr, args: &[Option<Expr>]) -> Expr {
    if is_callable(e) {
        return call(e, args);
    }
    if e.args().is_empty() {
        return e.clone();
    }
    e.func(e.args().iter().map(|sub| rcall(sub, args)).collect())
}
