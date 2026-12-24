//! Python on expressions, for the ports of ellipse, polygon, parabola and
//! curve.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

/// `bool(a < b)`: `TypeError` if that cannot be told.
pub(crate) fn lt(a: &Expr, b: &Expr) -> bool {
    ops::lt(a, b).truthy()
}

/// `bool(a <= b)`.
pub(crate) fn le(a: &Expr, b: &Expr) -> bool {
    ops::le(a, b).truthy()
}

/// `bool(a > b)`.
pub(crate) fn gt(a: &Expr, b: &Expr) -> bool {
    ops::gt(a, b).truthy()
}

/// Python's `min(items)`: the first of the smallest.
pub(crate) fn py_min(items: Vec<Expr>) -> Expr {
    pick(items, lt)
}

/// Python's `max(items)`.
pub(crate) fn py_max(items: Vec<Expr>) -> Expr {
    pick(items, gt)
}

fn pick(items: Vec<Expr>, better: fn(&Expr, &Expr) -> bool) -> Expr {
    let mut items = items.into_iter();
    let first = items
        .next()
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "iterable argument is empty"));
    items.fold(first, |best, x| if better(&x, &best) { x } else { best })
}

/// `_symbol(s, matching_symbol, real=True)`: `s` is a Symbol or, for a Python
/// string, a `Str`.
pub(crate) fn symbol(name: &Expr, matching: Option<&Expr>) -> Expr {
    if name.is_cls(C::Str) {
        let name = name.name().expect("Str.name");
        return match matching {
            Some(m) if m.name() == Some(name) => m.clone(),
            _ => crate::symbol::symbol_with(name, &[(Fact::Real, true)]),
        };
    }
    if name.is_a(Tag::Symbol) {
        return name.clone();
    }
    raise(
        ErrorKind::ValueError,
        "symbol must be string for symbol name or Symbol",
    )
}

/// The parameter `t` of `arbitrary_point` and the like: `ValueError` if one
/// of the free symbols has its name.
pub(crate) fn unused(t: Expr, free: &[Expr]) -> Expr {
    if free.iter().any(|f| f.name() == t.name()) {
        raise(
            ErrorKind::ValueError,
            format!("Symbol {t} already appears in object and cannot be used as a parameter."),
        );
    }
    t
}

/// `Str(name)`, how a Python string is passed where a Symbol may be.
pub(crate) fn name(name: &str) -> Expr {
    Expr::make(C::Str, crate::expr::Data::Str(name.into()), vec![])
}

/// `sqrt(x)`.
pub(crate) fn sqrt(x: &Expr) -> Expr {
    ops::pow(x, &s::half())
}

/// `list[0]`.
pub(crate) fn first(v: Vec<Expr>) -> Expr {
    v.into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `(a, b)`: coordinates, where SymPy passes a tuple.
pub(crate) fn coords(a: &Expr, b: &Expr) -> Expr {
    crate::containers::tuple(vec![a.clone(), b.clone()])
}

/// `not has_variety(seq)`: whether all are equal.
pub(crate) fn all_equal(seq: &[Expr]) -> bool {
    seq.iter().skip(1).all(|x| *x == seq[0])
}

/// A `Dummy` made when SymPy's module was imported, so before any other:
/// `n` numbers them in the order of the imports.
pub(crate) fn module_dummy(name: &str, n: u64) -> Expr {
    crate::symbol::dummy_with_index(name, 900_000 + n, &[(Fact::Real, true)])
}
