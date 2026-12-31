//! Pieces of `sympy.core` with the arguments that the solvers give them.

use rsympy_core::compare::{SortKey, default_sort_key, key_lt, py_sort_by};
pub(crate) use rsympy_core::expand::mexpand_with as mexpand;
pub(crate) use rsympy_core::nfloat::nfloat;
use rsympy_core::numbers::s;
use rsympy_core::py::PyDict;
use rsympy_core::simplify::constant::{self, Constancy, ConstantFlags};
use rsympy_core::{Expr, Fact};

/// `check_assumptions(expr, **symb.assumptions0)`.
pub(crate) fn check_assumptions_of(expr: &Expr, symb: &Expr) -> Option<bool> {
    // (Basic.assumptions0 is {}, only a Symbol's says more)
    match symb.symbol_data() {
        Some(d) => check_assumptions(expr, &d.assumptions0.items(false)),
        None => Some(true),
    }
}

/// `check_assumptions(expr, **assume)`.
pub(crate) fn check_assumptions(expr: &Expr, assume: &[(Fact, Option<bool>)]) -> Option<bool> {
    let mut known = Some(true);
    for (k, v) in assume {
        if v.is_none() {
            continue;
        }
        let e = expr.is(*k);
        if e.is_none() {
            known = None;
        } else if *v != e {
            return Some(false);
        }
    }
    known
}

/// `default_sort_key(items)` for a tuple of expressions.
pub(crate) fn sort_key_tuple(items: &[&Expr]) -> SortKey {
    let keys = items.iter().map(|e| default_sort_key(e, None)).collect();
    container_key("tuple", keys)
}

/// `default_sort_key(d)` for a dict of expressions.
pub(crate) fn sort_key_dict(d: &PyDict<Expr, Expr>) -> SortKey {
    let mut keys: Vec<SortKey> = d.iter().map(|(k, v)| sort_key_tuple(&[k, v])).collect();
    py_sort_by(&mut keys, key_lt);
    container_key("dict", keys)
}

fn container_key(class: &str, keys: Vec<SortKey>) -> SortKey {
    let cls = SortKey::tuple(vec![
        SortKey::Int(10),
        SortKey::Int(0),
        SortKey::Str(class.to_string()),
    ]);
    let args = SortKey::tuple(vec![SortKey::Int(keys.len() as i64), SortKey::tuple(keys)]);
    let one = s::one();
    SortKey::tuple(vec![
        cls,
        args,
        default_sort_key(&one, None),
        SortKey::Num(one),
    ])
}

/// `e.is_constant(*wrt, simplify=simplify)`.
pub fn is_constant(e: &Expr, wrt: &[Expr], simplify: bool) -> Option<bool> {
    no_boolean(e, "is_constant");
    if e.is_cls(rsympy_core::ClassId::Tuple) {
        no_method(e, "is_constant");
    }
    let flags = ConstantFlags {
        simplify,
        failing_number: false,
    };
    match constant::is_constant_with(e, wrt, flags) {
        Constancy::Known(b) => b,
        Constancy::Number(_) => unreachable!("failing_number is False"),
    }
}

/// A method of Expr that a Boolean does not have.
pub(crate) fn no_boolean(e: &Expr, method: &str) {
    if e.is_Boolean() && !e.is_Symbol() {
        no_method(e, method);
    }
}

fn no_method(e: &Expr, method: &str) -> ! {
    let class = e.class_name();
    rsympy_core::error::raise(
        rsympy_core::ErrorKind::AttributeError,
        format!("'{class}' object has no attribute '{method}'"),
    )
}

/// `this.equals(other)`.
pub fn equals(this: &Expr, other: &Expr) -> Option<bool> {
    rsympy_core::relational::equals(this, other)
}
