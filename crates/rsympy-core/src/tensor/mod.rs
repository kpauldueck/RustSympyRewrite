//! `sympy.tensor`.
//!
//! | module | SymPy |
//! |---|---|
//! | [`indexed`] | `tensor.indexed`: `Idx`, `IndexedBase`, `Indexed` |
//! | [`index_methods`] | `tensor.index_methods`: `get_indices`, `get_contraction_structure` |

pub mod index_methods;
pub mod indexed;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::has_attribute;

/// `isinstance(e, NDimArray)`.
pub fn is_array(_e: &Expr) -> bool {
    false
}

/// `isinstance(e, (MatrixBase, NDimArray))`.
pub(crate) fn is_array_or_matrix(e: &Expr) -> bool {
    is_array(e)
}

/// `isinstance(e, collections.abc.Iterable)`: whether the class has an
/// `__iter__`.
pub(crate) fn is_iterable(e: &Expr) -> bool {
    has_attribute(e, "__iter__")
}

/// `e[i]`, or `e[i, j, ...]` for several indices, for an object that is
/// not an `IndexedBase`.
pub(crate) fn getitem(e: &Expr, indices: &[Expr]) -> Expr {
    match (e.cls(), indices) {
        (C::Dict, [key]) => crate::containers::dict_item(e, key),
        (C::Range, [i]) if i.is_Integer() => {
            crate::sets::range::item(e, i.as_int().expect("an Integer"))
        }
        (C::Tuple, [i]) if i.is_Integer() => match i.as_int().and_then(|i| i.as_i64()) {
            Some(i) => crate::containers::tuple_item(e, i),
            None => raise(ErrorKind::IndexError, "tuple index out of range"),
        },
        (C::Tuple, _) => raise(
            ErrorKind::TypeError,
            "tuple indices must be integers or slices",
        ),
        _ => not_ported(format!("indexing a {}", e.class_name())),
    }
}

/// `e.shape`, as a Tuple.
pub(crate) fn shape_of(e: &Expr) -> Expr {
    if !has_attribute(e, "shape") {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", e.class_name()),
        );
    }
    not_ported(format!("the shape of a {}", e.class_name()))
}
