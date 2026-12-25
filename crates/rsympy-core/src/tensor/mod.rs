//! `sympy.tensor`.
//!
//! | module | SymPy |
//! |---|---|
//! | [`indexed`] | `tensor.indexed`: `Idx`, `IndexedBase`, `Indexed` |
//! | [`index_methods`] | `tensor.index_methods`: `get_indices`, `get_contraction_structure` |
//! | [`array`] | `tensor.array`: N-dimensional arrays |
//! | [`functions`] | `tensor.functions`: `TensorProduct`, `shape` |
//! | [`tensor`], [`wild`] | `tensor.tensor`: abstract tensors; [`components`] is their `replace_with_arrays` |
//! | [`toperators`] | `tensor.toperators`: `PartialDerivative` |

pub mod array;
pub mod components;
pub(crate) mod data;
pub mod functions;
pub mod index_methods;
pub mod indexed;
pub mod printing;
pub(crate) mod routes;
#[allow(clippy::module_inception)]
pub mod tensor;
pub mod toperators;
pub mod wild;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::has_attribute;
use crate::parsing::pyobj::Obj;

pub use array::is_array;
pub use index_methods::{Key, Structure, Terms, get_contraction_structure, get_indices};

/// `(i.lower, i.upper)` of an Idx, `None` where it has none.
pub fn idx_bounds(i: &Expr) -> (Option<Expr>, Option<Expr>) {
    if !i.is_cls(C::Idx) {
        return (None, None);
    }
    (indexed::lower(i).cloned(), indexed::upper(i).cloned())
}

/// Whether two lists without repetitions have the same items.
pub fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// `isinstance(e, (MatrixBase, NDimArray))`.
pub(crate) fn is_array_or_matrix(e: &Expr) -> bool {
    is_array(e) || e.as_mat().is_some()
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
        _ if is_array(e) => {
            let item = array::NDimArray::of_expr(e)
                .expect("an array")
                .getitem(&Obj::tuple(
                    indices.iter().cloned().map(Obj::Expr).collect(),
                ));
            crate::parsing::eval::sympify_expr(&item)
        }
        (_, [i, j]) if crate::matrices::expressions::is_matrix(e) => {
            crate::matrices::expressions::getitem(e, i, j)
        }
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
    if is_array(e) {
        return e.arg(1).clone();
    }
    if crate::matrices::expressions::is_matrix(e) {
        let (r, c) = crate::matrices::expressions::shape(e);
        return crate::containers::tuple(vec![r, c]);
    }
    not_ported(format!("the shape of a {}", e.class_name()))
}
