//! `replace_with_arrays`: the components of tensor expressions, from arrays
//! for the tensors in them (`_extract_data` and what it uses).

use rsympy_num::InOrder;
use std::rc::Rc;

use super::array::arrayop::{derive_by_array, permutedims, tensorcontraction, tensorproduct};
use super::array::{Class, NDimArray};
use super::tensor::*;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{binop, sympify_expr, type_name};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

/// A `replacement_dict`: arrays for tensors, and metrics for index types.
type Arrays = PyDict<Expr, NDimArray>;

/// The free indices of an expression, and its components in their order: an
/// array, or a number if there are none.
type Data = (Vec<Expr>, Obj);

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

/// `Array(o)`.
fn array(o: &Obj) -> NDimArray {
    NDimArray::new(Class::DENSE, Some(o), None)
}

/// `repr` of a list.
fn list_text(v: &[Expr]) -> String {
    let v: Vec<String> = v.iter().map(Expr::to_string).collect();
    format!("[{}]", v.join(", "))
}

/// `repr` of a `replacement_dict`.
fn dict_text(d: &Arrays) -> String {
    let item =
        |(k, v): (&Expr, &NDimArray)| format!("{}: {}", super::printing::py_str(k), v.to_expr());
    let v: Vec<String> = d.iter().map(item).collect();
    format!("{{{}}}", v.join(", "))
}

/// `replacement_dict[index_type]`.
fn metric_of<'a>(d: &'a Arrays, typ: &Expr) -> &'a NDimArray {
    d.get(typ)
        .unwrap_or_else(|| raise(ErrorKind::KeyError, super::printing::py_str(typ)))
}

/// `_TensorDataLazyEvaluator.inverse_matrix(ndarray)`.
pub(super) fn inverse_matrix(a: &NDimArray) -> NDimArray {
    let dims = a.dims();
    let [rows, cols] = dims.as_slice() else {
        value_error("Dimensions must be of size of 2");
    };
    let flat = a.flat().iter().map(sympify_expr).collect();
    let m = Mat::new(MatClass::Dense, *rows as usize, *cols as usize, flat).inv(None, false);
    NDimArray::from_list(
        Class::MUTABLE_DENSE,
        m.flat().into_iter().map(Obj::Expr).collect(),
        a.shape().to_vec(),
    )
}

/// `_TensorDataLazyEvaluator.data_contract_dum(ndarray_list, dum, ext_rank)`.
pub(super) fn contract_dum(arrays: &[Obj], dum: &[(usize, usize)]) -> Obj {
    let arrays: Vec<Obj> = arrays
        .iter()
        .map(|a| NDimArray::new(Class::MUTABLE_DENSE, Some(a), None).into_obj())
        .collect();
    let axes: Vec<Vec<i64>> = dum.iter().map(|d| vec![d.0 as i64, d.1 as i64]).collect();
    tensorcontraction(&tensorproduct(&arrays), &axes)
}

/// `TensExpr._contract_and_permute_with_metric(metric, array, pos, dim)`.
fn with_metric(metric: &NDimArray, array: &Obj, pos: usize, dim: usize) -> Obj {
    let product = tensorproduct(&[metric.clone().into_obj(), array.clone()]);
    let array = tensorcontraction(&product, &[vec![1, 2 + pos as i64]]);
    let mut perm: Vec<usize> = (0..dim).collect();
    if pos >= dim {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    perm.swap(0, pos);
    permutedims(&array, &perm)
}

/// `TensExpr._get_indices_permutation(indices1, indices2)`.
fn permutation_of(indices1: &[Expr], indices2: &[Expr]) -> Vec<usize> {
    let place = |i: &Expr| {
        let p = indices1.iter().position(|x| x == i);
        p.unwrap_or_else(|| value_error(format!("{i} is not in list")))
    };
    indices2.iter().map(place).collect()
}

/// `TensExpr._match_indices_with_other_tensor(array, free_ind1, free_ind2,
/// replacement_dict)`.
fn match_indices(mut array: Obj, free1: &[Expr], mut free2: Vec<Expr>, d: &Arrays) -> Data {
    // Check if variance of indices needs to be fixed:
    let mut up = vec![];
    let mut down = vec![];
    let mut remaining: Vec<Option<Expr>> = free2.iter().cloned().map(Some).collect();
    let incompatible = |free2: &[Expr]| -> ! {
        value_error(format!(
            "incompatible indices: {} and {}",
            list_text(free1),
            list_text(free2)
        ))
    };
    for (pos1, index1) in free1.iter().enumerate() {
        let find = |i: &Expr| remaining.iter().position(|x| x.as_ref() == Some(i));
        if let Some(pos2) = find(index1) {
            remaining[pos2] = None;
            continue;
        }
        let (pos, flip) = match find(&neg_index(index1)) {
            Some(pos2) => (pos2, true),
            None => match remaining.get(pos1) {
                None => raise(ErrorKind::IndexError, "list index out of range"),
                Some(None) => incompatible(&free2),
                Some(Some(index2)) => (pos1, is_up(index1) != is_up(index2)),
            },
        };
        remaining[pos] = None;
        free2[pos] = index1.clone();
        if flip {
            if is_up(index1) { &mut up } else { &mut down }.push(pos);
        }
    }
    let mut common: Vec<&Expr> = vec![];
    for i in free1 {
        if free2.contains(i) && !common.contains(&i) {
            common.push(i);
        }
    }
    if common.len() < free1.len() {
        incompatible(&free2);
    }
    let metric = |pos: usize| {
        let Some(index) = free1.get(pos) else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        d.get(index_type(index))
            .unwrap_or_else(|| value_error("No metric provided to lower index"))
    };
    // Raise indices:
    for pos in up {
        array = with_metric(&inverse_matrix(metric(pos)), &array, pos, free1.len());
    }
    // Lower indices:
    for pos in down {
        array = with_metric(metric(pos), &array, pos, free1.len());
    }
    if !free1.is_empty() {
        array = permutedims(&array, &permutation_of(&free2, free1));
    }
    if let Some(a) = NDimArray::of(&array)
        && a.rank() == 0
    {
        array = a.getitem(&Obj::tuple(vec![]));
    }
    (free2, array)
}

/// `t._extract_data(replacement_dict)`.
fn extract(t: &Expr, d: &Arrays) -> Data {
    match t.cls() {
        C::Tensor | C::WildTensor => extract_tensor(t, d),
        C::TensMul => extract_mul(t, d),
        C::TensAdd => extract_add(t, d),
        C::TensorElement => extract_element(t, d),
        C::PartialDerivative => extract_derivative(t, d),
        _ => no_attribute(t, "_extract_data"),
    }
}

fn extract_tensor(t: &Expr, d: &Arrays) -> Data {
    let found = d.iter().find(|(k, _)| is_tensor(k) && k.arg(0) == t.arg(0));
    let Some((other, array)) = found else {
        value_error(format!("{t} not found in {}", dict_text(d)));
    };
    let mut other = other.clone();
    let mut array = array.clone().into_obj();
    let mut dum1 = dum(t);
    let dum2 = dum(&other);
    // allow `dum2` if the contained values are also in `dum1`
    if dum2.iter().any(|pair| !dum1.contains(pair)) {
        raise(
            ErrorKind::NotImplementedError,
            format!("{other} with contractions is not implemented"),
        );
    }
    dum1.retain(|pair| !dum2.contains(pair));
    if !dum1.is_empty() {
        let indices1 = get_indices(t);
        let indices2 = get_indices(&other);
        let mut repl: Repl = PyDict::new();
        for &(p1, p2) in &dum1 {
            repl.insert(indices2[p2].clone(), neg_index(&indices2[p1]));
            for pos in [p1, p2] {
                if is_up(&indices1[pos]) == is_up(&indices2[pos]) {
                    continue;
                }
                let metric = metric_of(d, index_type(&indices1[pos]));
                array = if is_up(&indices1[pos]) {
                    with_metric(&inverse_matrix(metric), &array, pos, indices2.len())
                } else {
                    with_metric(metric, &array, pos, indices2.len())
                };
            }
        }
        other = other
            .xreplace(&repl)
            .doit(&crate::functions::Hints::default());
        array = contract_dum(&[array], &dum1);
    }
    match_indices(array, &get_free_indices(t), get_free_indices(&other), d)
}

fn extract_mul(t: &Expr, d: &Arrays) -> Data {
    let mut coeff = Obj::Expr(s::one());
    let mut indices = vec![];
    let mut arrays = vec![];
    for a in t.args() {
        if is_tens_expr(a) {
            let (i, x) = extract(a, d);
            indices.push(i);
            arrays.push(x);
        } else {
            coeff = binop(Kind::Mult, &coeff, &Obj::Expr(a.clone()));
        }
    }
    if arrays.is_empty() {
        value_error("not enough values to unpack (expected 2, got 0)");
    }
    let (_, mut free, dummy_data) = indices_to_free_dum(&indices);
    free.in_order_by_key(|x| x.1);
    let data = contract_dum(&arrays, &dummy_data_to_dum(&dummy_data));
    (
        free.into_iter().map(|x| x.0).collect(),
        binop(Kind::Mult, &coeff, &data),
    )
}

fn extract_add(t: &Expr, d: &Arrays) -> Data {
    let mut parts = t.args().iter().map(|a| {
        let (i, x) = if is_tens_expr(a) {
            extract(a, d)
        } else {
            (vec![], Obj::Expr(a.clone()))
        };
        (i, array(&x))
    });
    let Some((first, start)) = parts.next() else {
        value_error("not enough values to unpack (expected 2, got 0)");
    };
    let parts: Vec<(Vec<Expr>, NDimArray)> = parts.collect();
    let Some((_, last)) = parts.last() else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'array' where it is not associated with a value",
        );
    };
    // sum(arrays, Array.zeros(*array.shape))
    let zeros = NDimArray::zeros(Class::DENSE, last.shape().to_vec());
    let permuted: Vec<Obj> = parts
        .iter()
        .map(|(i, a)| permutedims(&a.clone().into_obj(), &permutation_of(i, &first)))
        .collect();
    let sum = std::iter::once(start.into_obj())
        .chain(permuted)
        .fold(zeros.into_obj(), |sum, a| binop(Kind::Add, &sum, &a));
    (first, sum)
}

fn whole() -> Obj {
    Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)))
}

fn extract_element(t: &Expr, d: &Arrays) -> Data {
    let (mut indices, data) = extract(t.arg(0), d);
    let map: Repl = crate::containers::dict_items(t.arg(1))
        .into_iter()
        .collect();
    let at = |i: &Expr| map.get(i).map_or_else(whole, |v| Obj::Expr(v.clone()));
    let at = Obj::tuple(indices.iter().map(at).collect());
    let Some(a) = NDimArray::of(&data) else {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '__getitem__'",
                type_name(&data)
            ),
        );
    };
    indices.retain(|i| !map.contains_key(i));
    (indices, a.getitem(&at))
}

fn extract_derivative(t: &Expr, d: &Arrays) -> Data {
    let rank = |o: &Obj| match NDimArray::of(o) {
        Some(a) => a.rank(),
        None => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", type_name(o)),
        ),
    };
    let (mut indices, mut array) = extract(t.arg(0), d);
    for variable in &t.args()[1..] {
        let (var_indices, var_array) = extract(variable, d);
        let var_indices: Vec<Expr> = var_indices.iter().map(neg_index).collect();
        let Some(var_array) = NDimArray::of(&var_array) else {
            raise(
                ErrorKind::TypeError,
                format!("'{}' object is not iterable", type_name(&var_array)),
            );
        };
        // (each item with its coefficient)
        let items: Vec<(Expr, Expr)> = (var_array.rows().iter())
            .map(|i| match i {
                Obj::Expr(e) if !super::array::is_array(e) => e.as_coeff_Mul(false),
                o => raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'as_coeff_Mul'", type_name(o)),
                ),
            })
            .collect();
        if items.is_empty() {
            value_error("not enough values to unpack (expected 2, got 0)");
        }
        let before = rank(&array);
        let by = items.iter().map(|i| Obj::Expr(i.1.clone())).collect();
        array = derive_by_array(&array, &Obj::tuple(by));
        let increase = rank(&array) - before;
        let perm: Vec<usize> = (0..before)
            .map(|i| i + increase)
            .chain(0..increase)
            .collect();
        array = permutedims(&array, &perm);
        let array_ = NDimArray::of(&array).expect("an array");
        // as_mutable()
        let class = Class {
            mutable: true,
            ..array_.class()
        };
        let mut a = array_.to_class(class);
        // Remove coefficients of base vector: (the first axis is not that of
        // the variable, but so it is in SymPy)
        for (i, (coeff, _)) in items.iter().enumerate() {
            let mut at = vec![Obj::Int((i as i64).into())];
            at.extend(indices.iter().map(|_| whole()));
            let at = Obj::tuple(at);
            let v = binop(Kind::Div, &a.getitem(&at), &Obj::Expr(coeff.clone()));
            a.setitem(&at, &v);
        }
        array = a.into_obj();
        let Some(index) = var_indices.first() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        let minus = neg_index(index);
        match indices.iter().position(|i| *i == minus) {
            Some(pos) => {
                array = tensorcontraction(&array, &[vec![0, pos as i64 + 1]]);
                indices.remove(pos);
            }
            None => indices.push(index.clone()),
        }
    }
    (indices, array)
}

/// `t._extract_data(replacement_dict)`, for a dict as given.
pub(crate) fn extract_data(t: &Expr, replacements: &[(Expr, Obj)]) -> Data {
    let as_array = |v: &Obj| NDimArray::of(v).unwrap_or_else(|| array(v));
    let d: Arrays = (replacements.iter())
        .map(|(k, v)| (k.clone(), as_array(v)))
        .collect();
    extract(t, &d)
}

/// `t.replace_with_arrays(replacement_dict, indices)`. An index can also be
/// given by its symbol.
pub fn replace_with_arrays(t: &Expr, replacements: &[(Expr, Obj)], indices: &[Expr]) -> Obj {
    let symbol = |i: &Expr| {
        if is_up(i) {
            i.arg(0).clone()
        } else {
            crate::ops::neg(i.arg(0))
        }
    };
    let remap: PyDict<Expr, Expr> = (get_free_indices(t).into_iter())
        .map(|k| (symbol(&k), k))
        .collect();
    let indices: Vec<Expr> = indices
        .iter()
        .map(|index| {
            if !index.is_Symbol() && !index.is_Mul() {
                return index.clone();
            }
            if let Some(i) = remap.get(index) {
                return i.clone();
            }
            let minus = crate::ops::neg(index);
            match remap.get(&minus) {
                Some(i) => neg_index(i),
                None => raise(ErrorKind::KeyError, minus.to_string()),
            }
        })
        .collect();
    let d: Arrays = (replacements.iter())
        .map(|(k, v)| (k.clone(), array(v)))
        .collect();
    // Check dimensions of replaced arrays:
    for (k, a) in d.iter() {
        let expected: Vec<Expr> = if k.is_cls(C::TensorIndexType) {
            vec![dim(k).clone(); 2]
        } else {
            index_types(k).iter().map(|i| dim(i).clone()).collect()
        };
        let shape: Vec<Expr> = a.shape().iter().map(sympify_expr).collect();
        let same = |(x, y): (&Expr, &Expr)| !x.is_number() || x == y;
        if expected.len() != shape.len() || !expected.iter().zip(&shape).all(same) {
            value_error(format!(
                "shapes for tensor {} expected to be {}, replacement array shape is {}",
                super::printing::py_str(k),
                list_text(&expected),
                super::array::tuple_text(&a.dims())
            ));
        }
    }
    let (ret_indices, data) = extract(t, &d);
    match_indices(data, &indices, ret_indices, &d).1
}
