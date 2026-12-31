//! `.data`: the components of index types, tensor heads and tensor
//! expressions (`_TensorDataLazyEvaluator`), which SymPy keeps in one
//! dictionary for all of them.

use std::cell::RefCell;

use super::array::arrayop::{permutedims, tensorcontraction, tensorproduct};
use super::array::{Class, NDimArray};
use super::components::{contract_dum, inverse_matrix};
use super::tensor as t;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, binop};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

/// The components of a metric with two indices, by whether these are up.
type Metric = [[Obj; 2]; 2];

#[derive(Default)]
struct Store {
    /// `_substitutions_dict`, of index types and tensor heads.
    arrays: PyDict<Expr, NDimArray>,
    /// `_substitutions_dict_tensmul`.
    metrics: PyDict<Expr, Metric>,
}

thread_local! {
    static STORE: RefCell<Store> = RefCell::default();
}

/// Forgets all components.
pub(crate) fn reset() {
    let old = STORE.with(|s| std::mem::take(&mut *s.borrow_mut()));
    drop(old);
}

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn no_attribute(name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'NoneType' object has no attribute '{name}'"),
    )
}

/// `_TensorDataLazyEvaluator.parse_data(data)`.
pub(super) fn parse_data(data: &Obj) -> NDimArray {
    if let Obj::Array(a) = data
        && a.borrow().class() == Class::MUTABLE_DENSE
    {
        return a.borrow().clone();
    }
    if !matches!(data, Obj::Array(_) | Obj::Matrix(_)) {
        let items = dispatch::iterate(data);
        if items.len() == 2 && items[0].callable() {
            not_ported("parse_data of a function");
        }
    }
    NDimArray::new(Class::MUTABLE_DENSE, Some(data), None)
}

/// `_TensorDataLazyEvaluator.__getitem__`, of what `_get` gives.
fn unpacked(o: Obj) -> Obj {
    match NDimArray::of(&o) {
        Some(a) if a.rank() == 0 => a.getitem(&Obj::tuple(vec![])),
        Some(a) if a.rank() == 1 && a.len() == 1 => a.at(&[0]),
        _ => o,
    }
}

fn stored(key: &Expr) -> Option<NDimArray> {
    STORE.with(|s| s.borrow().arrays.get(key).cloned())
}

fn put(key: &Expr, data: NDimArray) {
    STORE.with(|s| s.borrow_mut().arrays.insert(key.clone(), data));
}

/// `key.data`; None is Python's.
fn get(key: &Expr) -> Option<Obj> {
    raw(key).map(unpacked)
}

/// The components of a metric's tensor.
fn of_metric(head: &Expr, indices: &[Expr]) -> Option<Obj> {
    let [a, b] = indices else { return None };
    let (a, b) = (usize::from(t::is_up(a)), usize::from(t::is_up(b)));
    STORE.with(|s| Some(s.borrow().metrics.get(head)?[a][b].clone()))
}

/// `_TensorDataLazyEvaluator._get(key)`.
fn raw(key: &Expr) -> Option<Obj> {
    if let Some(a) = stored(key) {
        return Some(a.into_obj());
    }
    match key.cls() {
        C::Tensor => {
            if let Some(m) = of_metric(key.arg(0), &t::get_indices(key)) {
                return Some(m);
            }
            let Some(data) = of_tensor(key) else {
                // (the array of None is empty)
                if t::dum(key).is_empty() {
                    value_error("Index not valid with an empty array");
                }
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            Some(contract_dum(&[data], &t::dum(key)))
        }
        C::TensMul => {
            if let [only] = key.args()
                && t::is_tens_expr(only)
                && let [head] = t::components(only).as_slice()
                && let Some(m) = of_metric(head, &t::get_indices(only))
            {
                return Some(m);
            }
            let (tensors, factors): (Vec<&Expr>, Vec<&Expr>) =
                key.args().iter().partition(|a| t::is_tens_expr(a));
            let data = tensors.iter().map(|a| match a.cls() {
                C::Tensor => of_tensor(a),
                _ => attribute(a),
            });
            let data = all_or_none(data.collect())?;
            let coeff = (factors.into_iter()).fold(Obj::Int(1.into()), |a, b| {
                binop(Kind::Mult, &a, &Obj::Expr(b.clone()))
            });
            let data = contract_dum(&data, &t::dum(key));
            Some(binop(Kind::Mult, &coeff, &data))
        }
        C::TensAdd => {
            let args = key.args().iter();
            let data = args.clone().map(|a| {
                if t::is_tens_expr(a) {
                    attribute(a)
                } else {
                    Some(Obj::Expr(a.clone()))
                }
            });
            let data = all_or_none(data.collect())?;
            let place = |a: &Expr, i: &Expr| {
                let free = t::free(a).into_iter().rposition(|(x, _)| x == *i);
                free.unwrap_or_else(|| raise(ErrorKind::KeyError, i.to_string()))
            };
            let free_args = t::free_args(key);
            let sum = args.zip(data).map(|(a, d)| {
                if !t::is_tens_expr(a) || t::free(a).len() < 2 {
                    return d;
                }
                let axes: Vec<usize> = free_args.iter().map(|i| place(a, i)).collect();
                permutedims(&d, &axes)
            });
            sum.reduce(|a, b| binop(Kind::Add, &a, &b))
        }
        _ => None,
    }
}

fn all_or_none(data: Vec<Option<Obj>>) -> Option<Vec<Obj>> {
    if data.iter().all(Option::is_none) {
        return None;
    }
    if data.iter().any(Option::is_none) {
        value_error(
            "Mixing tensors with associated components data with tensors without components data",
        );
    }
    Some(data.into_iter().flatten().collect())
}

/// `_TensorDataLazyEvaluator.data_from_tensor(tensor)`.
fn of_tensor(tensor: &Expr) -> Option<Obj> {
    let data = get(tensor.arg(0))?;
    Some(with_signature(data, &t::get_indices(tensor), false))
}

/// `_correct_signature_from_indices(data, indices, free, dum, inverse)`.
fn with_signature(mut data: Obj, indices: &[Expr], inverse: bool) -> Obj {
    for (i, index) in indices.iter().enumerate() {
        if t::is_up(index) {
            continue;
        }
        let Some(metric) = get(t::index_type(index)) else {
            no_attribute(if inverse { "tomatrix" } else { "rank" });
        };
        let Some(metric) = NDimArray::of(&metric) else {
            not_ported("a metric of one component");
        };
        let metric = if inverse {
            inverse_matrix(&metric)
        } else {
            metric
        };
        // _flip_index_by_metric(data, metric, pos)
        let Some(rank) = NDimArray::of(&data).map(|a| a.rank() as i64) else {
            not_ported("a tensor of one component");
        };
        let (mdim, pos) = (metric.rank() as i64, i as i64);
        let metric = metric.into_obj();
        data = if i == 0 {
            tensorcontraction(&tensorproduct(&[metric, data]), &[vec![1, mdim]])
        } else {
            tensorcontraction(&tensorproduct(&[data, metric]), &[vec![pos, rank]])
        };
    }
    data
}

/// `_check_permutations_on_data(tens, data)`.
fn check_permutations(tens: &Expr, data: &Obj) {
    let (rank, head) = match tens.cls() {
        C::TensorHead => (t::head_index_types(tens).len(), tens.clone()),
        C::Tensor => (t::rank(tens), tens.arg(0).clone()),
        C::TensorIndexType => {
            let metric = t::metric(tens);
            if metric.is_py_none() {
                no_attribute("rank");
            }
            (t::head_index_types(&metric).len(), metric)
        }
        _ => not_ported("setting the components of this tensor expression"),
    };
    for g in t::symmetry_bsgs(t::head_symmetry(&head)).1 {
        let sign = if g[rank] == rank {
            Kind::Sub
        } else {
            Kind::Add
        };
        // (one less than the order of g)
        let mut power: Vec<usize> = g.to_vec();
        let (mut swapped, mut last) = (data.clone(), data.clone());
        while power.iter().enumerate().any(|(i, p)| i != *p) {
            power = power.iter().map(|&i| g[i]).collect();
            swapped = permutedims(&swapped, &g[..rank]);
            let difference = binop(sign, &last, &swapped);
            let a = NDimArray::of(&difference).expect("an array");
            if a.flat().iter().any(Obj::truthy) {
                value_error("Component data symmetry structure error");
            }
            last = swapped.clone();
        }
    }
}

/// `_TensorDataLazyEvaluator.__setitem__(key, value)`.
fn set_item(key: &Expr, value: &Obj) {
    let mut data = parse_data(value);
    check_permutations(key, &data.clone().into_obj());
    let mut head = key.clone();
    if key.is_cls(C::Tensor) {
        // _assign_data_to_tensor_expr
        let up = with_signature(data.into_obj(), &t::get_indices(key), true);
        data = NDimArray::of(&up).unwrap_or_else(|| not_ported("a tensor of one component"));
        head = key.arg(0).clone();
    }
    if head.is_cls(C::TensorHead) {
        for (dim, typ) in data.dims().iter().zip(t::head_index_types(&head)) {
            if stored(&typ).is_none() {
                value_error(format!(
                    "index type {typ} has no components data associated (needed to raise/lower index)"
                ));
            }
            if t::dim(&typ).is_number() && *t::dim(&typ) != Expr::integer(*dim) {
                value_error("wrong dimension of ndarray");
            }
        }
    }
    put(&head, data);
}

/// `TensorIndexType.data = data`.
fn set_type(typ: &Expr, value: &Obj) {
    let mut data = parse_data(value);
    if data.rank() > 2 {
        value_error("data have to be of rank 1 (diagonal metric) or 2.");
    }
    let dim = t::dim(typ);
    let check = |n: i64| {
        if dim.is_number() && *dim != Expr::integer(n) {
            value_error("Dimension mismatch");
        }
    };
    if data.rank() == 1 {
        let n = data.dims()[0];
        check(n);
        let side = || Obj::Int(n.into());
        let mut diagonal = NDimArray::zeros(Class::MUTABLE_DENSE, vec![side(), side()]);
        for i in 0..n {
            let at = Obj::tuple(vec![Obj::Int(i.into()), Obj::Int(i.into())]);
            diagonal.setitem(&at, &data.at(&[i]));
        }
        data = diagonal;
    }
    let [n, m] = data.dims()[..] else {
        value_error("not enough values to unpack (expected 2, got 0)");
    };
    if n != m {
        value_error("Non-square matrix tensor.");
    }
    check(n);
    set_item(typ, &data.clone().into_obj());
    // add_metric_data(metric, data)
    let matrix =
        |a: &NDimArray| dispatch::method(&a.clone().into_obj(), "tomatrix", vec![], vec![]);
    let up = matrix(&data);
    let inverse = matrix(&inverse_matrix(&data));
    let down = dispatch::attribute(&inverse, "T");
    let mixed = binop(Kind::Mult, &up, &down);
    let other = binop(Kind::Mult, &down, &up);
    let down = parse_data(&down).into_obj();
    let metric = [[down, other], [mixed, data.into_obj()]];
    STORE.with(|s| s.borrow_mut().metrics.insert(t::metric(typ), metric));
    // the Kronecker delta: delta(i1, -i2).data = eye(dim1)
    let index = |name: &str| t::tensor_index(name, typ, true);
    let delta = t::call_head(&t::delta(typ), &[index("i1"), t::neg_index(&index("i2"))]);
    let one = |i: i64| {
        (0..n)
            .map(move |j| Obj::Int(i64::from(i == j).into()))
            .collect()
    };
    let eye = Obj::list((0..n).map(|i| Obj::list(one(i))).collect());
    set_item(&delta, &eye);
}

/// `e.data`; None is Python's.
fn attribute(e: &Expr) -> Option<Obj> {
    match e.cls() {
        C::TensorIndexType | C::TensorHead | C::Tensor => get(e),
        C::TensMul | C::TensAdd => get(&t::expand(e)),
        _ => not_ported(format!("the components of a {}", e.class_name())),
    }
}

/// Whether objects of the class of `e` have the attribute `data`.
fn has_data(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::TensorIndexType | C::TensorHead | C::Tensor | C::TensMul | C::TensAdd
    )
}

/// `e.data`, if it has that.
pub(super) fn data(e: &Expr) -> Option<Obj> {
    has_data(e).then(|| {
        ctx::warn_deprecated();
        attribute(e).unwrap_or(Obj::None)
    })
}

/// `o.data = value`: whether `o` has that.
pub(crate) fn set(o: &Obj, value: &Obj) -> bool {
    let Obj::Expr(e) = o else { return false };
    if !has_data(e) {
        return false;
    }
    ctx::warn_deprecated();
    match e.cls() {
        C::TensorIndexType => set_type(e, value),
        C::TensMul => value_error("Not possible to set component data to a tensor expression"),
        _ => set_item(e, value),
    }
    true
}

/// `del o.data`: whether `o` has that.
pub(crate) fn delete(o: &Obj) -> bool {
    let Obj::Expr(e) = o else { return false };
    if !has_data(e) {
        return false;
    }
    ctx::warn_deprecated();
    match e.cls() {
        C::TensMul => value_error("Not possible to delete component data to a tensor expression"),
        // (Tensor has no attribute `metric`)
        C::Tensor => raise(
            ErrorKind::AttributeError,
            "'Tensor' object has no attribute 'metric'",
        ),
        _ => {}
    }
    let mut keys = vec![e.clone()];
    if e.is_cls(C::TensorIndexType) {
        keys.push(t::metric(e));
    }
    STORE.with(|s| {
        for k in &keys {
            s.borrow_mut().arrays.remove(k);
        }
    });
    true
}

/// `e._components_data_full_destroy()`.
fn destroy(e: &Expr) {
    let name = |e: &Expr| e.is_cls(C::TensorHead) && t::head_name(e) == "KD";
    if name(e) {
        return;
    }
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.arrays.remove(e);
        if e.is_cls(C::TensorIndexType) {
            s.metrics.remove(&t::metric(e));
            s.arrays.remove(&t::delta(e));
        }
    });
}

pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    match name {
        "_components_data_full_destroy"
            if matches!(e.cls(), C::TensorIndexType | C::TensorHead) =>
        {
            args.bind::<0>([], 0);
            destroy(e);
            Ok(Obj::None)
        }
        "get_matrix" if matches!(e.cls(), C::Tensor | C::TensMul | C::TensAdd) => {
            args.bind::<0>([], 0);
            ctx::warn_deprecated();
            let rank = t::rank(e);
            if !(1..=2).contains(&rank) {
                raise(
                    ErrorKind::NotImplementedError,
                    "missing multidimensional reduction to matrix.",
                );
            }
            let data = attribute(e).unwrap_or_else(|| no_attribute("shape"));
            let list = dispatch::method(&data, "tolist", vec![], vec![]);
            let matrix = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
            Ok(dispatch::call(&matrix, vec![list], vec![]))
        }
        _ => Err(args),
    }
}

/// `list(o)`.
pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    let Obj::Expr(e) = o else { return None };
    if !matches!(e.cls(), C::TensorHead | C::Tensor | C::TensMul | C::TensAdd) {
        return None;
    }
    ctx::warn_deprecated();
    let data = attribute(e);
    if e.is_cls(C::TensAdd) {
        let Some(data) = data.filter(Obj::truthy) else {
            value_error("No iteration on abstract tensors");
        };
        return Some(dispatch::iterate(&dispatch::method(
            &data,
            "flatten",
            vec![],
            vec![],
        )));
    }
    match data {
        Some(d) => Some(dispatch::iterate(&d)),
        None if e.is_cls(C::TensMul) => value_error("No iteration on abstract tensors"),
        None => no_attribute("__iter__"),
    }
}

/// `o[index]`.
pub(super) fn subscript(o: &Obj, index: &Obj) -> Option<Obj> {
    let Obj::Expr(e) = o else { return None };
    if !matches!(e.cls(), C::Tensor | C::TensMul | C::TensAdd) {
        return None;
    }
    ctx::warn_deprecated();
    let Some(data) = attribute(e) else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        );
    };
    Some(dispatch::subscript(&data, index))
}

/// `a ** b`.
pub(super) fn pow(a: &Expr, b: &Obj) -> Option<Obj> {
    let head = a.is_cls(C::TensorHead);
    if !head && !matches!(a.cls(), C::Tensor | C::TensMul | C::TensAdd) {
        return None;
    }
    ctx::warn_deprecated();
    let Some(mut array) = attribute(a) else {
        value_error(if head {
            "No power on abstract tensors."
        } else {
            "No power without ndarray data."
        });
    };
    let types: Vec<Expr> = if head {
        t::head_index_types(a)
    } else if a.is_cls(C::TensAdd) {
        raise(
            ErrorKind::AttributeError,
            "'TensAdd' object has no attribute 'free'",
        );
    } else {
        t::free(a)
            .iter()
            .map(|(i, _)| t::index_type(i).clone())
            .collect()
    };
    if types.is_empty() {
        let half = binop(Kind::Mult, b, &Obj::Expr(s::half()));
        return Some(binop(Kind::Pow, &array, &half));
    }
    let Some(rank) = NDimArray::of(&array).map(|a| a.rank() as i64) else {
        not_ported("the power of a tensor of one component");
    };
    for typ in &types {
        let metric = get(typ).unwrap_or_else(|| not_ported("a metric without components"));
        let product = tensorproduct(&[array.clone(), metric, array]);
        array = tensorcontraction(&product, &[vec![0, rank], vec![rank + 1, rank + 2]]);
    }
    let half = binop(Kind::Mult, b, &Obj::Expr(s::half()));
    Some(binop(Kind::Pow, &array, &half))
}
