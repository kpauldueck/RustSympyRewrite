//! `sympy.tensor.array.arrayop`: products, contractions, diagonals,
//! derivatives and permutations of arrays. The parent module has the same
//! functions for expressions only.
//!
//! Where SymPy hands over to the array expressions (`ArrayTensorProduct`
//! and the like, for an `ArraySymbol` or a `MatrixSymbol`), so does
//! [`symbolic`].

use std::collections::BTreeMap;

use crate::derivative::{self, diff_wrt};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, sympify_strict};
use crate::parsing::pyobj::Obj;

use super::{Class, NDimArray, choices, expressions, int, is_iterable};

/// `isinstance(o, (_ArrayExpr, _CodegenArrayAbstract, MatrixSymbol))`: the
/// functions here make array expressions of these.
fn symbolic(o: &Obj) -> Option<&Expr> {
    match o {
        Obj::Expr(e) if expressions::is_symbolic(e) => Some(e),
        _ => None,
    }
}

/// `_arrayfy(a)`, if that is an array.
fn arrayfy(o: &Obj) -> Option<NDimArray> {
    NDimArray::of(o).or_else(|| match o {
        o if crate::parsing::matobj::matrix(o).is_some() => {
            Some(NDimArray::new(Class::DENSE, Some(o), None))
        }
        Obj::List(_) | Obj::Tuple(_) => Some(NDimArray::new(Class::DENSE, Some(o), None)),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(NDimArray::new(Class::DENSE, Some(o), None)),
        _ => None,
    })
}

/// The array the other functions go on with; SymPy asks what is none for
/// its shape.
fn needs_array(o: &Obj) -> NDimArray {
    arrayfy(o).unwrap_or_else(|| {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", eval::type_name(o)),
        )
    })
}

/// `tensorproduct(*args)`.
pub fn tensorproduct(args: &[Obj]) -> Obj {
    match args {
        [] => return Obj::Expr(s::one()),
        [a] => return arrayfy(a).map_or_else(|| a.clone(), NDimArray::into_obj),
        _ => {}
    }
    if args.iter().any(|a| symbolic(a).is_some()) {
        let args = args.iter().map(eval::sympify_strict).collect();
        return Obj::Expr(expressions::tensor_product_node(args));
    }
    let (first, rest) = args.split_first().expect("two args");
    rest.iter().fold(first.clone(), |a, b| product2(&a, b))
}

fn product2(x: &Obj, y: &Obj) -> Obj {
    let (Some(a), Some(b)) = (arrayfy(x), arrayfy(y)) else {
        // a*b, after _arrayfy of both
        let f = |o: &Obj| arrayfy(o).map_or_else(|| o.clone(), NDimArray::into_obj);
        return eval::binop(Kind::Mult, &f(x), &f(y));
    };
    let mul = |x: &Obj, y: &Obj| {
        rsympy_num::limit::tick();
        eval::binop(Kind::Mult, x, y)
    };
    let shape = [a.shape(), b.shape()].concat();
    if let (Some(p), Some(q)) = (a.sparse_items(), b.sparse_items()) {
        let lp = b.len();
        let items = p
            .iter()
            .flat_map(|(k1, v1)| q.iter().map(move |(k2, v2)| (k1 * lp + k2, mul(v1, v2))))
            .collect();
        return NDimArray::from_dict(Class::SPARSE, items, shape).into_obj();
    }
    eval::room_for(a.len().saturating_mul(b.len()) as usize);
    let right = b.flat();
    let items = a
        .flat()
        .iter()
        .flat_map(|i| right.iter().map(move |j| mul(i, j)))
        .collect();
    NDimArray::from_list(Class::DENSE, items, shape).into_obj()
}

/// What `_util_contraction_diagonal` works out: the positions of the axes
/// left alone, their lengths, and the positions of the joined ones.
type Positions = (Vec<Vec<i64>>, Vec<Obj>, Vec<Vec<i64>>);

/// The axis `d` of `n`, counted from the end when negative.
fn axis(d: i64, n: usize) -> usize {
    let i = if d < 0 { d + n as i64 } else { d };
    if !(0..n as i64).contains(&i) {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    i as usize
}

/// `_util_contraction_diagonal(array, *axes)`.
fn positions(a: &NDimArray, axes: &[Vec<i64>]) -> Positions {
    let dims = a.dims();
    let rank = dims.len();
    let mut taken: Vec<i64> = Vec::new();
    for group in axes {
        let Some(first) = group.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let dim = dims[axis(*first, rank)];
        for d in group {
            if taken.contains(d) {
                raise(ErrorKind::ValueError, "dimension specified more than once");
            }
            if dim != dims[axis(*d, rank)] {
                raise(
                    ErrorKind::ValueError,
                    "cannot contract or diagonalize between axes of different dimension",
                );
            }
            taken.push(*d);
        }
    }
    let free: Vec<usize> = (0..rank)
        .filter(|i| !taken.contains(&(*i as i64)))
        .collect();
    let mut cumulative = vec![0i64; rank];
    let mut size = 1;
    for i in (0..rank).rev() {
        cumulative[i] = size;
        size *= dims[i];
    }
    let remaining = free
        .iter()
        .map(|i| (0..dims[*i]).map(|j| cumulative[*i] * j).collect())
        .collect();
    let shape = free.iter().map(|i| a.shape()[*i].clone()).collect();
    let joined = axes
        .iter()
        .map(|group| {
            (0..dims[axis(group[0], rank)])
                .map(|j| group.iter().map(|g| cumulative[axis(*g, rank)] * j).sum())
                .collect()
        })
        .collect();
    (remaining, shape, joined)
}

/// `tensorcontraction(array, *axes)`.
pub fn tensorcontraction(array: &Obj, axes: &[Vec<i64>]) -> Obj {
    if let Some(e) = symbolic(array) {
        return Obj::Expr(expressions::contraction(e, axes));
    }
    let a = needs_array(array);
    let (remaining, shape, joined) = positions(&a, axes);
    let joined: Vec<i64> = choices(&joined).iter().map(|v| v.iter().sum()).collect();
    let mut out = Vec::new();
    for base in choices(&remaining) {
        let base: i64 = base.iter().sum();
        out.push(joined.iter().fold(Obj::Expr(s::zero()), |sum, j| {
            let item = a.at(&a.split(base + j));
            eval::binop(Kind::Add, &sum, &item)
        }));
    }
    if remaining.is_empty() {
        return out.swap_remove(0);
    }
    NDimArray::from_list(a.class(), out, shape).into_obj()
}

/// `tensordiagonal(array, *axes)`.
pub fn tensordiagonal(array: &Obj, axes: &[Vec<i64>]) -> Obj {
    if axes.iter().any(|v| v.len() <= 1) {
        raise(
            ErrorKind::ValueError,
            "need at least two axes to diagonalize",
        );
    }
    if let Some(e) = symbolic(array) {
        return Obj::Expr(expressions::diagonal(e, axes));
    }
    // ArrayDiagonal._validate(array, *axes)
    let shape: Vec<i64> = match crate::parsing::matobj::matrix(array) {
        Some(_) => needs_array(array).dims(),
        None => NDimArray::of(array).map(|a| a.dims()).unwrap_or_default(),
    };
    for group in axes {
        if group.iter().any(|j| *j >= shape.len() as i64) {
            raise(
                ErrorKind::ValueError,
                "index is larger than expression shape",
            );
        }
        let dim = |j: &i64| shape[axis(*j, shape.len())];
        if group.iter().any(|j| dim(j) != dim(&group[0])) {
            raise(
                ErrorKind::ValueError,
                "diagonalizing indices of different dimensions",
            );
        }
        if group
            .iter()
            .enumerate()
            .any(|(i, j)| group[..i].contains(j))
        {
            raise(ErrorKind::ValueError, "axis index cannot be repeated");
        }
    }
    let a = needs_array(array);
    let (remaining, mut shape, joined) = positions(&a, axes);
    let lengths: Vec<Obj> = joined.iter().map(|v| int(v.len() as i64)).collect();
    let joined: Vec<i64> = choices(&joined).iter().map(|v| v.iter().sum()).collect();
    let mut rows = Vec::new();
    for base in choices(&remaining) {
        let base: i64 = base.iter().sum();
        let row: Vec<Obj> = joined.iter().map(|j| a.at(&a.split(base + j))).collect();
        let n = int(row.len() as i64);
        rows.push(
            NDimArray::new(a.class(), Some(&Obj::list(row)), Some(&n))
                .reshape(lengths.clone())
                .into_obj(),
        );
    }
    shape.extend(lengths);
    NDimArray::from_list(a.class(), rows, shape).into_obj()
}

/// `y.diff(x)`.
fn diff(y: &Obj, x: &Expr) -> Obj {
    match y {
        Obj::Expr(y) => Obj::Expr(derivative::diff(y, std::slice::from_ref(x))),
        y => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'diff'", eval::type_name(y)),
        ),
    }
}

/// `isinstance(o, (Iterable, MatrixBase, NDimArray))`.
fn is_arraylike(o: &Obj) -> bool {
    crate::parsing::matobj::matrix(o).is_some() || is_iterable(o)
}

/// `derive_by_array(expr, dx)`.
pub fn derive_by_array(e: &Obj, dx: &Obj) -> Obj {
    let by = is_arraylike(dx).then(|| {
        let by = NDimArray::new(Class::DENSE, Some(dx), None);
        for i in by.rows() {
            if !matches!(&i, Obj::Expr(i) if diff_wrt(i)) {
                raise(ErrorKind::ValueError, "cannot derive by this array");
            }
        }
        by
    });
    let by_items = |by: &NDimArray| -> Vec<Expr> { by.flat().iter().map(sympify_strict).collect() };
    if !is_arraylike(e) {
        let e = sympify_strict(e);
        return Obj::Expr(match by {
            Some(by) => {
                let xs = by_items(&by);
                let items = xs
                    .iter()
                    .map(|x| Obj::Expr(derivative::diff(&e, std::slice::from_ref(x))));
                NDimArray::from_list(Class::DENSE, items.collect(), by.shape().to_vec()).to_expr()
            }
            None => derivative::diff_function(&e, &[sympify_strict(dx)], derivative::EVALUATED),
        });
    }
    let a = match NDimArray::of(e) {
        // expr.as_immutable()
        Some(a) => NDimArray::of_expr(&a.to_expr()).expect("an array"),
        None => NDimArray::new(Class::DENSE, Some(e), None),
    };
    let Some(by) = by else {
        return diff(&Obj::Expr(a.to_expr()), &sympify_strict(dx));
    };
    let shape = [by.shape(), a.shape()].concat();
    if a.sparse_items().is_some() {
        let lp = a.len();
        let mut items = BTreeMap::new();
        for (i, x) in (0..).zip(by_items(&by)) {
            let d = diff(&Obj::Expr(a.to_expr()), &x);
            let Some(d) = NDimArray::of(&d) else {
                not_ported("the derivative of a sparse array that is none");
            };
            let Some(d) = d.sparse_items() else {
                raise(
                    ErrorKind::AttributeError,
                    "'ImmutableDenseNDimArray' object has no attribute '_sparse_array'",
                );
            };
            items.extend(d.iter().map(|(k, v)| (k + i * lp, v.clone())));
        }
        return NDimArray::from_dict(a.class(), items, shape).into_obj();
    }
    let flat = a.flat();
    let items = by_items(&by)
        .iter()
        .flat_map(|x| flat.iter().map(|y| diff(y, x)).collect::<Vec<_>>())
        .collect();
    NDimArray::from_list(a.class(), items, shape).into_obj()
}

/// `PermuteDims._get_permutation_from_index_orders(old, new, dim)`.
pub(crate) fn permutation_from_orders(old: &[Obj], new: &[Obj], dim: usize) -> Vec<usize> {
    let has = |v: &[Obj], x: &Obj| v.iter().any(|y| eval::py_eq(x, y));
    let distinct = |v: &[Obj]| (0..v.len()).filter(|i| !has(&v[..*i], &v[*i])).count();
    if distinct(new) != dim {
        raise(
            ErrorKind::ValueError,
            "wrong number of indices in index_order_new",
        );
    }
    if distinct(old) != dim {
        raise(
            ErrorKind::ValueError,
            "wrong number of indices in index_order_old",
        );
    }
    if new.iter().any(|x| !has(old, x)) || old.iter().any(|x| !has(new, x)) {
        raise(
            ErrorKind::ValueError,
            "index_order_new and index_order_old must have the same indices",
        );
    }
    new.iter()
        .map(|i| {
            old.iter()
                .position(|j| eval::py_eq(i, j))
                .expect("the same indices")
        })
        .collect()
}

/// `get_rank(expr)` for `permutedims`.
pub(crate) fn rank(o: &Obj) -> usize {
    match (NDimArray::of(o), o) {
        (Some(a), _) => a.rank(),
        (None, Obj::Expr(e)) => expressions::get_rank(e).max(0) as usize,
        _ => 0,
    }
}

/// `permutedims(expr, perm)`: axis `perm[i]` of the array becomes axis `i`.
/// `perm` is an array form, `Permutation(perm)`.
pub fn permutedims(e: &Obj, perm: &[usize]) -> Obj {
    if let Some(e) = symbolic(e) {
        return Obj::Expr(expressions::permute_dims(e, perm));
    }
    let a = NDimArray::of(e).unwrap_or_else(|| NDimArray::new(Class::DENSE, Some(e), None));
    let n = perm.len();
    expressions::check_permutation(perm);
    if n != a.rank() {
        raise(ErrorKind::ValueError, "wrong permutation size");
    }
    let dims = a.dims();
    let shape: Vec<Obj> = perm.iter().map(|i| a.shape()[*i].clone()).collect();
    if let Some(items) = a.sparse_items() {
        let new_dims: Vec<i64> = perm.iter().map(|i| dims[*i]).collect();
        let items = items
            .iter()
            .map(|(k, v)| {
                let idx = a.split(*k);
                let k = perm
                    .iter()
                    .zip(&new_dims)
                    .fold(0, |k, (i, d)| k * d + idx[*i]);
                (k, v.clone())
            })
            .collect();
        return NDimArray::from_dict(a.class(), items, shape).into_obj();
    }
    let spans: Vec<Vec<i64>> = perm.iter().map(|i| (0..dims[*i]).collect()).collect();
    let mut old = vec![0; n];
    let items = choices(&spans)
        .iter()
        .map(|idx| {
            for (i, x) in perm.iter().zip(idx) {
                old[*i] = *x;
            }
            a.at(&old)
        })
        .collect();
    NDimArray::from_list(a.class(), items, shape).into_obj()
}

/// Whether `e` can be `array` in `isinstance(e, NDimArray)` for a node.
pub(crate) fn as_node(e: &Expr) -> Option<NDimArray> {
    e.is_a(Tag::NDimArray)
        .then(|| NDimArray::of_expr(e).expect("an array"))
}
