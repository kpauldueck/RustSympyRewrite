//! `sympy.tensor.array.expressions`: the array expressions (products,
//! contractions, diagonals, sums and permutations of the axes of matrices
//! and array symbols), which derivatives by matrices are worked out in.
//!
//! An axis is named by its position (a `usize`). SymPy keeps the ranks and
//! the shape of a node as attributes; here they are worked out from the args.
//! `as_explicit` gives N-dimensional arrays, which are not ported.

mod convert;
mod derive;
mod edit;
mod indexed;
pub(crate) mod routes;
mod to_matrix;

pub(crate) use convert::convert_matrix_to_array;
pub(crate) use derive::{array_derive, matrix_derivative};
pub(crate) use indexed::{convert_array_to_indexed, convert_indexed_to_array};
pub(crate) use to_matrix::{convert_array_to_matrix, remove_trivial_dims};

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::combinatorics::perm;
use crate::construct::raw;
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::lambda;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions as mex;
use crate::numbers::s;
use crate::ops;

/// Axes that belong together, as the args of a node give them.
type Groups = Vec<Vec<usize>>;

fn value_error(message: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, message.into())
}

fn attribute_error(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

// ---------------------------------------------------------------------------
// what a node is

/// `isinstance(e, _CodegenArrayAbstract)`.
pub(crate) fn is_codegen(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::ArrayTensorProduct
            | C::ArrayAdd
            | C::PermuteDims
            | C::ArrayDiagonal
            | C::ArrayElementwiseApplyFunc
            | C::ArrayContraction
            | C::Reshape
    )
}

/// `isinstance(e, _ArrayExpr)`.
fn is_array_expr(e: &Expr) -> bool {
    matches!(e.cls(), C::ArraySymbol | C::ZeroArray | C::OneArray)
}

/// `isinstance(e, (ZeroArray, ZeroMatrix))`.
fn is_zero(e: &Expr) -> bool {
    e.is_cls(C::ZeroArray) || mex::is_zero_matrix(e)
}

fn is_one(e: &Expr) -> bool {
    *e == s::one()
}

/// `a == b` for shapes with sizes 1.
fn is_1x1(shape: &[Expr]) -> bool {
    shape.len() == 2 && shape.iter().all(is_one)
}

/// `get_shape(e)`: `None` for an `IndexedBase` without one.
pub(crate) fn get_shape(e: &Expr) -> Option<Vec<Expr>> {
    match e.cls() {
        _ if mex::is_matrix(e) || mex::is_explicit(e) => {
            let (r, c) = mex::shape(e);
            Some(vec![r, c])
        }
        C::ArraySymbol => Some(e.arg(1).args().to_vec()),
        C::ZeroArray | C::OneArray => Some(e.args().to_vec()),
        C::ArrayTensorProduct => {
            let shapes: Option<Vec<_>> = e.args().iter().map(get_shape).collect();
            Some(shapes?.concat())
        }
        C::ArrayAdd => {
            let shapes: Option<Vec<_>> = e.args().iter().map(own_shape).collect();
            shapes?.into_iter().next()
        }
        C::PermuteDims => {
            let shape = get_shape(e.arg(0))?;
            let p = permutation_of(e);
            Some((0..shape.len()).map(|i| shape[p[i]].clone()).collect())
        }
        C::ArrayDiagonal => {
            let shape = get_shape(e.arg(0))?;
            let p = positions(shape.len(), &index_groups(e));
            Some(p.iter().map(|p| shape[p.first()].clone()).collect())
        }
        C::ArrayElementwiseApplyFunc => own_shape(e.arg(1)),
        C::ArrayContraction => {
            let shape = get_shape(e.arg(0))?;
            let gone = index_groups(e).concat();
            let kept = shape.into_iter().enumerate();
            Some(
                kept.filter(|(i, _)| !gone.contains(i))
                    .map(|(_, n)| n)
                    .collect(),
            )
        }
        C::Reshape => Some(e.arg(1).args().to_vec()),
        C::ArrayDerivative => {
            let mut shape = Vec::new();
            for (v, count) in crate::derivative::variable_count(e) {
                if let Some(n) = has_shape(&v) {
                    let count = count.is_Integer().then(|| count.p().as_i64()).flatten();
                    let Some(count) = count else {
                        not_ported("the shape of an ArrayDerivative of symbolic order");
                    };
                    for _ in 0..count {
                        shape.extend(n.iter().cloned());
                    }
                }
            }
            shape.extend(has_shape(e.arg(0)).unwrap_or_default());
            Some(shape)
        }
        C::Indexed => {
            let shape = crate::tensor::shape(e);
            Some(shape.args().to_vec())
        }
        C::IndexedBase => crate::tensor::base_shape(e).map(|s| s.args().to_vec()),
        _ => Some(vec![]),
    }
}

/// `e.shape` if `hasattr(e, 'shape')`.
fn has_shape(e: &Expr) -> Option<Vec<Expr>> {
    let has = mex::is_matrix(e)
        || mex::is_explicit(e)
        || is_codegen(e)
        || is_array_expr(e)
        || matches!(e.cls(), C::ArrayDerivative | C::Indexed | C::IndexedBase);
    has.then(|| known_shape(e))
}

/// `e.shape`, or the `AttributeError`.
fn own_shape(e: &Expr) -> Option<Vec<Expr>> {
    if is_rankless(e) {
        return None;
    }
    match has_shape(e) {
        Some(_) => get_shape(e),
        None => attribute_error(e, "shape"),
    }
}

/// The shape, where `None` cannot be used.
fn known_shape(e: &Expr) -> Vec<Expr> {
    get_shape(e).unwrap_or_else(|| raise(ErrorKind::TypeError, "'NoneType' object is not iterable"))
}

/// `get_rank(e)`.
pub(crate) fn get_rank(e: &Expr) -> usize {
    match e.cls() {
        C::MatrixElement => 2,
        _ if mex::is_matrix(e) => 2,
        C::Indexed => e.args().len() - 1,
        C::IndexedBase if get_shape(e).is_none() => not_ported("the rank of a base without shape"),
        _ => known_shape(e).len(),
    }
}

/// Whether the rank is the -1 of an `IndexedBase` without shape. Only the
/// constructors that keep their args as they are can use it.
fn is_rankless(e: &Expr) -> bool {
    e.is_cls(C::IndexedBase) && get_shape(e).is_none()
}

/// `_get_subranks(e)`, for its errors alone.
fn check_subranks(e: &Expr) {
    match e.cls() {
        C::ArrayTensorProduct => e.args().iter().for_each(check_subranks),
        _ if is_rankless(e) => {}
        _ => {
            get_subranks(e);
        }
    }
}

/// `_get_subranks(e)`.
fn get_subranks(e: &Expr) -> Vec<usize> {
    match e.cls() {
        C::ArrayTensorProduct => e.args().iter().map(get_rank).collect(),
        C::ArrayAdd => vec![get_rank(e.arg(0))],
        C::PermuteDims => vec![get_rank(e.arg(0))],
        C::ArrayDiagonal | C::ArrayContraction => get_subranks(e.arg(0)),
        C::ArrayElementwiseApplyFunc => get_subranks(e.arg(1)),
        C::Reshape => attribute_error(e, "_subranks"),
        _ => vec![get_rank(e)],
    }
}

/// `_get_subrank(e)`.
fn get_subrank(e: &Expr) -> usize {
    if is_codegen(e) {
        get_subranks(e).iter().sum()
    } else {
        get_rank(e)
    }
}

/// `accumulate([0] + ranks)`.
fn cumulated(ranks: &[usize]) -> Vec<usize> {
    let mut total = 0;
    let mut out = vec![0];
    for r in ranks {
        total += r;
        out.push(total);
    }
    out
}

/// `_get_mapping_from_subranks(subranks)`: the arg and the place in it, of
/// every axis.
fn axes_of(subranks: &[usize]) -> Vec<(usize, usize)> {
    let axes = subranks.iter().enumerate();
    axes.flat_map(|(i, n)| (0..*n).map(move |j| (i, j)))
        .collect()
}

/// One of the axes in the args of a contraction or a diagonal.
fn axis(e: &Expr) -> usize {
    let i = e.is_Integer().then(|| e.p().as_i64()).flatten();
    match i.map(usize::try_from) {
        Some(Ok(i)) => i,
        _ => not_ported("an array expression with such axes"),
    }
}

/// `contraction_indices` or `diagonal_indices`.
fn index_groups(e: &Expr) -> Groups {
    let groups = e.args()[1..].iter();
    groups
        .map(|g| g.args().iter().map(axis).collect())
        .collect()
}

/// `expr` and groups of axes as the args of a node.
fn with_groups(cls: C, e: &Expr, groups: Groups) -> Expr {
    let numbers = |g: Vec<usize>| tuple(g.into_iter().map(mex::number).collect());
    let mut args = vec![e.clone()];
    args.extend(groups.into_iter().map(numbers));
    raw(cls, args)
}

/// `PermuteDims.permutation.array_form`.
fn permutation_of(e: &Expr) -> &[usize] {
    e.arg(1).permutation().expect("a Permutation")
}

fn is_sorted(v: &[usize]) -> bool {
    v.windows(2).all(|w| w[0] <= w[1])
}

/// The places of `v` in the order of the keys, equal ones as they were.
fn sorted_places<K: Ord>(v: &[K]) -> Vec<usize> {
    let mut at: Vec<usize> = (0..v.len()).collect();
    at.sort_by(|a, b| v[*a].cmp(&v[*b]));
    at
}

// ---------------------------------------------------------------------------
// the classes that hold no axes

/// `ArraySymbol(symbol, shape)`.
pub(crate) fn array_symbol(name: &Expr, shape: Vec<Expr>) -> Expr {
    raw(C::ArraySymbol, vec![name.clone(), tuple(shape)])
}

/// `ArrayElement(name, indices)`.
pub(crate) fn array_element(name: &Expr, indices: Vec<Expr>) -> Expr {
    check_shape(name, &indices);
    raw(C::ArrayElement, vec![name.clone(), tuple(indices)])
}

/// `ArrayElement._check_shape(name, indices)`.
fn check_shape(name: &Expr, indices: &[Expr]) {
    if let Some(shape) = has_shape(name) {
        if indices.len() != shape.len() {
            raise(
                ErrorKind::IndexError,
                "number of indices does not match shape of the array",
            );
        }
        if indices
            .iter()
            .zip(&shape)
            .any(|(i, n)| mex::is_true(&ops::ge(i, n)))
        {
            value_error("shape is out of bounds");
        }
    }
    if indices
        .iter()
        .any(|i| mex::is_true(&ops::lt(i, &s::zero())))
    {
        value_error("shape contains negative values");
    }
}

/// `expr[indices]`.
pub(crate) fn getitem(e: &Expr, indices: Vec<Expr>) -> Expr {
    check_shape(e, &indices);
    match e.cls() {
        C::ZeroArray => s::zero(),
        C::OneArray => s::one(),
        _ => array_element(e, indices),
    }
}

/// `ArrayElement._eval_derivative(s)`.
pub(crate) fn element_derivative(e: &Expr, v: &Expr) -> Expr {
    if !v.is_cls(C::ArrayElement) || v.arg(0) != e.arg(0) && v != e {
        return s::zero();
    }
    if v == e {
        return s::one();
    }
    let pairs = e.arg(1).args().iter().zip(v.arg(1).args());
    let delta = |(i, j): (&Expr, &Expr)| {
        crate::functions::call(C::KroneckerDelta, vec![i.clone(), j.clone()])
    };
    crate::mul::mul(pairs.map(delta).collect())
}

/// `ZeroArray(*shape)`.
pub(crate) fn zero_array(shape: Vec<Expr>) -> Expr {
    if shape.is_empty() {
        return s::zero();
    }
    raw(C::ZeroArray, shape)
}

/// `OneArray(*shape)`.
pub(crate) fn one_array(shape: Vec<Expr>) -> Expr {
    if shape.is_empty() {
        return s::one();
    }
    raw(C::OneArray, shape)
}

/// `ArrayElementwiseApplyFunc(function, element)` for a `Lambda`.
pub(crate) fn elementwise(function: &Expr, element: &Expr) -> Expr {
    get_subranks(element);
    raw(
        C::ArrayElementwiseApplyFunc,
        vec![function.clone(), element.clone()],
    )
}

/// `_get_function_fdiff()` of a node with a `Lambda` first, as the `Lambda`
/// that the constructor makes of it.
///
/// SymPy gives the class if the derivative is a function, so its argument
/// is lost: `sin(x + 1)` has the derivative `cos(x)`.
pub(crate) fn function_fdiff(e: &Expr) -> Expr {
    let d = crate::symbol::dummy(Some("d"), &[]);
    let fdiff = lambda::call(e.arg(0), std::slice::from_ref(&d)).diff(&d);
    if !fdiff.is_a(Tag::Function) {
        return lambda::lambda(&d, &fdiff);
    }
    if fdiff.args().len() != 1 {
        not_ported("the class of a function of several arguments");
    }
    let x = crate::symbol::dummy(Some("d"), &[]);
    lambda::lambda(&x, &crate::construct::rebuild(&fdiff, vec![x.clone()]))
}

/// `Reshape(expr, shape)`.
pub(crate) fn reshape(e: &Expr, shape: Vec<Expr>) -> Expr {
    let size = |v: Vec<Expr>| crate::mul::mul(v);
    let same = crate::relational::new_rel_args(
        C::Equality,
        &[size(known_shape_of_own(e)), size(shape.clone())],
        None,
    );
    if mex::is_false(&same) {
        value_error("shape mismatch");
    }
    raw(C::Reshape, vec![e.clone(), tuple(shape)])
}

fn known_shape_of_own(e: &Expr) -> Vec<Expr> {
    own_shape(e);
    known_shape(e)
}

// ---------------------------------------------------------------------------
// ArrayTensorProduct

/// `ArrayTensorProduct(*args)`.
pub(crate) fn tensor_product_node(args: Vec<Expr>) -> Expr {
    for a in args.iter().filter(|a| !is_rankless(a)) {
        get_rank(a);
    }
    raw(C::ArrayTensorProduct, args)
}

/// `_array_tensor_product(*args)`.
pub(crate) fn tensor_product(args: Vec<Expr>) -> Expr {
    let mut args: Vec<Expr> = args
        .into_iter()
        .flat_map(|a| match a.cls() {
            C::ArrayTensorProduct => a.args().to_vec(),
            _ => vec![a],
        })
        .collect();
    let ranks: Vec<usize> = args.iter().map(get_rank).collect();
    let cumul = cumulated(&ranks);
    let total: usize = ranks.iter().sum();

    // the permutations of the args go out of the product
    let mut p = perm::identity(total);
    let mut permuted = false;
    for (i, a) in args.iter_mut().enumerate() {
        if !a.is_cls(C::PermuteDims) {
            continue;
        }
        let own = permutation_of(a);
        for (j, k) in own.iter().enumerate() {
            p[cumul[i] + j] = cumul[i] + k;
        }
        permuted |= !perm::is_identity(own);
        *a = a.arg(0).clone();
    }
    if permuted {
        return permute_dims(&tensor_product(args), p);
    }
    if let [one] = args.as_slice() {
        return one.clone();
    }

    if args.iter().any(is_zero) {
        return zero_array(args.iter().flat_map(known_shape).collect());
    }

    // contractions go out as well
    let bare = |cls: C, args: &[Expr]| -> Vec<Expr> {
        let bare = |a: &Expr| if a.is_cls(cls) { a.arg(0) } else { a }.clone();
        args.iter().map(bare).collect()
    };
    let moved_groups = |cls: C, args: &[Expr]| -> Groups {
        let ranks: Vec<usize> = args
            .iter()
            .map(|a| {
                if a.is_cls(cls) {
                    get_subrank(a)
                } else {
                    get_rank(a)
                }
            })
            .collect();
        let cumul = cumulated(&ranks);
        let mut out = Groups::new();
        for (i, a) in args.iter().enumerate().filter(|(_, a)| a.is_cls(cls)) {
            for g in index_groups(a) {
                out.push(g.iter().map(|k| cumul[i] + k).collect());
            }
        }
        out
    };
    if args.iter().any(|a| a.is_cls(C::ArrayContraction)) {
        let tp = tensor_product(bare(C::ArrayContraction, &args));
        return contraction(&tp, moved_groups(C::ArrayContraction, &args));
    }

    if args.iter().any(|a| a.is_cls(C::ArrayDiagonal)) {
        let mut inverse = Vec::new();
        let mut last = Vec::new();
        let ranks: Vec<usize> = args.iter().map(get_rank).collect();
        let cumul = cumulated(&ranks);
        for (i, a) in args.iter().enumerate() {
            let diagonals = match a.cls() {
                C::ArrayDiagonal => a.args().len() - 1,
                _ => 0,
            };
            let i1 = ranks[i] - diagonals;
            inverse.extend((0..i1).map(|j| cumul[i] + j));
            last.extend((i1..ranks[i]).map(|j| cumul[i] + j));
        }
        inverse.extend(last);
        let tp = tensor_product(bare(C::ArrayDiagonal, &args));
        let d = diagonal(&tp, moved_groups(C::ArrayDiagonal, &args));
        return permute_dims(&d, perm::invert(&inverse));
    }
    tensor_product_node(args)
}

// ---------------------------------------------------------------------------
// ArrayAdd

/// `ArrayAdd(*args)`.
pub(crate) fn add_node(args: Vec<Expr>) -> Expr {
    // (`None` is the rank -1)
    let rank = |a: &Expr| (!is_rankless(a)).then(|| get_rank(a));
    let ranks: HashSet<Option<usize>> = args.iter().map(rank).collect();
    if ranks.len() != 1 {
        value_error("summing arrays of different ranks");
    }
    let shapes: Vec<Option<Vec<Expr>>> = args.iter().map(own_shape).collect();
    let mut given = shapes.iter().flatten();
    if let Some(first) = given.next()
        && given.any(|s| s != first)
    {
        value_error("mismatching shapes in addition");
    }
    raw(C::ArrayAdd, args)
}

/// `_array_add(*args)`.
pub(crate) fn array_add(args: Vec<Expr>) -> Expr {
    let e = add_node(args);
    let args: Vec<Expr> = e
        .args()
        .iter()
        .flat_map(|a| match a.cls() {
            C::ArrayAdd => a.args().to_vec(),
            _ => vec![a.clone()],
        })
        .collect();
    let shape = get_shape(&args[0]);
    let mut kept: Vec<Expr> = args.into_iter().filter(|a| !is_zero(a)).collect();
    match kept.len() {
        0 => zero_array(shape.unwrap_or_else(|| known_shape(&e))),
        1 => kept.pop().expect("one"),
        _ => add_node(kept),
    }
}

// ---------------------------------------------------------------------------
// PermuteDims

/// `PermuteDims(expr, permutation)`.
pub(crate) fn permute_dims_node(e: &Expr, p: Vec<usize>) -> Expr {
    if p.len() != get_rank(e) {
        value_error("Permutation size must be the length of the shape of expr");
    }
    raw(C::PermuteDims, vec![e.clone(), perm::permutation(p)])
}

/// `_permute_dims(expr, permutation)`.
pub(crate) fn permute_dims(e: &Expr, mut p: Vec<usize>) -> Expr {
    if p.len() != get_rank(e) {
        value_error("Permutation size must be the length of the shape of expr");
    }
    let mut e = e.clone();
    if e.is_cls(C::PermuteDims) {
        let inner = permutation_of(&e);
        p = p.iter().map(|i| inner[*i]).collect();
        e = e.arg(0).clone();
    }
    if e.is_cls(C::ArrayContraction) {
        (e, p) = permuted_contraction(&e, p);
    }
    if e.is_cls(C::ArrayTensorProduct) {
        (e, p) = permuted_product(&e, &p);
    }
    if is_zero(&e) {
        let shape = known_shape(&e);
        return zero_array(p.iter().map(|i| shape[*i].clone()).collect());
    }
    if is_sorted(&p) {
        return e;
    }
    permute_dims_node(&e, p)
}

/// `_PermuteDims_denestarg_ArrayTensorProduct(expr, permutation)`: the args
/// in the order of the axes they end up at.
fn permuted_product(e: &Expr, p: &[usize]) -> (Expr, Vec<usize>) {
    let image = perm::invert(p);
    let cumul = cumulated(&get_subranks(e));
    let own = |i: usize| image[cumul[i]..cumul[i + 1]].to_vec();
    let keys: Vec<Vec<usize>> = (0..e.args().len())
        .map(|i| {
            let mut v = own(i);
            v.sort_unstable();
            v
        })
        .collect();
    let order = sorted_places(&keys);
    let args = order.iter().map(|i| e.arg(*i).clone()).collect();
    let new: Vec<usize> = order.iter().flat_map(|i| own(*i)).collect();
    (tensor_product(args), perm::invert(&new))
}

/// `_PermuteDims_denestarg_ArrayContraction(expr, permutation)`.
fn permuted_contraction(e: &Expr, p: Vec<usize>) -> (Expr, Vec<usize>) {
    let product = e.arg(0);
    if !product.is_cls(C::ArrayTensorProduct) {
        return (e.clone(), p);
    }
    let args = product.args();
    let cumul = cumulated(&get_subranks(product));
    let groups = index_groups(e);
    let contracted = groups.concat();
    let image = perm::invert(&p);

    // the places of the axes of every arg that are left, after the
    // permutation
    let mut counter = 0;
    let mut blocks_up: Groups = Vec::new();
    for i in 0..args.len() {
        let mut current = Vec::new();
        for j in cumul[i]..cumul[i + 1] {
            if !contracted.contains(&j) {
                current.push(image[counter]);
                counter += 1;
            }
        }
        blocks_up.push(current);
    }
    let blocks: Groups = (0..args.len())
        .map(|i| (cumul[i]..cumul[i + 1]).collect())
        .collect();
    let up = Up::new(&groups);
    let keys: Vec<Vec<usize>> = blocks
        .iter()
        .map(|b| {
            b.iter()
                .filter_map(|j| up.at(*j))
                .map(|j| image[j])
                .collect()
        })
        .collect();
    let order = sorted_places(&keys);
    let new_axes: Vec<usize> = order.iter().flat_map(|i| blocks[*i].clone()).collect();
    let new_axes = perm::invert(&new_axes);
    let new_args = order.iter().map(|i| args[*i].clone()).collect();
    let new_groups = moved(&groups, |j| new_axes[j]);
    let new = contraction(&tensor_product(new_args), new_groups);
    let p: Vec<usize> = order.iter().flat_map(|i| blocks_up[*i].clone()).collect();
    (new, perm::invert(&p))
}

fn moved(groups: &Groups, f: impl Fn(usize) -> usize) -> Groups {
    groups
        .iter()
        .map(|g| g.iter().map(|j| f(*j)).collect())
        .collect()
}

/// `PermuteDims._check_permutation_mapping(expr, permutation)`.
pub(crate) fn check_permutation_mapping(e: &Expr, p: &[usize]) -> (Expr, Vec<usize>) {
    let subranks = get_subranks(e);
    let index2arg: Vec<usize> = axes_of(&subranks).into_iter().map(|a| a.0).collect();
    let permuted = p;
    let mut args = e.args().to_vec();
    if permuted.is_empty() {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let mut candidate = index2arg[permuted[0]];
    let mut current: Vec<usize> = Vec::new();
    let mut new: Vec<usize> = Vec::new();
    for (i, idx) in permuted.iter().enumerate() {
        if index2arg[*idx] != candidate {
            new.append(&mut current);
            candidate = index2arg[*idx];
        }
        current.push(*idx);
        if current.len() == subranks[candidate] {
            let mut sorted = current.clone();
            sorted.sort_unstable();
            let low = sorted[0];
            new.extend(sorted);
            let local = current.iter().map(|j| j - low).collect();
            let i1 = index2arg[i];
            args[i1] = permute_dims(&args[i1], local);
            current.clear();
        }
    }
    new.append(&mut current);

    // args_positions: where the args go that change places as a whole
    let cumul = cumulated(&subranks);
    let mut maps: Vec<(usize, usize)> = Vec::new();
    for i in 0..subranks.len() {
        let s: HashSet<usize> = (cumul[i]..cumul[i + 1])
            .map(|j| index2arg[new[j]])
            .collect();
        if s.len() == 1 {
            let elem = *s.iter().next().expect("one");
            if elem != i {
                maps.push((i, elem));
            }
        }
    }
    let mut positions: Vec<usize> = (0..args.len()).collect();
    let mut lines: Groups = Vec::new();
    let mut line: Vec<usize> = Vec::new();
    while !maps.is_empty() {
        let v = match line.last() {
            None => {
                let (k, v) = maps.pop().expect("not empty");
                line.push(k);
                v
            }
            Some(k) => {
                let Some(at) = maps.iter().position(|m| m.0 == *k) else {
                    line.clear();
                    continue;
                };
                maps.remove(at).1
            }
        };
        if line.contains(&v) {
            lines.push(std::mem::take(&mut line));
            continue;
        }
        line.push(v);
    }
    for line in lines {
        for (i, e) in line.iter().enumerate() {
            positions[line[(i + 1) % line.len()]] = *e;
        }
    }
    let new_args = positions.iter().map(|i| args[*i].clone()).collect();
    let p2 = positions
        .iter()
        .flat_map(|i| new[cumul[*i]..cumul[*i] + subranks[*i]].to_vec())
        .collect();
    (tensor_product(new_args), p2)
}

/// `PermuteDims._check_if_there_are_closed_cycles(expr, permutation)`.
pub(crate) fn check_closed_cycles(e: &Expr, p: &[usize]) -> (Expr, Vec<usize>) {
    let mut args = e.args().to_vec();
    let cumul = cumulated(&get_subranks(e));
    let mut keep = Vec::new();
    for cycle in perm::cyclic_form(p) {
        let (low, high) = (
            *cycle.iter().min().expect("a cycle"),
            *cycle.iter().max().expect("a cycle"),
        );
        let at = (0..args.len()).find(|j| low >= cumul[*j] && high < cumul[*j + 1]);
        match at {
            Some(j) => {
                let own: Vec<usize> = cycle.iter().map(|k| k - cumul[j]).collect();
                args[j] = permute_dims(&args[j], perm::from_cycles(&[own], None));
            }
            None => keep.push(cycle),
        }
    }
    let p = perm::from_cycles(&keep, Some(p.len()));
    (tensor_product(args), p)
}

/// `nest_permutation(expr)`.
pub(crate) fn nest_permutation(e: &Expr) -> Expr {
    if !e.is_cls(C::PermuteDims) {
        return e.clone();
    }
    let (inner, p) = (e.arg(0), permutation_of(e));
    match inner.cls() {
        C::ArrayTensorProduct => {
            let (x, p) = check_closed_cycles(inner, p);
            permute_dims(&x, p)
        }
        C::ArrayContraction => {
            let cycles = outer_to_inner(inner, &perm::cyclic_form(p));
            let p = perm::from_cycles(&cycles, None);
            let at = |j: usize| match p.get(j) {
                Some(i) => *i,
                None if j == p.len() => raise(ErrorKind::IndexError, "list index out of range"),
                None => raise(
                    ErrorKind::TypeError,
                    format!("{j} should be an integer between 0 and {}", p.len()),
                ),
            };
            let groups = moved(&index_groups(inner), at);
            contraction(&permute_dims_node(inner.arg(0), p.clone()), groups)
        }
        C::ArrayAdd => {
            let args = inner.args().iter();
            array_add(args.map(|a| permute_dims_node(a, p.to_vec())).collect())
        }
        _ => e.clone(),
    }
}

/// `PermuteDims._get_permutation_from_index_orders(old, new, dim)`.
pub(crate) fn permutation_from_orders(old: &[Expr], new: &[Expr], dim: usize) -> Vec<usize> {
    let set = |v: &[Expr]| v.iter().cloned().collect::<HashSet<Expr>>();
    let (old_set, new_set) = (set(old), set(new));
    if new_set.len() != dim {
        value_error("wrong number of indices in index_order_new");
    }
    if old_set.len() != dim {
        value_error("wrong number of indices in index_order_old");
    }
    if old_set != new_set {
        value_error("index_order_new and index_order_old must have the same indices");
    }
    let at = |i: &Expr| old.iter().position(|o| o == i).expect("the same indices");
    new.iter().map(at).collect()
}

// ---------------------------------------------------------------------------
// ArrayDiagonal

/// The axes of what a diagonal is taken of that make one of its own axes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Position {
    One(usize),
    Many(Vec<usize>),
}

impl Position {
    fn first(&self) -> usize {
        match self {
            Position::One(i) => *i,
            Position::Many(v) => match v.first() {
                Some(i) => *i,
                None => raise(ErrorKind::IndexError, "Tuple index out of range"),
            },
        }
    }

    fn contains(&self, i: usize) -> bool {
        match self {
            Position::One(j) => *j == i,
            Position::Many(v) => v.contains(&i),
        }
    }

    fn axes(&self) -> Vec<usize> {
        match self {
            Position::One(i) => vec![*i],
            Position::Many(v) => v.clone(),
        }
    }
}

/// `ArrayDiagonal._get_positions_shape(shape, diagonal_indices)[0]`.
fn positions(rank: usize, groups: &Groups) -> Vec<Position> {
    if groups.iter().any(|g| g.first().is_some_and(|i| *i >= rank)) {
        raise(ErrorKind::IndexError, "range object index out of range");
    }
    let single = (0..rank).filter(|i| !groups.iter().any(|g| g.contains(i)));
    let mut out: Vec<Position> = single.map(Position::One).collect();
    out.extend(groups.iter().cloned().map(Position::Many));
    out
}

/// `ArrayDiagonal._push_indices_up(diagonal_indices, i, rank)`.
fn diagonal_up(positions: &[Position], i: usize) -> Option<usize> {
    positions.iter().position(|p| p.contains(i))
}

fn sorted_groups(mut groups: Groups) -> Groups {
    groups.iter_mut().for_each(|g| g.sort_unstable());
    groups
}

/// `ArrayDiagonal._validate(expr, *diagonal_indices)`.
fn validate_diagonal(shape: &[Expr], groups: &Groups, allow_trivial: bool) {
    for g in groups {
        if g.iter().any(|j| *j >= shape.len()) {
            value_error("index is larger than expression shape");
        }
        if g.iter().map(|j| &shape[*j]).collect::<HashSet<_>>().len() != 1 {
            value_error("diagonalizing indices of different dimensions");
        }
        if !allow_trivial && g.len() <= 1 {
            value_error("need at least two axes to diagonalize");
        }
        if g.iter().collect::<HashSet<_>>().len() != g.len() {
            value_error("axis index cannot be repeated");
        }
    }
}

/// `ArrayDiagonal(expr, *diagonal_indices)`.
pub(crate) fn diagonal_node(e: &Expr, groups: Groups, allow_trivial: bool) -> Expr {
    let groups = sorted_groups(groups);
    if let Some(shape) = get_shape(e) {
        validate_diagonal(&shape, &groups, allow_trivial);
    }
    if groups.is_empty() {
        return e.clone();
    }
    check_subranks(e);
    with_groups(C::ArrayDiagonal, e, groups)
}

/// `_array_diagonal(expr, *diagonal_indices)`.
pub(crate) fn diagonal(e: &Expr, groups: Groups) -> Expr {
    diagonal_with(e, groups, false)
}

/// `_array_diagonal(expr, *diagonal_indices, allow_trivial_diags=...)`.
fn diagonal_with(e: &Expr, groups: Groups, allow_trivial: bool) -> Expr {
    let node = diagonal_node(e, groups, allow_trivial);
    if node == *e {
        return node;
    }
    canonical_diagonal(&node)
}

/// `ArrayDiagonal._canonicalize()`.
fn canonical_diagonal(node: &Expr) -> Expr {
    let e = node.arg(0);
    let groups = index_groups(node);
    if groups.iter().any(|g| g.len() == 1) {
        let trivial: HashMap<usize, usize> = groups
            .iter()
            .enumerate()
            .filter(|(_, g)| g.len() == 1)
            .map(|(i, g)| (g[0], i))
            .collect();
        let short: Groups = groups.iter().filter(|g| g.len() > 1).cloned().collect();
        let rank1 = get_rank(node);
        let rank3 = rank1 - groups.len();
        let down = positions(get_rank(e), &short);
        let mut inverse = Vec::new();
        let mut counter = 0;
        for i in 0..rank1 {
            match down.get(i) {
                Some(Position::One(i)) if trivial.contains_key(i) => {
                    inverse.push(rank3 + trivial[i]);
                }
                Some(Position::One(_)) => {
                    inverse.push(counter);
                    counter += 1;
                }
                Some(Position::Many(v)) => {
                    let at = groups.iter().rposition(|g| g == v).expect("a group");
                    inverse.push(rank3 + at);
                }
                None => raise(ErrorKind::KeyError, "None"),
            }
        }
        let p = perm::invert(&inverse);
        return if short.is_empty() {
            permute_dims(e, p)
        } else {
            permute_dims(&diagonal(e, short), p)
        };
    }
    match e.cls() {
        C::ArrayAdd => array_add(
            e.args()
                .iter()
                .map(|a| diagonal(a, groups.clone()))
                .collect(),
        ),
        C::ArrayDiagonal => {
            // _flatten
            let mut all = index_groups(e);
            all.extend(outer_to_inner(e, &groups));
            diagonal(e.arg(0), all)
        }
        C::PermuteDims => {
            let p = permutation_of(e);
            let back = moved(&groups, |j| p[j]);
            let free = (0..get_rank(e)).filter(|i| !groups.iter().any(|g| g.contains(i)));
            let free: Vec<usize> = free.map(|i| p[i]).collect();
            let mut sorted = free.clone();
            sorted.sort_unstable();
            let place = |i: &usize| sorted.binary_search(i).expect("one of them");
            let mut new: Vec<usize> = free.iter().map(place).collect();
            let shift = new.len();
            new.extend((0..back.len()).map(|i| i + shift));
            permute_dims(&diagonal(e.arg(0), back), new)
        }
        _ if is_zero(e) => zero_array(known_shape(node)),
        _ => diagonal_node(e, groups, false),
    }
}

/// How far the free axes of a contraction (or diagonal) move for those that
/// are contracted before them.
fn shifts(e: &Expr) -> Vec<usize> {
    let mut inner = index_groups(e).concat();
    inner.sort_unstable();
    let outer_rank = get_subrank(e).saturating_sub(inner.len());
    let mut out = Vec::new();
    let (mut counter, mut pointer) = (0, 0);
    for _ in 0..outer_rank {
        while pointer < inner.len() && counter >= inner[pointer] {
            counter += 1;
            pointer += 1;
        }
        out.push(pointer);
        counter += 1;
    }
    out
}

// ---------------------------------------------------------------------------
// ArrayContraction

/// `ArrayContraction._push_indices_up(contraction_indices, i)`.
struct Up {
    gone: Vec<usize>,
}

impl Up {
    fn new(groups: &Groups) -> Up {
        let mut gone = groups.concat();
        gone.sort_unstable();
        Up { gone }
    }

    /// The axis of the contraction, `None` for one that is contracted.
    fn at(&self, j: usize) -> Option<usize> {
        let below = self.gone.partition_point(|g| *g < j);
        // An axis in two groups counts twice, so SymPy can get a negative one.
        let up = || {
            j.checked_sub(below)
                .unwrap_or_else(|| not_ported("ArrayContraction._push_indices_up: a negative axis"))
        };
        (self.gone.get(below) != Some(&j)).then(up)
    }

    fn groups(&self, groups: &[Vec<usize>]) -> Groups {
        let at = |j: &usize| {
            self.at(*j)
                .unwrap_or_else(|| raise(ErrorKind::TypeError, "a contracted axis"))
        };
        groups.iter().map(|g| g.iter().map(at).collect()).collect()
    }
}

/// `ArrayContraction._push_indices_down(contraction_indices, i)`.
fn contraction_down(groups: &Groups) -> impl Fn(usize) -> usize + use<> {
    let mut gone = groups.concat();
    gone.sort_unstable();
    let Some(last) = gone.last() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let free: Vec<usize> = (0..last + 2).filter(|i| !gone.contains(i)).collect();
    move |j| match free.get(j) {
        Some(i) => *i,
        None => j + free[free.len() - 1] - free.len() + 1,
    }
}

/// `_sort_contraction_indices(contraction_indices)`.
fn sort_groups(groups: Groups) -> Groups {
    let mut groups = sorted_groups(groups);
    if groups.iter().any(Vec::is_empty) {
        value_error("min() iterable argument is empty");
    }
    groups.sort_by_key(|g| g[0]);
    groups
}

/// `ArrayContraction._validate(expr, *contraction_indices)`.
fn validate_contraction(shape: &[Expr], groups: &Groups) {
    for g in groups {
        let mut sizes = HashSet::new();
        for j in g {
            let Some(n) = shape.get(*j) else {
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            if *n != s::negative_one() {
                sizes.insert(n);
            }
        }
        if sizes.len() != 1 {
            value_error("contracting indices of different dimensions");
        }
    }
}

/// `ArrayContraction(expr, *contraction_indices)`.
pub(crate) fn contraction_node(e: &Expr, groups: Groups) -> Expr {
    let groups = sort_groups(groups);
    check_subranks(e);
    if let Some(shape) = get_shape(e) {
        validate_contraction(&shape, &groups);
    }
    with_groups(C::ArrayContraction, e, groups)
}

/// `_array_contraction(expr, *contraction_indices)`.
pub(crate) fn contraction(e: &Expr, groups: Groups) -> Expr {
    canonical_contraction(&contraction_node(e, groups))
}

/// `ArrayContraction._canonicalize()`.
fn canonical_contraction(node: &Expr) -> Expr {
    let mut e = node.arg(0).clone();
    let mut groups = index_groups(node);
    if groups.is_empty() {
        return e;
    }
    if e.is_cls(C::ArrayContraction) {
        // _flatten
        let mut all = index_groups(&e);
        all.extend(outer_to_inner(&e, &groups));
        return contraction(e.arg(0), all);
    }
    if is_zero(&e) {
        let gone = groups.concat();
        let shape = known_shape(&e).into_iter().enumerate();
        let kept = shape.filter(|(i, _)| !gone.contains(i));
        return zero_array(kept.map(|(_, n)| n).collect());
    }
    if e.is_cls(C::PermuteDims) {
        let p = permutation_of(&e);
        let new_groups = moved(&groups, |j| p[j]);
        let up = Up::new(&new_groups);
        let new_p = p.iter().filter_map(|i| up.at(*i)).collect();
        return permute_dims(&contraction(e.arg(0), new_groups), new_p);
    }
    if e.is_cls(C::ArrayTensorProduct) {
        (e, groups) = sort_fully_contracted(&e, groups);
        (e, groups) = lower_to_addends(&e, groups);
        if groups.is_empty() {
            return e;
        }
    }
    if e.is_cls(C::ArrayDiagonal) {
        return contracted_diagonal(&e, &groups);
    }
    if e.is_cls(C::ArrayAdd) {
        let args = e.args().iter();
        return array_add(args.map(|a| contraction(a, groups.clone())).collect());
    }
    // Check single index contractions on 1-dimensional axes:
    let shape = known_shape(&e);
    groups.retain(|g| g.len() > 1 || !is_one(&shape[g[0]]));
    if groups.is_empty() {
        return e;
    }
    contraction_node(&e, groups)
}

/// `_convert_outer_indices_to_inner_indices(expr, *outer)`.
fn outer_to_inner(e: &Expr, outer: &Groups) -> Groups {
    let shifts = shifts(e);
    moved(outer, |j| match shifts.get(j) {
        Some(n) => n + j,
        None => raise(ErrorKind::IndexError, "list index out of range"),
    })
}

/// `_sort_fully_contracted_args(expr, contraction_indices)`.
fn sort_fully_contracted(e: &Expr, groups: Groups) -> (Expr, Groups) {
    use crate::compare::{default_sort_key, key_lt};
    if get_shape(e).is_none() {
        return (e.clone(), groups);
    }
    let cumul = cumulated(&get_subranks(e));
    let gone: HashSet<usize> = groups.concat().into_iter().collect();
    let args = e.args();
    let (mut full, rest): (Vec<usize>, Vec<usize>) =
        (0..args.len()).partition(|i| (cumul[*i]..cumul[*i + 1]).all(|j| gone.contains(&j)));
    let keys: BTreeMap<usize, _> = full
        .iter()
        .map(|i| (*i, default_sort_key(&args[*i], None)))
        .collect();
    full.sort_by(|a, b| {
        if key_lt(&keys[a], &keys[b]) {
            std::cmp::Ordering::Less
        } else if key_lt(&keys[b], &keys[a]) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    full.extend(rest);
    let new_args = full.iter().map(|i| args[*i].clone()).collect();
    let axes: Vec<usize> = full.iter().flat_map(|i| cumul[*i]..cumul[*i + 1]).collect();
    let axes = perm::invert(&axes);
    let groups = sort_groups(moved(&groups, |j| axes[j]));
    (tensor_product(new_args), groups)
}

/// `_lower_contraction_to_addends(expr, contraction_indices)`.
fn lower_to_addends(e: &Expr, groups: Groups) -> (Expr, Groups) {
    if e.is_cls(C::ArrayAdd) {
        raise(ErrorKind::NotImplementedError, "");
    }
    if !e.is_cls(C::ArrayTensorProduct) {
        return (e.clone(), groups);
    }
    let cumul = cumulated(&get_subranks(e));
    let args = e.args();
    let mut remaining = Groups::new();
    let mut lowered: Vec<Groups> = vec![vec![]; args.len()];
    let mut gone = HashSet::new();
    for g in &groups {
        let at = (0..args.len()).find(|j| {
            args[*j].is_cls(C::ArrayAdd) && g.iter().all(|k| (cumul[*j]..cumul[*j + 1]).contains(k))
        });
        match at {
            Some(j) => {
                lowered[j].push(g.iter().map(|k| k - cumul[j]).collect());
                gone.extend(g.iter().copied());
            }
            None => remaining.push(g.clone()),
        }
    }
    if remaining.len() == groups.len() {
        return (e.clone(), groups);
    }
    let shift = |j: usize| (0..=j).filter(|i| gone.contains(i)).count();
    let remaining = moved(&remaining, |j| j - shift(j));
    let args = args.iter().zip(lowered);
    let e = tensor_product(args.map(|(a, g)| contraction(a, g)).collect());
    (e, remaining)
}

/// `_ArrayContraction_denest_ArrayDiagonal(expr, *contraction_indices)`.
fn contracted_diagonal(e: &Expr, groups: &Groups) -> Expr {
    let mut diagonals: Vec<Option<Vec<usize>>> = index_groups(e).into_iter().map(Some).collect();
    let down = positions(get_rank(e.arg(0)), &index_groups(e));
    let mut new_groups = Groups::new();
    for g in groups {
        let g: Vec<usize> = g.iter().flat_map(|j| down[*j].axes()).collect();
        let mut ind = g.clone();
        for d in &mut diagonals {
            if let Some(axes) = d
                && g.iter().any(|i| axes.contains(i))
            {
                ind.append(axes);
                *d = None;
            }
        }
        ind.sort_unstable();
        ind.dedup();
        new_groups.push(ind);
    }
    let left: Groups = diagonals.into_iter().flatten().collect();
    let new_diagonals = Up::new(&new_groups).groups(&left);
    diagonal(&contraction(e.arg(0), new_groups), new_diagonals)
}

/// `ArrayContraction.flatten_contraction_of_diagonal()`.
pub(crate) fn flatten_contraction_of_diagonal(e: &Expr) -> Expr {
    let d = e.arg(0);
    if !d.is_cls(C::ArrayDiagonal) {
        return e.clone();
    }
    // (_push_indices_down takes three arguments, and is given two)
    raise(
        ErrorKind::TypeError,
        "ArrayDiagonal._push_indices_down() missing 1 required positional argument: 'rank'",
    )
}

/// `ArrayContraction.sort_args_by_name()`.
pub(crate) fn sort_args_by_name(e: &Expr) -> Expr {
    let product = e.arg(0);
    if !product.is_cls(C::ArrayTensorProduct) {
        return e.clone();
    }
    let args = product.args();
    let mut sorted: Vec<(usize, Expr)> = args.iter().cloned().enumerate().collect();
    let keys: Vec<_> = args
        .iter()
        .map(|a| crate::compare::default_sort_key(a, None))
        .collect();
    sorted.sort_by(|(a, _), (b, _)| {
        use crate::compare::key_lt;
        if key_lt(&keys[*a], &keys[*b]) {
            std::cmp::Ordering::Less
        } else if key_lt(&keys[*b], &keys[*a]) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let place = |i: usize| {
        sorted
            .iter()
            .position(|(j, _)| *j == i)
            .expect("one of them")
    };
    let mapping = axes_of(&get_subranks(e));
    let tp = tensor_product(sorted.iter().map(|(_, a)| a.clone()).collect());
    let cumul = cumulated(&get_subranks(&tp));
    let groups = moved(&index_groups(e), |j| {
        let (arg, k) = mapping[j];
        cumul[place(arg)] + k
    });
    contraction(&tp, groups)
}

/// `ArrayContraction._get_contraction_links()`: `{arg: {place: (arg,
/// place)}}` of the axes that are contracted in pairs.
pub(crate) type Links = Vec<(usize, Vec<(usize, (usize, usize))>)>;

pub(crate) fn contraction_links(e: &Expr) -> Links {
    let mapping = axes_of(&get_subranks(e));
    let mut out: Links = Vec::new();
    let mut put = |at: (usize, usize), to: (usize, usize)| {
        let i = match out.iter().position(|(k, _)| *k == at.0) {
            Some(i) => i,
            None => {
                out.push((at.0, vec![]));
                out.len() - 1
            }
        };
        out[i].1.push((at.1, to));
    };
    for g in index_groups(e) {
        if let [a, b] = g.as_slice() {
            put(mapping[*a], mapping[*b]);
            put(mapping[*b], mapping[*a]);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// func(*args) and doit

/// `cls(*args)`.
pub(crate) fn construct(cls: C, args: &[Expr]) -> Expr {
    let group = |g: &Expr| -> Vec<usize> { g.args().iter().map(axis).collect() };
    match (cls, args) {
        (C::ArraySymbol, [name, shape]) => array_symbol(name, shape.args().to_vec()),
        (C::ArrayElement, [name, indices]) => array_element(name, indices.args().to_vec()),
        (C::ZeroArray, _) => zero_array(args.to_vec()),
        (C::OneArray, _) => one_array(args.to_vec()),
        (C::ArrayTensorProduct, _) => tensor_product_node(args.to_vec()),
        (C::ArrayAdd, _) => add_node(args.to_vec()),
        (C::PermuteDims, [e, p]) => match p.permutation() {
            Some(p) => permute_dims_node(e, p.to_vec()),
            None => not_ported("PermuteDims.func with these args"),
        },
        (C::ArrayDiagonal, [e, groups @ ..]) => {
            diagonal_node(e, groups.iter().map(group).collect(), false)
        }
        (C::ArrayContraction, [e, groups @ ..]) => {
            contraction_node(e, groups.iter().map(group).collect())
        }
        (C::ArrayElementwiseApplyFunc, [f, e]) if f.is_cls(C::Lambda) => elementwise(f, e),
        (C::Reshape, [e, shape]) => reshape(e, shape.args().to_vec()),
        _ => not_ported("the func of an array expression with these args"),
    }
}

/// `e._canonicalize()`.
fn canonicalize(e: &Expr) -> Expr {
    match e.cls() {
        C::ArrayTensorProduct => tensor_product(e.args().to_vec()),
        C::ArrayAdd => array_add(e.args().to_vec()),
        C::PermuteDims => permute_dims(e.arg(0), permutation_of(e).to_vec()),
        C::ArrayDiagonal => canonical_diagonal(e),
        C::ArrayContraction => canonical_contraction(e),
        _ => attribute_error(e, "_canonicalize"),
    }
}

/// `e.doit(**hints)` of an array expression.
pub(crate) fn doit(e: &Expr, hints: &crate::functions::Hints) -> Expr {
    let deep = mex::is_deep(hints);
    if e.is_cls(C::Reshape) {
        let inner = if deep {
            e.arg(0).doit(hints)
        } else {
            e.arg(0).clone()
        };
        let shape = e.arg(1).args().to_vec();
        if mex::is_explicit(&inner) {
            not_ported("Reshape.doit of an explicit matrix");
        }
        return reshape(&inner, shape);
    }
    if !deep {
        return canonicalize(e);
    }
    let args: Vec<Expr> = e.args().iter().map(|a| a.doit(hints)).collect();
    canonicalize(&construct(e.cls(), &args))
}
