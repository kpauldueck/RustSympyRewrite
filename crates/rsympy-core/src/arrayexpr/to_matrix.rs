//! `sympy.tensor.array.expressions.from_array_to_matrix`: recognizes matrix
//! expressions in array expressions, and drops the axes of length one.

use std::collections::HashSet;

use super::edit::{Arg, Editor, product_of, split_multiple_contractions};
use super::*;
use crate::functions::Hints;

/// `isinstance(e, MatrixBase)`, for objects that are no arrays.
fn is_matrix(e: &Expr) -> bool {
    mex::is_matrix(e)
}

fn mat_shape(e: &Expr) -> [Expr; 2] {
    let (r, c) = mex::shape(e);
    [r, c]
}

fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

/// `e.T`.
fn attribute_t(e: &Expr) -> Expr {
    if !mex::is_matrix(e) && !mex::is_explicit(e) {
        attribute_error(e, "T");
    }
    mex::transpose_method(e)
}

fn transposed(e: &Expr) -> Expr {
    mex::others::transpose_node(e)
}

fn trace(e: &Expr) -> Expr {
    mex::others::trace_normalize(&mex::others::trace_node(e))
}

fn is_identity(e: &Expr) -> bool {
    matches!(e.cls(), C::Identity | C::GenericIdentity)
}

// ---------------------------------------------------------------------------
// _a2m_...: operations on what may or may not be a matrix

pub(super) fn a2m_tensor_product(args: Vec<Expr>) -> Expr {
    let (mut arrays, scalars): (Vec<Expr>, Vec<Expr>) = args
        .into_iter()
        .partition(|a| is_matrix(a) || is_array_expr(a) || is_codegen(a));
    let scalar = product_of(scalars);
    if arrays.is_empty() {
        return scalar;
    }
    if !is_one(&scalar) {
        if is_codegen(&arrays[0]) {
            arrays.insert(0, scalar);
        } else {
            arrays[0] = ops::mul(&arrays[0], &scalar);
        }
    }
    tensor_product(arrays)
}

fn a2m_add(args: Vec<Expr>) -> Expr {
    if args.iter().any(is_codegen) {
        array_add(args)
    } else {
        doit(&mex::mat_add(args))
    }
}

fn a2m_transpose(e: &Expr) -> Expr {
    if is_codegen(e) {
        permute_dims(e, vec![1, 0])
    } else {
        doit(&transposed(e))
    }
}

// ---------------------------------------------------------------------------
// _array2matrix

/// `_get_candidate_for_matmul_from_contraction(scan_indices, args)`: the id
/// of the arg to multiply by, whether to transpose it, and the axis.
fn matmul_candidate(scan: &[i64], args: &[Arg]) -> Option<(usize, bool, i64)> {
    let mut candidate = None;
    let mut candidate_index = -1;
    let mut transpose = false;
    for a in args {
        if !is_matrix(a.element()) {
            continue;
        }
        for index in scan {
            if candidate_index != -1 && candidate_index != *index {
                continue;
            }
            if !a.has(Some(*index)) {
                continue;
            }
            if a.indices.iter().all(|i| *i == Some(*index)) {
                candidate = None;
                break;
            }
            if candidate.is_some() {
                candidate = None;
                break;
            }
            candidate = Some(a.id);
            candidate_index = *index;
            transpose = a.indices[1] == Some(*index);
        }
    }
    candidate.map(|id| (id, transpose, candidate_index))
}

/// `_support_function_tp1_recognize(contraction_indices, args)`: joins the
/// matrices that are contracted with each other into products and traces.
pub(super) fn recognize(groups: Groups, args: Vec<Expr>) -> Expr {
    if groups.is_empty() {
        return a2m_tensor_product(args);
    }
    let mut editor = Editor::new(&contraction(&tensor_product(args), groups));
    editor.track_permutation_start();
    while recognize_one(&mut editor) {}
    editor.refresh_indices();
    editor.into_array_contraction()
}

fn recognize_one(editor: &mut Editor) -> bool {
    for i in 0..editor.args.len() {
        let a = editor.args[i].clone();
        if !is_matrix(a.element()) {
            continue;
        }
        let (first, second) = (a.indices[0], a.indices[1]);
        let first_frequency = editor.count_args_with_index(first);
        let second_frequency = editor.count_args_with_index(second);
        if first.is_some() && first_frequency == 1 && first == second {
            editor.args[i].element = Some(trace(a.element()));
            editor.args[i].indices = vec![];
            return true;
        }
        let mut scan = Vec::new();
        if first_frequency == 2 {
            scan.extend(first);
        }
        if second_frequency == 2 {
            scan.extend(second);
        }
        let Some((id, transpose, found)) = matmul_candidate(&scan, &editor.args[i + 1..]) else {
            continue;
        };
        editor.track_permutation_merge(a.id, id);
        let candidate = editor.args[editor.place(id)].clone();
        let transpose1 = Some(found) == first;
        let (other, other_index) = if transpose {
            (transposed(candidate.element()), candidate.indices[0])
        } else {
            (candidate.element().clone(), candidate.indices[1])
        };
        let own = if transpose1 {
            transposed(a.element())
        } else {
            a.element().clone()
        };
        let mut element = ops::mul(&own, &other);
        editor.remove(id);
        let mut indices = vec![if transpose1 { second } else { first }, other_index];
        if indices[0] == indices[1] && indices[0].is_some() {
            element = trace(&element);
            indices = vec![];
        }
        editor.args[i] = editor.arg(element, Some(indices));
        return true;
    }
    false
}

/// `_array2matrix(expr)`.
pub(super) fn array2matrix(e: &Expr) -> Expr {
    match e.cls() {
        C::ZeroArray => match e.args() {
            [m, n] => mex::special::zero_matrix(m, n),
            _ => e.clone(),
        },
        C::ArrayTensorProduct => a2m_tensor_product(e.args().iter().map(array2matrix).collect()),
        C::ArrayContraction => contraction_to_matrix(e),
        C::ArrayDiagonal => {
            let mut p = diagonal(&array2matrix(e.arg(0)), index_groups(e));
            p = identify_hadamard_products(&p);
            if p.is_cls(C::ArrayDiagonal) {
                p = diagonal_to_diag_matrix(&p);
            }
            if p == *e { p } else { array2matrix(&p) }
        }
        C::PermuteDims => permuted_to_matrix(e),
        C::ArrayAdd => a2m_add(e.args().iter().map(array2matrix).collect()),
        C::ArrayElementwiseApplyFunc => {
            let f = e.arg(0);
            let inner = array2matrix(e.arg(1));
            if !is_matrix(&inner) {
                return elementwise(f, &inner);
            }
            if !is_1x1(&mat_shape(&inner)) {
                let d = lambda::variables(f).swap_remove(0);
                let wild = |name: &str| {
                    let exclude = vec![crate::basic::Pattern::Expr(d.clone())];
                    crate::symbol::wild_with(name, exclude, vec![], &[])
                };
                let (w, p) = (wild("w"), wild("p"));
                let pattern = ops::mul(&w, &ops::pow(&d, &p));
                if let Some(m) = lambda::expr(f).match_(&pattern) {
                    let get = |k: &Expr| m.get(k).expect("matched").clone();
                    let power = mex::hadamard::hadamard_power_new(&inner, &get(&p));
                    return ops::mul(&get(&w), &power);
                }
            }
            mex::others::elementwise(f, &inner)
        }
        C::ArrayElement => {
            let name = array2matrix(e.arg(0));
            let indices = e.arg(1).args();
            match indices {
                [i, j] if is_matrix(&name) => mex::others::matrix_element(&name, i, j),
                _ if is_matrix(&name) => raise(
                    ErrorKind::TypeError,
                    "MatrixElement.__new__() takes another number of positional arguments",
                ),
                _ => array_element(&name, indices.to_vec()),
            }
        }
        _ => e.clone(),
    }
}

fn contraction_to_matrix(e: &Expr) -> Expr {
    let e = flatten_contraction_of_diagonal(e);
    let e = identify_removable_identity_matrices(&e);
    let e = split_multiple_contractions(&e);
    let e = identify_hadamard_products(&e);
    if !e.is_cls(C::ArrayContraction) {
        return array2matrix(&e);
    }
    let inner = e.arg(0);
    let groups = index_groups(&e);
    let single = |i: usize, other: usize| {
        groups.as_slice() == [vec![i]] && {
            let shape = known_shape(inner);
            match shape.get(other) {
                Some(n) => is_one(n),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            }
        }
    };
    let mut inner = inner.clone();
    if groups == [vec![0], vec![1]] || single(0, 1) || single(1, 0) {
        let shape = known_shape(&inner);
        inner = array2matrix(&inner);
        if is_matrix(&inner) {
            let ones =
                |m: &Expr, n: &Expr| mex::special::one_matrix(vec![m.clone(), n.clone()], false);
            let left = ops::mul(&ones(&s::one(), &shape[0]), &inner);
            return ops::mul(&left, &ones(&shape[1], &s::one()));
        }
    }
    if inner.is_cls(C::ArrayTensorProduct) {
        let mut new = contraction(&array2matrix(&inner), groups);
        if !new.is_cls(C::ArrayContraction) {
            attribute_error(&new, "contraction_indices");
        }
        let groups = index_groups(&new);
        if get_subranks(&new).iter().any(|i| *i > 2) {
            let mut products: Vec<Vec<Expr>> = vec![vec![]];
            for a in e.arg(0).args() {
                let addends = match a.cls() {
                    C::ArrayAdd => a.args().to_vec(),
                    _ => vec![a.clone()],
                };
                products = products
                    .iter()
                    .flat_map(|p| {
                        addends.iter().map(move |a| {
                            let mut p = p.clone();
                            p.push(a.clone());
                            p
                        })
                    })
                    .collect();
            }
            let sum = array_add(products.into_iter().map(a2m_tensor_product).collect());
            new = contraction(&sum, groups.clone());
        }
        if new.is_cls(C::ArrayAdd) {
            return array2matrix(&new);
        }
        if !new.is_cls(C::ArrayContraction) {
            raise(ErrorKind::AssertionError, "");
        }
        return recognize(groups, new.arg(0).args().to_vec());
    }
    if is_codegen(&inner) {
        not_ported("_array2matrix of such a contraction (None in SymPy)");
    }
    let new = array2matrix(&inner);
    if !is_matrix(&new) {
        return contraction(&new, groups);
    }
    if groups != [vec![0, 1]] {
        raise(ErrorKind::AssertionError, "");
    }
    mex::others::trace_node(&new)
}

fn permuted_to_matrix(e: &Expr) -> Expr {
    let p = permutation_of(e);
    let inner = e.arg(0);
    if *p == [1, 0] {
        return a2m_transpose(&array2matrix(inner));
    }
    match inner.cls() {
        C::ArrayTensorProduct => {
            let places = perm::invert(p);
            let cumul = cumulated(&get_subranks(inner));
            let mut args = Vec::new(); // the scalars first
            let mut arrays = Vec::new();
            let mut new_p = Vec::new();
            for (i, a) in inner.args().iter().enumerate() {
                let pos = &places[cumul[i]..cumul[i + 1]];
                if pos.is_empty() {
                    args.push(array2matrix(a));
                } else if is_sorted(pos) {
                    arrays.push(array2matrix(a));
                    new_p.extend_from_slice(pos);
                } else if pos.len() == 2 {
                    arrays.push(a2m_transpose(&array2matrix(a)));
                    new_p.extend(pos.iter().rev());
                } else {
                    raise(ErrorKind::NotImplementedError, "");
                }
            }
            args.append(&mut arrays);
            permute_dims(&a2m_tensor_product(args), perm::invert(&new_p))
        }
        C::ArrayContraction => {
            let lines = array2matrix(inner);
            if !lines.is_cls(C::ArrayTensorProduct) {
                return permute_dims(&lines, p.to_vec());
            }
            let n = lines.args().len();
            let mut p = p.to_vec();
            p.extend(p.len()..2 * n);
            let mut args = Vec::new();
            for i in 0..n {
                let (p1, p2) = (p[2 * i], p[2 * i + 1]);
                if p1 / 2 != p2 / 2 {
                    return permute_dims(&lines, p);
                }
                let Some(a) = lines.args().get(p1 / 2) else {
                    raise(ErrorKind::IndexError, "tuple index out of range");
                };
                args.push(if p1 > p2 { a2m_transpose(a) } else { a.clone() });
            }
            a2m_tensor_product(args)
        }
        _ => e.clone(),
    }
}

// ---------------------------------------------------------------------------
// _remove_trivial_dims

/// `convert_array_to_matrix(expr)`.
pub(crate) fn convert_array_to_matrix(e: &Expr) -> Expr {
    remove_trivial_dims(&array2matrix(e)).0
}

/// `_remove_trivial_dims(expr)`: without the axes of length one that can go,
/// and which ones went.
pub(crate) fn remove_trivial_dims(e: &Expr) -> (Expr, Vec<usize>) {
    match e.cls() {
        C::ArrayTensorProduct => trivial_of_product(e),
        C::ArrayAdd => {
            let (args, removed): (Vec<Expr>, Vec<Vec<usize>>) =
                e.args().iter().map(remove_trivial_dims).unzip();
            let shapes: HashSet<_> = args.iter().map(get_shape).collect();
            if shapes.len() > 1 {
                return (e.clone(), vec![]);
            }
            let first = removed.into_iter().next().expect("a sum has args");
            (a2m_add(args), first)
        }
        C::PermuteDims => {
            let (inner, gone) = remove_trivial_dims(e.arg(0));
            let p = permutation_of(e);
            let inverse = perm::invert(p);
            let shift = |e: usize| (0..=e).filter(|i| gone.contains(i)).count();
            let mut removed: Vec<usize> = gone.iter().map(|i| inverse[*i]).collect();
            let kept = p.iter().filter(|e| !gone.contains(e));
            let new_p = kept.map(|e| e - shift(*e)).collect();
            let mut new = permute_dims(&inner, new_p);
            removed.sort_unstable();
            if new != *e {
                let removed2;
                (new, removed2) = remove_trivial_dims(&array2matrix(&new));
                removed = combine_removed(removed, removed2);
            }
            (new, removed)
        }
        C::ArrayContraction => trivial_of_contraction(e),
        C::ArrayDiagonal => trivial_of_diagonal(e),
        C::ElementwiseApplyFunction => {
            let (inner, mut removed) = remove_trivial_dims(e.arg(1));
            if is_1x1(&own_shape(&inner).expect("a shape")) {
                removed.extend([0, 1]);
                return (lambda::call(e.arg(0), &[inner]), removed);
            }
            (mex::others::elementwise(e.arg(0), &inner), vec![])
        }
        C::ArrayElementwiseApplyFunc => {
            let (inner, removed) = remove_trivial_dims(e.arg(1));
            (elementwise(e.arg(0), &inner), removed)
        }
        _ => (e.clone(), vec![]),
    }
}

/// `e.shape[i]`.
fn size(e: &Expr, i: usize) -> Expr {
    match own_shape(e).and_then(|v| v.into_iter().nth(i)) {
        Some(n) => n,
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

fn trivial_of_product(e: &Expr) -> (Expr, Vec<usize>) {
    let args = e.args();
    let ranks: Vec<usize> = args.iter().map(get_rank).collect();
    let cumul = cumulated(&ranks);
    let mut removed: Vec<usize> = Vec::new();
    let mut new: Vec<Expr> = Vec::new();
    // a vector that waits for another one of its length
    let mut pending: Option<(Expr, usize)> = None;
    for (i, a) in args.iter().enumerate() {
        let axes = cumul[i]..cumul[i + 1];
        if a.is_cls(C::OneArray) {
            removed.extend(axes);
            continue;
        }
        if !is_matrix(a) {
            let (a, gone) = remove_trivial_dims(a);
            removed.extend(gone);
            new.push(a);
            continue;
        }
        let shape = mat_shape(a);
        if is_1x1(&shape) {
            if mex::is_identity(a) == Some(true) {
                // drop the identity matrices of size one
                removed.extend(axes);
                continue;
            }
            let (a, _) = remove_trivial_dims(a);
            match new.last_mut() {
                Some(last) if known_shape(last).iter().any(is_one) => {
                    *last = if is_one(&size(last, 1)) {
                        ops::mul(last, &a)
                    } else {
                        ops::mul(&a, last)
                    };
                    removed.extend(axes);
                }
                _ => new.push(a),
            }
        } else if shape.iter().any(is_one) {
            let k = shape.iter().find(|n| !is_one(n)).expect("not 1x1").clone();
            match &pending {
                Some((length, prev_i)) if *length == k => {
                    // two vectors: their outer product
                    let prev_i = *prev_i;
                    let last = new.last_mut().expect("the one that waits");
                    let (prev, d1) = if is_one(&size(last, 0)) {
                        (a2m_transpose(last), cumul[prev_i])
                    } else {
                        (last.clone(), cumul[prev_i] + 1)
                    };
                    let (a, d2) = if is_one(&shape[1]) {
                        (a2m_transpose(a), cumul[i] + 1)
                    } else {
                        (a.clone(), cumul[i])
                    };
                    *last = ops::mul(&prev, &a);
                    pending = None;
                    removed.extend([d1, d2]);
                }
                _ => {
                    new.push(a.clone());
                    pending = Some((k, i));
                }
            }
        } else {
            new.push(a.clone());
            pending = None;
        }
    }
    let mut out = a2m_tensor_product(new);
    removed.sort_unstable();
    if out.is_cls(C::ArrayTensorProduct) {
        let (e, removed2) = trivial_matrices_rewrite(&out);
        out = e;
        removed = combine_removed(removed, removed2);
    }
    if out.is_cls(C::ArrayTensorProduct) {
        let (e, removed2) = trivial_kronecker_products(&out);
        out = e;
        removed = combine_removed(removed, removed2);
    }
    (out, removed)
}

/// `_find_trivial_matrices_rewrite(expr)`: puts the 1x1 matrices into a
/// product that has an inner axis of length one.
fn trivial_matrices_rewrite(e: &Expr) -> (Expr, Vec<usize>) {
    let mut trivial = Vec::new();
    let mut found: Option<(usize, Expr, Expr)> = None;
    let mut removed = Vec::new();
    let mut counter = 0;
    let mut args: Vec<Option<Expr>> = e.args().iter().cloned().map(Some).collect();
    for (i, a) in e.args().iter().enumerate() {
        if is_matrix(a) {
            if is_1x1(&mat_shape(a)) {
                trivial.push(a.clone());
                args[i] = None;
                removed.extend([counter, counter + 1]);
            } else if found.is_none() && a.is_cls(C::MatMul) {
                let factors = a.args();
                let at = factors
                    .iter()
                    .position(|f| is_matrix(f) && is_one(&mat_shape(f)[1]));
                if let Some(j) = at {
                    let product = |v: &[Expr]| mex::mat_mul(v.to_vec());
                    found = Some((i, product(&factors[..=j]), product(&factors[j + 1..])));
                }
            }
        }
        counter += get_rank(a);
    }
    let Some((at, first, second)) = found else {
        return (e.clone(), vec![]);
    };
    let middle = ops::mul(&first, &mex::mat_mul(trivial));
    args[at] = Some(doit(&ops::mul(&middle, &second)));
    (
        tensor_product(args.into_iter().flatten().collect()),
        removed,
    )
}

/// `_find_trivial_kronecker_products_broadcast(expr)`.
fn trivial_kronecker_products(e: &Expr) -> (Expr, Vec<usize>) {
    let mut new: Vec<Expr> = Vec::new();
    let mut removed: Vec<usize> = Vec::new();
    let mut count = 0;
    for a in e.args() {
        count += get_rank(a);
        let shape = known_shape(a);
        let start = count - shape.len();
        let last = new.last().map(known_shape);
        let kronecker =
            |a: &Expr, b: &Expr| mex::kronecker::kronecker_product_new(vec![a.clone(), b.clone()]);
        let broadcast = is_1x1(&shape)
            && last.as_ref().is_some_and(|l| !l.iter().any(is_one))
            && new.last().is_some_and(is_matrix)
            && is_matrix(a);
        if broadcast {
            let l = new.last_mut().expect("not empty");
            *l = kronecker(l, a);
            removed.extend(start..count);
        } else if !shape.iter().any(is_one) && last.is_some_and(|l| is_1x1(&l)) {
            let l = new.last_mut().expect("not empty");
            *l = kronecker(l, a);
            if shape.is_empty() {
                value_error("min() iterable argument is empty");
            }
            let before: Vec<usize> = (0..start).filter(|i| !removed.contains(i)).collect();
            removed.extend(&before[before.len().saturating_sub(2)..]);
        } else {
            new.push(a.clone());
        }
    }
    (tensor_product(new), removed)
}

fn trivial_of_contraction(e: &Expr) -> (Expr, Vec<usize>) {
    let (new, removed0) = contraction_to_diagonal(e);
    if new != *e {
        let (new, removed1) = remove_trivial_dims(&array2matrix(&new));
        return (new, combine_removed(removed0, removed1));
    }
    let (e, removed1) = remove_identity_matrices(e);
    if !e.is_cls(C::ArrayContraction) {
        let (e, removed2) = remove_trivial_dims(&e);
        return (e, combine_removed(removed1, removed2));
    }
    let (new, gone) = remove_trivial_dims(e.arg(0));
    let shift = |j: usize| (0..=j).filter(|i| gone.contains(i)).count();
    let groups = index_groups(&e);
    let kept = groups.iter().map(|g| {
        let kept = g.iter().filter(|j| !gone.contains(j));
        kept.map(|j| j - shift(*j)).collect::<Vec<usize>>()
    });
    let kept: Groups = kept.filter(|g| !g.is_empty()).collect();
    // the axes that are not contracted anyway
    let up = Up::new(&groups);
    let removed2 = gone.iter().filter_map(|i| up.at(*i)).collect();
    (contraction(&new, kept), combine_removed(removed1, removed2))
}

fn trivial_of_diagonal(e: &Expr) -> (Expr, Vec<usize>) {
    let (mut new, mut removed) = remove_trivial_dims(e.arg(0));
    let rank = get_rank(e.arg(0));
    let gone = removed.clone();
    let shift = |j: usize| (0..j).filter(|i| gone.contains(i)).count();
    let groups = index_groups(e);
    let mut kept_groups = Groups::new();
    for g in &groups {
        // (a diagonal with one axis left is still there)
        let kept: Vec<usize> = g.iter().copied().filter(|j| !removed.contains(j)).collect();
        kept_groups.push(kept);
    }
    for (g, kept) in groups.iter().zip(&kept_groups) {
        if kept.len() == 1 {
            removed.retain(|i| !g.contains(i));
        }
    }
    let kept_groups: Groups = moved(&kept_groups, |j| j - shift(j))
        .into_iter()
        .filter(|g| !g.is_empty())
        .collect();
    let at = positions(rank, &groups);
    let mut removed: Vec<usize> = removed
        .iter()
        .filter_map(|i| diagonal_up(&at, *i))
        .collect();
    removed.sort_unstable();
    removed.dedup();
    if !kept_groups.is_empty() {
        new = diagonal_with(&new, kept_groups, true);
    }
    if !new.is_cls(C::ArrayDiagonal) {
        return (new, removed);
    }
    let (new, removed2) = remove_diagonalized_identities(&new);
    (new, combine_removed(removed, removed2))
}

/// `_remove_diagonalized_identity_matrices(expr)`.
fn remove_diagonalized_identities(e: &Expr) -> (Expr, Vec<usize>) {
    let mut editor = Editor::new(e);
    let diagonals = editor.number_of_diagonal_indices() as i64;
    let mapping: Vec<Vec<usize>> = (1..=diagonals)
        .map(|i| {
            let with = editor.args.iter().filter(|a| a.has(Some(-i)));
            with.map(|a| a.id).collect()
        })
        .collect();
    let mut removed = Vec::new();
    for i in 0..editor.args.len() {
        let a = editor.args[i].clone();
        let Some(element) = &a.element else {
            continue;
        };
        if !is_identity(element) || !a.has(None) || !a.indices.iter().flatten().any(|i| *i < 0) {
            continue;
        }
        let diagonal = a.indices.iter().flatten().next().expect("one of them");
        let with = &mapping[(-1 - diagonal) as usize];
        let Some(other) = with.iter().find(|id| **id != a.id) else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        let at = editor.place(*other);
        let other = &editor.args[at];
        let Some(vector) = other.element.as_ref().filter(|x| is_matrix(x)) else {
            continue;
        };
        if !mat_shape(vector).iter().any(is_one) {
            continue;
        }
        let Some(free) = other.indices.iter().position(Option::is_none) else {
            continue;
        };
        let new = mex::others::diag_matrix(vector);
        editor.args[i].element = None;
        editor.args[at].element = Some(new);
        removed.push(editor.absolute_start(editor.args[at].id) + free);
    }
    editor.sweep();
    let at = positions(get_rank(e.arg(0)), &index_groups(e));
    let removed = removed
        .iter()
        .filter_map(|i| diagonal_up(&at, *i))
        .collect();
    (editor.into_array_contraction(), removed)
}

/// `_combine_removed(dim, removed1, removed2)`: the second ones are places
/// among what the first ones left.
pub(super) fn combine_removed(mut removed1: Vec<usize>, mut removed2: Vec<usize>) -> Vec<usize> {
    removed1.sort_unstable();
    removed2.sort_unstable();
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while j < removed2.len() {
        if i < removed1.len() && removed1[i] <= i + removed2[j] {
            out.push(removed1[i]);
            i += 1;
        } else {
            out.push(i + removed2[j]);
            j += 1;
        }
    }
    out.extend(&removed1[i..]);
    out
}

// ---------------------------------------------------------------------------
// diagonals

/// `_array_diag2contr_diagmatrix(expr)`: a diagonal over a vector is a
/// contraction with a diagonal matrix.
pub(super) fn diagonal_to_diag_matrix(e: &Expr) -> Expr {
    let has_expr = matches!(
        e.cls(),
        C::ArrayDiagonal | C::ArrayContraction | C::PermuteDims | C::Reshape
    );
    if !has_expr {
        attribute_error(e, "expr");
    }
    let product = e.arg(0);
    if !product.is_cls(C::ArrayTensorProduct) {
        return e.clone();
    }
    if !e.is_cls(C::ArrayDiagonal) {
        attribute_error(e, "diagonal_indices");
    }
    let mut args = product.args().to_vec();
    let mut diagonals: Vec<Option<Vec<usize>>> = index_groups(e).into_iter().map(Some).collect();
    let mapping = axes_of(&args.iter().map(get_subrank).collect::<Vec<_>>());
    let mut contracted: Vec<[(usize, usize); 2]> = Vec::new();
    let mut replaced = vec![false; args.len()];
    for d in &mut diagonals {
        let Some([a, b]) = d
            .as_deref()
            .map(|d| d.to_vec())
            .and_then(|d| <[usize; 2]>::try_from(d).ok())
        else {
            continue;
        };
        let ((outer1, inner1), (outer2, inner2)) = (mapping[a], mapping[b]);
        let (arg1, arg2) = (args[outer1].clone(), args[outer2].clone());
        if get_rank(&arg1) != 2 || get_rank(&arg2) != 2 {
            if replaced[outer1] || replaced[outer2] {
                *d = None;
            }
            continue;
        }
        let mut vector = |outer: usize, inner: usize, arg: &Expr, other: (usize, usize)| {
            let shape = known_shape(arg);
            if !is_one(&shape[1 - inner]) {
                return false;
            }
            let new = if is_one(&shape[inner]) {
                arg.clone()
            } else {
                mex::others::diag_matrix(arg)
            };
            args.push(new);
            contracted.push([other, (args.len() - 1, inner)]);
            args[outer] = one_array(vec![shape[1 - inner].clone()]);
            replaced[outer] = true;
            true
        };
        if vector(outer1, inner1, &arg1, (outer2, inner2))
            || vector(outer2, inner2, &arg2, (outer1, inner1))
        {
            *d = None;
        }
    }
    let cumul = cumulated(&args.iter().map(get_rank).collect::<Vec<_>>());
    let groups = contracted
        .iter()
        .map(|pair| pair.iter().map(|(a, b)| cumul[*a] + b).collect());
    let tc = contraction(&tensor_product(args), groups.collect());
    diagonal(&tc, diagonals.into_iter().flatten().collect())
}

/// `identify_hadamard_products(expr)`.
pub(crate) fn identify_hadamard_products(e: &Expr) -> Expr {
    let mut editor = Editor::new(e);
    // the args by the axes they have, if none is free
    let mut by_axes: Vec<(Vec<i64>, Vec<usize>)> = Vec::new();
    let mut count: HashMap<i64, usize> = HashMap::new();
    for a in &editor.args {
        for i in a.indices.iter().flatten() {
            *count.entry(*i).or_default() += 1;
        }
        if a.has(None) {
            continue;
        }
        let mut axes: Vec<i64> = a.indices.iter().flatten().copied().collect();
        axes.sort_unstable();
        axes.dedup();
        match by_axes.iter_mut().find(|(k, _)| *k == axes) {
            Some((_, v)) => v.push(a.id),
            None => by_axes.push((axes, vec![a.id])),
        }
    }
    let in_order = |a: &Arg| {
        let at = |i: &Option<i64>| i.map_or(0, |i| if i >= 0 { i } else { -1 - i });
        a.indices.is_sorted_by_key(at)
    };
    for (k, v) in &by_axes {
        let mut make_trace = false;
        if k.len() == 1
            && k[0] >= 0
            && by_axes.iter().filter(|(i, _)| i.contains(&k[0])).count() == 1
        {
            make_trace = true;
        } else if k.len() != 2 {
            continue;
        }
        if v.len() == 1 {
            continue;
        }
        let args: Vec<Arg> = v
            .iter()
            .map(|id| editor.args[editor.place(*id)].clone())
            .collect();
        let mut first = s::one();
        let mut factors = args.as_slice();
        if k.iter().all(|j| *j >= 0 && count[j] == v.len()) {
            // all of them are contracted with each other: a trace
            make_trace = true;
            first = args[0].element().clone();
            if !in_order(&args[0]) {
                first = attribute_t(&first);
            }
            factors = &args[1..];
        }
        let oriented = |a: &Arg| {
            if in_order(a) {
                a.element().clone()
            } else {
                transposed(a.element())
            }
        };
        let mut hp = mex::hadamard::hadamard_product(factors.iter().map(oriented).collect());
        let mut indices = args[0].indices.clone();
        if !in_order(&factors[0]) {
            indices.reverse();
        }
        if make_trace {
            hp = trace(&ops::mul(&first, &attribute_t(&hp)));
            indices = vec![];
        }
        let new = editor.arg(hp, Some(indices));
        editor.insert_after(args[0].id, new);
        for id in v {
            editor.remove(*id);
        }
    }
    editor.into_array_contraction()
}

// ---------------------------------------------------------------------------
// identity matrices

/// `identify_removable_identity_matrices(expr)`.
pub(crate) fn identify_removable_identity_matrices(e: &Expr) -> Expr {
    let mut editor = Editor::new(e);
    while remove_one_identity(&mut editor) {}
    editor.into_array_contraction()
}

fn remove_one_identity(editor: &mut Editor) -> bool {
    for i in 0..editor.args.len() {
        let a = editor.args[i].clone();
        let free = a.free_axes();
        if is_identity(a.element()) {
            let Some(ind) = a.indices.iter().flatten().next().copied() else {
                continue;
            };
            let counted = editor.count_args_with_index(Some(ind));
            if free > 0 {
                if counted == 1 {
                    // (SymPy puts a OneArray where an _ArgE has to be)
                    raise(
                        ErrorKind::AttributeError,
                        "'OneArray' object has no attribute 'element'",
                    );
                }
            } else if a.indices[0] == a.indices[1] && counted > 1 {
                editor.remove(a.id);
                return true;
            }
        } else if is_matrix(a.element()) && mex::asks::diagonal(a.element()) == Some(true) {
            if free > 0 || a.indices[0] != a.indices[1] {
                continue;
            }
            let ind = a.indices[0].expect("not free");
            if editor.count_args_with_index(Some(ind)) == 3 {
                let new = editor.new_contraction_index();
                let others: Vec<usize> = editor
                    .args
                    .iter()
                    .filter(|b| b.id != a.id)
                    .map(|b| b.id)
                    .collect();
                let at = editor.place(others[1]);
                for j in &mut editor.args[at].indices {
                    if *j == Some(ind) {
                        *j = Some(new);
                    }
                }
                editor.args[i].indices = vec![Some(ind), Some(new)];
                return true;
            }
        }
    }
    false
}

/// `remove_identity_matrices(expr)`.
pub(crate) fn remove_identity_matrices(e: &Expr) -> (Expr, Vec<usize>) {
    let mut editor = Editor::new(e);
    let rank = get_rank(e);
    let free = cumulated(&editor.args.iter().map(Arg::free_axes).collect::<Vec<_>>());
    let free_of: HashMap<usize, usize> = editor
        .args
        .iter()
        .zip(&free)
        .map(|(a, i)| (a.id, *i))
        .collect();
    let mut removed: Vec<usize> = Vec::new();
    // (the axis that goes, the contraction, the indices of the arg)
    let mut pairs: Vec<(usize, i64, Vec<Option<i64>>)> = Vec::new();
    // SymPy looks the places up by the last arg of the loop
    let mut last_id = None;
    for ind in 0..editor.contractions as i64 {
        let args: Vec<Arg> = editor
            .args
            .iter()
            .filter(|a| a.has(Some(ind)))
            .cloned()
            .collect();
        let of_identity = |a: &Arg| a.element.as_ref().is_some_and(is_identity);
        let (identities, others): (Vec<Arg>, Vec<Arg>) = args.into_iter().partition(of_identity);
        if identities.is_empty() || others.len() != 1 {
            continue;
        }
        let other = &others[0];
        last_id = Some(other.id);
        if identities.iter().any(|a| !a.has(None)) {
            continue;
        }
        for a in &identities {
            let at = editor.place(a.id);
            editor.args[at].element = None;
            let start = free_of[&a.id];
            removed.extend(start..start + a.free_axes());
        }
        let last = removed.pop().expect("an identity has a free axis");
        pairs.push((last, ind, other.indices.clone()));
        let at = editor.place(other.id);
        for i in &mut editor.args[at].indices {
            *i = i.filter(|i| *i != ind);
        }
    }
    removed.sort_unstable();
    let shift = |j: usize| (0..=j).filter(|i| removed.contains(i)).count();
    let mut permutation_map: HashMap<usize, usize> = HashMap::new();
    for (last, ind, indices) in &pairs {
        let start = free_of[&last_id.expect("not empty")];
        let mut at = (0..indices.len()).filter(|i| indices[*i] == Some(*ind));
        let (Some(i), None) = (at.next(), at.next()) else {
            raise(ErrorKind::AssertionError, "");
        };
        permutation_map.insert(start + i, *last);
    }
    editor.sweep();
    let new = editor.into_array_contraction();
    let mut p = Vec::new();
    let (mut counter, mut counter2) = (0, 0);
    let targets: HashSet<usize> = permutation_map.values().copied().collect();
    for j in 0..rank {
        if removed.contains(&j) {
            continue;
        }
        match permutation_map.get(&counter2) {
            Some(target) => p.push(target - shift(*target)),
            None => {
                while targets.contains(&counter) {
                    counter += 1;
                }
                p.push(counter);
                counter += 1;
            }
        }
        counter2 += 1;
    }
    let mut seen = p.clone();
    seen.sort_unstable();
    if seen.iter().enumerate().any(|(i, j)| i != *j) {
        not_ported("remove_identity_matrices with axes that make no permutation");
    }
    (permute_dims(&new, perm::invert(&p)), removed)
}

/// `_array_contraction_to_diagonal_multiple_identity(expr)`.
pub(crate) fn contraction_to_diagonal(e: &Expr) -> (Expr, Vec<usize>) {
    let mut editor = Editor::new(e);
    editor.track_permutation_start();
    let mut removed: Vec<usize> = Vec::new();
    let mut diagonals = 0;
    for i in 0..editor.contractions as i64 {
        let with: Vec<Arg> = editor
            .args
            .iter()
            .filter(|a| a.has(Some(i)))
            .cloned()
            .collect();
        let of_identity = |a: &Arg| a.element.as_ref().is_some_and(is_identity);
        let (identities, args): (Vec<Arg>, Vec<Arg>) = with.into_iter().partition(of_identity);
        if identities.is_empty() || args.len() + identities.len() < 3 {
            continue;
        }
        diagonals += 1;
        let new = -diagonals;
        let first = &identities[0];
        if !first.has(None) {
            continue;
        }
        let free = editor.absolute_free_range(first.id).start;
        let track = editor.track.as_mut().expect("started");
        track.last_mut().expect("the diagonals").push(free as i64);
        let at = editor.place(first.id);
        editor.args[at].element = None;
        for a in &identities[1..] {
            let at = editor.place(a.id);
            editor.args[at].element = None;
            removed.extend(editor.absolute_free_range(a.id));
        }
        for a in &args {
            let at = editor.place(a.id);
            for j in &mut editor.args[at].indices {
                if *j == Some(i) {
                    *j = Some(new);
                }
            }
        }
    }
    let track = editor.track.take().expect("started");
    let gone = |j: usize| editor.args.get(j).is_some_and(|a| a.element.is_none());
    let track: Vec<Vec<i64>> = track
        .into_iter()
        .enumerate()
        .filter(|(j, _)| !gone(*j))
        .map(|(_, t)| t)
        .collect();
    let mut used = track.concat();
    used.sort_unstable();
    used.dedup();
    let place = |j: &i64| used.binary_search(j).expect("one of them") as i64;
    editor.track = Some(
        track
            .iter()
            .map(|t| t.iter().map(place).collect())
            .collect(),
    );
    editor.sweep();
    (editor.into_array_contraction(), removed)
}
