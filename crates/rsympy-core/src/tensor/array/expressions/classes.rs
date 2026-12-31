//! `_CodegenArrayAbstract`: products, sums, permutations, diagonals and
//! contractions of arrays, and their canonical forms.

use super::*;
use crate::combinatorics::perm::{self, Af};
use crate::compare::{SortKey, default_sort_key, key_lt};
use rsympy_num::InOrder;

/// `e._canonicalize()`.
pub(crate) fn canonicalize(e: &Expr) -> Expr {
    match e.cls() {
        C::ArrayTensorProduct => canonical_product(e),
        C::ArrayAdd => canonical_add(e),
        C::PermuteDims => canonical_permutation(e),
        C::ArrayDiagonal => canonical_diagonal(e),
        C::ArrayContraction => canonical_contraction(e),
        _ => attribute_error(e, "_canonicalize"),
    }
}

/// `sorted(range(len(v)), key=...)` for keys that compare with `<`.
fn order_by<K>(keys: &[K], less: impl Fn(&K, &K) -> bool) -> Vec<usize> {
    let mut order: Vec<usize> = (0..keys.len()).collect();
    order.in_order_by(|a, b| {
        use std::cmp::Ordering::{Equal, Greater, Less};
        if less(&keys[*a], &keys[*b]) {
            Less
        } else if less(&keys[*b], &keys[*a]) {
            Greater
        } else {
            Equal
        }
    });
    order
}

fn flat(groups: &Groups) -> Vec<i64> {
    groups.concat()
}

fn range(from: i64, to: i64) -> Vec<i64> {
    (from..to).collect()
}

/// `_af_invert(v)` of positions.
pub fn af_invert(v: &[i64]) -> Af {
    let v: Af = v
        .iter()
        .map(|i| {
            // (a negative index counts from the end)
            let i = if *i < 0 { i + v.len() as i64 } else { *i };
            usize::try_from(i).unwrap_or(usize::MAX)
        })
        .collect();
    perm::invert(&v)
}

/// `p(i)` for a Permutation.
fn image(p: &[usize], i: i64) -> i64 {
    match usize::try_from(i).ok().and_then(|i| p.get(i)) {
        Some(k) => *k as i64,
        // (SymPy's check lets the size itself through)
        None if i == p.len() as i64 => raise(ErrorKind::IndexError, "list index out of range"),
        None => raise(
            ErrorKind::TypeError,
            format!(
                "{i} should be an integer between 0 and {}",
                p.len() as i64 - 1
            ),
        ),
    }
}

/// The array form of `e.permutation`.
pub fn permutation(e: &Expr) -> &[usize] {
    e.arg(1).permutation().expect("a Permutation")
}

/// `e.contraction_indices` or `e.diagonal_indices`.
pub fn groups(e: &Expr) -> Groups {
    e.args()[1..].iter().map(axes).collect()
}

/// `e.contraction_indices`.
pub(super) fn contraction_indices(e: &Expr) -> Groups {
    if !e.is_cls(C::ArrayContraction) {
        attribute_error(e, "contraction_indices");
    }
    groups(e)
}

fn total_shape(args: &[Expr]) -> Vec<Expr> {
    args.iter().flat_map(dims).collect()
}

// ---------------------------------------------------------------------------
// ArrayTensorProduct

/// `ArrayTensorProduct(*args)`.
pub fn tensor_product_node(args: Vec<Expr>) -> Expr {
    for a in &args {
        get_rank(a);
    }
    raw(C::ArrayTensorProduct, args)
}

/// `_array_tensor_product(*args)`.
pub fn tensor_product(args: Vec<Expr>) -> Expr {
    canonical_product(&tensor_product_node(args))
}

fn canonical_product(e: &Expr) -> Expr {
    // _flatten
    let mut args: Vec<Expr> = Vec::new();
    for a in e.args() {
        if a.is_cls(C::ArrayTensorProduct) {
            args.extend_from_slice(a.args());
        } else {
            args.push(a.clone());
        }
    }
    let ranks: Vec<i64> = args.iter().map(get_rank).collect();
    let start = cumulative(&ranks);

    // Check if there are nested permutation and lift them up:
    let mut cycles: Vec<Vec<usize>> = Vec::new();
    for (i, a) in args.iter_mut().enumerate() {
        if a.is_cls(C::PermuteDims) {
            let shift = |k: usize| k + start[i] as usize;
            cycles.extend(
                perm::cyclic_form(permutation(a))
                    .into_iter()
                    .map(|c| c.into_iter().map(shift).collect()),
            );
            *a = a.arg(0).clone();
        }
    }
    if !cycles.is_empty() {
        let n: i64 = ranks.iter().sum();
        let p = perm::mul(
            &perm::identity(n as usize),
            &perm::from_cycles(&cycles, None),
        );
        return permute_dims(&tensor_product(args), &p);
    }

    if args.len() == 1 {
        return args.pop().expect("one");
    }

    // If any object is a ZeroArray, return a ZeroArray:
    if args.iter().any(is_zero) {
        return zero_array(total_shape(&args));
    }

    // If there are contraction objects inside, transform the whole
    // expression into `ArrayContraction`:
    let inner = |cls: C| -> Vec<Expr> {
        args.iter()
            .map(|a| if a.is_cls(cls) { a.arg(0) } else { a }.clone())
            .collect()
    };
    let inner_ranks = |cls: C| -> Vec<i64> {
        args.iter()
            .map(|a| {
                if a.is_cls(cls) {
                    get_subrank(a)
                } else {
                    get_rank(a)
                }
            })
            .collect()
    };
    let shifted = |cls: C, start: &[i64]| -> Groups {
        args.iter()
            .enumerate()
            .filter(|(_, a)| a.is_cls(cls))
            .flat_map(|(i, a)| {
                groups(a)
                    .into_iter()
                    .map(move |g| g.into_iter().map(|k| start[i] + k).collect())
            })
            .collect()
    };
    if args.iter().any(|a| a.is_cls(C::ArrayContraction)) {
        let start = cumulative(&inner_ranks(C::ArrayContraction));
        let tp = tensor_product(inner(C::ArrayContraction));
        return contraction(&tp, &shifted(C::ArrayContraction, &start));
    }

    if args.iter().any(|a| a.is_cls(C::ArrayDiagonal)) {
        let start = cumulative(&args.iter().map(get_rank).collect::<Vec<_>>());
        let mut inverse = Vec::new();
        let mut last = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let rank = get_rank(a);
            let i2 = if a.is_cls(C::ArrayDiagonal) {
                a.args().len() as i64 - 1
            } else {
                0
            };
            inverse.extend(range(start[i], start[i] + rank - i2));
            last.extend(range(start[i] + rank - i2, start[i] + rank));
        }
        inverse.extend(last);
        let start2 = cumulative(&inner_ranks(C::ArrayDiagonal));
        let tp = tensor_product(inner(C::ArrayDiagonal));
        return permute_dims(
            &diagonal(&tp, &shifted(C::ArrayDiagonal, &start2)),
            &af_invert(&inverse),
        );
    }

    tensor_product_node(args)
}

// ---------------------------------------------------------------------------
// ArrayAdd

/// `ArrayAdd(*args)`.
pub fn array_add_node(args: Vec<Expr>) -> Expr {
    let ranks: Vec<i64> = args.iter().map(get_rank).collect();
    if ranks.is_empty() || ranks.iter().any(|r| *r != ranks[0]) {
        raise(ErrorKind::ValueError, "summing arrays of different ranks");
    }
    let shapes: Vec<_> = args.iter().filter_map(shape).collect();
    if shapes.iter().any(|s| *s != shapes[0]) {
        raise(ErrorKind::ValueError, "mismatching shapes in addition");
    }
    raw(C::ArrayAdd, args)
}

/// `_array_add(*args)`.
pub fn array_add(args: Vec<Expr>) -> Expr {
    canonical_add(&array_add_node(args))
}

fn canonical_add(e: &Expr) -> Expr {
    let mut args: Vec<Expr> = Vec::new();
    for a in e.args() {
        if a.is_cls(C::ArrayAdd) {
            args.extend_from_slice(a.args());
        } else {
            args.push(a.clone());
        }
    }
    let first = get_shape(&args[0]);
    args.retain(|a| !is_zero(a));
    match args.len() {
        0 => zero_array(known(first)),
        1 => args.pop().expect("one"),
        _ => array_add_node(args),
    }
}

// ---------------------------------------------------------------------------
// PermuteDims

/// What `Permutation(p)` raises.
pub(crate) fn check_permutation(p: &[usize]) {
    if (1..p.len()).any(|i| p[..i].contains(&p[i])) {
        raise(ErrorKind::ValueError, "there were repeated elements.");
    }
    if (0..p.len()).any(|i| !p.contains(&i)) {
        let last = p.iter().max().expect("not empty");
        raise(
            ErrorKind::ValueError,
            format!("Integers 0 through {last} must be present."),
        );
    }
}

/// `PermuteDims(e, Permutation(p))`.
pub fn permute_dims_node(e: &Expr, p: &[usize]) -> Expr {
    check_permutation(p);
    if p.len() as i64 != get_rank(e) {
        raise(
            ErrorKind::ValueError,
            "Permutation size must be the length of the shape of expr",
        );
    }
    raw(
        C::PermuteDims,
        vec![e.clone(), perm::permutation(p.to_vec())],
    )
}

/// `_permute_dims(e, p)`.
pub fn permute_dims(e: &Expr, p: &[usize]) -> Expr {
    canonical_permutation(&permute_dims_node(e, p))
}

/// `PermuteDims._get_permutation_from_index_orders(old, new, dim)`, the
/// orders given as positions in some list of all the names.
pub fn permutation_from_orders<T: PartialEq>(old: &[T], new: &[T], dim: i64) -> Vec<i64> {
    let distinct = |v: &[T]| (0..v.len()).filter(|i| !v[..*i].contains(&v[*i])).count() as i64;
    let check = |ok: bool, message: &str| {
        if !ok {
            raise(ErrorKind::ValueError, message);
        }
    };
    check(
        distinct(new) == dim,
        "wrong number of indices in index_order_new",
    );
    check(
        distinct(old) == dim,
        "wrong number of indices in index_order_old",
    );
    check(
        new.iter().all(|i| old.contains(i)) && old.iter().all(|i| new.contains(i)),
        "index_order_new and index_order_old must have the same indices",
    );
    new.iter()
        .map(|i| old.iter().position(|j| j == i).expect("checked") as i64)
        .collect()
}

fn canonical_permutation(e: &Expr) -> Expr {
    let mut x = e.arg(0).clone();
    let mut p: Af = permutation(e).to_vec();
    if x.is_cls(C::PermuteDims) {
        p = perm::mul(&p, permutation(&x));
        x = x.arg(0).clone();
    }
    if x.is_cls(C::ArrayContraction) {
        (x, p) = denest_contraction(&x, p);
    }
    if x.is_cls(C::ArrayTensorProduct) {
        (x, p) = denest_product(&x, &p);
    }
    if is_zero(&x) {
        let shape = dims(&x);
        return zero_array(p.iter().map(|i| at(&shape, *i as i64)).collect());
    }
    if p.windows(2).all(|w| w[0] <= w[1]) {
        return x;
    }
    permute_dims_node(&x, &p)
}

/// `_PermuteDims_denestarg_ArrayTensorProduct(expr, permutation)`: the args
/// sorted by where their axes go.
fn denest_product(x: &Expr, p: &[usize]) -> (Expr, Af) {
    let image_form = perm::invert(p);
    let start = cumulative(&subranks(x));
    let slice = |i: usize| {
        let n = image_form.len();
        let (a, b) = (start[i] as usize, start[i + 1] as usize);
        image_form[a.min(n)..b.min(n)].to_vec()
    };
    let parts: Vec<Af> = (0..x.args().len()).map(slice).collect();
    let keys: Vec<Af> = parts
        .iter()
        .map(|c| {
            let mut c = c.clone();
            c.sort_unstable();
            c
        })
        .collect();
    let order = order_by(&keys, |a, b| a < b);
    let args = order.iter().map(|i| x.arg(*i).clone()).collect();
    let all: Af = order.iter().flat_map(|i| parts[*i].clone()).collect();
    (tensor_product(args), perm::invert(&all))
}

/// `_PermuteDims_denestarg_ArrayContraction(expr, permutation)`.
fn denest_contraction(x: &Expr, p: Af) -> (Expr, Af) {
    let inner = x.arg(0);
    if !inner.is_cls(C::ArrayTensorProduct) {
        return (x.clone(), p);
    }
    let args = inner.args();
    let ranks: Vec<i64> = args.iter().map(get_rank).collect();
    let contracted = groups(x);
    let taken = flat(&contracted);
    let start = cumulative(&ranks);

    // Spread the permutation in its array form across the args in the
    // corresponding tensor-product arguments with free indices:
    let image_form = perm::invert(&p);
    let mut counter = 0;
    let mut blocks_up: Vec<Vec<i64>> = Vec::new();
    for i in 0..ranks.len() {
        let mut current = Vec::new();
        for j in start[i]..start[i + 1] {
            if !taken.contains(&j) {
                let Some(k) = image_form.get(counter) else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                current.push(*k as i64);
                counter += 1;
            }
        }
        blocks_up.push(current);
    }

    // Get the map of axis repositioning for every argument of tensor-product:
    let index_blocks: Groups = (0..ranks.len())
        .map(|i| range(start[i], start[i + 1]))
        .collect();
    let up = push_up(&contracted, &index_blocks);
    let inverse = &image_form;
    let keys: Vec<Vec<i64>> = up
        .iter()
        .map(|b| b.iter().flatten().map(|j| image(inverse, *j)).collect())
        .collect();
    let order = order_by(&keys, |a, b| a < b);

    // Apply the args-level permutation to various elements:
    let all: Vec<i64> = order
        .iter()
        .flat_map(|i| index_blocks[*i].clone())
        .collect();
    let array_form = af_invert(&all);
    let new_args = order.iter().map(|i| args[*i].clone()).collect();
    let new_groups: Groups = contracted
        .iter()
        .map(|g| g.iter().map(|j| array_form[*j as usize] as i64).collect())
        .collect();
    let new_expr = contraction(&tensor_product(new_args), &new_groups);
    let all: Vec<i64> = order.iter().flat_map(|k| blocks_up[*k].clone()).collect();
    (new_expr, af_invert(&all))
}

/// `nest_permutation(e)`.
pub fn nest_permutation(e: &Expr) -> Expr {
    if !e.is_cls(C::PermuteDims) {
        return e.clone();
    }
    let (x, p) = (e.arg(0), permutation(e));
    match x.cls() {
        C::ArrayTensorProduct => {
            let (x, p) = sink_closed_cycles(x, p);
            permute_dims(&x, &p)
        }
        C::ArrayContraction => {
            // Invert tree hierarchy: put the contraction above.
            let cycles: Groups = perm::cyclic_form(p)
                .into_iter()
                .map(|c| c.into_iter().map(|i| i as i64).collect())
                .collect();
            let cycles: Vec<Af> = outer_to_inner(x, &cycles)
                .into_iter()
                .map(|c| c.into_iter().map(|i| i as usize).collect())
                .collect();
            let p = perm::from_cycles(&cycles, None);
            let new: Groups = groups(x)
                .iter()
                .map(|g| g.iter().map(|j| image(&p, *j)).collect())
                .collect();
            contraction(&permute_dims_node(x.arg(0), &p), &new)
        }
        C::ArrayAdd => array_add(x.args().iter().map(|a| permute_dims_node(a, p)).collect()),
        _ => e.clone(),
    }
}

/// `_check_if_there_are_closed_cycles(expr, permutation)`: cycles within one
/// factor go into it.
fn sink_closed_cycles(x: &Expr, p: &[usize]) -> (Expr, Af) {
    let mut args = x.args().to_vec();
    let start = cumulative(&subranks(x));
    let mut keep = Vec::new();
    for cycle in perm::cyclic_form(p) {
        let min = *cycle.iter().min().expect("two") as i64;
        let max = *cycle.iter().max().expect("two") as i64;
        match (0..start.len() - 1).find(|j| min >= start[*j] && max < start[*j + 1]) {
            Some(j) => {
                let local = cycle.iter().map(|k| k - start[j] as usize).collect();
                args[j] = permute_dims(&args[j], &perm::from_cycles(&[local], None));
            }
            None => keep.push(cycle),
        }
    }
    (
        tensor_product(args),
        perm::from_cycles(&keep, Some(p.len())),
    )
}

// ---------------------------------------------------------------------------
// ArrayDiagonal

/// An axis of a diagonal: one of the array, or the axes it joins.
#[derive(Clone, Debug, PartialEq)]
pub enum Position {
    Axis(i64),
    Joined(Vec<i64>),
}

/// The first half of `_get_positions_shape(shape, diagonal_indices)`.
fn positions(n: i64, diagonals: &Groups) -> Vec<Position> {
    (0..n)
        .filter(|i| !diagonals.iter().any(|g| g.contains(i)))
        .map(Position::Axis)
        .chain(diagonals.iter().map(|g| {
            // (shape[g[0]])
            if g.is_empty() || !(-n..n).contains(&g[0]) {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            Position::Joined(g.clone())
        }))
        .collect()
}

/// `ArrayDiagonal._push_indices_down(diagonal_indices, indices, rank)`.
pub(super) fn diagonal_down(
    diagonals: &Groups,
    indices: &[i64],
    rank: i64,
) -> Vec<Option<Position>> {
    let positions = positions(rank, diagonals);
    indices
        .iter()
        .map(|i| (*i < positions.len() as i64).then(|| at(&positions, *i)))
        .collect()
}

/// `ArrayDiagonal._push_indices_up(diagonal_indices, indices, rank)`.
pub(super) fn diagonal_up(diagonals: &Groups, indices: &[i64], rank: i64) -> Vec<Option<i64>> {
    let positions = positions(rank, diagonals);
    indices
        .iter()
        .map(|x| {
            let is = |p: &Position| match p {
                Position::Axis(i) => i == x,
                Position::Joined(v) => v.contains(x),
            };
            positions.iter().position(is).map(|i| i as i64)
        })
        .collect()
}

/// `ArrayDiagonal(e, *diagonal_indices)`; `trivial`: `allow_trivial_diags`.
pub fn diagonal_node(e: &Expr, diagonals: &[Vec<i64>], trivial: bool) -> Expr {
    let diagonals: Groups = diagonals
        .iter()
        .map(|g| {
            let mut g = g.clone();
            g.sort_unstable();
            g
        })
        .collect();
    if let Some(shape) = get_shape(e) {
        let error = |message: &str| raise(ErrorKind::ValueError, message);
        for g in &diagonals {
            if g.iter().any(|j| *j >= shape.len() as i64) {
                error("index is larger than expression shape");
            }
            let lengths: Vec<Expr> = g.iter().map(|j| at(&shape, *j)).collect();
            if lengths.is_empty() || lengths.iter().any(|n| *n != lengths[0]) {
                error("diagonalizing indices of different dimensions");
            }
            if !trivial && g.len() <= 1 {
                error("need at least two axes to diagonalize");
            }
            if g.windows(2).any(|w| w[0] == w[1]) {
                error("axis index cannot be repeated");
            }
        }
    }
    if diagonals.is_empty() {
        return e.clone();
    }
    let mut args = vec![e.clone()];
    args.extend(diagonals.iter().map(|g| ints(g)));
    raw(C::ArrayDiagonal, args)
}

/// `_array_diagonal(e, *diagonal_indices)`.
pub fn diagonal(e: &Expr, diagonals: &[Vec<i64>]) -> Expr {
    diagonal_with(e, diagonals, false)
}

pub(super) fn diagonal_with(e: &Expr, diagonals: &[Vec<i64>], trivial: bool) -> Expr {
    let d = diagonal_node(e, diagonals, trivial);
    if diagonals.is_empty() {
        return d;
    }
    canonical_diagonal(&d)
}

fn canonical_diagonal(e: &Expr) -> Expr {
    let x = e.arg(0);
    let diagonals = groups(e);
    if diagonals.iter().any(|g| g.len() == 1) {
        let short: Groups = diagonals.iter().filter(|g| g.len() > 1).cloned().collect();
        let rank1 = get_rank(e);
        let rank3 = rank1 - diagonals.len() as i64;
        let mut inverse = Vec::new();
        let mut counter = 0;
        for i in diagonal_down(&short, &range(0, rank1), get_rank(x)) {
            let group = match &i {
                Some(Position::Axis(a)) => diagonals.iter().rposition(|g| g.as_slice() == [*a]),
                Some(Position::Joined(v)) => diagonals.iter().rposition(|g| g == v),
                None => raise(ErrorKind::KeyError, "None"),
            };
            match group {
                Some(k) => inverse.push(rank3 + k as i64),
                None => {
                    inverse.push(counter);
                    counter += 1;
                }
            }
        }
        let p = af_invert(&inverse);
        return permute_dims(&diagonal(x, &short), &p);
    }
    match x.cls() {
        C::ArrayAdd => array_add(x.args().iter().map(|a| diagonal(a, &diagonals)).collect()),
        C::ArrayDiagonal => {
            let mut all = groups(x);
            all.extend(outer_to_inner(x, &diagonals));
            diagonal(x.arg(0), &all)
        }
        C::PermuteDims => {
            let p = permutation(x);
            let back: Groups = diagonals
                .iter()
                .map(|g| g.iter().map(|j| image(p, *j)).collect())
                .collect();
            let back_free: Vec<i64> = range(0, get_rank(x))
                .into_iter()
                .filter(|i| !diagonals.iter().any(|g| g.contains(i)))
                .map(|i| image(p, i))
                .collect();
            let mut sorted = back_free.clone();
            sorted.sort_unstable();
            let mut new: Af = back_free
                .iter()
                .map(|i| sorted.iter().position(|j| j == i).expect("there"))
                .collect();
            let shift = new.len();
            new.extend((0..back.len()).map(|i| i + shift));
            permute_dims(&diagonal(x.arg(0), &back), &new)
        }
        _ if is_zero(x) => {
            let shape = dims(x);
            let shape = positions(shape.len() as i64, &diagonals)
                .iter()
                .map(|p| match p {
                    Position::Axis(i) => at(&shape, *i),
                    Position::Joined(v) => at(&shape, v[0]),
                })
                .collect();
            zero_array(shape)
        }
        _ => diagonal_node(x, &diagonals, false),
    }
}

// ---------------------------------------------------------------------------
// ArrayContraction

/// `_sort_contraction_indices(pairing_indices)`.
fn sort_groups(groups: &[Vec<i64>]) -> Groups {
    let mut out: Groups = groups
        .iter()
        .map(|g| {
            let mut g = g.clone();
            g.sort_unstable();
            g
        })
        .collect();
    if out.iter().any(Vec::is_empty) {
        raise(ErrorKind::ValueError, "min() iterable argument is empty");
    }
    out.in_order_by_key(|g| g[0]);
    out
}

/// `ArrayContraction(e, *contraction_indices)`.
pub fn contraction_node(e: &Expr, contracted: &[Vec<i64>]) -> Expr {
    let contracted = sort_groups(contracted);
    if let Some(shape) = get_shape(e) {
        for g in &contracted {
            let mut lengths: Vec<Expr> = g.iter().map(|j| at(&shape, *j)).collect();
            lengths.retain(|n| *n != int(-1));
            if lengths.is_empty() || lengths.iter().any(|n| *n != lengths[0]) {
                raise(
                    ErrorKind::ValueError,
                    "contracting indices of different dimensions",
                );
            }
        }
    }
    let mut args = vec![e.clone()];
    args.extend(contracted.iter().map(|g| ints(g)));
    raw(C::ArrayContraction, args)
}

/// `_array_contraction(e, *contraction_indices)`.
pub fn contraction(e: &Expr, contracted: &[Vec<i64>]) -> Expr {
    canonical_contraction(&contraction_node(e, contracted))
}

fn canonical_contraction(e: &Expr) -> Expr {
    let mut x = e.arg(0).clone();
    let mut contracted = groups(e);
    if contracted.is_empty() {
        return x;
    }
    if x.is_cls(C::ArrayContraction) {
        let mut all = groups(&x);
        all.extend(outer_to_inner(&x, &contracted));
        return contraction(x.arg(0), &all);
    }
    if is_zero(&x) {
        let taken = flat(&contracted);
        let shape = dims(&x).into_iter().enumerate();
        let rest = shape.filter(|(i, _)| !taken.contains(&(*i as i64)));
        return zero_array(rest.map(|(_, n)| n).collect());
    }
    if x.is_cls(C::PermuteDims) {
        return contraction_of_permutation(&x, &contracted);
    }
    if x.is_cls(C::ArrayTensorProduct) {
        (x, contracted) = sort_fully_contracted(&x, contracted);
        (x, contracted) = lower_to_addends(x, contracted);
        if contracted.is_empty() {
            return x;
        }
    }
    if x.is_cls(C::ArrayDiagonal) {
        return contraction_of_diagonal(&x, &contracted);
    }
    if x.is_cls(C::ArrayAdd) {
        return array_add(
            x.args()
                .iter()
                .map(|a| contraction(a, &contracted))
                .collect(),
        );
    }
    // Check single index contractions on 1-dimensional axes:
    contracted.retain(|g| g.len() > 1 || !is_one(&at(&dims(&x), g[0])));
    if contracted.is_empty() {
        return x;
    }
    contraction_node(&x, &contracted)
}

/// `_push_indices_up(contraction_indices, indices)`: where axes are after
/// the contraction; `None` for those that are gone.
pub fn push_up(contracted: &Groups, indices: &[Vec<i64>]) -> Vec<Vec<Option<i64>>> {
    let mut taken = flat(contracted);
    taken.sort_unstable();
    let up =
        |j: &i64| (!taken.contains(j)).then(|| j - taken.iter().filter(|t| *t < j).count() as i64);
    indices.iter().map(|g| g.iter().map(up).collect()).collect()
}

/// `_push_indices_down(contraction_indices, indices)`: where axes were
/// before it.
pub fn push_down(contracted: &Groups, indices: &[Vec<i64>]) -> Groups {
    let taken = flat(contracted);
    let Some(last) = taken.iter().max() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let shifts: Vec<i64> = range(0, last + 2)
        .into_iter()
        .filter(|i| !taken.contains(i))
        .collect();
    let n = shifts.len() as i64;
    let down = |j: &i64| {
        if *j < n {
            at(&shifts, *j)
        } else {
            j + shifts[shifts.len() - 1] - n + 1
        }
    };
    indices
        .iter()
        .map(|g| g.iter().map(down).collect())
        .collect()
}

/// `_convert_outer_indices_to_inner_indices(e, *outer)` of a contraction,
/// and what `ArrayDiagonal._flatten` does: axes of `e` as axes of `e.expr`.
/// (The joined axes of a diagonal do not count as ones of it.)
pub fn outer_to_inner(e: &Expr, outer: &[Vec<i64>]) -> Groups {
    let mut inner = flat(&groups(e));
    inner.sort_unstable();
    let outer_rank = get_subrank(e) - inner.len() as i64;
    let mut shifts = Vec::new();
    let mut counter = 0;
    let mut pointer = 0;
    for _ in 0..outer_rank {
        while pointer < inner.len() && counter >= inner[pointer] {
            counter += 1;
            pointer += 1;
        }
        shifts.push(pointer as i64);
        counter += 1;
    }
    let shift = |j: &i64| {
        let k = if *j < 0 { j + shifts.len() as i64 } else { *j };
        match usize::try_from(k).ok().and_then(|k| shifts.get(k)) {
            Some(s) => s + j,
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    };
    outer
        .iter()
        .map(|g| g.iter().map(shift).collect())
        .collect()
}

/// `_ArrayContraction_denest_PermuteDims`.
fn contraction_of_permutation(x: &Expr, contracted: &Groups) -> Expr {
    let p = permutation(x);
    let new: Groups = contracted
        .iter()
        .map(|g| g.iter().map(|j| image(p, *j)).collect())
        .collect();
    let rest: Vec<i64> = p
        .iter()
        .map(|i| *i as i64)
        .filter(|i| !new.iter().any(|g| g.contains(i)))
        .collect();
    let rest = no_none(push_up(&new, &[rest]).remove(0));
    let rest: Af = rest.into_iter().map(|i| i as usize).collect();
    permute_dims(&contraction(x.arg(0), &new), &rest)
}

/// `_ArrayContraction_denest_ArrayDiagonal`.
fn contraction_of_diagonal(x: &Expr, contracted: &Groups) -> Expr {
    let inner = x.arg(0);
    let mut diagonals: Vec<Option<Vec<i64>>> = groups(x).into_iter().map(Some).collect();
    let rank = get_rank(inner);
    let mut new: Groups = Vec::new();
    for g in contracted {
        // Flatten diagonally contracted indices:
        let mut group: Vec<Option<i64>> = Vec::new();
        for p in diagonal_down(&groups(x), g, rank) {
            match p {
                Some(Position::Joined(v)) => group.extend(v.into_iter().map(Some)),
                Some(Position::Axis(i)) => group.push(Some(i)),
                None => group.push(None),
            }
        }
        let mut all = group.clone();
        for d in &mut diagonals {
            if d.as_ref()
                .is_some_and(|d| group.iter().flatten().any(|i| d.contains(i)))
            {
                all.extend(d.take().expect("some").into_iter().map(Some));
            }
        }
        let mut all = no_none(all);
        all.sort_unstable();
        all.dedup();
        new.push(all);
    }
    let rest: Groups = diagonals.into_iter().flatten().collect();
    let rest: Groups = push_up(&new, &rest).into_iter().map(no_none).collect();
    diagonal(&contraction(inner, &new), &rest)
}

/// `_sort_fully_contracted_args(expr, contraction_indices)`.
fn sort_fully_contracted(x: &Expr, contracted: Groups) -> (Expr, Groups) {
    if get_shape(x).is_none() {
        return (x.clone(), contracted);
    }
    let args = x.args();
    let start = cumulative(&subranks(x));
    let taken = flat(&contracted);
    let keys: Vec<Option<SortKey>> = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            (start[i]..start[i + 1])
                .all(|j| taken.contains(&j))
                .then(|| default_sort_key(a, None))
        })
        .collect();
    let order = order_by(&keys, |a, b| match (a, b) {
        (Some(a), Some(b)) => key_lt(a, b),
        (Some(_), None) => true,
        _ => false,
    });
    let all: Vec<i64> = order
        .iter()
        .flat_map(|i| range(start[*i], start[*i + 1]))
        .collect();
    let form: Vec<i64> = af_invert(&all).into_iter().map(|i| i as i64).collect();
    let new: Groups = contracted
        .iter()
        .map(|g| g.iter().map(|j| at(&form, *j)).collect())
        .collect();
    let new_args = order.iter().map(|i| args[*i].clone()).collect();
    (tensor_product(new_args), sort_groups(&new))
}

/// `_lower_contraction_to_addends(expr, contraction_indices)`.
fn lower_to_addends(x: Expr, contracted: Groups) -> (Expr, Groups) {
    if x.is_cls(C::ArrayAdd) {
        raise(ErrorKind::NotImplementedError, "");
    }
    if !x.is_cls(C::ArrayTensorProduct) {
        return (x, contracted);
    }
    let args = x.args();
    let start = cumulative(&subranks(&x));
    let mut of_args: Vec<Groups> = vec![vec![]; args.len()];
    let mut remaining: Groups = Vec::new();
    let mut backshift: Vec<i64> = Vec::new();
    for g in &contracted {
        let owner = (0..args.len()).find(|j| {
            args[*j].is_cls(C::ArrayAdd) && g.iter().all(|k| start[*j] <= *k && *k < start[*j + 1])
        });
        match owner {
            Some(j) => {
                of_args[j].push(g.iter().map(|k| k - start[j]).collect());
                backshift.extend(g);
            }
            None => remaining.push(g.clone()),
        }
    }
    if remaining.len() == contracted.len() {
        return (x, contracted);
    }
    let shift = |j: i64| backshift.iter().filter(|b| **b <= j).count() as i64;
    let remaining = remaining
        .into_iter()
        .map(|g| g.into_iter().map(|j| j - shift(j)).collect())
        .collect();
    let args = args.iter().zip(&of_args);
    (
        tensor_product(args.map(|(a, g)| contraction(a, g)).collect()),
        remaining,
    )
}

/// `e.flatten_contraction_of_diagonal()`.
pub fn flatten_contraction_of_diagonal(e: &Expr) -> Expr {
    if !e.is_cls(C::ArrayContraction) {
        attribute_error(e, "flatten_contraction_of_diagonal");
    }
    let x = e.arg(0);
    if !x.is_cls(C::ArrayDiagonal) {
        return e.clone();
    }
    // (_push_indices_down is called without the rank)
    raise(
        ErrorKind::TypeError,
        "ArrayDiagonal._push_indices_down() missing 1 required positional argument: 'rank'",
    )
}

/// `e._get_contraction_tuples()`.
pub fn contraction_tuples(e: &Expr) -> Vec<Vec<(usize, usize)>> {
    let m = mapping(&subranks(e));
    contraction_indices(e)
        .iter()
        .map(|g| g.iter().map(|j| mapped(&m, *j)).collect())
        .collect()
}

/// `_contraction_tuples_to_contraction_indices(e, tuples)`.
pub fn tuples_to_indices(e: &Expr, tuples: &[Vec<(usize, usize)>]) -> Groups {
    let start = cumulative(&subranks(e));
    tuples
        .iter()
        .map(|t| {
            t.iter()
                .map(|(j, k)| at(&start, *j as i64) + *k as i64)
                .collect()
        })
        .collect()
}

/// `e.sort_args_by_name()`.
pub fn sort_args_by_name(e: &Expr) -> Expr {
    let x = e.arg(0);
    if !x.is_cls(C::ArrayTensorProduct) {
        return e.clone();
    }
    let keys: Vec<SortKey> = x.args().iter().map(|a| default_sort_key(a, None)).collect();
    let order = order_by(&keys, key_lt);
    let tuples: Vec<Vec<(usize, usize)>> = contraction_tuples(e)
        .into_iter()
        .map(|t| {
            t.into_iter()
                .map(|(j, k)| (order.iter().position(|i| *i == j).expect("there"), k))
                .collect()
        })
        .collect();
    let tp = tensor_product(order.iter().map(|i| x.arg(*i).clone()).collect());
    let new = tuples_to_indices(&tp, &tuples);
    contraction(&tp, &new)
}

/// `e._get_contraction_links()`: for each arg, `axis: (arg, axis)` of the
/// one it is contracted with.
#[allow(clippy::type_complexity)]
pub fn contraction_links(e: &Expr) -> Vec<(usize, Vec<(usize, (usize, usize))>)> {
    let mut out: Vec<(usize, Vec<(usize, (usize, usize))>)> = Vec::new();
    let mut set = |a: usize, i: usize, to: (usize, usize)| {
        let d = match out.iter().position(|(k, _)| *k == a) {
            Some(p) => &mut out[p].1,
            None => {
                out.push((a, vec![]));
                &mut out.last_mut().expect("pushed").1
            }
        };
        match d.iter_mut().find(|(k, _)| *k == i) {
            Some(x) => x.1 = to,
            None => d.push((i, to)),
        }
    };
    for t in contraction_tuples(e) {
        if let [(a, i), (b, j)] = t.as_slice() {
            set(*a, *i, (*b, *j));
            set(*b, *j, (*a, *i));
        }
    }
    out
}
