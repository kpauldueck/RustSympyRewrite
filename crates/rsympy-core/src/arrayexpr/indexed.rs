//! `from_array_to_indexed` and `from_indexed_to_array`: array expressions
//! and sums over indexed elements.

use super::edit::invert;
use super::*;

// ---------------------------------------------------------------------------
// to elements

/// `convert_array_to_indexed(expr, indices)`.
pub(crate) fn convert_array_to_indexed(e: &Expr, indices: Vec<Expr>) -> Expr {
    to_indexed(e, indices, &mut 0)
}

fn given(v: Vec<Option<Expr>>) -> Vec<Expr> {
    let all: Option<Vec<Expr>> = v.into_iter().collect();
    all.unwrap_or_else(|| not_ported("an axis of an array expression without an index"))
}

fn place<T>(v: &mut [T], i: usize) -> &mut T {
    match v.get_mut(i) {
        Some(p) => p,
        None => raise(ErrorKind::IndexError, "list assignment index out of range"),
    }
}

fn to_indexed(e: &Expr, indices: Vec<Expr>, dummies: &mut usize) -> Expr {
    let args = e.args();
    match e.cls() {
        C::ArrayTensorProduct => {
            let cumul = cumulated(&args.iter().map(get_rank).collect::<Vec<_>>());
            let n = indices.len();
            let part = |i: usize| indices[cumul[i].min(n)..cumul[i + 1].min(n)].to_vec();
            let factors = args.iter().enumerate();
            crate::mul::mul(
                factors
                    .map(|(i, a)| to_indexed(a, part(i), dummies))
                    .collect(),
            )
        }
        C::ArrayContraction => {
            let inner = e.arg(0);
            let shape = known_shape(inner);
            let mut new: Vec<Option<Expr>> = vec![None; get_rank(inner)];
            let mut limits = Vec::new();
            for g in index_groups(e) {
                let d = crate::symbol::dummy(Some(&format!("d{dummies}")), &[]);
                *dummies += 1;
                let last = ops::sub(&shape[g[0]], &s::one());
                limits.push(tuple(vec![d.clone(), s::zero(), last]));
                for i in g {
                    new[i] = Some(d.clone());
                }
            }
            let mut free = indices.into_iter();
            for i in new.iter_mut().filter(|i| i.is_none()) {
                *i = free.next();
                if i.is_none() {
                    raise(ErrorKind::IndexError, "list index out of range");
                }
            }
            let f = to_indexed(inner, given(new), dummies);
            crate::concrete::with_limits(C::Sum, &f, &limits)
        }
        C::ArrayDiagonal => {
            let mut new: Vec<Option<Expr>> = vec![None; get_rank(e.arg(0))];
            // (SymPy gives the rank of the diagonal, not of its expr)
            let at = positions(get_rank(e), &index_groups(e));
            for (i, index) in indices.into_iter().enumerate() {
                let Some(p) = at.get(i) else {
                    raise(
                        ErrorKind::TypeError,
                        "list indices must be integers or slices, not NoneType",
                    );
                };
                for j in p.axes() {
                    *place(&mut new, j) = Some(index.clone());
                }
            }
            to_indexed(e.arg(0), given(new), dummies)
        }
        C::PermuteDims => {
            let p = permutation_of(e);
            let mut new = vec![None; p.len()];
            for (i, index) in indices.into_iter().enumerate() {
                match p.get(i) {
                    Some(i) => new[*i] = Some(index),
                    None => raise(ErrorKind::IndexError, "list index out of range"),
                }
            }
            to_indexed(e.arg(0), given(new), dummies)
        }
        C::ArrayAdd => {
            let terms = args.iter();
            crate::add::add(
                terms
                    .map(|a| to_indexed(a, indices.clone(), dummies))
                    .collect(),
            )
        }
        _ if is_array_expr(e) => getitem(e, indices),
        C::ArrayElementwiseApplyFunc => {
            lambda::call(e.arg(0), &[to_indexed(e.arg(1), indices, dummies)])
        }
        C::Reshape => {
            // the place of the element in a flat list
            let mut size = s::one();
            let mut terms = Vec::new();
            for (i, n) in indices.iter().rev().zip(known_shape(e).iter().rev()) {
                terms.push(ops::mul(i, &size));
                size = ops::mul(&size, n);
            }
            let flat = crate::add::add(terms);
            let down = known_shape(e.arg(0));
            let mut new = Vec::new();
            let mut c = s::one();
            for (i, n) in down.iter().rev().enumerate() {
                let mut x = flat.clone();
                if !is_one(&c) {
                    x = ops::floordiv(&x, &c);
                }
                if i != down.len() - 1 {
                    x = ops::rem(&x, n);
                }
                new.push(x);
                c = ops::mul(&c, n);
            }
            new.reverse();
            to_indexed(e.arg(0), new, dummies)
        }
        _ => array_element(e, indices),
    }
}

// ---------------------------------------------------------------------------
// from elements

/// An index of an element, or several that a `KroneckerDelta` makes equal.
#[derive(Clone, Debug)]
pub(super) enum Index {
    One(Expr),
    Same(Vec<Expr>),
}

impl PartialEq for Index {
    fn eq(&self, other: &Index) -> bool {
        match (self, other) {
            (Index::One(a), Index::One(b)) => a == b,
            (Index::Same(a), Index::Same(b)) => {
                a.len() == b.len() && a.iter().all(|i| b.contains(i))
            }
            _ => false,
        }
    }
}

impl Index {
    /// `i == self or i in self`.
    fn has(&self, i: &Expr) -> bool {
        match self {
            Index::One(j) => i == j,
            Index::Same(v) => v.contains(i),
        }
    }

    fn is_integer(&self) -> bool {
        matches!(self, Index::One(i) if i.is_Integer())
    }
}

fn single(v: &[Expr]) -> Vec<Index> {
    v.iter().cloned().map(Index::One).collect()
}

/// `convert_indexed_to_array(expr, first_indices)`.
pub(crate) fn convert_indexed_to_array(e: &Expr, first: Vec<Expr>) -> Expr {
    let (mut result, mut indices) = from_indexed(e);
    if indices.iter().any(Index::is_integer) {
        let shape = known_shape(&result);
        let mut plain = Vec::new();
        for (i, n) in indices.iter().zip(&shape) {
            match i {
                Index::One(i) if ops::ge(i, n) == s::true_() => {
                    raise(ErrorKind::ValueError, "shape is out of bounds")
                }
                Index::One(i) => plain.push(i.clone()),
                // the FiniteSet that a frozenset becomes
                Index::Same(_) => raise(ErrorKind::TypeError, "Invalid comparison of set"),
            }
        }
        result = array_element(&result, plain);
        indices = vec![];
    }
    if first.is_empty() {
        return result;
    }
    let is_in = |i: &Index, v: &[Index]| {
        v.contains(i) || matches!(i, Index::One(i) if v.iter().any(|j| j.has(i)))
    };
    let mut first: Vec<Index> = first
        .into_iter()
        .map(|i| {
            let same = indices.iter().rev();
            let mut same = same.filter(|j| matches!(j, Index::Same(_)) && j.has(&i));
            same.next().cloned().unwrap_or(Index::One(i))
        })
        .collect();
    // (the list changes while it is gone through)
    let mut at = 0;
    while at < first.len() {
        if !is_in(&first[at], &indices) {
            let i = first.iter().position(|i| *i == first[at]).expect("there");
            first.remove(i);
        }
        at += 1;
    }
    let rest: Vec<Index> = indices
        .iter()
        .filter(|i| !is_in(i, &first))
        .cloned()
        .collect();
    first.extend(rest);
    let place = |i: &Index| -> i64 {
        let at = first.iter().position(|j| j == i).or_else(|| match i {
            Index::One(i) => first.iter().position(|j| j.has(i)),
            Index::Same(_) => None,
        });
        at.unwrap_or_else(|| value_error("not found")) as i64
    };
    let p = invert(&indices.iter().map(place).collect::<Vec<_>>());
    if result.is_cls(C::ArrayAdd) {
        let args = result.args().iter();
        return array_add(args.map(|a| permute_dims(a, p.clone())).collect());
    }
    permute_dims(&result, p)
}

/// `_get_diagonal_indices(flattened_indices)`: the groups of places with
/// the same index, and the indices with those once at the end.
fn diagonal_indices(flat: &[Index]) -> (Groups, Vec<Index>) {
    let mut places: Vec<(Index, Vec<usize>)> = Vec::new();
    for (i, ind) in flat.iter().enumerate().filter(|(_, i)| !i.is_integer()) {
        match places.iter_mut().find(|(k, _)| k == ind) {
            Some((_, v)) => v.push(i),
            None => places.push((ind.clone(), vec![i])),
        }
    }
    places.retain(|(_, v)| v.len() > 1);
    let twice = |i: &&Index| places.iter().any(|(k, _)| k == *i);
    let mut left: Vec<Index> = flat.iter().filter(|i| !twice(i)).cloned().collect();
    left.extend(places.iter().map(|(k, _)| k.clone()));
    (places.into_iter().map(|(_, v)| v).collect(), left)
}

/// An array with these indices, equal ones as a diagonal.
fn with_diagonals(e: Expr, indices: &[Index]) -> (Expr, Vec<Index>) {
    let (groups, left) = diagonal_indices(indices);
    if groups.is_empty() {
        (e, left)
    } else {
        (diagonal(&e, groups), left)
    }
}

fn from_sum(e: &Expr) -> (Expr, Vec<Index>) {
    let f = e.arg(0);
    let (mut inner, indices) = from_indexed(f);
    let limits: Vec<&[Expr]> = e.args()[1..].iter().map(Expr::args).collect();
    let summed: Vec<Index> = limits
        .iter()
        .map(|l| {
            let same = indices.iter().rev();
            let mut same = same.filter(|j| matches!(j, Index::Same(_)) && j.has(&l[0]));
            same.next().cloned().unwrap_or(Index::One(l[0].clone()))
        })
        .collect();
    // indices of deltas are not summed over
    let mut of_deltas: Vec<Expr> = Vec::new();
    if f.is_Mul() {
        for a in f.args().iter().filter(|a| a.is_cls(C::KroneckerDelta)) {
            if a.arg(0) != a.arg(1) {
                of_deltas.extend(a.args()[..2].iter().cloned());
            }
        }
    }
    let shape = known_shape(&inner);
    if !shape.is_empty() {
        for l in &limits {
            let [ind, start, end] = l else {
                value_error("not enough values to unpack (expected 3)");
            };
            let Some(i) = indices.iter().position(|i| i.has(ind)) else {
                raise(ErrorKind::IndexError, format!("{ind} not found"));
            };
            if *start != s::zero() || ops::add(end, &s::one()) != shape[i] {
                value_error(format!(
                    "summation index and array dimension mismatch: {ind}"
                ));
            }
        }
    }
    let mut groups = Groups::new();
    let mut indices: Vec<Index> = indices;
    if inner.is_cls(C::ArrayDiagonal) {
        let mut diagonals: Vec<Option<Vec<usize>>> =
            index_groups(&inner).into_iter().map(Some).collect();
        let of_diagonals = indices.split_off(indices.len().saturating_sub(diagonals.len()));
        for (n, i) in summed.iter().enumerate() {
            if summed[..n].contains(i) {
                continue; // a set
            }
            if let Some(at) = of_diagonals.iter().position(|j| j == i) {
                groups.extend(diagonals[at].take());
            }
        }
        let left: Groups = diagonals.into_iter().flatten().collect();
        inner = if left.is_empty() {
            inner.arg(0).clone()
        } else {
            diagonal(inner.arg(0), left)
        };
    }
    let mut free = Vec::new();
    let mut places: Vec<(Index, Vec<usize>)> = Vec::new();
    for (i, ind) in indices.into_iter().enumerate() {
        let delta = of_deltas.iter().any(|j| ind.has(j));
        if delta || !summed.contains(&ind) {
            free.push(ind);
            continue;
        }
        match places.iter_mut().find(|(k, _)| *k == ind) {
            Some((_, v)) => v.push(i),
            None => places.push((ind, vec![i])),
        }
    }
    groups.extend(places.into_iter().map(|(_, v)| v));
    // (sorted by the first place of each)
    let keys: Vec<usize> = free
        .iter()
        .map(|i| free.iter().position(|j| j == i).expect("there"))
        .collect();
    let free = sorted_places(&keys)
        .iter()
        .map(|i| free[*i].clone())
        .collect();
    (contraction(&inner, groups), free)
}

fn from_product(e: &Expr) -> (Expr, Vec<Index>) {
    let parts: Vec<(Expr, Vec<Index>)> = e.args().iter().map(from_indexed).collect();
    let mut same: Vec<(Expr, Vec<Expr>)> = Vec::new();
    for (a, _) in parts.iter().filter(|(a, _)| a.is_cls(C::KroneckerDelta)) {
        let mut all: Vec<Expr> = Vec::new();
        for i in &a.args()[..2] {
            let known = same.iter().find(|(k, _)| k == i).map(|(_, v)| v.clone());
            for i in known.unwrap_or_default().into_iter().chain([i.clone()]) {
                if !all.contains(&i) {
                    all.push(i);
                }
            }
        }
        for i in &all {
            match same.iter_mut().find(|(k, _)| k == i) {
                Some((_, v)) => *v = all.clone(),
                None => same.push((i.clone(), all.clone())),
            }
        }
    }
    let mut args = Vec::new();
    let mut flat = Vec::new();
    for (a, indices) in parts {
        if a.is_cls(C::KroneckerDelta) {
            continue;
        }
        args.push(a);
        flat.extend(indices.into_iter().map(|i| match &i {
            Index::One(j) => match same.iter().find(|(k, _)| k == j) {
                Some((_, v)) => Index::Same(v.clone()),
                None => i,
            },
            Index::Same(_) => i,
        }));
    }
    with_diagonals(tensor_product(args), &flat)
}

fn from_addition(e: &Expr) -> (Expr, Vec<Index>) {
    let parts: Vec<(Expr, Vec<Index>)> = e.args().iter().map(from_indexed).collect();
    let mut all: Vec<Index> = Vec::new();
    let mut shape: Vec<Expr> = Vec::new();
    for (a, indices) in &parts {
        let missing: Vec<usize> = (0..indices.len())
            .filter(|i| !all.contains(&indices[*i]))
            .collect();
        let own = known_shape(a);
        for i in missing {
            all.push(indices[i].clone());
            match own.get(i) {
                Some(n) => shape.push(n.clone()),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            }
        }
    }
    let args = parts.into_iter().map(|(mut a, mut indices)| {
        if indices.len() < all.len() {
            let missing: Vec<usize> = (0..all.len())
                .filter(|i| !indices.contains(&all[*i]))
                .collect();
            let sizes = missing.iter().map(|i| shape[*i].clone()).collect();
            let mut new: Vec<Index> = missing.iter().map(|i| all[*i].clone()).collect();
            new.append(&mut indices);
            indices = new;
            a = tensor_product(vec![one_array(sizes), a]);
        }
        let place = |j: &Index| match indices.iter().position(|i| i == j) {
            Some(i) => i as i64,
            None => value_error("tuple.index(x): x not in tuple"),
        };
        let p: Vec<i64> = all.iter().map(place).collect();
        // (Permutation checks what it is given)
        let p = perm::invert(&invert(&p));
        permute_dims(&a, p)
    });
    (array_add(args.collect()), all)
}

/// `_convert_indexed_to_array(expr)`: the array and the indices of its axes.
pub(super) fn from_indexed(e: &Expr) -> (Expr, Vec<Index>) {
    match e.cls() {
        C::Sum => from_sum(e),
        C::Mul => from_product(e),
        C::MatrixElement => with_diagonals(e.arg(0).clone(), &single(&e.args()[1..])),
        C::ArrayElement => with_diagonals(e.arg(0).clone(), &single(e.arg(1).args())),
        C::Indexed => with_diagonals(e.arg(0).clone(), &single(&e.args()[1..])),
        C::IndexedBase => raise(ErrorKind::NotImplementedError, ""),
        C::KroneckerDelta => (e.clone(), single(&e.args()[..2])),
        C::Add => from_addition(e),
        C::Pow if e.arg(1).is_Integer() => {
            let (inner, indices) = from_indexed(e.arg(0));
            let n = e.arg(1).p().as_i64().unwrap_or(i64::MAX).max(0);
            if n > 10_000 {
                raise(ErrorKind::MemoryError, "too many factors");
            }
            let n = n as usize;
            let product = tensor_product(vec![inner; n]);
            if n == 0 {
                return (product, indices);
            }
            let axes = |shift: usize| (0..n).map(|i| 2 * i + shift).collect();
            (diagonal(&product, vec![axes(0), axes(1)]), indices)
        }
        _ if e.is_a(Tag::Function) => {
            let (inner, indices) = from_indexed(e.arg(0));
            let d = crate::symbol::dummy(Some("d"), &[]);
            if e.args().len() != 1 {
                not_ported("the class of a function of several arguments");
            }
            let f = lambda::lambda(&d, &crate::construct::rebuild(e, vec![d.clone()]));
            (elementwise(&f, &inner), indices)
        }
        _ => (e.clone(), vec![]),
    }
}
