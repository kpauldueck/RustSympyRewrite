//! `from_indexed_to_array` and `from_array_to_indexed`.

use super::*;
use crate::concrete::{self, Limit};
use rsympy_num::InOrder;

/// The name of an axis of what an indexed expression is made of: an index,
/// or a `frozenset` of those that `KroneckerDelta`s say are equal.
#[derive(Clone, Debug)]
pub enum Name {
    One(Expr),
    Set(Vec<Expr>),
}

impl PartialEq for Name {
    fn eq(&self, other: &Name) -> bool {
        match (self, other) {
            (Name::One(a), Name::One(b)) => a == b,
            (Name::Set(a), Name::Set(b)) => a.len() == b.len() && a.iter().all(|x| b.contains(x)),
            _ => false,
        }
    }
}

impl Name {
    /// `isinstance(self, frozenset) and e in self`.
    fn joins(&self, e: &Name) -> bool {
        matches!((self, e), (Name::Set(v), Name::One(e)) if v.contains(e))
    }

    fn is_number(&self) -> bool {
        matches!(self, Name::One(e) if e.is_Integer())
    }
}

fn names(v: &[Expr]) -> Vec<Name> {
    v.iter().cloned().map(Name::One).collect()
}

fn insert(v: &mut Vec<Expr>, e: &Expr) {
    if !v.contains(e) {
        v.push(e.clone());
    }
}

/// A `defaultdict(list)` of the places of each name.
fn places<'a>(v: impl Iterator<Item = (usize, &'a Name)>) -> Vec<(Name, Vec<i64>)> {
    let mut out: Vec<(Name, Vec<i64>)> = Vec::new();
    for (i, name) in v {
        match out.iter_mut().find(|(n, _)| n == name) {
            Some((_, at)) => at.push(i as i64),
            None => out.push((name.clone(), vec![i as i64])),
        }
    }
    out
}

/// `_get_diagonal_indices(flattened_indices)`: the axes with the same name,
/// and the names there are, these last.
fn diagonal_indices(v: &[Name]) -> (Groups, Vec<Name>) {
    // If the indices is a number, there can be no diagonal operation:
    let mut twice = places(v.iter().enumerate().filter(|(_, n)| !n.is_number()));
    twice.retain(|(_, at)| at.len() > 1);
    let mut rest: Vec<Name> = v
        .iter()
        .filter(|n| !twice.iter().any(|(t, _)| t == *n))
        .cloned()
        .collect();
    let (more, groups): (Vec<Name>, Groups) = twice.into_iter().unzip();
    rest.extend(more);
    (groups, rest)
}

fn with_diagonal(e: &Expr, v: &[Name]) -> (Expr, Vec<Name>) {
    let (groups, rest) = diagonal_indices(v);
    if groups.is_empty() {
        (e.clone(), rest)
    } else {
        (diagonal(e, &groups), rest)
    }
}

/// `convert_indexed_to_array(expr, first_indices)`.
pub fn convert_indexed_to_array(e: &Expr, first: &[Expr]) -> Expr {
    let (mut result, mut indices) = convert(e);
    if indices.iter().any(Name::is_number) {
        let shape = get_shape(&result);
        let mut v: Vec<Expr> = Vec::new();
        for (i, n) in indices.iter().enumerate() {
            match n {
                Name::One(e) => v.push(e.clone()),
                Name::Set(_) => {
                    let Some(shape) = shape.as_ref().filter(|s| s.len() == indices.len()) else {
                        not_ported("an ArrayElement with a FrozenSet");
                    };
                    // the comparisons before this one may end the search
                    if v.iter()
                        .zip(shape)
                        .any(|(i, n)| ops::ge(i, n) == s::true_())
                    {
                        raise(ErrorKind::ValueError, "shape is out of bounds");
                    }
                    raise(
                        ErrorKind::TypeError,
                        format!("Invalid comparison of set with {}", shape[i].class_name()),
                    );
                }
            }
        }
        result = array_element(&result, &v);
        indices = vec![];
    }
    if first.is_empty() {
        return result;
    }
    let is_in = |n: &Name, v: &[Name]| v.contains(n) || v.iter().any(|i| i.joins(n));
    // (of two sets with the same index the last counts)
    let mut first: Vec<Name> = names(first)
        .into_iter()
        .map(|n| {
            indices
                .iter()
                .rev()
                .find(|s| s.joins(&n))
                .cloned()
                .unwrap_or(n)
        })
        .collect();
    // (SymPy changes the list while it goes through it)
    let mut k = 0;
    while k < first.len() {
        if !is_in(&first[k], &indices) {
            let same = first.iter().position(|n| *n == first[k]).expect("there");
            first.remove(same);
        }
        k += 1;
    }
    let more: Vec<Name> = indices
        .iter()
        .filter(|n| !is_in(n, &first))
        .cloned()
        .collect();
    first.extend(more);
    let position = |n: &Name| -> i64 {
        first
            .iter()
            .position(|i| i == n)
            .or_else(|| first.iter().position(|i| i.joins(n)))
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "not found")) as i64
    };
    let p = af_invert(&indices.iter().map(position).collect::<Vec<_>>());
    if result.is_cls(C::ArrayAdd) {
        array_add(result.args().iter().map(|a| permute_dims(a, &p)).collect())
    } else {
        permute_dims(&result, &p)
    }
}

/// `_convert_indexed_to_array(expr)`: the array, and the names of its axes.
pub fn convert(e: &Expr) -> (Expr, Vec<Name>) {
    match e.cls() {
        C::Sum => convert_sum(e),
        C::Mul | C::MatMul => convert_mul(e),
        C::MatrixElement => with_diagonal(e.arg(0), &names(&e.args()[1..])),
        C::ArrayElement => with_diagonal(e.arg(0), &names(e.arg(1).args())),
        C::Indexed => with_diagonal(e.arg(0), &names(crate::tensor::indexed::indices(e))),
        C::IndexedBase => raise(ErrorKind::NotImplementedError, ""),
        C::KroneckerDelta => (e.clone(), names(&e.args()[..2])),
        C::Add | C::MatAdd => convert_add(e),
        C::Pow => {
            let (x, indices) = convert(e.arg(0));
            let Some(n) = e.arg(1).as_int() else {
                return (e.clone(), vec![]);
            };
            let n = n
                .as_i64()
                .unwrap_or_else(|| not_ported("a large power"))
                .max(0);
            let args = vec![x; n as usize];
            let axes = |k: i64| (0..n).map(|i| 2 * i + k).collect::<Vec<i64>>();
            let groups = if n == 0 {
                vec![]
            } else {
                vec![axes(0), axes(1)]
            };
            (diagonal(&tensor_product(args), &groups), indices)
        }
        _ if e.is_a(Tag::Function) => {
            let Some(x) = e.args().first() else {
                raise(ErrorKind::IndexError, "tuple index out of range")
            };
            let (x, indices) = convert(x);
            (
                elementwise(&lambda_of(|d| same_function(e, d)), &x),
                indices,
            )
        }
        _ => (e.clone(), vec![]),
    }
}

fn convert_sum(e: &Expr) -> (Expr, Vec<Name>) {
    let function = e.arg(0);
    let limits = &e.args()[1..];
    let (mut x, mut indices) = convert(function);
    // (which are sorted here, and again by the contraction)
    let summed: Vec<Name> = limits
        .iter()
        .map(|l| {
            let n = Name::One(l.arg(0).clone());
            indices
                .iter()
                .rev()
                .find(|s| s.joins(&n))
                .cloned()
                .unwrap_or(n)
        })
        .collect();
    let mut kronecker: Vec<Expr> = Vec::new();
    if matches!(function.cls(), C::Mul | C::MatMul) {
        for a in function.args() {
            if a.is_cls(C::KroneckerDelta) && a.arg(0) != a.arg(1) {
                insert(&mut kronecker, a.arg(0));
                insert(&mut kronecker, a.arg(1));
            }
        }
    }
    // Check dimensional consistency:
    let shape = get_shape(&x).unwrap_or_default();
    if !shape.is_empty() {
        for l in limits {
            let [ind, start, end] = l.args() else {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "not enough values to unpack (expected 3, got {})",
                        l.args().len()
                    ),
                )
            };
            let n = Name::One(ind.clone());
            let Some(i) = indices.iter().position(|i| *i == n || i.joins(&n)) else {
                let all: Option<Vec<Expr>> = indices
                    .iter()
                    .map(|n| match n {
                        Name::One(e) => Some(e.clone()),
                        Name::Set(_) => None,
                    })
                    .collect();
                let all = all.unwrap_or_else(|| not_ported("the text of a frozenset"));
                raise(
                    ErrorKind::IndexError,
                    format!("{ind} not found in {}", tuple(all)),
                )
            };
            if *start != s::zero() || ops::add(end, &s::one()) != at(&shape, i as i64) {
                raise(
                    ErrorKind::ValueError,
                    format!("summation index and array dimension mismatch: {ind}"),
                );
            }
        }
    }
    let mut contracted: Groups = Vec::new();
    if x.is_cls(C::ArrayDiagonal) {
        let mut diagonals: Vec<Option<Vec<i64>>> = groups(&x).into_iter().map(Some).collect();
        // (subindices[-len(...):], all if there are none)
        let k = match diagonals.len() {
            0 => 0,
            n => indices.len().saturating_sub(n),
        };
        let joined = indices.split_off(k);
        for (i, name) in summed.iter().enumerate() {
            if summed[..i].contains(name) {
                continue;
            }
            if let Some(i) = joined.iter().position(|n| n == name) {
                match diagonals[i].take() {
                    Some(g) => contracted.push(g),
                    None => not_ported("a summation index twice"),
                }
            }
        }
        let left: Groups = diagonals.into_iter().flatten().collect();
        x = if left.is_empty() {
            x.arg(0).clone()
        } else {
            diagonal(x.arg(0), &left)
        };
    }
    let is_summed = |n: &Name| {
        summed.contains(n)
            && !match n {
                Name::One(e) => kronecker.contains(e),
                Name::Set(v) => v.iter().any(|e| kronecker.contains(e)),
            }
    };
    let axes = places(indices.iter().enumerate().filter(|(_, n)| is_summed(n)));
    contracted.extend(axes.into_iter().map(|(_, at)| at));
    indices.retain(|n| !is_summed(n));
    let free = indices.clone();
    indices.in_order_by_key(|n| free.iter().position(|f| f == n));
    (contraction(&x, &contracted), indices)
}

fn convert_mul(e: &Expr) -> (Expr, Vec<Name>) {
    let parts: Vec<(Expr, Vec<Name>)> = e.args().iter().map(convert).collect();
    // Check if there are KroneckerDelta objects: diagonalize two indices
    let mut joined: Vec<(Expr, Vec<Expr>)> = Vec::new();
    let (deltas, rest): (Vec<_>, Vec<_>) = parts
        .into_iter()
        .partition(|(a, _)| a.is_cls(C::KroneckerDelta));
    for (a, _) in &deltas {
        let mut all = Vec::new();
        for i in &a.args()[..2] {
            insert(&mut all, i);
        }
        for i in &a.args()[..2] {
            if let Some((_, more)) = joined.iter().find(|(k, _)| k == i) {
                more.iter().for_each(|m| insert(&mut all, m));
            }
        }
        for i in &all {
            joined.retain(|(k, _)| k != i);
            joined.push((i.clone(), all.clone()));
        }
    }
    // Remove KroneckerDelta objects, their relations should be handled by
    // ArrayDiagonal:
    let (args, indices): (Vec<Expr>, Vec<Vec<Name>>) = rest.into_iter().unzip();
    let all: Vec<Name> = indices
        .concat()
        .into_iter()
        .map(|n| match &n {
            Name::One(e) => match joined.iter().find(|(k, _)| k == e) {
                Some((_, v)) => Name::Set(v.clone()),
                None => n,
            },
            Name::Set(_) => n,
        })
        .collect();
    with_diagonal(&tensor_product(args), &all)
}

fn convert_add(e: &Expr) -> (Expr, Vec<Name>) {
    let parts: Vec<(Expr, Vec<Name>)> = e.args().iter().map(convert).collect();
    // Check if all indices are compatible. Otherwise expand the dimensions:
    let mut all: Vec<Name> = Vec::new();
    let mut shape: Vec<Expr> = Vec::new();
    for (a, indices) in &parts {
        let sh = get_shape(a);
        let new: Vec<(usize, &Name)> = indices
            .iter()
            .enumerate()
            .filter(|(_, n)| !all.contains(n))
            .collect();
        for (i, _) in &new {
            let Some(sh) = &sh else {
                raise(
                    ErrorKind::TypeError,
                    "'NoneType' object is not subscriptable",
                )
            };
            shape.push(at(sh, *i as i64));
        }
        all.extend(new.into_iter().map(|(_, n)| n.clone()));
    }
    let args = parts
        .into_iter()
        .map(|(mut a, mut indices)| {
            if indices.len() < all.len() {
                let missing: Vec<usize> = (0..all.len())
                    .filter(|i| !indices.contains(&all[*i]))
                    .collect();
                let ones = one_array(missing.iter().map(|i| shape[*i].clone()).collect());
                let mut more: Vec<Name> = missing.iter().map(|i| all[*i].clone()).collect();
                more.append(&mut indices);
                indices = more;
                a = tensor_product(vec![ones, a]);
            }
            let p: Vec<usize> = all
                .iter()
                .map(|n| {
                    indices.iter().position(|i| i == n).unwrap_or_else(|| {
                        raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple")
                    })
                })
                .collect();
            // Perform index permutations:
            permute_dims(&a, &p)
        })
        .collect();
    (array_add(args), all)
}

// ---------------------------------------------------------------------------
// the other way

/// `convert_array_to_indexed(expr, indices)`.
pub fn convert_array_to_indexed(e: &Expr, indices: &[Expr]) -> Expr {
    to_indexed(e, indices, &mut 0)
}

fn to_indexed(e: &Expr, indices: &[Expr], dummies: &mut usize) -> Expr {
    let none = || -> ! { not_ported("an index that is None") };
    match e.cls() {
        C::ArrayTensorProduct => {
            let start = cumulative(&e.args().iter().map(get_rank).collect::<Vec<_>>());
            let n = indices.len();
            let factors = e.args().iter().enumerate().map(|(i, a)| {
                let [from, to] = [start[i], start[i + 1]].map(|k| (k.max(0) as usize).min(n));
                to_indexed(a, &indices[from..to.max(from)], dummies)
            });
            crate::mul::mul(factors.collect())
        }
        C::ArrayContraction => {
            let x = e.arg(0);
            let mut new: Vec<Option<Expr>> = vec![None; get_rank(x).max(0) as usize];
            let Some(shape) = get_shape(x) else {
                raise(
                    ErrorKind::TypeError,
                    "'NoneType' object is not subscriptable",
                )
            };
            let mut limits = Vec::new();
            for g in groups(e) {
                let d = symbol::dummy(Some(&format!("d{dummies}")), &[]);
                *dummies += 1;
                let last = ops::sub(&at(&shape, at(&g, 0)), &s::one());
                limits.push(Limit::Seq(vec![
                    Some(d.clone()),
                    Some(s::zero()),
                    Some(last),
                ]));
                for i in g {
                    new[i as usize] = Some(d.clone());
                }
            }
            let mut rest = indices.iter();
            let new: Vec<Expr> = new
                .into_iter()
                .map(|i| {
                    i.or_else(|| rest.next().cloned())
                        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
                })
                .collect();
            concrete::sum(&to_indexed(x, &new, dummies), &limits)
        }
        C::ArrayDiagonal => {
            let x = e.arg(0);
            let mut new: Vec<Option<Expr>> = vec![None; get_rank(x).max(0) as usize];
            let all: Vec<i64> = (0..indices.len() as i64).collect();
            // (SymPy gives it the rank of the diagonal)
            let down = diagonal_down(&groups(e), &all, get_rank(e));
            for (p, index) in down.into_iter().zip(indices) {
                let axes = match p {
                    Some(Position::Axis(i)) => vec![i],
                    Some(Position::Joined(v)) => v,
                    None => raise(
                        ErrorKind::TypeError,
                        "list indices must be integers or slices, not NoneType",
                    ),
                };
                for i in axes {
                    new[i as usize] = Some(index.clone());
                }
            }
            let new: Vec<Expr> = new
                .into_iter()
                .map(|i| i.unwrap_or_else(|| none()))
                .collect();
            to_indexed(x, &new, dummies)
        }
        C::PermuteDims => {
            let p = permutation(e);
            let mut new: Vec<Option<Expr>> = vec![None; p.len()];
            for (i, index) in indices.iter().enumerate() {
                match p.get(i) {
                    Some(j) => new[*j] = Some(index.clone()),
                    None => not_ported("more indices than axes"),
                }
            }
            let new: Vec<Expr> = new
                .into_iter()
                .map(|i| i.unwrap_or_else(|| none()))
                .collect();
            to_indexed(e.arg(0), &new, dummies)
        }
        C::ArrayAdd => {
            let addends = e.args().iter().map(|a| to_indexed(a, indices, dummies));
            crate::add::add(addends.collect())
        }
        C::ArraySymbol | C::ZeroArray | C::OneArray => getitem(e, indices),
        C::ArrayElementwiseApplyFunc => {
            lambda::call(e.arg(0), &[to_indexed(e.arg(1), indices, dummies)])
        }
        C::Reshape => {
            let mut stride = s::one();
            let mut terms = Vec::new();
            for (i, n) in indices
                .iter()
                .rev()
                .zip(std::iter::once(None).chain(e.arg(1).args().iter().rev().map(Some)))
            {
                if let Some(n) = n {
                    stride = ops::mul(&stride, n);
                }
                terms.push(ops::mul(i, &stride));
            }
            let index = crate::add::add(terms);
            let down = dims(e.arg(0));
            let mut c = s::one();
            let mut new = Vec::new();
            for (i, n) in down.iter().rev().enumerate() {
                let last = i == down.len() - 1;
                let q = if is_one(&c) {
                    index.clone()
                } else {
                    ops::floordiv(&index, &c)
                };
                new.push(if last { q } else { ops::rem(&q, n) });
                c = ops::mul(&c, n);
            }
            new.reverse();
            to_indexed(e.arg(0), &new, dummies)
        }
        _ => array_element(e, indices),
    }
}
