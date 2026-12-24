//! `matadd.py`.

use super::*;
use crate::compare::{default_sort_key, py_sort_by};

/// `validate_matadd_integer(*args)`.
pub(crate) fn validate(args: &[Expr]) {
    if args.is_empty() {
        // rows, cols = zip(*())
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    let shapes: Vec<(Expr, Expr)> = args.iter().map(shape).collect();
    let mismatch = |v: Vec<&Expr>| {
        let mut ints = v.into_iter().filter(|x| x.is_Integer());
        let first = ints.next();
        first.is_some_and(|f| ints.any(|x| x != f))
    };
    if mismatch(shapes.iter().map(|x| &x.0).collect())
        || mismatch(shapes.iter().map(|x| &x.1).collect())
    {
        raise(ErrorKind::ShapeError, "Matrices have mismatching shape");
    }
}

/// `MatAdd(*args)`.
pub fn mat_add(args: Vec<Expr>) -> Expr {
    if args.is_empty() {
        return raw(C::GenericZeroMatrix, vec![]);
    }
    let args: Vec<Expr> = args
        .into_iter()
        .filter(|a| !a.is_cls(C::GenericZeroMatrix))
        .collect();
    if !args.iter().all(is_matrix) {
        raise(ErrorKind::TypeError, "Mix of Matrix and Scalar symbols");
    }
    validate(&args);
    raw(C::MatAdd, args)
}

/// `Basic.__new__(MatAdd, *args)`: the `new` of the rules.
fn new(args: Vec<Expr>) -> Expr {
    raw(C::MatAdd, args)
}

fn rm_id(e: &Expr) -> Expr {
    super::rm_id(e, is_zero_matrix)
}

fn glom(e: &Expr) -> Expr {
    let mut groups: Vec<(Expr, Vec<Expr>)> = Vec::new();
    for a in e.args() {
        let (count, m) = as_coeff_mmul(a);
        let key = unpack(&m);
        match groups.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => v.push(count),
            None => groups.push((key, vec![count])),
        }
    }
    let args: Vec<Expr> = groups
        .into_iter()
        .map(|(m, counts)| {
            let n = total(counts);
            if n.is_cls(C::One) || n == s::one() {
                m
            } else {
                ops::mul(&n, &m)
            }
        })
        .collect();
    // set(newargs) != set(expr.args)
    let same =
        args.iter().all(|a| e.args().contains(a)) && e.args().iter().all(|a| args.contains(a));
    if same { e.clone() } else { new(args) }
}

pub fn merge_explicit(e: &Expr) -> Expr {
    let (explicit, mut rest): (Vec<Expr>, Vec<Expr>) =
        e.args().iter().cloned().partition(is_explicit);
    if explicit.len() < 2 {
        return e.clone();
    }
    let sum = explicit
        .into_iter()
        .reduce(|a, b| ops::add(&a, &b))
        .expect("two matrices");
    rest.push(sum);
    mat_add(rest)
}

/// `sorted(args, key=default_sort_key)`.
pub(crate) fn sorted(args: &[Expr]) -> Vec<Expr> {
    let mut v: Vec<_> = args
        .iter()
        .map(|a| (default_sort_key(a, None), a.clone()))
        .collect();
    py_sort_by(&mut v, |a, b| crate::compare::key_lt(&a.0, &b.0));
    v.into_iter().map(|(_, a)| a).collect()
}

/// `canonicalize(e)`.
pub fn canonicalize(e: &Expr) -> Expr {
    let rules: [fn(&Expr) -> Expr; 6] = [
        rm_id,
        unpack,
        |e| flatten(e),
        glom,
        merge_explicit,
        |e| new(sorted(e.args())),
    ];
    let mut e = e.clone();
    let mut rounds = crate::error::Rounds::default();
    while e.is_cls(C::MatAdd) {
        rounds.next();
        match rules.iter().map(|r| r(&e)).find(|r| *r != e) {
            Some(r) => e = r,
            None => break,
        }
    }
    e
}
