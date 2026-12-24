//! `matmul.py`.

use super::*;
use crate::basic::Pattern;
use crate::error::catch_kind;

/// `validate_matmul_integer(*args)`.
fn validate(args: &[Expr]) {
    for w in args.windows(2) {
        let (i, j) = (cols(&w[0]), rows(&w[1]));
        if i.is_Integer() && j.is_Integer() && i != j {
            raise(ErrorKind::ShapeError, "Matrices are not aligned");
        }
    }
}

/// `MatMul(*args)`.
pub fn mat_mul(args: Vec<Expr>) -> Expr {
    if args.is_empty() {
        return raw(C::GenericIdentity, vec![]);
    }
    let args = args
        .into_iter()
        .filter(|a| !a.is_cls(C::GenericIdentity))
        .collect();
    let e = raw(C::MatMul, args);
    let (factor, matrices) = as_coeff_matrices(&e);
    validate(&matrices);
    if matrices.is_empty() { factor } else { e }
}

/// `e.as_coeff_matrices()` of a `MatMul`.
pub fn as_coeff_matrices(e: &Expr) -> (Expr, Vec<Expr>) {
    let (matrices, scalars): (Vec<Expr>, Vec<Expr>) =
        e.args().iter().cloned().partition(|a| a.is_Matrix());
    let coeff = crate::mul::mul(scalars);
    if coeff.is_commutative() == Some(false) {
        raise(
            ErrorKind::NotImplementedError,
            "noncommutative scalars in MatMul are not supported.",
        );
    }
    (coeff, matrices)
}

/// `e.as_coeff_mmul()`.
pub fn as_coeff_mmul(e: &Expr) -> (Expr, Expr) {
    if e.is_cls(C::MatMul) {
        let (coeff, m) = as_coeff_matrices(e);
        (coeff, mat_mul(m))
    } else if is_matrix(e) {
        (s::one(), mat_mul(vec![e.clone()]))
    } else {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_coeff_mmul'",
                e.class_name()
            ),
        )
    }
}

/// `newmul(*args)`.
fn newmul(factor: Expr, mut args: Vec<Expr>) -> Expr {
    if factor != s::one() {
        args.insert(0, factor);
    }
    raw(C::MatMul, args)
}

fn distribute_monom(e: &Expr) -> Expr {
    let [a, b] = e.args() else {
        return e.clone();
    };
    let map = |m: &Expr, f: &dyn Fn(&Expr) -> Vec<Expr>| {
        mat_add(m.args().iter().map(|x| doit(&mat_mul(f(x)))).collect())
    };
    if a.is_cls(C::MatAdd) && b.is_Rational() {
        return map(a, &|x| vec![x.clone(), b.clone()]);
    }
    if b.is_cls(C::MatAdd) && a.is_Rational() {
        return map(b, &|x| vec![a.clone(), x.clone()]);
    }
    e.clone()
}

pub fn any_zeros(e: &Expr) -> Expr {
    let zero = |a: &Expr| {
        // (a matrix has is_zero None or, a dense one, no fact at all)
        !is_matrix(a) && a.is_zero() == Some(true) || is_zero_matrix(a)
    };
    if !e.args().iter().any(zero) {
        return e.clone();
    }
    let (r, c) = shape(e);
    special::zero_matrix(&r, &c)
}

pub fn remove_ids(e: &Expr) -> Expr {
    let (factor, m) = as_coeff_mmul(e);
    let r = super::rm_id(&m, |a| is_identity(a) == Some(true));
    if r == m {
        return e.clone();
    }
    newmul(factor, r.args().to_vec())
}

fn combine_one_matrices(e: &Expr) -> Expr {
    let (mut factor, args) = as_coeff_matrices(e);
    let mut out = vec![args[0].clone()];
    for b in &args[1..] {
        let a = out.last().expect("a matrix").clone();
        if !a.is_cls(C::OneMatrix) || !b.is_cls(C::OneMatrix) {
            out.push(b.clone());
            continue;
        }
        out.pop();
        out.push(special::one_matrix(
            vec![a.arg(0).clone(), b.arg(1).clone()],
            false,
        ));
        factor = ops::mul(&factor, a.arg(1));
    }
    newmul(factor, out)
}

pub fn combine_powers(e: &Expr) -> Expr {
    let (factor, mut args) = as_coeff_matrices(e);
    let mut out: Vec<Expr> = vec![args[0].clone()];
    let identity_of = |m: &Expr| special::identity(&rows(m));
    let base_exp = |m: &Expr| {
        if is_matpow(m) {
            (m.arg(0).clone(), m.arg(1).clone())
        } else {
            (m.clone(), s::one())
        }
    };
    for i in 1..args.len() {
        let a = out.last().expect("a matrix").clone();
        let b = args[i].clone();
        if b.is_cls(C::MatInverse) && b.arg(0).is_cls(C::MatMul) {
            let bargs = b.arg(0).args();
            if out.ends_with(bargs) {
                out.truncate(out.len() - bargs.len());
                out.push(identity_of(&b));
                continue;
            }
        }
        if a.is_cls(C::MatInverse) && a.arg(0).is_cls(C::MatMul) {
            let aargs = a.arg(0).args();
            if args[i..].starts_with(aargs) {
                let id = identity_of(&a);
                *out.last_mut().expect("a matrix") = id.clone();
                for x in &mut args[i..i + aargs.len()] {
                    *x = id.clone();
                }
                continue;
            }
        }
        if is_square(&a) == Some(false) || is_square(&b) == Some(false) {
            out.push(b);
            continue;
        }
        let (a_base, a_exp) = base_exp(&a);
        let (b_base, b_exp) = base_exp(&b);
        if a_base == b_base {
            let p = mat_pow(&a_base, &ops::add(&a_exp, &b_exp)).doit(&shallow());
            *out.last_mut().expect("a matrix") = p;
            continue;
        }
        if !is_explicit(&b_base) {
            let inv = catch_kind(ErrorKind::NonInvertibleMatrixError, || inverse(&b_base));
            if inv.is_some_and(|inv| a_base == inv) {
                let p = mat_pow(&a_base, &ops::sub(&a_exp, &b_exp)).doit(&shallow());
                *out.last_mut().expect("a matrix") = p;
                continue;
            }
        }
        out.push(b);
    }
    newmul(factor, out)
}

fn merge_explicit(e: &Expr) -> Expr {
    if !e.args().iter().any(is_explicit) {
        return e.clone();
    }
    let mut out = Vec::new();
    let mut last = e.arg(0).clone();
    let good = |x: &Expr| is_explicit(x) || x.is_a(Tag::Number);
    for a in &e.args()[1..] {
        if good(a) && good(&last) {
            last = ops::mul(&last, a);
        } else {
            out.push(std::mem::replace(&mut last, a.clone()));
        }
    }
    out.push(last);
    mat_mul(out)
}

pub fn factor_in_front(e: &Expr) -> Expr {
    let (factor, m) = as_coeff_matrices(e);
    if factor == s::one() {
        return e.clone();
    }
    newmul(factor, m)
}

fn combine_permutations(e: &Expr) -> Expr {
    match e.args().len() {
        0 | 1 => e.clone(),
        _ => mat_mul(super::permutation::combine(e.args())),
    }
}

/// `canonicalize(e)`.
pub fn canonicalize(e: &Expr) -> Expr {
    let rules: [fn(&Expr) -> Expr; 11] = [
        distribute_monom,
        any_zeros,
        remove_ids,
        combine_one_matrices,
        combine_powers,
        unpack,
        |e| super::rm_id(e, |a| *a == s::one()),
        merge_explicit,
        factor_in_front,
        |e| flatten(e),
        combine_permutations,
    ];
    let mut e = e.clone();
    let mut rounds = crate::error::Rounds::default();
    while e.is_cls(C::MatMul) {
        rounds.next();
        match rules.iter().map(|r| r(&e)).find(|r| *r != e) {
            Some(r) => e = r,
            None => break,
        }
    }
    e
}

/// `only_squares(*matrices)`.
pub(crate) fn only_squares(m: &[Expr]) -> Vec<Expr> {
    if rows(&m[0]) != cols(&m[m.len() - 1]) {
        raise(ErrorKind::RuntimeError, "Invalid matrices being multiplied");
    }
    let mut out = Vec::new();
    let mut start = 0;
    for i in 0..m.len() {
        // (matrices[start] stays in range: the last one closes the last)
        if cols(&m[i]) == rows(&m[start]) {
            out.push(doit(&mat_mul(m[start..=i].to_vec())));
            start = i + 1;
        }
    }
    out
}

pub(crate) fn eval_determinant(e: &Expr) -> Expr {
    let (factor, m) = as_coeff_matrices(e);
    let dets = only_squares(&m).iter().map(determinant).collect();
    ops::mul(&ops::pow(&factor, &rows(e)), &crate::mul::mul(dets))
}

/// `MatMul._entry(i, j, expand=True, **options)`.
pub(crate) fn entry(e: &Expr, i: &Expr, j: &Expr, o: EntryOptions<'_>) -> Expr {
    let mut expand = o.expand.unwrap_or(true);
    let (coeff, m) = as_coeff_matrices(e);
    if let [m] = m.as_slice() {
        return ops::mul(&coeff, &getitem(m, i, j));
    }
    let own = std::cell::Cell::new(0);
    let counter = o.dummies.unwrap_or(&own);
    let next = || {
        counter.set(counter.get() + 1);
        crate::symbol::dummy(Some(&format!("i_{}", counter.get())), &[])
    };
    let mut indices = vec![i.clone()];
    indices.extend((1..m.len()).map(|_| next()));
    indices.push(j.clone());
    let ends: Vec<Expr> = m[..m.len() - 1]
        .iter()
        .map(|a| ops::sub(&cols(a), &s::one()))
        .collect();
    let options = EntryOptions {
        expand: None,
        dummies: Some(counter),
    };
    let entries: Vec<Expr> = m
        .iter()
        .enumerate()
        .map(|(k, a)| super::entry(a, &indices[k], &indices[k + 1], options))
        .collect();
    if entries
        .iter()
        .any(|v| has(v, &[Pattern::Class(C::ImmutableDenseMatrix)]))
    {
        expand = true;
    }
    let f = entries
        .into_iter()
        .reduce(|a, b| crate::mul::mul(vec![a, b]))
        .expect("entries");
    let limits: Vec<Expr> = indices[1..indices.len() - 1]
        .iter()
        .zip(&ends)
        .map(|(i, b)| crate::containers::tuple(vec![i.clone(), s::zero(), b.clone()]))
        .collect();
    let sum = crate::concrete::with_limits(C::Sum, &f, &limits);
    if !ends.iter().any(Expr::is_Integer) {
        expand = false;
    }
    if !expand {
        return ops::mul(&coeff, &sum);
    }
    if !ends.iter().all(Expr::is_Integer) || !sum.is_cls(C::Sum) {
        not_ported("Sum.doit");
    }
    let mut f = f;
    for (i, end) in indices[1..].iter().zip(&ends) {
        f = sum_direct(&f, i, end, true);
    }
    // (coeff*Sum(...)).doit()
    doit(&ops::mul(&doit(&coeff), &f))
}

/// `eval_sum(f, (i, 0, end))` for a product of entries, as `Sum.doit` gets
/// to it: `eval_sum_direct`, whose `apart` raises `PolynomialError` where
/// an entry has `i` in its index.
fn sum_direct(f: &Expr, i: &Expr, end: &Expr, outer: bool) -> Expr {
    let has_i = |e: &Expr| has(e, &[Pattern::Expr(i.clone())]);
    let n = ops::add(end, &s::one());
    let count = n
        .p()
        .as_i64()
        .filter(|n| (1..=100).contains(n))
        .unwrap_or_else(|| not_ported("Sum.doit"));
    if outer {
        if f.is_zero() == Some(true) {
            return s::zero();
        }
        if !f.free_symbols().contains(i) {
            return ops::mul(f, &n);
        }
        if end.is_cls(C::Zero) {
            return f.subs(i, &s::zero());
        }
        if has(f, &[Pattern::Class(C::KroneckerDelta)]) {
            not_ported("Sum.doit: deltasummation");
        }
    }
    let deps = [Pattern::Expr(i.clone())];
    if f.is_Mul() {
        let (without, with) = f.as_independent(&deps, None);
        if without != s::one() {
            let v = sum_direct(&with, i, end, false);
            if v.truthy() {
                return ops::mul(&without, &v);
            }
        }
    }
    // apart(f, i)
    let entry_of = |e: &Expr| e.is_cls(C::MatrixElement) && has_i(e);
    if !f
        .args()
        .iter()
        .chain([f])
        .any(|a| entry_of(a) || a.args().iter().any(entry_of))
    {
        not_ported("Sum.doit: apart");
    }
    if f.is_Add() {
        let (without, with) = f.as_independent(&deps, None);
        if without != s::zero() {
            let v = sum_direct(&with, i, end, false);
            if v.truthy() {
                return ops::add(&ops::mul(&without, &n), &v);
            }
        } else {
            // Add.as_two_terms()
            let (l, r) = match f.args() {
                [a, b] => (a.clone(), b.clone()),
                v => (v[0].clone(), crate::add::new_rawargs(f, v[1..].to_vec())),
            };
            return ops::add(
                &sum_direct(&l, i, end, false),
                &sum_direct(&r, i, end, false),
            );
        }
    }
    crate::add::add((0..count).map(|k| f.subs(i, &Expr::integer(k))).collect())
}
