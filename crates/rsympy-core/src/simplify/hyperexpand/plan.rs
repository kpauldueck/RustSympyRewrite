//! `devise_plan` and `devise_plan_meijer`: the shifts that lead from one
//! function to another.

use crate::compare::{default_sort_key, key_lt, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;

use super::functions::{
    Buckets, GFunction, HyperFunction, bucket, is_at_most_zero, is_positive_number, sift_mod1,
    sort_by_default_key,
};
use super::operators::{MeijerParams, Operator};

/// More shifts than any plan has: SymPy would loop for ever.
const LIMIT: usize = 100_000;

/// `do_shifts(fro, to, inc, dec)`: moves each of `fro` to its counterpart in
/// `to`, in place.
fn do_shifts(
    fro: &mut [Expr],
    to: &[Expr],
    inc: &dyn Fn(&[Expr], usize) -> Operator,
    dec: &dyn Fn(&[Expr], usize) -> Operator,
) -> Vec<Operator> {
    let mut ops = Vec::new();
    for i in 0..fro.len() {
        let up = is_positive_number(&(&to[i] - &fro[i]));
        while to[i] != fro[i] {
            if ops.len() > LIMIT {
                not_ported("devise_plan: parameters that never meet");
            }
            ops.push(if up { inc(fro, i) } else { dec(fro, i) });
            fro[i] = if up { &fro[i] + 1 } else { &fro[i] - 1 };
        }
    }
    ops
}

fn joined(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    a.iter().chain(b).cloned().collect()
}

/// `do_shifts_a`: from (nal, nbk) to (al, nbk).
fn do_shifts_a(
    nal: &mut [Expr],
    nbk: &[Expr],
    al: &[Expr],
    (aother, bother): (&[Expr], &[Expr]),
    z: &Expr,
) -> Vec<Operator> {
    do_shifts(nal, al, &|p, i| Operator::shift_a(&p[i]), &|p, i| {
        Operator::unshift_a(&joined(p, aother), &joined(nbk, bother), i, z)
    })
}

/// `do_shifts_b`: from (nal, nbk) to (nal, bk).
fn do_shifts_b(
    nal: &[Expr],
    nbk: &mut [Expr],
    bk: &[Expr],
    (aother, bother): (&[Expr], &[Expr]),
    z: &Expr,
) -> Vec<Operator> {
    do_shifts(
        nbk,
        bk,
        &|p, i| Operator::unshift_b(&joined(nal, aother), &joined(p, bother), i, z),
        &|p, i| Operator::shift_b(&p[i]),
    )
}

/// `others(dic, key)`: the parameters of the other buckets.
fn others(dic: &Buckets, key: &Expr) -> Vec<Expr> {
    dic.iter()
        .filter(|(k, _)| *k != key)
        .flat_map(|(_, v)| v.iter().cloned())
        .collect()
}

/// `devise_plan(target, origin, z)`: the operators that make `target` out of
/// `origin`.
pub fn devise_plan(target: &HyperFunction, origin: &HyperFunction, z: &Expr) -> Vec<Operator> {
    let unreachable = || -> ! {
        raise(
            ErrorKind::ValueError,
            format!(
                "{} not reachable from {}",
                target.to_expr(),
                origin.to_expr()
            ),
        )
    };
    let (abuckets, bbuckets) = (sift_mod1(&target.ap), sift_mod1(&target.bq));
    let (mut nabuckets, mut nbbuckets) = (sift_mod1(&origin.ap), sift_mod1(&origin.bq));

    if abuckets.len() != nabuckets.len() || bbuckets.len() != nbbuckets.len() {
        unreachable();
    }

    let mut ops = Vec::new();

    // (a class that is in both dicts comes twice)
    let mut classes: Vec<_> = abuckets
        .keys()
        .chain(bbuckets.keys())
        .map(|r| (default_sort_key(r, None), r.clone()))
        .collect();
    py_sort_by(&mut classes, |a, b| key_lt(&a.0, &b.0));

    for (_, r) in classes {
        let mut al = bucket(&abuckets, &r).to_vec();
        let mut bk = bucket(&bbuckets, &r).to_vec();
        let mut nal = Vec::new();
        let mut nbk = Vec::new();
        if abuckets.contains_key(&r) {
            nal = bucket(&nabuckets, &r).to_vec();
        }
        if bbuckets.contains_key(&r) {
            nbk = bucket(&nbbuckets, &r).to_vec();
        }
        if al.len() != nal.len() || bk.len() != nbk.len() {
            unreachable();
        }

        for w in [&mut al, &mut nal, &mut bk, &mut nbk] {
            sort_by_default_key(w, Expr::clone);
        }

        let aother = others(&nabuckets, &r);
        let bother = others(&nbbuckets, &r);
        let other = (aother.as_slice(), bother.as_slice());

        if al.is_empty() {
            // there can be no complications, just shift the bs as we please
            ops.extend(do_shifts_b(&[], &mut nbk, &bk, other, z));
        } else if bk.is_empty() {
            // there can be no complications, just shift the as as we please
            ops.extend(do_shifts_a(&mut nal, &[], &al, other, z));
        } else {
            let namax = nal[nal.len() - 1].clone();
            let amax = al[al.len() - 1].clone();

            if is_at_most_zero(&(&nbk[0] - &namax)) || is_at_most_zero(&(&bk[0] - &amax)) {
                raise(ErrorKind::ValueError, "Non-suitable parameters.");
            }

            if is_positive_number(&(&namax - &amax)) {
                // we are going to shift down - first do the as, then the bs
                ops.extend(do_shifts_a(&mut nal, &nbk, &al, other, z));
                ops.extend(do_shifts_b(&al, &mut nbk, &bk, other, z));
            } else {
                // we are going to shift up - first do the bs, then the as
                ops.extend(do_shifts_b(&nal, &mut nbk, &bk, other, z));
                ops.extend(do_shifts_a(&mut nal, &bk, &al, other, z));
            }
        }

        nabuckets.insert(r.clone(), al);
        nbbuckets.insert(r, bk);
    }

    ops.reverse();
    ops
}

/// `try_shift(f, t, shifter, diff, counter)`: the first of `f` that can come
/// nearer to its counterpart in `t` without meeting one of `counter`.
fn try_shift(f: &[Expr], t: &[Expr], diff: i64, counter: &[Expr]) -> Option<usize> {
    f.iter().zip(t).position(|(a, b)| {
        (a - b).is_integer() == Some(true)
            && is_positive_number(&((b - a) / diff))
            && counter.iter().all(|x| a != x)
    })
}

/// `devise_plan_meijer(fro, to, z)`: the operators that make `to` out of
/// `fro`.
pub fn devise_plan_meijer(fro: &GFunction, to: &GFunction, z: &Expr) -> Vec<Operator> {
    let mut f = fro.clone();
    let mut ops = Vec::new();
    let params = |f: &GFunction, i: usize| MeijerParams {
        an: f.an.clone(),
        ap: f.ap.clone(),
        bm: f.bm.clone(),
        bq: f.bq.clone(),
        i,
        z: z.clone(),
    };
    // inverse-shift when possible, shift otherwise
    loop {
        if ops.len() > LIMIT {
            not_ported("devise_plan_meijer: parameters that never meet");
        }
        let lower = joined(&f.bm, &f.bq);
        if let Some(i) = try_shift(&f.an, &to.an, 1, &lower) {
            ops.push(Operator::meijer_unshift_b(params(&f, i)));
            f.an[i] = &f.an[i] + 1;
            continue;
        }
        if let Some(i) = try_shift(&f.ap, &to.ap, 1, &lower) {
            ops.push(Operator::meijer_unshift_d(params(&f, i)));
            f.ap[i] = &f.ap[i] + 1;
            continue;
        }
        let upper = joined(&f.an, &f.ap);
        if let Some(i) = try_shift(&f.bm, &to.bm, -1, &upper) {
            ops.push(Operator::meijer_unshift_a(params(&f, i)));
            f.bm[i] = &f.bm[i] - 1;
            continue;
        }
        if let Some(i) = try_shift(&f.bq, &to.bq, -1, &upper) {
            ops.push(Operator::meijer_unshift_c(params(&f, i)));
            f.bq[i] = &f.bq[i] - 1;
            continue;
        }
        if let Some(i) = try_shift(&f.an, &to.an, -1, &[]) {
            ops.push(Operator::meijer_shift_b(&f.an[i]));
            f.an[i] = &f.an[i] - 1;
            continue;
        }
        if let Some(i) = try_shift(&f.ap, &to.ap, -1, &[]) {
            ops.push(Operator::meijer_shift_d(&f.ap[i]));
            f.ap[i] = &f.ap[i] - 1;
            continue;
        }
        if let Some(i) = try_shift(&f.bm, &to.bm, 1, &[]) {
            ops.push(Operator::meijer_shift_a(&f.bm[i]));
            f.bm[i] = &f.bm[i] + 1;
            continue;
        }
        if let Some(i) = try_shift(&f.bq, &to.bq, 1, &[]) {
            ops.push(Operator::meijer_shift_c(&f.bq[i]));
            f.bq[i] = &f.bq[i] + 1;
            continue;
        }
        break;
    }
    if f != *to {
        raise(ErrorKind::NotImplementedError, "Could not devise plan.");
    }
    ops.reverse();
    ops
}
