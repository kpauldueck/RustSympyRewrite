//! `_eval_rewrite_as_*` and `_eval_expand_func` methods whose result is a
//! `Sum`, a `Product` or a set, and those of the number symbols: the
//! entries of these classes in [`crate::functions`]' tables.

use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, ExpandFn, Hints, RewriteFn};
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions::{self as mex, permutation};
use crate::numbers::s;
use crate::ops;
use crate::sets;

/// More of [`functions::BUILTIN_REWRITES`].
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("GoldenRatio", "sqrt", |_, _, _| Some(golden_ratio())),
    ("TribonacciConstant", "sqrt", |_, _, _| {
        Some(tribonacci_constant())
    }),
    ("Catalan", "Sum", catalan_as_sum),
    ("harmonic", "Sum", harmonic_as_sum),
    ("factorial", "Product", factorial_as_product),
    ("catalan", "Product", catalan_as_product),
    ("Product", "Sum", product_as_sum),
    ("Trace", "Sum", trace_as_sum),
    ("PermutationMatrix", "BlockDiagMatrix", |e, _, _| {
        Some(permutation::as_block_diag(e))
    }),
    ("MatrixPermute", "MatMul", |e, _, _| {
        Some(permutation::as_mat_mul(e, e.arg(0).rewrite("MatMul")))
    }),
    ("PowerSet", "FiniteSet", power_set_as_finite_set),
    ("FiniteSet", "PowerSet", finite_set_as_power_set),
    ("DisjointUnion", "Union", |_, args, _| {
        Some(sets::regions::disjoint_union_as_union(args))
    }),
];

/// More of [`functions::BUILTIN_EXPANDS`].
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("GoldenRatio", "func", |_, _| golden_ratio()),
    ("TribonacciConstant", "func", |_, _| tribonacci_constant()),
    ("KroneckerProduct", "kroneckerproduct", |e, _| {
        mex::kronecker::eval_expand(e)
    }),
];

fn sqrt(e: &Expr) -> Expr {
    ops::pow(e, &s::half())
}

/// `GoldenRatio._eval_expand_func()`: `1/2 + sqrt(5)/2`.
fn golden_ratio() -> Expr {
    ops::add(&s::half(), &ops::mul(&s::half(), &sqrt(&Expr::integer(5))))
}

/// `TribonacciConstant._eval_expand_func()`.
fn tribonacci_constant() -> Expr {
    let cbrt = |e: &Expr| ops::pow(e, &Expr::rational(1, 3));
    let t = ops::mul(&Expr::integer(3), &sqrt(&Expr::integer(33)));
    let n = Expr::integer(19);
    let sum = ops::add(&s::one(), &cbrt(&ops::sub(&n, &t)));
    ops::div(&ops::add(&sum, &cbrt(&ops::add(&n, &t))), &Expr::integer(3))
}

fn series(cls: C, f: &Expr, k: &Expr, from: i64, to: &Expr) -> Expr {
    let limits = crate::containers::tuple(vec![k.clone(), Expr::integer(from), to.clone()]);
    crate::concrete::with_limits(cls, f, &[limits])
}

/// `Trace._eval_rewrite_as_Sum(expr)`.
fn trace_as_sum(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _ = h;
    let i = crate::symbol::symbol(&functions::special::fresh_name("i", args));
    let arg = e.arg(0);
    let to = ops::sub(&mex::rows(arg), &s::one());
    let sum = series(C::Sum, &mex::getitem(arg, &i, &i), &i, 0, &to);
    Some(mex::doit(&sum))
}

/// `Catalan._eval_rewrite_as_Sum()`.
fn catalan_as_sum(e: &Expr, _args: &[Expr], hints: &Hints) -> Option<Expr> {
    if hints.get("k_sym").is_some() || hints.get("symbols").is_some() {
        return Some(e.clone());
    }
    let k = crate::symbol::dummy(
        Some("k"),
        &[(Fact::Integer, true), (Fact::Nonnegative, true)],
    );
    let d = ops::add(&ops::mul(&Expr::integer(2), &k), &s::one());
    let f = ops::div(
        &ops::pow(&s::negative_one(), &k),
        &ops::pow(&d, &Expr::integer(2)),
    );
    Some(series(C::Sum, &f, &k, 0, &s::infinity()))
}

/// `harmonic._eval_rewrite_as_Sum(n, m=None)`.
fn harmonic_as_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let k = crate::symbol::dummy(Some("k"), &[(Fact::Integer, true)]);
    let m = args.get(1).cloned().unwrap_or_else(s::one);
    let f = ops::pow(&k, &ops::neg(&m));
    Some(series(C::Sum, &f, &k, 1, &args[0]))
}

/// `factorial._eval_rewrite_as_Product(n)`.
fn factorial_as_product(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    if n.is_nonnegative() != Some(true) || n.is_integer() != Some(true) {
        return None;
    }
    let i = crate::symbol::dummy(Some("i"), &[(Fact::Integer, true)]);
    Some(series(C::Product, &i, &i, 1, n))
}

/// `catalan._eval_rewrite_as_Product(n)`.
fn catalan_as_product(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    if n.is_integer() != Some(true) || n.is_nonnegative() != Some(true) {
        return Some(e.clone());
    }
    let k = crate::symbol::dummy(Some("k"), &[(Fact::Integer, true), (Fact::Positive, true)]);
    let f = ops::div(&ops::add(n, &k), &k);
    Some(series(C::Product, &f, &k, 2, n))
}

/// `Product._eval_rewrite_as_Sum(*args)`: of the product itself, not of
/// its rewritten args.
fn product_as_sum(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let log = functions::call(C::Log, vec![e.arg(0).clone()]);
    let sum = crate::concrete::with_limits(C::Sum, &log, &e.args()[1..]);
    Some(functions::call(C::Exp, vec![sum]))
}

/// `PowerSet._eval_rewrite_as_FiniteSet(*args)`.
fn power_set_as_finite_set(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let arg = e.arg(0);
    // (EmptySet.is_FiniteSet too)
    matches!(arg.cls(), C::FiniteSet | C::EmptySet).then(|| sets::powerset(arg))
}

/// `FiniteSet._eval_rewrite_as_PowerSet(*args)`.
fn finite_set_as_power_set(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let is_finite = |a: &Expr| a.is_a(Tag::Set) && matches!(a.cls(), C::FiniteSet | C::EmptySet);
    if !e.args().len().is_power_of_two() || !args.iter().all(is_finite) {
        return None;
    }
    // max(args, key=len): the first of the longest
    let biggest = args.iter().rev().max_by_key(|a| a.args().len())?;
    // the subsets of the biggest are distinct, so they are all in args only
    // when there are no more of them than args
    let n = biggest.args().len();
    if n >= usize::BITS as usize || 1usize << n > args.len() {
        return None;
    }
    for mask in 0..1usize << n {
        let items = biggest.args().iter().enumerate();
        let subset = items.filter(|(i, _)| mask >> i & 1 == 1);
        let subset = sets::finite_set(subset.map(|(_, x)| x.clone()).collect());
        if !args.contains(&subset) {
            return None;
        }
    }
    Some(sets::power_set(biggest))
}

/// `Product(func(sum.function), *sum.limits)`, for `func(sum)`: what
/// `_eval_expand_power_exp` makes of `exp` of a `Sum`.
pub(crate) fn exp_of_sum(sum: &Expr, func: impl Fn(&Expr) -> Expr) -> Expr {
    crate::concrete::with_limits(C::Product, &func(sum.arg(0)), &sum.args()[1..])
}
