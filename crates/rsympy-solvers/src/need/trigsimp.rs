//! `sympy.simplify.trigsimp.trigsimp` with its default method, `futrig`.

use rsympy_core::basic::{Pattern, atoms, has};
use rsympy_core::expand::{expand_mul, mexpand};
use rsympy_core::exprtools::factor_terms;
use rsympy_core::fu;
use rsympy_core::mul::mul;
use rsympy_core::numbers::s;
use rsympy_core::polys::polytools::factor;
use rsympy_core::radsimp::normal;
use rsympy_core::simplify::signsimp;
use rsympy_core::simptools::{collect, count_ops};
use rsympy_core::symbol::dummy;
use rsympy_core::traversal::bottom_up;
use rsympy_core::{ClassId as C, Expr, Tag};

fn trigs(e: &Expr) -> bool {
    has(e, &[Pattern::Tag(Tag::TrigonometricFunction)])
}

/// `hyper_as_trig(e)` with `f` applied to the trigonometric form before it
/// is turned back.
pub(crate) fn through_hyper_as_trig(e: &Expr, f: impl FnOnce(&Expr) -> Expr) -> Expr {
    // mask off trig functions
    let trigs = atoms(e, &[Pattern::Tag(Tag::TrigonometricFunction)]);
    let reps: Vec<(Expr, Expr)> = trigs.into_iter().map(|t| (t, dummy(None, &[]))).collect();
    let masked = e.xreplace(&reps.iter().cloned().collect());
    // get inversion substitutions in place
    let back = reps.into_iter().map(|(t, d)| (d, t)).collect();
    let d = dummy(None, &[]);
    let trig = f(&fu::osborne(&masked, &d));
    let new = fu::osbornei(&trig, &d).xreplace(&back);
    collect(&signsimp(&new, None), &[s::imaginary_unit()], None, false)
}

/// `trigsimp(e)`
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    futrig(e)
}

/// `futrig(e)`
pub(crate) fn futrig(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    let mut new = bottom_up(e, &futrig_, false);
    if has(&new, &[Pattern::Tag(Tag::HyperbolicFunction)]) {
        new = through_hyper_as_trig(&new, |e| bottom_up(e, &futrig_, false));
    }
    if new != *e && new.is_Mul() && new.arg(0).is_Rational() {
        // redistribute leading coeff on 2-arg Add
        let (c, m) = new.as_coeff_Mul(false);
        new = mul(vec![c, m]);
    }
    new
}

/// `_is_Expr(e)`
fn is_expr(e: &Expr) -> bool {
    if e.is_cls(C::Derivative) {
        return is_expr(e.arg(0));
    }
    e.is_a(Tag::Expr) && e.args().iter().all(is_expr)
}

/// `_eapply(func, e, trigs)`; without `cond` where that is false.
fn eapply(func: &dyn Fn(&Expr) -> Expr, e: &Expr, cond: bool) -> Expr {
    if !e.is_a(Tag::Expr) {
        return e.clone();
    }
    if is_expr(e) || e.args().is_empty() {
        return func(e);
    }
    let args = e.args().iter().map(|ei| {
        if !cond || trigs(ei) {
            eapply(func, ei, false)
        } else {
            ei.clone()
        }
    });
    e.func(args.collect())
}

/// `_nodes(e)`
fn nodes(e: &Expr) -> i64 {
    fn count(e: &Expr) -> i64 {
        1 + e.args().iter().map(count).sum::<i64>()
    }
    if e.is_cls(C::Derivative) {
        let counts = e.args()[1..].iter().map(|vc| {
            let n = vc.arg(1);
            match n.as_int().and_then(|n| n.as_i64()) {
                Some(n) => n,
                None => nodes(n),
            }
        });
        return nodes(e.arg(0)) + counts.sum::<i64>();
    }
    count(e)
}

/// `_futrig(e)`
fn futrig_(e: &Expr) -> Expr {
    if !trigs(e) {
        return e.clone();
    }
    let trig = [Pattern::Tag(Tag::TrigonometricFunction)];
    let (coeff, mut e) = if e.is_Mul() {
        let (c, e) = e.as_independent(&trig, None);
        (Some(c), e)
    } else {
        (None, e.clone())
    };

    let lops = |x: &Expr| {
        (
            fu::length(x),
            count_ops(x),
            nodes(x),
            x.args().len(),
            x.is_Add(),
        )
    };
    type Rule<'a> = &'a dyn Fn(&Expr) -> Expr;
    let four = &Expr::integer(4);
    let same: Rule = &Expr::clone;
    let factored: Rule = &|x| eapply(&factor, x, true);
    let expanded: Rule = &|x| eapply(&|i| mexpand(i, false), x, true);
    let mul_expanded = |x: &Expr| eapply(&|i| expand_mul(i, true), x, true);
    let terms = |x: &Expr| factor_terms(x, false, false, false, true);
    // greedy(tree, objective=Lops): each row is the best of its rules
    let tree: &[&[Rule]] = &[
        &[&fu::tr3],               // canonical angles
        &[&fu::tr1],               // sec-csc -> cos-sin
        &[&|x| fu::tr12(x, true)], // expand tan of sum
        &[factored],
        &[&fu::tr2], // tan-cot -> sin-cos
        &[same, expanded],
        &[&|x| fu::tr2i(x, false)], // sin-cos ratio -> tan
        &[&|x| eapply(&|i| factor(&normal(i)), x, true)],
        &[&|x| fu::tr14(x, true)],       // factored identities
        &[&|x| fu::tr5(x, four, false)], // sin-pow -> cos_pow
        &[&|x| fu::tr10(x, true)],       // sin-cos of sums -> sin-cos prod
        // reduce double angles and rewrite cos pows
        &[&|x| fu::tr11(x, None)],
        &[&fu::tr11_ratio],
        &[&|x| fu::tr6(x, four, false)],
        &[factored],
        &[&|x| fu::tr14(x, true)], // factored powers of identities
        &[same, expanded],
        &[&fu::tr10i], // sin-cos products > sin-cos of sums
        &[&fu::tr_morrie],
        &[same, &|x| fu::tr8(x, true)], // sin-cos products -> sin-cos of sums
        &[same, &|x| fu::tr2i(&fu::tr2(x), false)], // tan -> sin-cos -> tan
        // pos/neg powers of sin
        &[&|x| mul_expanded(&fu::tr5(x, four, false)), &|x| {
            mul_expanded(&fu::tr15(x, four, false))
        }],
        // pos/neg powers of cos
        &[&|x| mul_expanded(&fu::tr6(x, four, false)), &|x| {
            mul_expanded(&fu::tr16(x, four, false))
        }],
        &[&fu::tr111],                    // tan, sin, cos to neg power -> cot, csc, sec
        &[same, &|x| fu::tr2i(x, false)], // sin-cos ratio to tan
        // tan-cot to sec-csc
        &[same, &|x| mul_expanded(&fu::tr22(x, four, false))],
        &[&fu::tr1],
        &[&fu::tr2],
        &[&|x| fu::tr2i(x, false)],
        // expand tan of sum
        &[same, &|x| eapply(&terms, &fu::tr12(x, true), true)],
    ];
    let start = e.clone();
    for rules in tree {
        e = if let [rule] = rules {
            rule(&e)
        } else {
            let results = rules.iter().map(|rule| rule(&e));
            results.min_by_key(&lops).expect("a rule")
        };
    }
    // (the tree is [identity, (the rules above, one after the other)])
    if lops(&start) <= lops(&e) {
        e = start;
    }
    match coeff {
        Some(c) => c * e,
        None => e,
    }
}
