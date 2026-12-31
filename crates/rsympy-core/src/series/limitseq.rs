//! `sympy.series.limitseq`: limits of sequences.

use crate::accumbounds;
use crate::basic::{Pattern, atoms, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, abs, call};
use crate::generated::ClassId as C;
use crate::limit;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::{factor, gammasimp};
use crate::py::PyDict;
use crate::rewrite::rewrite;
use crate::symbol::dummy;

/// `difference_delta(expr, n, step)`: `expr` at `n + step` less `expr` at
/// `n`.
pub fn difference_delta(expr: &Expr, n: Option<&Expr>, step: &Expr) -> Expr {
    let n = match n {
        Some(n) => n.clone(),
        None => match expr.free_symbols().as_slice() {
            [n] => n.clone(),
            [] => return s::zero(),
            _ => raise(
                ErrorKind::ValueError,
                format!(
                    "Since there is more than one variable in the expression, a variable \
                     must be supplied to take the difference of {expr}"
                ),
            ),
        },
    };
    if !step.is_number() || step.is_finite() == Some(false) {
        raise(ErrorKind::ValueError, "Step should be a finite number.");
    }
    if let Some(result) = eval_difference_delta(expr, &n, step)
        && result.truthy()
    {
        return result;
    }
    ops::sub(&expr.subs(&n, &ops::add(&n, step)), expr)
}

/// `expr._eval_difference_delta(n, step)`, for the classes that have it.
fn eval_difference_delta(expr: &Expr, n: &Expr, step: &Expr) -> Option<Expr> {
    let dd = |e: &Expr| difference_delta(e, Some(n), step);
    let shifted = |e: &Expr| e.subs(n, &ops::add(n, step));
    match expr.cls() {
        C::Add => Some(expr.func(expr.args().iter().map(dd).collect())),
        C::Mul => {
            let arg0 = expr.arg(0);
            let rest = crate::mul::mul(expr.args()[1..].to_vec());
            Some(ops::add(
                &ops::mul(&shifted(arg0), &dd(&rest)),
                &ops::mul(&dd(arg0), &rest),
            ))
        }
        C::Pow => {
            let (b, e) = (expr.arg(0), expr.arg(1));
            (e.has(n) && !b.has(n)).then(|| {
                let growth = ops::pow(b, &ops::sub(&shifted(e), e));
                ops::mul(&(growth - 1), expr)
            })
        }
        C::Sum => {
            let (last, rest) = expr.args().split_last().expect("a Sum has args");
            let [k, _, upper] = last.args() else {
                raise(ErrorKind::ValueError, "not enough values to unpack")
            };
            let f = match rest {
                [f] => f.clone(),
                _ => expr.func(rest.to_vec()),
            };
            let limits = crate::containers::tuple(vec![k.clone(), upper + 1, shifted(upper)]);
            let sum = crate::concrete::with_limits(C::Sum, &f, &[limits]);
            Some(sum.doit(&Hints::default()))
        }
        _ => None,
    }
}

/// `dominant(expr, n)`: the term of a sum that dominates all others for
/// `n -> oo`; `None` when no single one does.
pub fn dominant(expr: &Expr, n: &Expr) -> Option<Expr> {
    let terms = expr
        .expand(true, &Hints::flags(&[("func", true)]))
        .add_args();
    let (last, others) = terms.split_last().expect("a term");
    let mut term0 = last.clone();
    let mut comparable = 1;
    for t in others {
        let r = ops::div(&term0, t);
        let mut e = gammasimp(&r);
        if e == r {
            e = factor(&r);
        }
        let l = limit_seq(&e, Some(n), 5)?;
        if l.is_zero() == Some(true) {
            term0 = t.clone();
            comparable = 1;
        } else if l != s::infinity() && l != s::negative_infinity() {
            comparable += 1;
        }
    }
    (comparable == 1).then_some(term0)
}

/// `_limit_inf(expr, n)`.
fn limit_inf(expr: &Expr, n: &Expr) -> Option<Expr> {
    match catch(|| limit::compute_limit(expr, n, &s::infinity(), "+")) {
        Ok(l) => Some(l),
        Err(e)
            if matches!(
                e.kind,
                ErrorKind::NotImplementedError | ErrorKind::PoleError
            ) =>
        {
            None
        }
        Err(e) => reraise(e),
    }
}

/// `_limit_seq(expr, n, trials)`.
fn limit_seq_trials(expr: &Expr, n: &Expr, trials: usize) -> Option<Expr> {
    let mut expr = expr.clone();
    let without_sum = |e: &Expr| {
        if e.has_cls(C::Sum) {
            None
        } else {
            limit_inf(e, n)
        }
    };
    let step = s::one();
    let delta = |t: &Expr| difference_delta(&t.expand(true, &Hints::default()), Some(n), &step);
    for _ in 0..trials {
        if let Some(result) = without_sum(&expr) {
            return Some(result);
        }

        let (num, den) = expr.as_numer_denom();
        if !den.has(n) || !num.has(n) {
            return limit_inf(&expr.doit(&Hints::default()), n);
        }

        let (num, den) = (delta(&num), delta(&den));
        expr = gammasimp(&ops::div(&num, &den));
        if let Some(result) = without_sum(&expr) {
            return Some(result);
        }

        let (num, den) = expr.as_numer_denom();
        let num = dominant(&num, n)?;
        let den = dominant(&den, n)?;
        expr = gammasimp(&ops::div(&num, &den));
    }
    None
}

/// `limit_seq(expr, n, trials)`: the limit of a sequence as its index
/// tends to infinity; `None` when it is not found.
pub fn limit_seq(expr: &Expr, n: Option<&Expr>, trials: usize) -> Option<Expr> {
    let free = expr.free_symbols();
    let n = match n {
        None => match free.as_slice() {
            [n] => n.clone(),
            [] => return Some(expr.clone()),
            _ => raise(
                ErrorKind::ValueError,
                "Expression has more than one variable. Please specify a variable.",
            ),
        },
        Some(n) if !free.contains(n) => return Some(expr.clone()),
        Some(n) => n.clone(),
    };

    let class = Pattern::Class;
    let hints = Hints::default();
    let expr = rewrite(expr, &[class(C::Fibonacci)], "GoldenRatio", true, &hints);
    let factorials = [class(C::Factorial), class(C::Subfactorial)];
    let expr = rewrite(&expr, &factorials, "gamma", true, &hints);
    let index = |facts: &[Fact]| {
        let facts: Vec<(Fact, bool)> = facts.iter().map(|f| (*f, true)).collect();
        dummy(Some("n"), &facts)
    };
    let n_ = index(&[Fact::Integer, Fact::Positive]);
    let n1 = index(&[Fact::Odd, Fact::Positive]);
    let n2 = index(&[Fact::Even, Fact::Positive]);
    let with = |v: &Expr| {
        let rule: PyDict<Expr, Expr> = [(n.clone(), v.clone())].into_iter().collect();
        expr.xreplace(&rule)
    };

    // If there is a negative term raised to a power involving n, or a
    // trigonometric function, then consider even and odd n separately.
    let alternates = atoms(&expr, &[class(C::Pow)]).iter().any(|p| {
        let (b, e) = p.as_base_exp();
        b.is_negative() == Some(true) && e.has(&n)
    });
    let l1;
    if alternates || has(&expr, &[class(C::Cos), class(C::Sin)]) {
        l1 = limit_seq_trials(&with(&n1), &n1, trials);
        if let Some(l1) = &l1 {
            let l2 = limit_seq_trials(&with(&n2), &n2, trials);
            if Some(l1) != l2.as_ref() {
                if !l1.is_comparable() {
                    return None;
                }
                let Some(l2) = l2 else {
                    raise(
                        ErrorKind::AttributeError,
                        "'NoneType' object has no attribute 'is_comparable'",
                    )
                };
                if !l2.is_comparable() {
                    return None;
                }
                let both = vec![l1.clone(), l2];
                return Some(accumbounds::new(
                    &call(C::Min, both.clone()),
                    &call(C::Max, both),
                ));
            }
        }
    } else {
        l1 = limit_seq_trials(&with(&n_), &n_, trials);
    }
    if l1.is_some() {
        return l1;
    }
    if expr.is_Add() {
        let limits: Vec<Option<Expr>> = expr
            .args()
            .iter()
            .map(|term| limit_seq(term, Some(&n), trials))
            .collect();
        return limits
            .into_iter()
            .collect::<Option<Vec<Expr>>>()
            .map(crate::add::add);
    }
    // Maybe the absolute value is easier to deal with (though not if
    // it has a Sum). If it tends to 0, the limit is 0.
    if !expr.has_cls(C::Sum) {
        let lim = limit_seq_trials(&abs(&with(&n_)), &n_, trials)?;
        if lim.is_zero() == Some(true) {
            return Some(s::zero());
        }
    }
    None
}
