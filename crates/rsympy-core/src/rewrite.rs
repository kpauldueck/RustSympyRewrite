//! `Basic.rewrite`: rewriting an expression in terms of other functions,
//! through the `_eval_rewrite_as_<rule>` methods of its nodes; and the
//! methods of that kind that `Pow` and `Exp1` have.

use std::cell::{Cell, RefCell};

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{
    HintValue, Hints, call_with, eval_rewrite_as_of, eval_rewrite_of, exp, exponential, log,
};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::Obj;

#[doc(hidden)]
impl Expr {
    /// `self.rewrite(rule)` for a rule named `rule` (`rule.__name__`:
    /// "exp", "cos", "sqrt", "Pow", ...).
    pub fn rewrite(&self, rule: &str) -> Expr {
        rewrite(self, &[], rule, true, &Hints::default())
    }
}

/// `expr.rewrite(pattern, rule, deep=deep, **hints)`: with an empty
/// `pattern` (classes), every node is rewritten.
pub fn rewrite(expr: &Expr, pattern: &[Pattern], rule: &str, deep: bool, hints: &Hints) -> Expr {
    // Special case: map `abs` to `Abs`
    let rule = if rule == "abs" { "Abs" } else { rule };
    let present: Vec<Pattern> = pattern
        .iter()
        .filter(|p| has(expr, std::slice::from_ref(p)))
        .cloned()
        .collect();
    if !pattern.is_empty() && present.is_empty() {
        return expr.clone();
    }
    let _nested = Nested::enter();
    // hereafter, empty pattern is interpreted as all pattern.
    rewrite_node(expr, &present, rule, deep, hints)
}

thread_local! {
    /// The rule that Python code gave, for the methods of its own classes.
    static RULE: RefCell<Option<(String, Obj)>> = const { RefCell::new(None) };
}

/// Runs `f`, which rewrites by the rule `o` called `name`.
pub(crate) fn with_rule<T>(name: &str, o: &Obj, f: impl FnOnce() -> T) -> T {
    struct Back(Option<(String, Obj)>);
    impl Drop for Back {
        fn drop(&mut self) {
            RULE.set(self.0.take());
        }
    }
    let _back = Back(RULE.replace(Some((name.to_string(), o.clone()))));
    f()
}

/// The rule called `name`, as SymPy's code passes it on.
pub(crate) fn rule_object(name: &str) -> Obj {
    let given = RULE.with_borrow(|r| r.as_ref().filter(|r| r.0 == name).map(|r| r.1.clone()));
    given
        .or_else(|| crate::parsing::namespace::default_global_obj(name))
        .unwrap_or_else(|| Obj::str(name))
}

/// Counts the `rewrite` calls that `_eval_rewrite_as_*` methods make inside
/// each other: some never end (`besseli(n, x).rewrite(jn)` for an integer
/// `n`), which Python stops.
struct Nested;

thread_local! {
    static NESTED: Cell<u32> = const { Cell::new(0) };
}

impl Nested {
    fn enter() -> Nested {
        let depth = NESTED.get();
        if depth == 60 {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        NESTED.set(depth + 1);
        Nested
    }
}

impl Drop for Nested {
    fn drop(&mut self) {
        NESTED.set(NESTED.get() - 1);
    }
}

/// `Basic._rewrite(pattern, rule, method, deep=deep, **hints)`. (The
/// recursive calls do not pass `deep` on, so it is `True` below the root.)
fn rewrite_node(e: &Expr, pattern: &[Pattern], rule: &str, deep: bool, hints: &Hints) -> Expr {
    let args: Vec<Expr> = if deep {
        e.args()
            .iter()
            .map(|a| rewrite_node(a, pattern, rule, true, hints))
            .collect()
    } else {
        e.args().to_vec()
    };
    if pattern.is_empty() || pattern.iter().any(|p| p.isinstance(e)) {
        let rewritten = match eval_rewrite_as_of(e, rule, &args, hints) {
            Some(rewritten) => rewritten,
            None => eval_rewrite_of(e, rule, &args, hints),
        };
        if let Some(rewritten) = rewritten {
            return rewritten;
        }
    }
    // (a unit loses its `is_prefixed` in `func`, but the `Pow` or `Mul` that is
    // made with it is equal to one in SymPy's cache, which has the unit
    // that was there before)
    if args.is_empty() || (e.is_cls(C::Quantity) && args == e.args()) {
        return e.clone();
    }
    // SymPy's cache of these constructors finds the old object again, with
    // all that the parts have besides their args (a prefixed Quantity)
    let new = e.func(args);
    if new == *e { e.clone() } else { new }
}

// ---------------------------------------------------------------------------
// the rewrites of Pow and Exp1

/// `Equality._eval_rewrite_as_Add(L, R, evaluate=True)`.
pub(crate) fn equality_rewrite_add(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    crate::ctx::warn_deprecated();
    let (l, r) = (&args[0], &args[1]);
    if crate::numbers::py_eq(l, &crate::numbers::s::zero()) {
        return Some(r.clone());
    }
    if crate::numbers::py_eq(r, &crate::numbers::s::zero()) {
        return Some(l.clone());
    }
    let all = || {
        let mut v = l.add_args();
        v.extend(crate::ops::neg(r).add_args());
        v
    };
    Some(match h.get("evaluate") {
        // no cancellation, but canonical
        Some(HintValue::None) => crate::add::unevaluated_add(all()),
        // no cancellation, not canonical
        Some(HintValue::Bool(false)) => crate::add::from_args(all(), None),
        // allow cancellation of args
        _ => crate::ops::sub(l, r),
    })
}

/// `Pow._eval_rewrite_as_exp(base, expo)`.
pub(crate) fn pow_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (base, expo) = (&args[0], &args[1]);
    let has_exp = |e: &Expr| has(e, &[Pattern::Class(C::Exp)]);
    if base.is_zero() == Some(true) || has_exp(base) || has_exp(expo) {
        return Some(base.pow(expo));
    }
    let has_symbol = |e: &Expr| e.has_a(Tag::Symbol);
    // delay evaluation if expo is non symbolic
    // (as exp(x*log(5)) automatically reduces to x**5)
    let evaluate = has_symbol(expo);
    if !has_symbol(base) {
        let i = s::imaginary_unit();
        let v = log(&crate::functions::abs(base)) + i * crate::functions::arg(base);
        return Some(exp(&(v * expo)));
    }
    let x = log(base) * expo;
    Some(if crate::ctx::exp_is_pow() {
        crate::power::pow_with(&s::exp1(), &x, evaluate)
    } else {
        call_with(C::Exp, vec![x], Some(evaluate))
    })
}

/// The exponent of a power of `E`.
fn exponent_of_e(e: &Expr) -> Option<&Expr> {
    e.arg(0).is_cls(C::Exp1).then(|| e.arg(1))
}

/// `Pow._eval_rewrite_as_sin(base, exp)`: `exp`'s, for `E**x`.
pub(crate) fn pow_rewrite_sin(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    exponential::exp_rewrite_sin(e, &[exponent_of_e(e)?.clone()], h)
}

/// `Pow._eval_rewrite_as_cos(base, exp)`: `exp`'s, for `E**x`.
pub(crate) fn pow_rewrite_cos(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    exponential::exp_rewrite_cos(e, &[exponent_of_e(e)?.clone()], h)
}

/// `Pow._eval_rewrite_as_tanh(base, exp)`: `exp`'s, for `E**x`.
pub(crate) fn pow_rewrite_tanh(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    exponential::exp_rewrite_tanh(e, &[exponent_of_e(e)?.clone()], h)
}

/// `Pow._eval_rewrite_as_sqrt(base, exp)`: `exp`'s, for `E**x`.
pub(crate) fn pow_rewrite_sqrt(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    if !args[0].is_cls(C::Exp1) {
        return None;
    }
    exponential::exp_rewrite_sqrt(e, &args[1..], h)
}

/// `Exp1._eval_rewrite_as_sin()`: `exp`'s, for `E = exp(1)`.
pub(crate) fn exp1_rewrite_sin(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    exponential::exp_rewrite_sin(e, &[s::one()], h)
}

/// `Exp1._eval_rewrite_as_cos()`: `exp`'s, for `E = exp(1)`.
pub(crate) fn exp1_rewrite_cos(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    exponential::exp_rewrite_cos(e, &[s::one()], h)
}
