//! Bound symbols: `bound_symbols`, `Basic.canonical_variables`,
//! `Basic.as_dummy` and `Basic.dummy_eq`.
//!
//! Ported from `sympy/core/basic.py`, `core/function.py` and
//! `concrete/expr_with_limits.py`. SymPy's sets are lists in first-seen
//! order here; nothing below depends on their order.

use crate::basic::{Pattern, SubsArgs, has, subs, xreplace};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::py::PyDict;
use crate::symbol::{dummy, symbol};

/// `hasattr(e, 'bound_symbols')`: `Lambda` (and `IdentityFunction`),
/// `Subs`, `ConditionSet`, `ArrayComprehension` and the `ExprWithLimits` (`Integral`, `Sum`, `Product`).
pub(crate) fn has_bound_symbols(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Lambda
            | C::IdentityFunction
            | C::Subs
            | C::ConditionSet
            | C::ArrayComprehension
            | C::ArrayComprehensionMap
    ) || e.is_a(Tag::ExprWithLimits)
}

/// `e.bound_symbols` (`None` where the class has no such property).
pub fn bound_symbols(e: &Expr) -> Option<Vec<Expr>> {
    match e.cls() {
        C::Lambda | C::IdentityFunction => Some(crate::functions::lambda::variables(e)),
        C::ArrayComprehension | C::ArrayComprehensionMap => Some(
            (crate::tensor::array::comprehension::limits(e).iter())
                .map(|l| l.arg(0).clone())
                .collect(),
        ),
        C::Subs => Some(e.arg(1).args().to_vec()),
        C::ConditionSet => Some(crate::sets::conditionset::bound_symbols(e)),
        _ if e.is_a(Tag::ExprWithLimits) => Some(
            e.args()[1..]
                .iter()
                .filter(|l| l.args().len() != 1)
                .map(|l| l.arg(0).clone())
                .collect(),
        ),
        _ => None,
    }
}

fn update(set: &mut Vec<Expr>, items: Vec<Expr>) {
    for i in items {
        if !set.contains(&i) {
            set.push(i);
        }
    }
}

/// `e.canonical_variables`: each bound symbol with the Symbol `_0`, `_1`,
/// ... that replaces it, skipping the names of the free symbols.
pub fn canonical_variables(e: &Expr) -> PyDict<Expr, Expr> {
    let mut reps = PyDict::new();
    let Some(bound) = bound_symbols(e) else {
        return reps;
    };
    // watch out for free symbol that are not in bound symbols;
    // those that are in bound symbols are about to get changed
    let names: Vec<String> = e
        .free_symbols()
        .iter()
        .filter(|i| !bound.contains(i))
        .map(|i| match i.name() {
            Some(n) => n.to_string(),
            None if i.is_cls(C::Indexed) => i.to_string(),
            None if i.is_cls(C::MatrixSymbol) => crate::matrices::expressions::name(i),
            None => not_ported(format!("{}.name of a free symbol", i.class_name())),
        })
        .collect();
    let mut dums = (0..).map(|i| format!("_{i}"));
    for b in bound {
        let mut d = dums.next().expect("endless");
        if b.is_Symbol() {
            while names.contains(&d) {
                d = dums.next().expect("endless");
            }
        }
        reps.insert(b, symbol(&d));
    }
    reps
}

/// `e.as_dummy()`: `e` with every object with bound symbols rewritten in
/// terms of the canonical symbols (for a Symbol, `Symbol.as_dummy`).
pub fn as_dummy(e: &Expr) -> Expr {
    fn can(x: &Expr) -> Expr {
        // mask free that shadow bound
        let free = x.free_symbols();
        let mut d: Vec<(Expr, Expr)> = Vec::new();
        for i in bound_symbols(x).expect("an object with bound symbols") {
            if free.contains(&i) && !d.iter().any(|(k, _)| *k == i) {
                d.push((i, dummy(None, &[])));
            }
        }
        let x = subs(x, SubsArgs::Unordered(d.clone()), false);
        // replace bound with canonical names
        let x = xreplace(&x, &canonical_variables(&x));
        // return after undoing masking
        xreplace(&x, &d.into_iter().map(|(k, v)| (v, k)).collect())
    }

    if e.is_Symbol() {
        return crate::symbol::as_dummy(e);
    }
    if !has(e, &[Pattern::Tag(Tag::Symbol)]) {
        return e.clone();
    }
    crate::matching::replace_filter(e, &has_bound_symbols, &can, false)
}

/// `e.dummy_eq(other, symbol)`: whether the two are equal when the one
/// Dummy of `e` stands for `symbol` (or the only free symbol of `other`).
pub fn dummy_eq(e: &Expr, other: &Expr, sym: Option<&Expr>) -> bool {
    let s = as_dummy(e);
    let o = as_dummy(other);
    let dummies: Vec<Expr> = s
        .free_symbols()
        .into_iter()
        .filter(|i| i.is_Dummy())
        .collect();
    let [d] = dummies.as_slice() else {
        return s == o;
    };
    let sym = match sym {
        Some(x) => x.clone(),
        None => match o.free_symbols().as_slice() {
            [x] => x.clone(),
            _ => return s == o,
        },
    };
    // tmp = dummy.__class__()
    let tmp = dummy(None, &[]);
    let rule =
        |k: &Expr| -> PyDict<Expr, Expr> { [(k.clone(), tmp.clone())].into_iter().collect() };
    xreplace(&s, &rule(d)) == xreplace(&o, &rule(&sym))
}
