//! `sympy.sets.conditionset.ConditionSet`: `{x | condition(x) & x in S}`.

use super::{
    contains, contains_new, finite_set, fuzzy_bool, intersection, is_false, is_set, is_true, tuple,
    union,
};
use crate::basic::xreplace;
use crate::construct::raw;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::functions::lambda;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, as_boolean};
use crate::numbers::s;
use crate::py::PyDict;
use crate::relational::equality;
use crate::symbol::dummy;

/// `flatten([sym])`.
fn flatten(sym: &Expr) -> Vec<Expr> {
    if sym.is_cls(C::Tuple) {
        sym.args().iter().flat_map(flatten).collect()
    } else {
        vec![sym.clone()]
    }
}

/// `getattr(i, '_diff_wrt', False)`.
fn diff_wrt(e: &Expr) -> bool {
    if e.is_cls(C::Derivative) {
        // self.expr._diff_wrt and isinstance(self.doit(), Derivative)
        crate::error::not_ported("Derivative._diff_wrt");
    }
    e.is_Symbol() || matches!(e.cls(), C::AppliedUndef | C::Indexed | C::Idx)
}

/// Whether two signatures nest their symbols alike: what
/// `ConditionSet(s, Eq(adummy, 0)).as_dummy().sym` compares.
fn same_shape(a: &Expr, b: &Expr) -> bool {
    match (a.is_cls(C::Tuple), b.is_cls(C::Tuple)) {
        (false, false) => true,
        (true, true) => {
            a.args().len() == b.args().len()
                && a.args().iter().zip(b.args()).all(|(x, y)| same_shape(x, y))
        }
        _ => false,
    }
}

fn share_symbols(a: &Expr, b: &Expr) -> bool {
    let free = b.free_symbols();
    a.free_symbols().iter().any(|x| free.contains(x))
}

/// `ConditionSet(sym, condition, base_set)`.
pub fn new(sym: &Expr, condition: &Expr, base_set: &Expr) -> Expr {
    let mut sym = sym.clone();
    let mut base_set = base_set.clone();
    let flat = flatten(&sym);
    if (1..flat.len()).any(|i| flat[..i].contains(&flat[i])) {
        raise(ErrorKind::BadSignatureError, "Duplicate symbols detected");
    }
    if !is_set(&base_set) {
        raise(
            ErrorKind::TypeError,
            format!("base set should be a Set object, not {base_set}"),
        );
    }
    let mut condition = if condition.is_cls(C::FiniteSet) {
        // (deprecated)
        and(condition
            .args()
            .iter()
            .map(|lhs| equality(lhs, &s::zero()))
            .collect())
    } else {
        condition.clone()
    };
    condition = as_boolean(&condition);
    if is_true(&condition) {
        return base_set;
    }
    if is_false(&condition) || base_set.is_cls(C::EmptySet) {
        return s::empty_set();
    }
    // no simple answers, so now check syms
    if let Some(i) = flat.iter().find(|i| !diff_wrt(i)) {
        raise(ErrorKind::ValueError, format!("`{i}` is not symbol-like"));
    }
    if is_false(&contains(&base_set, &sym)) {
        raise(
            ErrorKind::TypeError,
            format!("sym `{sym}` is not in base_set `{base_set}`"),
        );
    }
    let mut know = None;
    if base_set.is_cls(C::FiniteSet) {
        let (mut yes, mut unknown) = (Vec::new(), Vec::new());
        for i in base_set.args() {
            match fuzzy_bool(&condition.subs(&sym, i)) {
                Some(true) => yes.push(i.clone()),
                Some(false) => {}
                None => unknown.push(i.clone()),
            }
        }
        if unknown.is_empty() {
            return finite_set(yes);
        }
        know = Some(finite_set(yes));
        base_set = finite_set(unknown);
    }
    if base_set.is_cls(C::ConditionSet) {
        let [s_, c, b] = [0, 1, 2].map(|i| base_set.arg(i).clone());
        if !same_shape(&sym, &s_) {
            raise(
                ErrorKind::BadSignatureError,
                "sym does not match sym of base set",
            );
        }
        let pairs = || flat.iter().cloned().zip(flatten(&s_));
        if s_ == sym {
            condition = and(vec![condition, c]);
            base_set = b;
        } else if !share_symbols(&c, &sym) {
            let reps: PyDict<Expr, Expr> = pairs().map(|(k, v)| (v, k)).collect();
            condition = and(vec![condition, xreplace(&c, &reps)]);
            base_set = b;
        } else if !share_symbols(&condition, &s_) {
            let reps: PyDict<Expr, Expr> = pairs().collect();
            sym = xreplace(&sym, &reps);
            condition = and(vec![xreplace(&condition, &reps), c]);
            base_set = b;
        }
    }
    // flatten ConditionSet(Contains(ConditionSet())) expressions
    if condition.is_cls(C::Contains) && sym == *condition.arg(0) {
        return intersection(vec![condition.arg(1).clone(), base_set]);
    }
    let rv = raw(C::ConditionSet, vec![sym, condition, base_set]);
    match know {
        None => rv,
        Some(know) => union(vec![know, rv]),
    }
}

/// `self.bound_symbols`.
pub(crate) fn bound_symbols(e: &Expr) -> Vec<Expr> {
    flatten(e.arg(0))
}

/// `self.free_symbols`.
pub(crate) fn free_symbols(e: &Expr) -> Vec<Expr> {
    let bound = e.arg(0).free_symbols();
    let mut out: Vec<Expr> = e.arg(1).free_symbols();
    out.retain(|x| !bound.contains(x));
    for x in e.arg(2).free_symbols() {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// `self._contains(other)`.
pub(crate) fn contains_(e: &Expr, other: &Expr) -> Option<Expr> {
    fn ok_sig(a: &Expr, b: &Expr) -> bool {
        match (a.is_cls(C::Tuple), b.is_cls(C::Tuple)) {
            (true, true) => {
                a.args().len() == b.args().len()
                    && a.args().iter().zip(b.args()).all(|(i, j)| ok_sig(i, j))
            }
            (a, b) => a == b,
        }
    }
    if !ok_sig(e.arg(0), other) {
        return Some(s::false_());
    }
    // try doing base_cond first and return
    // False immediately if it is False
    let base_cond = contains_new(other, e.arg(2), None);
    if is_false(&base_cond) {
        return Some(s::false_());
    }
    // Substitute other into condition. This could raise e.g. for
    // ConditionSet(x, 1/x >= 0, Reals).contains(0)
    let lamda = lambda::lambda(&tuple(vec![e.arg(0).clone()]), e.arg(1));
    let cond = catch_kind(ErrorKind::TypeError, || {
        lambda::call(&lamda, std::slice::from_ref(other))
    })?;
    Some(and(vec![base_cond, cond]))
}

/// `self.as_relational(other)`.
pub(crate) fn as_relational(e: &Expr, other: &Expr) -> Expr {
    let f = lambda::lambda(e.arg(0), e.arg(1));
    let f = if e.arg(0).is_cls(C::Tuple) {
        if !other.is_cls(C::Tuple) {
            raise(
                ErrorKind::TypeError,
                format!(
                    "Value after * must be an iterable, not {}",
                    other.class_name()
                ),
            );
        }
        lambda::call(&f, other.args())
    } else {
        lambda::call(&f, std::slice::from_ref(other))
    };
    and(vec![f, contains(e.arg(2), other)])
}

/// `self._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new_: &Expr) -> Expr {
    let (sym, base) = (e.arg(0), e.arg(2));
    let mut cond = e.arg(1).clone();
    let adummy = dummy(Some("conditionset"), &[]);
    let insym = crate::basic::has(
        &sym.subs(old, &adummy),
        &[crate::basic::Pattern::Expr(adummy.clone())],
    );
    // prioritize changing a symbol in the base
    let newbase = base.subs(old, new_);
    if newbase != *base {
        if !insym {
            cond = cond.subs(old, new_);
        }
        return new(sym, &cond, &newbase);
    }
    // (no change of bound symbols via subs; an error about the symbol
    // comes from the constructor)
    if !insym && diff_wrt(new_) {
        cond = cond.subs(old, new_);
    }
    new(sym, &cond, base)
}
