//! The `_eval_subs` methods of `And`, `Or` and `Xor`
//! (`sympy/logic/boolalg.py`).

use std::cell::Cell;
use std::collections::HashSet;

use crate::error::{ErrorKind, SympyError, catch, raise, reraise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::eq_py_bool;
use crate::numbers::s;

/// `e._eval_subs(old, new)` for an `And`, `Or` or `Xor`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    let replacement = (old.cls() == e.cls()).then_some((old, new));
    match e.cls() {
        C::Xor => {
            // If old is Xor, replace the parts of the arguments with new
            // if all are there
            let (old, new) = replacement?;
            replace_args(e.args(), old, new).map(|args| e.func(args))
        }
        _ => Some(and_or(e, &|i| i.subs(old, new), replacement)),
    }
}

/// `set(args) - set(old.args)` plus `new`, when every arg of `old` is in
/// `args`. (A set in SymPy; the classes sort their args themselves.)
fn replace_args(args: &[Expr], old: &Expr, new: &Expr) -> Option<Vec<Expr>> {
    let old_set: HashSet<&Expr> = old.args().iter().collect();
    if !old_set.iter().all(|a| args.contains(a)) {
        return None;
    }
    let mut out: Vec<Expr> = args
        .iter()
        .filter(|a| !old_set.contains(a))
        .cloned()
        .collect();
    if !out.contains(new) {
        out.push(new.clone());
    }
    Some(out)
}

/// `And._eval_subs` and `Or._eval_subs`, with `i.subs(old, new)` given as
/// `sub` and `(old, new)` as `replacement` when `old` is of the class of
/// `e`.
pub(crate) fn and_or(
    e: &Expr,
    sub: &dyn Fn(&Expr) -> Expr,
    replacement: Option<(&Expr, &Expr)>,
) -> Expr {
    let mut args = match and_or_args(e, &|i| Some(sub(i))) {
        Ok(args) => args,
        Err(result) => return result,
    };
    // If old is And (Or), replace the parts of the arguments with new if
    // all are there
    if let Some((old, new)) = replacement
        && let Some(replaced) = replace_args(&args, old, new)
    {
        args = replaced;
    }
    e.func(args)
}

/// `And._eval_subs(old, new)` and `Or._eval_subs(old, new)` for a function
/// class `new`: `sub(i)` is `None` where the class takes the place of `i`.
pub(crate) fn and_or_class(e: &Expr, old: &Expr, sub: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
    let has_class = Cell::new(false);
    let args = and_or_args(e, &|i| {
        let i = sub(i);
        if i.is_none() {
            has_class.set(true);
        }
        i
    });
    let args = match args {
        Ok(args) => args,
        Err(result) => return result,
    };
    if has_class.get() || old.cls() == e.cls() && old.args().iter().all(|a| args.contains(a)) {
        // self.func(*args) with the class in args
        raise(ErrorKind::SympifyError, "SympifyError: a function class");
    }
    e.func(args)
}

/// The arguments of `e` after `sub`, without the neutral ones and those
/// `sub` gives no expression for; `Err` is the value of `e` when one of
/// them decides it.
fn and_or_args(e: &Expr, sub: &dyn Fn(&Expr) -> Option<Expr>) -> Result<Vec<Expr>, Expr> {
    // the value that decides the result: False for And, True for Or
    let absorbing = e.is_cls(C::Or);
    let mut args = Vec::new();
    let mut bad: Option<SympyError> = None;
    for i in e.args() {
        let i = match catch(|| sub(i)) {
            Ok(Some(i)) => i,
            Ok(None) => continue,
            Err(err) if err.kind.is_subclass_of(ErrorKind::TypeError) => {
                // store TypeError
                bad.get_or_insert(err);
                continue;
            }
            Err(err) => reraise(err),
        };
        if eq_py_bool(&i, absorbing) {
            return Err(if absorbing { s::true_() } else { s::false_() });
        } else if !eq_py_bool(&i, !absorbing) {
            args.push(i);
        }
    }
    if let Some(err) = bad {
        // let it raise
        reraise(err);
    }
    Ok(args)
}
