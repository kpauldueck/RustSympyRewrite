//! `sympy.assumptions.assume`: evaluating predicates, and the assumptions
//! that hold globally.

use std::cell::RefCell;

use super::{P, arguments, function, handlers, relation};
use crate::error::{ErrorKind, catch_kind};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::relational::Fuzzy;

thread_local! {
    static GLOBAL: RefCell<Vec<Expr>> = const { RefCell::new(Vec::new()) };
}

/// The members of `global_assumptions` (a set in SymPy; here in the order
/// they were added).
pub fn global_assumptions() -> Vec<Expr> {
    GLOBAL.with(|g| g.borrow().clone())
}

/// `global_assumptions.add(*assumptions)`.
pub fn add_global_assumptions(assumptions: &[Expr]) {
    GLOBAL.with(|g| {
        let mut g = g.borrow_mut();
        for a in assumptions {
            if !g.contains(a) {
                g.push(a.clone());
            }
        }
    });
}

/// Replaces the members of `global_assumptions`.
pub fn set_global_assumptions(assumptions: Vec<Expr>) {
    GLOBAL.with(|g| *g.borrow_mut() = assumptions);
}

/// `with assuming(*assumptions): f()`.
pub fn assuming<T>(assumptions: &[Expr], f: impl FnOnce() -> T) -> T {
    struct Restore(Vec<Expr>);
    impl Drop for Restore {
        fn drop(&mut self) {
            set_global_assumptions(std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(global_assumptions());
    add_global_assumptions(assumptions);
    f()
}

/// `predicate.eval(args, assumptions)`: the answer of the handlers for these
/// arguments, without logical inference.
pub fn eval(predicate: &Expr, args: &[Expr], assumptions: &Expr) -> Fuzzy {
    let Some(p) = P::of(predicate) else {
        // UndefinedPredicate.eval: it has no handlers (register_handler is
        // for Python classes)
        return Fuzzy::Py(None);
    };
    if p.is_binary_relation() {
        return relation::equality::eval(p, args, assumptions);
    }
    // `except NotImplementedError: pass`. (Handlers take one argument, so
    // for more there is no signature.)
    let [x] = args else {
        return Fuzzy::Py(None);
    };
    Fuzzy::Py(
        catch_kind(ErrorKind::NotImplementedError, || {
            handlers::dispatch(p, x, assumptions)
        })
        .flatten(),
    )
}

/// `applied._eval_ask(assumptions)`.
pub fn eval_ask(applied: &Expr, assumptions: &Expr) -> Fuzzy {
    if applied.is_cls(C::AppliedBinaryRelation) {
        relation::binrel::eval_ask(applied, assumptions)
    } else {
        eval(function(applied), arguments(applied), assumptions)
    }
}

/// `applied.binary_symbols`.
pub fn binary_symbols(applied: &Expr) -> Vec<Expr> {
    let args = arguments(applied);
    match P::of(function(applied)) {
        Some(P::IsTrue) => {
            let i = &args[0];
            if i.is_Boolean() || i.is_Symbol() {
                return crate::relational::binary_symbols(i);
            }
        }
        Some(P::Eq | P::Ne) => {
            if args.contains(&s::true_()) || args.contains(&s::false_()) {
                if args[0].is_Symbol() {
                    return vec![args[0].clone()];
                } else if args[1].is_Symbol() {
                    return vec![args[1].clone()];
                }
            }
        }
        _ => {}
    }
    vec![]
}
