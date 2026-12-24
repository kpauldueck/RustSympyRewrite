//! SymPy's own source expressions, evaluated by the parser's evaluator.
//!
//! The Laplace transforms are tables of formulas. Writing them here as the
//! Python text SymPy has keeps them exact: operator order, Python's `3/2`
//! (a float), what is sympified and what is not.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::numbers::s;
use crate::parsing::eval::{Compiled, compile_eval_str, eval_expr};
use crate::parsing::namespace::Namespace;
use crate::parsing::pyobj::Obj;

thread_local! {
    static COMPILED: RefCell<HashMap<&'static str, Rc<Compiled>>> = RefCell::default();
}

/// `eval(code)` in SymPy's namespace with these variables.
pub fn eval(code: &'static str, vars: &[(&str, &Expr)]) -> Obj {
    let compiled = COMPILED.with(|c| c.borrow().get(code).cloned());
    let compiled = compiled.unwrap_or_else(|| {
        let new = Rc::new(compile_eval_str(code));
        COMPILED.with(|c| c.borrow_mut().insert(code, new.clone()));
        new
    });
    let mut ns = Namespace::new();
    for (name, value) in vars {
        ns.local_set(name, Obj::Expr((*value).clone()));
    }
    eval_expr(&compiled, &mut ns)
}

/// [`eval`] for an expression.
pub fn expr(code: &'static str, vars: &[(&str, &Expr)]) -> Expr {
    match eval(code, vars) {
        Obj::Expr(e) => e,
        Obj::Int(i) => Expr::integer(i),
        Obj::Bool(true) => s::true_(),
        Obj::Bool(false) => s::false_(),
        o => not_ported(format!("the value {o:?} of {code}")),
    }
}
