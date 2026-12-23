//! The series methods of `Expr` (`core.expr`), with the hooks of `Add`,
//! `Mul`, `Pow`, `Function`, `Derivative`, `Integral`, `Order` and `Subs`.
//!
//! `n` is Python's int. `logx` is `None` or the symbol that stands for
//! `log(x)`; `cdir` is the direction (0, 1, -1 or a complex number).

use crate::error::not_ported;
use crate::expr::Expr;

/// `e.series(x, x0, n, dir, logx, cdir)` for an int `n`.
pub fn series(
    _e: &Expr,
    _x: Option<&Expr>,
    _x0: &Expr,
    _n: i64,
    _dir: &str,
    _logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    not_ported("Expr.series")
}

/// `e.nseries(x, x0, n, dir, logx, cdir)` at `x0 = 0` with `dir = "+"`:
/// how SymPy's own code calls it.
pub fn nseries(_e: &Expr, _x: &Expr, _n: i64, _logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    not_ported("Expr.nseries")
}

/// `e._eval_nseries(x, n, logx, cdir)`, dispatched on the class of `e`.
pub fn eval_nseries(_e: &Expr, _x: &Expr, _n: i64, _logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    not_ported("Expr._eval_nseries")
}

/// `e.as_leading_term(x, logx=logx, cdir=cdir)`.
pub fn as_leading_term(_e: &Expr, _x: &Expr, _logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    not_ported("Expr.as_leading_term")
}

/// `e._eval_as_leading_term(x, logx, cdir)`, dispatched on the class of
/// `e`; `None` is Python's None.
pub fn eval_as_leading_term(
    _e: &Expr,
    _x: &Expr,
    _logx: Option<&Expr>,
    _cdir: &Expr,
) -> Option<Expr> {
    not_ported("Expr._eval_as_leading_term")
}

/// `e.leadterm(x, logx=logx, cdir=cdir)`: `(c, ex)` with leading term
/// `c*x**ex`.
pub fn leadterm(_e: &Expr, _x: &Expr, _logx: Option<&Expr>, _cdir: &Expr) -> (Expr, Expr) {
    not_ported("Expr.leadterm")
}

/// `e.aseries(x, n, bound, hir)`.
pub fn aseries(_e: &Expr, _x: Option<&Expr>, _n: i64, _bound: i64, _hir: bool) -> Expr {
    not_ported("Expr.aseries")
}

/// `e.removeO()`.
pub fn remove_o(e: &Expr) -> Expr {
    if e.is_Order() {
        return crate::numbers::s::zero();
    }
    if !e.is_Add() {
        return e.clone();
    }
    let args = e.args().iter().filter(|a| !a.is_Order());
    crate::add::new_rawargs(e, args.cloned().collect())
}

/// `e.getO()`.
pub fn get_o(e: &Expr) -> Option<Expr> {
    if e.is_Order() {
        return Some(e.clone());
    }
    if !e.is_Add() {
        return None;
    }
    let args: Vec<Expr> = e.args().iter().filter(|a| a.is_Order()).cloned().collect();
    (!args.is_empty()).then(|| crate::add::new_rawargs(e, args))
}

/// `e.getn()`: the order of the Order term.
pub fn getn(_e: &Expr) -> Option<Expr> {
    not_ported("Expr.getn")
}

/// `Function._eval_nseries(x, n, logx, cdir)`: what a class's own hook
/// calls as `super()._eval_nseries(...)`.
pub fn function_eval_nseries(
    _e: &Expr,
    _x: &Expr,
    _n: i64,
    _logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    not_ported("Function._eval_nseries")
}
