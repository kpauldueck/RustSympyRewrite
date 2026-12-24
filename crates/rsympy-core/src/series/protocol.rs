//! The series methods of `Expr` (`core.expr`), with the hooks of `Add`,
//! `Mul`, `Pow`, `Function`, `Derivative`, `Integral`, `Order` and `Subs`.
//!
//! `n` is Python's int. SymPy itself sometimes passes a Rational on (the
//! order of a term like `x**(3/2)`), so each function that takes `n` has a
//! twin named `.._to` that takes it as an expression. `logx` is `None` or
//! the symbol that stands for `log(x)`; `cdir` is the direction (0, 1, -1 or
//! a complex number).

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::head_of;
use crate::generated::{Method, Tag};
use crate::numbers::s;

pub use super::aseries::aseries;
pub use super::expr::{as_leading_term, dir, get_o, getn, leadterm, remove_o, series};
pub use super::lseries::{Terms, lseries, series_terms};
pub use crate::order::extract_leading_order;

/// `raise AttributeError` for a method that `e` does not have.
fn no_method(e: &Expr, method: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{method}'", e.class_name()),
    )
}

/// `e.nseries(x, x0, n, dir, logx, cdir)` at `x0 = 0` with `dir = "+"`:
/// how SymPy's own code calls it.
pub fn nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    nseries_to(e, x, &Expr::integer(n), logx, cdir)
}

/// [`nseries`] for an `n` that need not be an int.
pub fn nseries_to(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    if !e.is_a(Tag::Expr) {
        no_method(e, "nseries");
    }
    if !e.free_symbols().contains(x) {
        return e.clone();
    }
    eval_nseries_to(e, x, n, logx, cdir)
}

/// `e._eval_nseries(x, n, logx, cdir)`, dispatched on the class of `e`.
pub fn eval_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    eval_nseries_to(e, x, &Expr::integer(n), logx, cdir)
}

/// [`eval_nseries`] for an `n` that need not be an int.
pub fn eval_nseries_to(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    match e.method_owner(Method::EvalNseries) {
        "AtomicExpr" | "Order" => e.clone(),
        "Add" => super::add::eval_nseries(e, x, n, logx, cdir),
        "Mul" => super::mul::eval_nseries(e, x, n, logx, cdir),
        "Pow" => super::power::eval_nseries(e, x, n, logx, cdir),
        "Derivative" => super::nodes::derivative_eval_nseries(e, x, n, logx),
        "Subs" => super::nodes::subs_eval_nseries(e, x, n, logx),
        "Integral" => super::nodes::integral_eval_nseries(e, x, n, logx),
        "Expr" => raise(
            ErrorKind::NotImplementedError,
            format!(
                "The _eval_nseries method should be added to {}",
                e.class_name()
            ),
        ),
        "" => no_method(e, "_eval_nseries"),
        _ if e.is_a(Tag::Application) => head_of(e).eval_nseries_to(e, x, n, logx, cdir),
        o => not_ported(format!("{o}._eval_nseries")),
    }
}

/// `e._eval_nseries(x, n, logx)`: `Expr`'s own method, which classes without
/// one inherit (Min, Max), has no default for the `cdir` that is missing.
pub fn eval_nseries_without_cdir(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    if e.method_owner(Method::EvalNseries) == "Expr" {
        raise(
            ErrorKind::TypeError,
            "Expr._eval_nseries() missing 1 required positional argument: 'cdir'",
        );
    }
    eval_nseries_to(e, x, n, logx, &s::zero())
}

/// `e._eval_as_leading_term(x, logx, cdir)`, dispatched on the class of
/// `e`; `None` is Python's None.
pub fn eval_as_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Option<Expr> {
    Some(match e.method_owner(Method::EvalAsLeadingTerm) {
        "Expr" | "AppliedUndef" => e.clone(),
        "FourierSeries" | "FormalPowerSeries" => {
            return super::series_class::eval_as_leading_term(e);
        }
        "Add" => super::add::eval_as_leading_term(e, x, logx, cdir),
        "Mul" => super::mul::eval_as_leading_term(e, x, logx, cdir),
        "Pow" => super::power::eval_as_leading_term(e, x, logx, cdir),
        "Derivative" => super::nodes::derivative_eval_as_leading_term(e, x),
        "Subs" => super::nodes::subs_eval_as_leading_term(e, x),
        "Integral" => super::nodes::integral_eval_as_leading_term(e, x),
        "" => no_method(e, "_eval_as_leading_term"),
        _ if e.is_a(Tag::Application) => head_of(e).eval_as_leading_term(e, x, logx, cdir),
        o => not_ported(format!("{o}._eval_as_leading_term")),
    })
}

/// `e.taylor_term(n, x, *previous_terms)`. SymPy also passes `None` for "no
/// previous term": leave it out.
pub fn taylor_term(e: &Expr, n: i64, x: &Expr, previous_terms: &[Expr]) -> Expr {
    if e.is_Pow() {
        return super::power::taylor_term(e, n, x, previous_terms);
    }
    if e.is_a(Tag::Application) {
        let head = head_of(e);
        if crate::functions::hook_owner(head, crate::generated_function::Hook::TaylorTerm) != "Expr"
        {
            return head.taylor_term(n, x, previous_terms);
        }
    }
    super::expr::taylor_term(e, n, x)
}

/// `Function._eval_nseries(x, n, logx, cdir)`: what a class's own hook
/// calls as `super()._eval_nseries(...)`.
pub fn function_eval_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    super::function::eval_nseries(e, x, &Expr::integer(n), logx, cdir)
}

/// `Function._eval_as_leading_term(x, logx, cdir)`.
pub fn function_eval_as_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>) -> Expr {
    super::function::eval_as_leading_term(e, x, logx)
}

/// `Function._eval_aseries(n, args0, x, logx)`: always a PoleError.
pub fn function_eval_aseries(e: &Expr, args0: &[Expr]) -> ! {
    super::function::eval_aseries(e, args0)
}
