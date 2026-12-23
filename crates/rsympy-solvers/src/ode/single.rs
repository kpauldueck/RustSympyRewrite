//! `sympy.solvers.ode.single`.
//!
//! PLACEHOLDER of the ode-core branch: the trait and names that `ode.rs`
//! and `deutils.rs` build against. The ode-single branch has the real file,
//! which replaces this one at the merge.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::Args;

/// `SingleODESolver`.
pub trait SingleODESolver {
    fn hint(&self) -> &'static str;
    fn has_integral(&self) -> bool;
    fn order(&self) -> &'static [usize];
    fn matches(&mut self) -> bool;
    fn get_general_solution(&mut self, simplify: bool) -> Vec<Expr>;
}

/// `SingleODEProblem(eq, func, sym, prep=True, **kwargs)`.
pub struct SingleODEProblem;

impl SingleODEProblem {
    pub fn new(
        _eq: &Expr,
        _func: &Expr,
        _sym: &Expr,
        _prep: bool,
        _xi: Option<&Expr>,
        _eta: Option<&Expr>,
    ) -> SingleODEProblem {
        not_ported("SingleODEProblem")
    }
}

/// A class of `solver_map`, called with the problem.
pub type SolverClass = fn(Rc<SingleODEProblem>) -> Rc<RefCell<dyn SingleODESolver>>;

/// `solver_map`, in its order.
pub fn solver_map() -> Vec<(&'static str, SolverClass)> {
    not_ported("solver_map")
}

/// The functions of this module, by the name after `sympy.solvers.ode.single.`.
pub(crate) fn route(name: &str, args: Args) -> Result<Obj, Args> {
    let _ = name;
    Err(args)
}
