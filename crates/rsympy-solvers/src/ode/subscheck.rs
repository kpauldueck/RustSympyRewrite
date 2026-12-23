//! `sympy.solvers.ode.subscheck`.

use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::Args;

/// The functions of this module, by the name after `sympy.solvers.ode.subscheck.`.
pub(crate) fn route(name: &str, args: Args) -> Result<Obj, Args> {
    let _ = name;
    Err(args)
}
