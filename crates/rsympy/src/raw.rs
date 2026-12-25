//! The functions behind the API, without its safety net: for the tests of
//! this repository and for whoever needs more speed than comfort.
//!
//! They raise SymPy's exceptions by unwinding (wrap calls in [`catch`] to get
//! a `Result`), run on the stack of the caller, know no time limit and have
//! to be told to [`install`] first.

pub use rsympy_core::derivative::diff;
pub use rsympy_core::evalf::{N, evalf};
pub use rsympy_core::expand::{expand_log, expand_trig};
pub use rsympy_core::exprtools::fraction;
pub use rsympy_core::functions::Hints;
pub use rsympy_core::parsing::{Transformation, parse_expr, parse_expr_with};
pub use rsympy_core::printing::latex::{LatexSettings, latex, latex_obj};
pub use rsympy_core::printing::repr::srepr;
pub use rsympy_core::printing::str::{StrSettings, sstr, sstr_obj};
pub use rsympy_core::simplify::logcombine;
pub use rsympy_core::sympify::{SympifyOptions, sympify_str, sympify_str_with};
pub use rsympy_core::{ErrorKind, Expr, Fact, SympyError, SympyResult, catch};

/// `expand(e)` with SymPy's default hints.
pub fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// Makes the functions of the domain crates known to [`parse_expr`] and to
/// `core::parsing::dispatch`, by their SymPy names. Call it once at the
/// start; calling it again does nothing.
pub fn install() {
    rsympy_solvers::install();
}
