//! rsympy: SymPy 1.14, rewritten in Rust to behave exactly like it.
//!
//! So far: exact numbers ([`num`]), the number-theory base ([`ntheory`]) and
//! the expression core ([`core`]), whose everyday calls are re-exported here
//! under their SymPy names. `docs/PLAN.md` describes the tiers, and
//! `tests/oracle.rs` measures how many SymPy golden cases we reproduce.
//!
//! ```
//! use rsympy::{catch, expand, latex, sstr, sympify_str};
//!
//! let e = catch(|| expand(&sympify_str("(x + 1)**2", true))).unwrap();
//! assert_eq!(sstr(&e), "x**2 + 2*x + 1");
//! assert_eq!(latex(&e), "x^{2} + 2 x + 1");
//! ```
//!
//! SymPy's exceptions, and `NotPortedYet` for what is not ported, are
//! raised by unwinding; wrap calls in [`catch`] to get a `Result`.

pub use rsympy_core as core;
pub use rsympy_ntheory as ntheory;
pub use rsympy_num as num;
pub use rsympy_solvers as solvers;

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
