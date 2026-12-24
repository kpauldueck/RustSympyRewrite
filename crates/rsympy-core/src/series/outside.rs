//! Small spellings of the Python calls the series code makes into other
//! parts of SymPy.

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

/// `e.limit(x, x0, dir)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr, dir: &str) -> Expr {
    if e.is_cls(C::TupleArg) {
        // `TupleArg.limit(x, xlim, dir)`
        let args = e.args().iter();
        return e.func(args.map(|f| limit(f, x, x0, dir)).collect());
    }
    crate::limit::compute_limit(e, x, x0, dir)
}

/// `e.limit(x, 0)`.
pub(crate) fn limit_at_zero(e: &Expr, x: &Expr) -> Expr {
    limit(e, x, &s::zero(), "+")
}

/// `e.trigsimp()`.
pub(crate) use crate::trigsimp::trigsimp;

/// `e.simplify()`.
pub(crate) use crate::simplify::simplify;

/// `integrate(e, *limits)`.
pub(crate) fn integrate(e: &Expr, limits: &[Expr]) -> Expr {
    limits
        .iter()
        .fold(e.clone(), |e, l| crate::polyhooks::integrate(&e, l))
}

/// `degree(f, gen)`.
pub(crate) use crate::polys::polytools::degree;

/// `powdenest(eq, force=True)`.
pub(crate) fn powdenest_force(eq: &Expr) -> Expr {
    crate::powsimp::powdenest_with(eq, true, false)
}
