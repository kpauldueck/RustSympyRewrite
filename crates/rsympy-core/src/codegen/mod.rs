//! `sympy.codegen`: special functions of C, NumPy and SciPy, and the
//! rewriting of expressions in terms of them.
//!
//! Submodules mirror SymPy's files.

pub mod approximations;
pub mod cfunctions;
pub mod numpy_nodes;
pub mod rewriting;
pub mod scipy_nodes;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Head, RewriteFn};
use crate::generated::ClassId as C;

/// The head of a function class of this package.
pub(crate) fn head(cls: C) -> Option<&'static dyn Head> {
    cfunctions::head(cls)
        .or_else(|| numpy_nodes::head(cls))
        .or_else(|| scipy_nodes::head(cls))
}

/// `module.qualname` of a class of this package.
pub(crate) fn path(cls: C) -> Option<String> {
    let module = if cfunctions::head(cls).is_some() {
        "cfunctions"
    } else if numpy_nodes::head(cls).is_some() || matches!(cls, C::Maximum | C::Minimum) {
        "numpy_nodes"
    } else if scipy_nodes::head(cls).is_some() {
        "scipy_nodes"
    } else {
        return None;
    };
    let name = crate::generated::CLASSES[cls as usize].name;
    Some(format!("sympy.codegen.{module}.{name}"))
}

/// `e.simplify()` for the expressions `simplify` returns as they are.
fn simplify(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("the method simplify")
}

/// `e.factor()`.
fn factor(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("the method factor")
}

/// The `TypeError` of a method called with more arguments than it takes.
fn too_many_arguments(name: &str) -> ! {
    raise(
        ErrorKind::TypeError,
        format!("{name}() takes fewer positional arguments"),
    )
}

/// The `_eval_rewrite_as_<target>` methods: (defining class, target,
/// function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("expm1", "exp", cfunctions::rewrite),
    ("expm1", "tractable", cfunctions::rewrite),
    ("log1p", "log", cfunctions::rewrite),
    ("log1p", "tractable", cfunctions::rewrite),
    ("exp2", "Pow", cfunctions::rewrite),
    ("exp2", "tractable", cfunctions::rewrite),
    ("log2", "log", cfunctions::rewrite),
    ("log2", "tractable", cfunctions::rewrite),
    ("fma", "tractable", cfunctions::rewrite),
    ("log10", "log", cfunctions::rewrite),
    ("log10", "tractable", cfunctions::rewrite),
    ("Sqrt", "Pow", cfunctions::rewrite),
    ("Sqrt", "tractable", cfunctions::rewrite),
    ("Cbrt", "Pow", cfunctions::rewrite),
    ("Cbrt", "tractable", cfunctions::rewrite),
    ("hypot", "Pow", cfunctions::rewrite),
    ("hypot", "tractable", cfunctions::rewrite),
    ("logaddexp", "log", numpy_nodes::rewrite_log),
    ("logaddexp2", "log", numpy_nodes::rewrite_log),
    ("maximum", "Max", numpy_nodes::rewrite_max),
    ("minimum", "Min", numpy_nodes::rewrite_min),
    ("cosm1", "cos", scipy_nodes::cosm1_rewrite_cos),
    ("powm1", "Pow", scipy_nodes::powm1_rewrite_pow),
];
