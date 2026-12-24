//! `sympy.simplify.hyperexpand`: hypergeometric functions and Meijer
//! G-functions in terms of named special functions.
//!
//! | module | SymPy names |
//! |---|---|
//! | [`functions`] | `Hyper_Function`, `G_Function`, `_mod1` |
//! | [`operators`] | `Operator` and its subclasses, `reduce_order`, `reduce_order_meijer`, `make_derivative_operator`, `apply_operators` |
//! | [`plan`] | `devise_plan`, `devise_plan_meijer` |
//! | [`formula`] | `Formula`, `MeijerFormula`, their collections |
//! | [`recognize`] | `try_shifted_sum`, `try_polynomial`, `try_lerchphi`, `build_hypergeometric_formula`, `hyperexpand_special` |
//! | here | `_hyperexpand`, `_meijergexpand`, `hyperexpand` |
//!
//! The formulae are tables that `oracle/gen_tables_hyperexpand.py` writes.
//! What belongs to other packages is called through `deps`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::s;

mod deps;
mod expand;
pub mod formula;
pub mod functions;
pub mod matrix;
mod meijer;
pub mod operators;
pub mod plan;
pub mod recognize;

pub use deps::simplify;
use formula::has_infinity;
use functions::{GFunction, HyperFunction};

/// `hyperexpand(f, allow_hyper, rewrite, place)`; `rewrite` is "default" by default.
pub fn hyperexpand(
    f: &Expr,
    allow_hyper: bool,
    rewrite: Option<&str>,
    place: Option<&Expr>,
) -> Expr {
    let do_replace = |args: &[Expr]| {
        let [ap, bq, z] = args else {
            raise(ErrorKind::TypeError, "hyper has 3 arguments");
        };
        let func = HyperFunction::new(ap.args(), bq.args());
        Some(expand::expand_hyper(&func, z, rewrite))
    };
    let do_meijer = |args: &[Expr]| {
        let [ap, bq, z] = args else {
            raise(ErrorKind::TypeError, "meijerg has 3 arguments");
        };
        let part = |e: &Expr, i: usize| e.arg(i).args().to_vec();
        let func = GFunction::new(&part(ap, 0), &part(ap, 1), &part(bq, 0), &part(bq, 1));
        let r = meijer::expand_meijerg(&func, z, allow_hyper, rewrite, place);
        (!has_infinity(&r)).then_some(r)
    };
    let f = deps::replace_class(f, "hyper", &do_replace);
    deps::replace_class(&f, "meijerg", &do_meijer)
}

/// `z*f.diff(z)`.
fn z_derivative(z: &Expr) -> impl Fn(&Expr) -> Expr {
    let z = z.clone();
    move |f: &Expr| &z * f.diff(&z)
}

/// `a**b` for `a = -1`.
fn sign(n: usize) -> Expr {
    s::negative_one().powi(n as i64)
}
