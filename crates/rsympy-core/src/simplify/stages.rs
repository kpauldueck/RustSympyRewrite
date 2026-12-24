//! The calls of `simplify` into other modules, one function each, where
//! there is something to add to what is called: the default arguments, or
//! the check that SymPy does nothing.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::nsimplify::{NsimplifyOptions, nsimplify};
use crate::parsing::Obj;
use crate::polyhooks;

/// Whether a class with one of these names is in `e`. (For classes that
/// have no `ClassId` yet.)
fn has_class_named(e: &Expr, names: &[&str]) -> bool {
    e.preorder().iter().any(|n| names.contains(&n.class_name()))
}

/// `hyperexpand(e)`: replaces `hyper` and `meijerg`, and nothing else.
pub fn hyperexpand(e: &Expr) -> Expr {
    if has_class_named(e, &["hyper", "meijerg"]) {
        polyhooks::hyperexpand(e)
    } else {
        e.clone()
    }
}

/// `e.has(BesselBase)`.
pub fn has_bessel(e: &Expr) -> bool {
    has_class_named(
        e,
        &[
            "besselj", "bessely", "besseli", "besselk", "hankel1", "hankel2", "jn", "yn", "hn1",
            "hn2",
        ],
    )
}

/// `quantity_simplify(e)` for an expression with a `Quantity` in it.
pub fn quantity_simplify(e: &Expr) -> Expr {
    if has_class_named(e, &["Quantity", "PhysicalConstant"]) {
        not_ported("quantity_simplify (sympy.physics.units)");
    }
    e.clone()
}

/// `nsimplify(e, rational=True)`.
pub fn nsimplify_rational(e: &Expr) -> Expr {
    let options = NsimplifyOptions {
        rational: Some(true),
        ..NsimplifyOptions::default()
    };
    nsimplify(e, &options)
}

/// `nsimplify(e, constants=constants)`.
pub fn nsimplify_constants(e: &Expr, constants: &[Expr]) -> Expr {
    let options = NsimplifyOptions {
        constants: constants.to_vec(),
        ..NsimplifyOptions::default()
    };
    nsimplify(e, &options)
}
