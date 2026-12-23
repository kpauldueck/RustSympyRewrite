//! The calls of `simplify` into other modules, one function each.
//!
//! Where a module is not ported yet its function here raises
//! `NotPortedYet`, but only for input on which SymPy does something. The
//! differential tests can put SymPy's answers in with [`with_answers`], so
//! that the code around these calls is tested before (and apart from) what
//! they call.

use std::cell::RefCell;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::polyhooks;

/// One answer of SymPy: the name of the stage, its input and its output.
pub type Answer = (String, Expr, Expr);

thread_local! {
    static ANSWERS: RefCell<Vec<Answer>> = const { RefCell::new(Vec::new()) };
}

/// Runs `f` with `answers` used for the stages of `simplify` where they
/// have the input asked for.
pub fn with_answers<T>(answers: Vec<Answer>, f: impl FnOnce() -> T) -> T {
    struct Restore(Vec<Answer>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let old = std::mem::take(&mut self.0);
            ANSWERS.with(|a| *a.borrow_mut() = old);
        }
    }
    let _restore = Restore(ANSWERS.with(|a| a.replace(answers)));
    f()
}

/// The recorded answer of `stage` for `e`, or else `f(e)`.
fn stage(name: &str, e: &Expr, f: impl FnOnce(&Expr) -> Expr) -> Expr {
    let known = ANSWERS.with(|a| {
        let a = a.borrow();
        a.iter()
            .find(|(n, input, _)| n == name && input == e)
            .map(|(_, _, out)| out.clone())
    });
    known.unwrap_or_else(|| f(e))
}

/// Whether a class with one of these names is in `e`. (For classes that
/// have no `ClassId` yet.)
fn has_class_named(e: &Expr, names: &[&str]) -> bool {
    e.preorder().iter().any(|n| names.contains(&n.class_name()))
}

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    stage("cancel", e, polyhooks::cancel)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    stage("factor", e, polyhooks::factor)
}

/// `together(e, deep=True)`.
pub fn together_deep(e: &Expr) -> Expr {
    stage("together", e, |_| {
        not_ported("together(deep=True) (sympy.polys)")
    })
}

/// `hyperexpand(e)`: replaces `hyper` and `meijerg`, and nothing else.
pub fn hyperexpand(e: &Expr) -> Expr {
    if !has_class_named(e, &["hyper", "meijerg"]) {
        return e.clone();
    }
    stage("hyperexpand", e, |_| not_ported("hyperexpand"))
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

/// `gammasimp(e)`.
pub fn gammasimp(e: &Expr) -> Expr {
    stage("gammasimp", e, |_| not_ported("gammasimp"))
}

/// `_gammasimp(e, as_comb=True)`.
pub fn gammasimp_as_comb(e: &Expr) -> Expr {
    stage("_gammasimp", e, |_| not_ported("_gammasimp"))
}

/// `trigsimp(e, deep=True)`.
pub fn trigsimp_deep(e: &Expr) -> Expr {
    stage("trigsimp", e, |_| not_ported("trigsimp"))
}

/// `exptrigsimp(e)`.
pub fn exptrigsimp(e: &Expr) -> Expr {
    stage("exptrigsimp", e, |_| not_ported("exptrigsimp"))
}

/// `radsimp(e, symbolic=False, max_terms=1)`.
pub fn radsimp_one_term(e: &Expr) -> Expr {
    stage("radsimp", e, |_| {
        not_ported("radsimp(symbolic=False, max_terms=1)")
    })
}

/// `collect_abs(e)`: only a term with an Abs in it can change.
pub fn collect_abs(e: &Expr) -> Expr {
    if !e.has_cls(C::Abs) {
        return e.clone();
    }
    stage("collect_abs", e, |_| not_ported("collect_abs"))
}

/// `sqrtdenest(e)`.
pub fn sqrtdenest(e: &Expr) -> Expr {
    stage("sqrtdenest", e, |_| not_ported("sqrtdenest"))
}

/// `nc_simplify(e)`.
pub fn nc_simplify(e: &Expr) -> Expr {
    stage("nc_simplify", e, |_| not_ported("nc_simplify"))
}

/// `nsimplify(e, rational=True)`.
pub fn nsimplify_rational(e: &Expr) -> Expr {
    stage("nsimplify", e, |_| not_ported("nsimplify(rational=True)"))
}

/// `nsimplify(e, constants=constants)`.
pub fn nsimplify_constants(_e: &Expr, _constants: &[Expr]) -> Expr {
    not_ported("nsimplify with constants")
}

/// `nfloat(e, exponent=False)`.
pub fn nfloat(e: &Expr) -> Expr {
    stage("nfloat", e, |_| not_ported("nfloat"))
}
