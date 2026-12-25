//! `sympy.integrals.manualintegrate`: integration by the techniques taught
//! for doing it by hand. [`integral_steps`] picks a tree of rules,
//! [`manualintegrate`] evaluates it.
//!
//! Three places of SymPy's code iterate a `set` of expressions, so its own
//! answer can hang on the hash seed: the `exp` terms of
//! `find_substitutions`, the quadratics of `trig_substitution_rule` and the
//! radicals of `sqrt_linear_rule`. Where the order would change the answer
//! this module raises `NotPortedYet`.

mod deps;
mod memo;
pub mod rule;
mod rules;
mod substitutions;
mod trig;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::error::{ErrorKind, catch, reraise};
use crate::expr::Expr;
use crate::functions::piecewise::piecewise;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::relational::unequality;

pub use rule::{Field, Rule, RuleClass, RuleRef};
pub use rules::{Parts, parts_rule_step};
pub use substitutions::{find_substitutions, manual_diff, manual_subs};

/// The module's global variables.
#[derive(Clone, Default)]
struct State {
    /// `_integral_cache`: the integrals being worked on, to break cycles.
    /// (It gets no values other than None.)
    integral_cache: HashSet<Expr>,
    /// `_parts_u_cache`: how often each "u" of an integration by parts was
    /// used, to avoid infinite repetition.
    parts_u_cache: HashMap<Expr, u32>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::default();
}

fn with_state<T>(f: impl FnOnce(&mut State) -> T) -> T {
    STATE.with(|s| f(&mut s.borrow_mut()))
}

/// Empties the caches, as in a new process.
pub(crate) fn reset() {
    with_state(|s| *s = State::default());
}

/// Runs `f`. What `f` leaves in the caches when it raises stays there, as
/// in SymPy, unless it stopped at unported code, which SymPy would not have.
fn guarded<T>(f: impl FnOnce() -> T) -> T {
    let saved = with_state(|s| s.clone());
    match catch(f) {
        Ok(v) => v,
        Err(e) => {
            if e.kind == ErrorKind::NotPortedYet {
                with_state(|s| *s = saved);
                memo::disturbed();
            }
            reraise(e)
        }
    }
}

/// `name((integrand, symbol))` or `name(integrand, symbol, degenerate)` for
/// a function of the module that gives a rule or None. (The outer Option:
/// whether there is such a function.)
pub fn rule_by_name(
    name: &str,
    integrand: &Expr,
    symbol: &Expr,
    degenerate: bool,
) -> Option<Option<RuleRef>> {
    let one = match name {
        "inverse_trig_rule" => |e: &Expr, x: &Expr, d: bool| rules::inverse_trig_rule(e, x, d),
        "sqrt_quadratic_rule" => |e: &Expr, x: &Expr, d: bool| rules::sqrt_quadratic_rule(e, x, d),
        _ => {
            let rule = rules::by_name(name)?;
            return Some(guarded(|| rule(integrand, symbol)));
        }
    };
    Some(guarded(|| one(integrand, symbol, degenerate)))
}

/// `integral_steps(integrand, symbol)`: the steps needed to compute an
/// integral.
pub fn integral_steps(integrand: &Expr, symbol: &Expr) -> RuleRef {
    guarded(|| rules::integral_steps(integrand, symbol))
}

/// `manualintegrate(f, var)`.
pub fn manualintegrate(f: &Expr, var: &Expr) -> Expr {
    guarded(|| {
        let result = memo::keeping(|| rules::integral_steps(f, var)).eval();
        // Clear the cache of u-parts
        with_state(|s| s.parts_u_cache.clear());
        memo::disturbed();
        // If we got Piecewise with two parts, put generic first
        if let (true, [first, second]) = (result.is_Piecewise(), result.args()) {
            let cond = first.arg(1);
            if cond.is_cls(C::Equality) && second.arg(1).is_cls(C::BooleanTrue) {
                return piecewise(vec![
                    (second.arg(0).clone(), unequality(cond.arg(0), cond.arg(1))),
                    (first.arg(0).clone(), s::true_()),
                ]);
            }
        }
        result
    })
}
