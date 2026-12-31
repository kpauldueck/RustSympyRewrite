//! `_invert`.

use std::cell::RefCell;

use rsympy_core::ErrorKind::{NotImplementedError, ValueError};
use rsympy_core::basic::Pattern;
use rsympy_core::compare::ordered;
use rsympy_core::error::{catch_kind, raise};
use rsympy_core::functions::misc::sqrt;
use rsympy_core::functions::{call, head_of};
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::powsimp::{Combine, powdenest, powsimp};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, ErrorKind, Expr, Tag, add};

use super::{intersects, ispow, patterns};

thread_local! {
    /// `var` of the class `diffx(Function)` that `NthAlgebraic` makes for it.
    static DIFFX: RefCell<Option<Expr>> = const { RefCell::new(None) };
}

/// `f()`, in which the function named `diffx` is the class `diffx` of
/// `NthAlgebraic._get_diffx(var)`: its `inverse()` is
/// `lambda expr: Integral(expr, var) + Dummy('C')`.
pub(crate) fn with_diffx<T>(var: &Expr, f: impl FnOnce() -> T) -> T {
    /// Puts the old value back, on a panic too.
    struct Restore(Option<Expr>);
    impl Drop for Restore {
        fn drop(&mut self) {
            DIFFX.with(|d| *d.borrow_mut() = self.0.take());
        }
    }
    let _restore = Restore(DIFFX.with(|d| d.borrow_mut().replace(var.clone())));
    f()
}

/// `lhs.inverse()(rhs)` if `lhs` is a `diffx`.
fn diffx_inverse(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    if !lhs.is_a(Tag::AppliedUndef) || lhs.class_name() != "diffx" {
        return None;
    }
    let var = DIFFX.with(|d| d.borrow().clone())?;
    Some(crate::ode::single::integral(rhs, &var) + dummy(Some("C"), &[]))
}

/// `_invert(eq, *symbols, integer_power=integer_power)`: `(i, d)` where `d`
/// is a function of the symbols and `i` is independent of them, with
/// `eq == 0` where `d == i`. All free symbols if `symbols` is empty.
pub fn invert(eq: &Expr, symbols: &[Expr], integer_power: bool) -> (Expr, Expr) {
    let mut eq = eq.clone();
    if !eq.args().is_empty() {
        // make sure we are working with flat eq
        eq = eq.func(eq.args().to_vec());
    }
    let free = eq.free_symbols();
    let symbols = if symbols.is_empty() { &free } else { symbols };
    if !intersects(&free, symbols) {
        return (eq, s::zero());
    }
    let pats = patterns(symbols);

    let mut lhs = eq;
    let mut rhs = s::zero();
    loop {
        let was = lhs.clone();
        loop {
            let (indep, dep) = lhs.as_independent(&pats, None);
            if lhs.is_Add() {
                // dep + indep == rhs
                // this indicates we have done it all
                if indep.is_zero() == Some(true) {
                    break;
                }
                lhs = dep;
                rhs = rhs - indep;
            } else {
                // dep * indep == rhs
                // this indicates we have done it all
                if indep.is_cls(C::One) {
                    break;
                }
                lhs = dep;
                rhs = rhs / indep;
            }
        }

        // collect like-terms in symbols
        if lhs.is_Add() {
            let mut terms: PyDict<Expr, Vec<Expr>> = PyDict::new();
            for a in lhs.args() {
                let (i, d) = a.as_independent(&pats, None);
                terms.setdefault_with(d, Vec::new).push(i);
            }
            if terms.values().any(|v| v.len() > 1) {
                let args = terms
                    .into_iter()
                    .map(|(d, mut i)| match i.len() {
                        1 => i.remove(0) * d,
                        _ => add::add(i) * d,
                    })
                    .collect();
                lhs = add::add(args);
            }
        }

        // if it's a two-term Add with rhs = 0 and two powers we can get the
        // dependent terms together, e.g. 3*f(x) + 2*g(x) -> f(x)/g(x) = -2/3
        if lhs.is_Add()
            && !rhs.truthy()
            && lhs.args().len() == 2
            && lhs.is_polynomial(symbols) != Some(true)
        {
            let ab = ordered(lhs.args().to_vec());
            let (ai, ad) = ab[0].as_independent(&pats, None);
            let (bi, bd) = ab[1].as_independent(&pats, None);
            if ispow(&ad) || ispow(&bd) {
                let (a_base, a_exp) = ad.as_base_exp();
                let (b_base, b_exp) = bd.as_base_exp();
                if a_base == b_base && a_exp.extract_additively(&b_exp).is_none() {
                    // a = -b and exponents do not have canceling terms/factors
                    // e.g. if exponents were 3*x and x then the ratio would have
                    // an exponent of 2*x: one of the roots would be lost
                    lhs = powsimp(&powdenest(&(&ad / &bd)), Combine::All);
                    rhs = -&bi / &ai;
                } else {
                    let rat = &ad / &bd;
                    let new = powsimp(&rat, Combine::All);
                    if new != rat {
                        lhs = new;
                        rhs = -&bi / &ai;
                    }
                }
            } else if ai == -&bi && ad.is_Function() && same_func(&ad, &bd) {
                let (x, y) = single_args(&ad, &bd);
                lhs = x - y;
            }
        } else if lhs.is_Mul() && lhs.args().iter().any(ispow) {
            lhs = powsimp(&powdenest(&lhs), Combine::All);
        }

        if lhs.is_Function() {
            // hasattr(lhs, 'inverse')
            let inverse = catch_kind(ErrorKind::AttributeError, || {
                let head = head_of(&lhs);
                (lhs.args().len() == 1).then(|| head.inverse(&lhs, 1))
            })
            .flatten();
            if let Some(new) = diffx_inverse(&lhs, &rhs) {
                rhs = new;
                lhs = lhs.arg(0).clone();
            } else if let Some(inverse) = inverse {
                //                    -1
                // f(x) = g  ->  x = f  (g)
                //
                // /!\ inverse should not be defined if there are multiple values
                // for the function -- these are handled in _tsolve
                //
                rhs = inverse.call(vec![rhs]);
                lhs = lhs.arg(0).clone();
            } else if lhs.is_cls(C::Atan2) {
                let (y, x) = (lhs.arg(0), lhs.arg(1));
                let two = Expr::integer(2);
                let r = sqrt(&(ops::pow(x, &two) + ops::pow(y, &two)), None);
                lhs = two * call(C::Atan, vec![y / (r + x)]);
            } else if same_func(&lhs, &rhs) {
                (lhs, rhs) = single_args(&lhs, &rhs);
            }
        }

        if rhs.truthy()
            && lhs.is_Pow()
            && lhs.arg(1).is_Integer()
            && lhs.arg(1).is_negative() == Some(true)
        {
            lhs = s::one() / &lhs;
            rhs = s::one() / &rhs;
        }

        // base**a = b -> base = b**(1/a) if
        //    a is an Integer and dointpow=True (this gives real branch of root)
        //    a is not an Integer and the equation is multivariate and the
        //      base has more than 1 symbol in it
        // The rationale for this is that right now the multi-system solvers
        // doesn't try to resolve generators to see, for example, if the whole
        // system is written in terms of sqrt(x + y) so it will just fail, so we
        // do that step here.
        if lhs.is_Pow() {
            let (base, e) = (lhs.arg(0).clone(), lhs.arg(1).clone());
            let of_interest = || {
                let free = base.free_symbols();
                free.iter().filter(|s| symbols.contains(s)).count()
            };
            if e.is_Integer() && integer_power
                || !e.is_Integer() && symbols.len() > 1 && of_interest() > 1
            {
                rhs = ops::pow(&rhs, &(s::one() / e));
                lhs = base;
            }
        }

        if lhs == was {
            break;
        }
    }
    (rhs, lhs)
}

/// `a.func == b.func` for a function `a`.
fn same_func(a: &Expr, b: &Expr) -> bool {
    b.is_Function() && Pattern::type_of(a) == Pattern::type_of(b)
}

/// `(a.args[0], b.args[0])` if both have one argument.
fn single_args(a: &Expr, b: &Expr) -> (Expr, Expr) {
    match (a.args(), b.args()) {
        ([x], [y]) => (x.clone(), y.clone()),
        (x, y) if x.len() == y.len() => {
            // should be able to solve
            // f(x, y) - f(2 - x, 0) == 0 -> x == 1
            raise(
                NotImplementedError,
                "equal function with more than 1 argument",
            )
        }
        _ => raise(ValueError, "function with different numbers of args"),
    }
}
