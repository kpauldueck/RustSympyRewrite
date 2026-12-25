//! `sympy.functions.special.beta_functions`: `beta`, `betainc` and
//! `betainc_regularized`.

use super::hyper::hyper;
use super::*;
use crate::facts::Fact;
use crate::functions::{Head, conjugate, default_eval_is};

constructors! {
    /// `beta(x, y)`.
    beta(x, y) => Beta;
    /// `betainc(a, b, x1, x2)`.
    betainc(a, b, x1, x2) => Betainc;
    /// `betainc_regularized(a, b, x1, x2)`.
    betainc_regularized(a, b, x1, x2) => BetaincRegularized;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Beta => &BetaHead,
        C::Betainc => &IncompleteHead(C::Betainc),
        C::BetaincRegularized => &IncompleteHead(C::BetaincRegularized),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// beta

/// The head of `beta`.
pub struct BetaHead;

impl Head for BetaHead {
    fn class_id(&self) -> C {
        C::Beta
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let x = &args[0];
        let Some(y) = args.get(1) else {
            return Some(beta(x, x));
        };
        if !(x.is_Number() && y.is_Number()) {
            return None;
        }
        let e = crate::functions::call_with(C::Beta, args.to_vec(), Some(false));
        Some(beta_doit(&e, &Hints::default()))
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (x, y) = pair(e);
        let z = match argindex {
            1 => x,
            2 => y,
            _ => argument_index_error(e, argindex),
        };
        beta(x, y) * (digamma(z) - digamma(&(x + y)))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("beta._eval_is_real") => {
                let r = e.arg(0).is_real();
                if yes(r) { second(e).is_real() } else { r }
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (x, y) = (e.arg(0), second(e));
        Some(beta(&conjugate(x), &conjugate(y)))
    }
}

/// `self.args[1]`.
fn second(e: &Expr) -> &Expr {
    e.args()
        .get(1)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `x, y = self.args`.
fn pair(e: &Expr) -> (&Expr, &Expr) {
    if e.args().len() != 2 {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 1)",
        );
    }
    (e.arg(0), e.arg(1))
}

/// `beta.doit(**hints)`.
pub(crate) fn beta_doit(e: &Expr, hints: &Hints) -> Expr {
    let xold = e.arg(0);
    // Deal with unevaluated single argument beta
    let single_argument = e.args().len() == 1;
    let yold = if single_argument { xold } else { e.arg(1) };
    let (mut x, mut y) = (xold.clone(), yold.clone());
    if hints.get("deep").is_none() || hints.is_set("deep") {
        x = x.doit(hints);
        y = y.doit(hints);
    }
    if yes(y.is_zero()) || yes(x.is_zero()) {
        return s::complex_infinity();
    }
    if y.is_cls(C::One) {
        return s::one() / x;
    }
    if x.is_cls(C::One) {
        return s::one() / y;
    }
    if py_eq(&y, &(&x + 1)) {
        let catalan = call(C::CatalanNumber, vec![x.clone()]);
        return s::one() / (&x * y * catalan);
    }
    let sum = &x + &y;
    if yes(sum.is_integer()) && yes(sum.is_negative()) && no(x.is_integer()) && no(y.is_integer()) {
        return s::zero();
    }
    if py_eq(&x, xold) && py_eq(&y, yold) && !single_argument {
        return e.clone();
    }
    beta(&x, &y)
}

/// `beta._eval_expand_func`.
fn beta_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (x, y) = pair(e);
    gamma(x) * gamma(y) / gamma(&(x + y))
}

/// The rewrites take `x` and `y`.
fn check_two(rule: &str, args: &[Expr]) {
    if args.len() != 2 {
        raise(
            ErrorKind::TypeError,
            format!("beta._eval_rewrite_as_{rule}() missing 1 required positional argument: 'y'"),
        );
    }
}

/// `beta._eval_rewrite_as_gamma`.
fn beta_rewrite_gamma(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    check_two("gamma", args);
    Some(beta_expand_func(e, h))
}

/// `t**(a - 1)*(1 - t)**(b - 1)`.
fn integrand(a: &Expr, b: &Expr, t: &Expr) -> Expr {
    pow(t, &(a - 1)) * pow(&(s::one() - t), &(b - 1))
}

/// `beta._eval_rewrite_as_Integral`.
fn beta_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    check_two("Integral", args);
    let t = fresh("t", args);
    let f = integrand(&args[0], &args[1], &t);
    Some(integral_over(&f, &t, &s::zero(), &s::one()))
}

// ---------------------------------------------------------------------------
// betainc and betainc_regularized

/// The head of `betainc` or `betainc_regularized`.
pub struct IncompleteHead(C);

impl Head for IncompleteHead {
    fn class_id(&self) -> C {
        self.0
    }

    /// (`betainc_regularized.__new__` takes no `evaluate`.)
    #[allow(clippy::new_ret_no_self, clippy::wrong_self_convention)]
    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        if self.0 == C::BetaincRegularized && evaluate.is_some() {
            raise(
                ErrorKind::TypeError,
                "betainc_regularized.__new__() got an unexpected keyword argument 'evaluate'",
            );
        }
        crate::functions::application::function_new(self, args, evaluate)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (a, b, x1, x2) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
        let f = |x: &Expr| pow(&(s::one() - x), &(b - 1));
        let d = match argindex {
            3 => -f(x1) * pow(x1, &(a - 1)),
            4 => f(x2) * pow(x2, &(a - 1)),
            _ => argument_index_error(e, argindex),
        };
        if self.0 == C::Betainc {
            d
        } else {
            d / beta(a, b)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("betainc._eval_is_real" | "betainc_regularized._eval_is_real") => {
                e.args().iter().all(|a| yes(a.is_real())).then_some(true)
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(self.0, e.args().iter().map(conjugate).collect()))
    }
}

/// `Function._eval_evalf(prec)` with `betainc_mpmath_fix`.
pub(crate) fn incomplete_evalf(e: &Expr, prec: i64) -> Option<Expr> {
    let args: Option<Vec<N>> = e.args().iter().map(|a| to_n(a, prec + 5)).collect();
    let args = args?;
    if args[2].eq(&args[3]) {
        return Some(from_mpmath(&mp::convert_int(&0.into()), prec));
    }
    let name = if e.is_cls(C::Betainc) {
        "betainc"
    } else {
        "betainc_regularized"
    };
    Some(mpmath_eval(name, &args, prec))
}

/// `betainc._eval_rewrite_as_Integral`.
fn betainc_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = fresh("t", args);
    let f = integrand(&args[0], &args[1], &t);
    Some(integral_over(&f, &t, &args[2], &args[3]))
}

/// `betainc._eval_rewrite_as_hyper`.
fn betainc_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (a, b) = (&args[0], &args[1]);
    let f = |x: &Expr| pow(x, a) * hyper(&[a.clone(), s::one() - b], &[a + 1], x);
    Some((f(&args[3]) - f(&args[2])) / a)
}

/// `betainc_regularized._eval_rewrite_as_Integral`.
fn regularized_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = fresh("t", args);
    let f = integrand(&args[0], &args[1], &t);
    let expr = integral_over(&f, &t, &args[2], &args[3]);
    Some(expr / integral_over(&f, &t, &s::zero(), &s::one()))
}

/// `betainc_regularized._eval_rewrite_as_hyper`.
fn regularized_rewrite_hyper(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    Some(betainc_rewrite_hyper(e, args, h)? / beta(&args[0], &args[1]))
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("beta", "gamma", beta_rewrite_gamma),
    ("beta", "Integral", beta_rewrite_integral),
    ("betainc", "Integral", betainc_rewrite_integral),
    ("betainc", "hyper", betainc_rewrite_hyper),
    (
        "betainc_regularized",
        "Integral",
        regularized_rewrite_integral,
    ),
    ("betainc_regularized", "hyper", regularized_rewrite_hyper),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[("beta", "func", beta_expand_func)];
