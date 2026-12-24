//! `sympy.functions.special.delta_functions`: `DiracDelta` and `Heaviside`.

use crate::assume::fuzzy_not;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::exponential::argument_index_error;
use crate::functions::factorials::yes;
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, HintValue, Hints, application, call, call_with, im, sign};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::polyhooks::{poly_all_coeffs, roots};
use crate::relational::{equality, unequality};

/// `DiracDelta(x)`.
fn dirac_delta(x: &Expr) -> Expr {
    call(C::DiracDelta, vec![x.clone()])
}

/// The head of `DiracDelta`.
pub struct DiracDeltaHead;

impl Head for DiracDeltaHead {
    fn class_id(&self) -> C {
        C::DiracDelta
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        let k = args.get(1).cloned().unwrap_or_else(s::zero);
        if !k.is_Integer() || k.p().is_negative() {
            raise(
                ErrorKind::ValueError,
                "Error: the second argument of DiracDelta must be a non-negative integer",
            );
        }
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        }
        if yes(arg.is_nonzero()) {
            return Some(s::zero());
        }
        if yes(fuzzy_not(im(arg).is_zero())) {
            raise(
                ErrorKind::ValueError,
                "Function defined only for Real Values.",
            );
        }
        let (c, _) = arg.args_cnc(true);
        if c.first().is_some_and(|c| c.is_cls(C::NegativeOne)) {
            // keep this fast and simple instead of using
            // could_extract_minus_sign
            let neg = ops::neg(arg);
            Some(if k.p().is_odd() {
                -call(C::DiracDelta, vec![neg, k])
            } else if k.is_cls(C::Zero) {
                dirac_delta(&neg)
            } else {
                call(C::DiracDelta, vec![neg, k])
            })
        } else if k.is_cls(C::Zero) {
            Some(call_with(C::DiracDelta, vec![arg.clone()], Some(false)))
        } else {
            None
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex);
        }
        let k = e.args().get(1).cloned().unwrap_or_else(s::zero);
        call(C::DiracDelta, vec![e.arg(0).clone(), k + 1])
    }
}

/// `DiracDelta._eval_rewrite_as_Piecewise(*args)`.
pub(crate) fn dirac_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    (args.len() == 1).then(|| {
        let zero = s::zero();
        piecewise(vec![
            (dirac_delta(&zero), equality(&args[0], &zero)),
            (zero.clone(), s::true_()),
        ])
    })
}

/// `DiracDelta._eval_expand_diracdelta(wrt=None)`.
pub(crate) fn dirac_expand_diracdelta(e: &Expr, h: &Hints) -> Expr {
    let wrt = match h.get("wrt") {
        Some(HintValue::Expr(wrt)) => wrt.clone(),
        None | Some(HintValue::None) => match &e.free_symbols()[..] {
            [x] => x.clone(),
            _ => raise(
                ErrorKind::TypeError,
                "When there is more than 1 free symbol or variable in the expression, the 'wrt' \
                 keyword is required as a hint to expand when using the DiracDelta hint.",
            ),
        },
        Some(_) => not_ported("the hint wrt of this type"),
    };
    let arg = e.arg(0);
    if !arg.has(&wrt) || e.args().get(1).is_some_and(|k| *k != s::zero()) {
        return e.clone();
    }
    let expanded = catch_kind(ErrorKind::PolynomialError, || {
        let mut result = s::zero();
        let darg = ops::abs(&arg.diff(&wrt));
        for (r, m) in roots(arg, &wrt).iter() {
            if r.is_real() == Some(false) || *m != s::one() {
                // don't handle non-real and if m != 1 then
                // a polynomial will have a zero in the derivative (darg)
                // at r
                return None;
            }
            result = result + dirac_delta(&(&wrt - r)) / darg.subs(&wrt, r);
        }
        Some(result)
    });
    expanded.flatten().unwrap_or_else(|| e.clone())
}

/// `DiracDelta.is_simple(x)`: whether the argument is linear in `x`.
pub(crate) fn is_simple(e: &Expr, x: &Expr) -> bool {
    poly_all_coeffs(e.arg(0), x).is_some_and(|c| c.len() == 2)
}

/// The head of `Heaviside`.
pub struct HeavisideHead;

/// `Heaviside(0, H0=H0)`.
fn heaviside_at_zero(h0: &Expr) -> Expr {
    call(C::Heaviside, vec![s::zero(), h0.clone()])
}

impl Head for HeavisideHead {
    fn class_id(&self) -> C {
        C::Heaviside
    }

    /// `Heaviside.__new__(arg, H0=S.Half)`: the node always has both args.
    fn new(&self, mut args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        match args.len() {
            0 => raise(
                ErrorKind::TypeError,
                "Heaviside.__new__() missing 1 required positional argument: 'arg'",
            ),
            1 => args.push(s::half()),
            2 => {
                if args[1].is_cls(C::Heaviside) && args[1].args().len() == 1 {
                    args[1] = s::half();
                }
            }
            n => raise(
                ErrorKind::TypeError,
                format!(
                    "Heaviside.__new__() takes from 2 to 3 positional arguments but {} were given",
                    n + 1
                ),
            ),
        }
        application::function_new(self, args, evaluate)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (arg, h0) = (&args[0], &args[1]);
        if yes(arg.is_extended_negative()) {
            Some(s::zero())
        } else if yes(arg.is_extended_positive()) {
            Some(s::one())
        } else if yes(arg.is_zero()) {
            Some(h0.clone())
        } else if arg.is_cls(C::NaN) {
            Some(s::nan())
        } else if yes(fuzzy_not(im(arg).is_zero())) {
            raise(
                ErrorKind::ValueError,
                "Function defined only for Real Values.",
            )
        } else {
            None
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex);
        }
        dirac_delta(e.arg(0))
    }
}

/// `SingularityFunction(x, solve(arg, x)[0], n)` for the one symbol `x` of
/// `e`.
fn rewrite_singularity(e: &Expr, arg: &Expr, n: &Expr) -> Expr {
    let free = e.free_symbols();
    let [x] = &free[..] else {
        raise(
            ErrorKind::TypeError,
            "\nrewrite(SingularityFunction) does not support arguments with more that\none variable.",
        );
    };
    let solutions = crate::integrals::needs::solve(arg, x, true);
    let Some(at) = solutions.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    call(
        C::SingularityFunction,
        vec![x.clone(), at.clone(), n.clone()],
    )
}

/// `DiracDelta._eval_rewrite_as_SingularityFunction(*args)`.
pub(crate) fn dirac_rewrite_singularity(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let zero = s::zero();
    let at_zero = |n: i64| {
        let n = Expr::integer(n);
        Some(call(
            C::SingularityFunction,
            vec![zero.clone(), zero.clone(), n],
        ))
    };
    if *e == dirac_delta(&zero) {
        return at_zero(-1);
    }
    if *e == call(C::DiracDelta, vec![zero.clone(), s::one()]) {
        return at_zero(-2);
    }
    let n = args
        .get(1)
        .map_or(s::negative_one(), |k| ops::sub(&ops::neg(k), &s::one()));
    Some(rewrite_singularity(e, &args[0], &n))
}

/// `Heaviside._eval_rewrite_as_SingularityFunction(args, H0=S.Half)`.
pub(crate) fn heaviside_rewrite_singularity(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let zero = s::zero();
    if *e == call(C::Heaviside, vec![zero.clone()]) {
        return Some(call(
            C::SingularityFunction,
            vec![zero.clone(), zero.clone(), zero],
        ));
    }
    Some(rewrite_singularity(e, &args[0], &zero))
}

/// `Heaviside._eval_rewrite_as_Piecewise(arg, H0=None)`.
pub(crate) fn heaviside_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (arg, zero, one) = (&args[0], s::zero(), s::one());
    if arg.is_cls(C::Tuple) {
        // Tuple.__lt__ and __le__
        raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'args'",
        );
    }
    let h0 = args.get(1);
    let last = (one.clone(), s::true_());
    Some(piecewise(match h0 {
        Some(h0) if py_eq(h0, &zero) => vec![(zero.clone(), ops::le(arg, &zero)), last],
        Some(h0) if py_eq(h0, &one) => vec![(zero.clone(), ops::lt(arg, &zero)), last],
        _ => {
            // (`Piecewise((None, cond))` fails to sympify None)
            let Some(h0) = h0 else {
                raise(
                    ErrorKind::TypeError,
                    "Second argument must be a Boolean, not None",
                )
            };
            vec![
                (zero.clone(), ops::lt(arg, &zero)),
                (h0.clone(), equality(arg, &zero)),
                last,
            ]
        }
    }))
}

/// `Heaviside._eval_rewrite_as_sign(arg, H0=S.Half)`.
pub(crate) fn heaviside_rewrite_sign(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let arg = &args[0];
    let h0 = args.get(1).cloned().unwrap_or_else(s::half);
    if !yes(arg.is_extended_real()) {
        return None;
    }
    let value = (sign(arg) + 1) / 2;
    let pw1 = piecewise(vec![
        (value.clone(), unequality(arg, &s::zero())),
        (heaviside_at_zero(&h0), s::true_()),
    ]);
    Some(piecewise(vec![
        (value, equality(&heaviside_at_zero(&h0), &s::half())),
        (pw1, s::true_()),
    ]))
}
