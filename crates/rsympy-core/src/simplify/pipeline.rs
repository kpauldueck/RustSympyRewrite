//! `simplify(expr, ratio, measure, rational, inverse, doit)`.

use std::rc::Rc;

use crate::basic::{Pattern, Transform, has, xreplace_with};
use crate::expand::{expand_log, expand_mul, expand_power_exp, mexpand};
use crate::expr::Expr;
use crate::exprtools::{factor_terms, fraction};
use crate::functions::Hints;
use crate::functions::piecewise::piecewise_fold;
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_filter;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::{cancel, together_deep};
use crate::powsimp::{Combine, powsimp, powsimp_deep_exp};
use crate::py::PyDict;
use crate::radsimp::{collect_abs, radsimp};
use crate::simptools::count_ops;
use crate::traversal::bottom_up;

use super::bessel::besselsimp;
use super::special::{inversecombine, kroneckersimp};
use super::sums::{product_simplify, sum_simplify};
use super::{combsimp::combsimp, eval, logcombine, signsimp, stages};

/// A `measure` for [`SimplifyOptions`]: how complex an expression is.
pub type Measure = Rc<dyn Fn(&Expr) -> f64>;

/// The keyword arguments of `simplify`.
#[derive(Clone)]
pub struct SimplifyOptions {
    /// `ratio`: the input is returned when the result is more than this many
    /// times as complex. `S.Infinity` is `f64::INFINITY`.
    pub ratio: f64,
    /// `measure`; `None` is the default, `count_ops`.
    pub measure: Option<Measure>,
    /// `rational`: whether Floats are recast as Rationals, and (`None`)
    /// back again at the end.
    pub rational: Option<bool>,
    /// `inverse`: whether `asin(sin(x))` and the like are `x`.
    pub inverse: bool,
    /// `doit`: whether the result is evaluated with `doit()`.
    pub doit: bool,
}

impl Default for SimplifyOptions {
    fn default() -> Self {
        SimplifyOptions {
            ratio: 1.7,
            measure: None,
            rational: Some(false),
            inverse: false,
            doit: true,
        }
    }
}

impl SimplifyOptions {
    /// `measure(e)`.
    pub fn measure(&self, e: &Expr) -> f64 {
        match &self.measure {
            Some(f) => f(e),
            None => count_ops(e) as f64,
        }
    }

    /// `measure(new) < ratio*measure(old)`.
    pub(crate) fn is_simpler(&self, new: &Expr, old: &Expr) -> bool {
        self.measure(new) < self.ratio * self.measure(old)
    }

    /// `measure(new) <= ratio*measure(old)`.
    pub(crate) fn is_no_worse(&self, new: &Expr, old: &Expr) -> bool {
        self.measure(new) <= self.ratio * self.measure(old)
    }

    /// `min(choices, key=measure)`.
    pub(crate) fn min(&self, choices: Vec<Expr>) -> Expr {
        let mut best: Option<(f64, Expr)> = None;
        for c in choices {
            let m = self.measure(&c);
            if best.as_ref().is_none_or(|(b, _)| m < *b) {
                best = Some((m, c));
            }
        }
        best.expect("a choice").1
    }

    /// `shorter(*choices)`: the choice with the fewest operations, the first
    /// of equals.
    fn shorter(&self, choices: Vec<Expr>) -> Expr {
        if choices.iter().all(|c| *c == choices[0]) {
            return choices.into_iter().next().expect("a choice");
        }
        self.min(choices)
    }

    /// `done(e)`.
    fn done(&self, e: &Expr) -> Expr {
        let rv = if self.doit {
            e.doit(&Hints::default())
        } else {
            e.clone()
        };
        let collected = collect_abs(&rv);
        self.shorter(vec![rv, collected])
    }
}

/// `simplify(expr)`.
pub fn simplify(expr: &Expr) -> Expr {
    simplify_with(expr, &SimplifyOptions::default())
}

/// `isinstance(e, (Add, Mul, Pow, ExpBase))`: what the pipeline works on.
fn is_handled(e: &Expr) -> bool {
    e.is_Add() || e.is_Mul() || e.is_Pow() || e.is_a(Tag::ExpBase)
}

fn has_trig_or_hyperbolic(e: &Expr) -> bool {
    e.has_a(Tag::TrigonometricFunction) || e.has_a(Tag::HyperbolicFunction)
}

/// `factor_terms(e)` with its defaults.
fn factored(e: &Expr) -> Expr {
    factor_terms(e, false, false, false, true)
}

/// `simplify(expr, **kwargs)`.
pub fn simplify_with(expr: &Expr, opts: &SimplifyOptions) -> Expr {
    // no routine for Expr needs to check for is_zero
    if expr.is_a(Tag::Expr) && expr.is_zero() == Some(true) {
        return if expr.is_Number() {
            expr.clone()
        } else {
            s::zero()
        };
    }

    if let Some(rv) = eval::eval_simplify(expr, opts) {
        return rv;
    }

    let original_expr = collect_abs(&signsimp(expr, None));
    let mut expr = original_expr.clone();
    if expr.args().is_empty() {
        return expr;
    }

    if opts.inverse && expr.has_a(Tag::Function) {
        expr = inversecombine(&expr);
        if expr.args().is_empty() {
            return expr; // simplified to atomic
        }
    }

    // do deep simplification
    expr = replace_filter(
        &expr,
        &|x| x.is_a(Tag::Expr) && !x.args().is_empty() && !is_handled(x),
        &|x| {
            let args: Vec<Expr> = x.args().iter().map(|i| simplify_with(i, opts)).collect();
            if x.is_cls(C::BaseScalar) && args == x.args() {
                // A rebuilt one has no name of its own but equals the
                // original, which SymPy's cache mostly gives back instead.
                return x.clone();
            }
            x.func(args)
        },
        false,
    );
    if !is_handled(&expr) {
        return opts.done(&expr);
    }

    if expr.is_commutative() != Some(true) {
        expr = crate::nc_simplify::nc_simplify(&expr, true);
    }

    // rationalize Floats
    let mut floats = false;
    if opts.rational != Some(false) && expr.has_cls(C::Float) {
        floats = true;
        expr = stages::nsimplify_rational(&expr);
    }

    expr = combine_fractions(&expr, opts);

    // must come before `Piecewise` since this introduces more `Piecewise` terms
    if expr.has_cls(C::Sign) {
        expr = expr.rewrite("Abs");
    }

    // Deal with Piecewise separately to avoid recursive growth of expressions
    if expr.has_cls(C::Piecewise) {
        expr = match simplify_piecewise(&expr, opts) {
            Ok(done) => return done,
            Err(expr) => expr,
        };
    }

    expr = simplify_functions(&expr, opts);

    let short = opts.shorter(vec![
        powsimp_deep_exp(&expr),
        powsimp(&expr, Combine::All),
        expr,
    ]);
    let cancelled = cancel(&short);
    let short = opts.shorter(vec![short, cancelled]);
    let other = [
        factored(&short),
        expand_power_exp(&expand_mul(&short, true), true),
    ];
    let mut short = opts.shorter([short].into_iter().chain(other).collect());
    let exponential = [Pattern::Tag(Tag::ExpBase), Pattern::Class(C::Exp)];
    if has_trig_or_hyperbolic(&short) || has(&short, &exponential) {
        short = crate::trigsimp::exptrigsimp(&short);
    }

    expr = finish_fraction(&short);

    if opts.measure(&expr) > opts.ratio * opts.measure(&original_expr) {
        expr = original_expr;
    }

    // restore floats
    if floats && opts.rational.is_none() {
        expr = crate::nfloat::nfloat(&expr, 15, false);
    }

    opts.done(&expr)
}

/// The part of `simplify` that brings `expr` over a common denominator and
/// takes out common factors.
fn combine_fractions(expr: &Expr, opts: &SimplifyOptions) -> Expr {
    let normal = |e: &Expr| {
        if e.is_a(Tag::Expr) {
            e.normal()
        } else {
            e.clone()
        }
    };
    let expr = bottom_up(expr, &normal, false);
    let (content, primitive) = powsimp(&expr, Combine::All).as_content_primitive(false, true);
    let expr = mul(vec![content, primitive]);
    let e = cancel(&expr);
    let expanded = cancel(&mexpand(&e));
    let expr1 = opts.shorter(vec![e, expanded]); // issue 6829
    let expr2 = opts.shorter(vec![together_deep(&expr), together_deep(&expr1)]);
    let expr = if opts.ratio == f64::INFINITY {
        expr2
    } else {
        opts.shorter(vec![expr2, expr1, expr])
    };
    factor_terms(&expr, false, false, false, false)
}

/// The part of `simplify` for an `expr` with a Piecewise in it: the final
/// result, or (`Err`) an expression without one, to go on with.
fn simplify_piecewise(expr: &Expr, opts: &SimplifyOptions) -> Result<Expr, Expr> {
    let has_piecewise = |e: &Expr| e.has_cls(C::Piecewise);
    // Fold into a single Piecewise
    let mut expr = piecewise_fold(expr, Some(true));
    // Apply doit, if doit=True
    expr = opts.done(&expr);
    // Still a Piecewise?
    if !has_piecewise(&expr) {
        return Err(expr);
    }
    // Fold into a single Piecewise, in case doit lead to some
    // expressions being Piecewise
    expr = piecewise_fold(&expr, Some(true));
    // kroneckersimp also affects Piecewise
    if expr.has_cls(C::KroneckerDelta) {
        expr = kroneckersimp(&expr);
    }
    if !has_piecewise(&expr) {
        return Err(expr);
    }
    // Do not apply doit on the segments as it has already
    // been done above, but simplify
    // (`piecewise_simplify(expr, deep=True, doit=False)`: the other
    // arguments are the defaults again)
    let segments = SimplifyOptions {
        doit: false,
        ..SimplifyOptions::default()
    };
    expr = crate::functions::piecewise::piecewise_simplify(&expr, &segments);
    if !has_piecewise(&expr) {
        return Err(expr);
    }
    // Try factor common terms
    // As all expressions have been simplified above with the
    // complete simplify, nothing more needs to be done here
    let factors = factored(&expr);
    Ok(opts.shorter(vec![expr, factors]))
}

/// The part of `simplify` that calls the simplifier of each kind of function
/// `expr` has.
fn simplify_functions(expr: &Expr, opts: &SimplifyOptions) -> Expr {
    // hyperexpand automatically only works on hypergeometric terms
    // Do this after the Piecewise part to avoid recursive expansion
    let mut expr = stages::hyperexpand(expr);

    if expr.has_cls(C::KroneckerDelta) {
        expr = kroneckersimp(&expr);
    }
    if stages::has_bessel(&expr) {
        expr = besselsimp(&expr);
    }
    if has_trig_or_hyperbolic(&expr) {
        expr = crate::trigsimp::trigsimp(&expr);
    }
    if expr.has_cls(C::Log) {
        let expanded = expand_log(&expr, true, false, false);
        expr = opts.shorter(vec![expanded, logcombine(&expr, false)]);
    }
    if expr.has_a(Tag::CombinatorialFunction) || expr.has_cls(C::Gamma) {
        // expression with gamma functions or non-integer arguments is
        // automatically passed to gammasimp
        expr = combsimp(&expr);
    }
    if expr.has_cls(C::Sum) {
        expr = sum_simplify(&expr, opts);
    }
    if expr.has_cls(C::Integral) {
        let reps: PyDict<Expr, Expr> = expr
            .atoms_where(|e| e.is_cls(C::Integral))
            .into_iter()
            .map(|i| (i.clone(), factored(&i)))
            .collect();
        expr = expr.xreplace(&reps);
    }
    if expr.has_cls(C::Product) {
        expr = product_simplify(&expr, opts);
    }
    stages::quantity_simplify(&expr)
}

/// The last steps of `simplify`: hollow factors, a surd or a sign in the
/// denominator.
fn finish_fraction(short: &Expr) -> Expr {
    // get rid of hollow 2-arg Mul factorization
    let hollow_mul = Transform {
        transform: &|x| mul(x.args().to_vec()),
        filter: &|x| {
            x.is_Mul()
                && x.args().len() == 2
                && x.arg(0).is_Number()
                && x.arg(1).is_Add()
                && x.is_commutative() == Some(true)
        },
    };
    let mut expr = xreplace_with(short, &hollow_mul);

    let (numer, denom) = expr.as_numer_denom();
    if denom.is_Add() {
        let (n, d) = fraction(&radsimp(&ops::div(&s::one(), &denom), false, 1), false);
        if !n.is_cls(C::One) {
            let numer = ops::mul(&numer, &n).expand(true, &Hints::default());
            expr = ops::div(&numer, &d);
        }
    }

    if expr.could_extract_minus_sign() {
        let (n, d) = fraction(&expr, false);
        if d != s::zero() {
            expr = signsimp(&ops::div(&ops::neg(&n), &ops::neg(&d)), None);
        }
    }
    expr
}
