//! `sympy.functions.special` beyond the gamma, delta and tensor functions
//! (which have modules of their own next to this one).
//!
//! Submodules mirror SymPy's files:
//! - `errors`: `error_functions` (`erf` and its inverses, `Ei`, `expint`,
//!   the logarithmic, trigonometric and Fresnel integrals);
//! - `zetas`: `zeta_functions` (`zeta` itself is in [`super::zeta`]);
//! - `betas`: `beta_functions`;
//! - `bessel`: the Bessel, Hankel and Airy functions, `marcumq`;
//! - `orthogonal`: `polynomials` (`chebyshevt` and `chebyshevu` are in
//!   [`super::chebyshev`]), `spherical`: `spherical_harmonics`;
//! - `elliptic`, `mathieu`, `singularity`, `bsplines`;
//! - `hyper`: `hyper`, `meijerg`, `appellf1`, `HyperRep`.
//! - `taylor`: `taylor_term`.
//!
//! The other series methods (`_eval_nseries`, `_eval_aseries`,
//! `_eval_as_leading_term`) are in each module's own `series`; `series` here
//! has what they share.

pub mod bessel;
pub mod betas;
pub mod bsplines;
pub mod elliptic;
pub mod errors;
pub(crate) mod evalfs;
pub mod hyper;
pub mod mathieu;
pub mod orthogonal;
mod series;
pub mod singularity;
pub mod spherical;
pub mod taylor;
pub mod zetas;

use std::collections::HashSet;

use rsympy_mpf::ctx as mp;
use rsympy_mpf::pynum::N;

use crate::concrete::with_limits;
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::evalf::{Mpm, from_mpmath, to_mpmath};
use crate::expr::Expr;
use crate::functions::factorials::{int, yes};
use crate::functions::{ExpandFn, HintValue, Hints, RewriteFn, call};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;

pub(crate) use crate::functions::complexes::{exp_polar, polar_lift};
pub(crate) use crate::functions::exponential::argument_index_error;
pub(crate) use crate::functions::factorials::{no, rf, sqrt};
pub(crate) use crate::functions::gamma::{digamma_of as digamma, gamma, uppergamma};
pub(crate) use crate::functions::misc::root as root_with;
pub(crate) use crate::numbers::py_eq;
pub(crate) use crate::ops::pow;

/// The rewrites of these modules: (defining class, target, function).
pub(crate) static REWRITES: &[&[(&str, &str, RewriteFn)]] = &[
    errors::REWRITES,
    zetas::REWRITES,
    betas::REWRITES,
    bessel::REWRITES,
    orthogonal::REWRITES,
    spherical::REWRITES,
    elliptic::REWRITES,
    singularity::REWRITES,
    hyper::REWRITES,
];

/// The expand hints of these modules: (defining class, hint, function).
pub(crate) static EXPANDS: &[&[(&str, &str, ExpandFn)]] = &[
    errors::EXPANDS,
    zetas::EXPANDS,
    betas::EXPANDS,
    bessel::EXPANDS,
    spherical::EXPANDS,
    hyper::EXPANDS,
];

/// The heads of these modules' classes.
pub(crate) fn head(cls: C) -> Option<&'static dyn super::Head> {
    errors::head(cls)
        .or_else(|| zetas::head(cls))
        .or_else(|| betas::head(cls))
        .or_else(|| bessel::head(cls))
        .or_else(|| orthogonal::head(cls))
        .or_else(|| spherical::head(cls))
        .or_else(|| elliptic::head(cls))
        .or_else(|| mathieu::head(cls))
        .or_else(|| singularity::head(cls))
        .or_else(|| hyper::head(cls))
}

/// `fn name(args..) -> Expr` for `cls(*args)`.
macro_rules! constructors {
    ($($(#[$doc:meta])* $name:ident($($a:ident),*) => $cls:ident;)*) => {
        $($(#[$doc])* pub fn $name($($a: &$crate::expr::Expr),*) -> $crate::expr::Expr {
            $crate::functions::call($crate::generated::ClassId::$cls, vec![$($a.clone()),*])
        })*
    };
}
pub(crate) use constructors;

// ---------------------------------------------------------------------------
// helpers shared by the modules

pub(crate) fn i() -> Expr {
    s::imaginary_unit()
}

pub(crate) fn pi() -> Expr {
    s::pi()
}

/// `root(x, n)`.
pub(crate) fn root(x: &Expr, n: i64) -> Expr {
    root_with(x, &int(n), &s::zero(), None)
}

/// `o is S.<cls>`.
pub(crate) fn is_opt(o: &Option<Expr>, cls: C) -> bool {
    o.as_ref().is_some_and(|e| e.is_cls(cls))
}

/// `unpolarify(x)`.
pub(crate) fn unpol(x: &Expr) -> Expr {
    crate::functions::complexes::unpolarify(x, false)
}

/// `int(n)` for a loop bound.
pub(crate) fn small_int(n: &Expr) -> i64 {
    crate::functions::factorials::small(&n.p(), "a special function")
}

/// `Sum(f, (k, lo, hi))`.
pub(crate) fn sum_over(f: &Expr, k: &Expr, lo: &Expr, hi: &Expr) -> Expr {
    let limits = tuple(vec![k.clone(), lo.clone(), hi.clone()]);
    with_limits(C::Sum, f, &[limits])
}

/// `Integral(f, (t, lo, hi))`.
pub(crate) fn integral_over(f: &Expr, t: &Expr, lo: &Expr, hi: &Expr) -> Expr {
    let limits = tuple(vec![t.clone(), lo.clone(), hi.clone()]);
    with_limits(C::Integral, f, &[limits])
}

/// `Dummy(uniquely_named_symbol(name, exprs).name)`.
pub(crate) fn fresh(name: &str, exprs: &[impl std::borrow::Borrow<Expr>]) -> Expr {
    crate::symbol::dummy(Some(&fresh_name(name, exprs)), &[])
}

/// `uniquely_named_symbol(name, exprs).name`.
pub(crate) fn fresh_name(name: &str, exprs: &[impl std::borrow::Borrow<Expr>]) -> String {
    fn collect(e: &Expr, names: &mut HashSet<String>) {
        if e.is_a(Tag::Symbol) || e.is_cls(C::AppliedUndef) {
            let name = match e.symbol_data() {
                Some(d) => d.name.to_string(),
                None => e.class_name().to_string(),
            };
            names.insert(name);
        }
        e.args().iter().for_each(|a| collect(a, names));
    }
    let mut names = HashSet::new();
    exprs.iter().for_each(|e| collect(e.borrow(), &mut names));
    // numbered_string_incr
    let mut x = name.to_string();
    let mut n = 0;
    while names.contains(&x) {
        x = format!("{name}{n}");
        n += 1;
    }
    x
}

/// `real_to_real_as_real_imag(self, deep, **hints)` of `error_functions`.
pub(crate) fn real_to_real_as_real_imag(
    e: &Expr,
    deep: bool,
    hints: &Hints,
) -> Option<(Expr, Expr)> {
    let a = e.arg(0);
    if yes(a.is_extended_real()) {
        if !deep {
            return Some((e.clone(), s::zero()));
        }
        let mut hints = hints.clone();
        hints.set("complex", HintValue::Bool(false));
        return Some((e.expand(deep, &hints), s::zero()));
    }
    let (x, y) = if deep {
        a.expand(deep, hints).as_real_imag()
    } else {
        a.as_real_imag()
    };
    let f = |x: Expr| call(e.cls(), vec![x]);
    let (plus, minus) = (&x + i() * &y, &x - i() * &y);
    let re = (f(plus.clone()) + f(minus.clone())) / 2;
    let im = (f(plus) - f(minus)) / (int(2) * i());
    Some((re, im))
}

/// `x._to_mpmath(prec)`; `None` where that raises `ValueError` (`x` does
/// not evaluate to a number).
pub(crate) fn to_n(x: &Expr, prec: i64) -> Option<N> {
    let v = crate::error::catch_kind(ErrorKind::ValueError, || to_mpmath(x, prec, true))?;
    Some(match v {
        Mpm::Int(i) => N::I(i),
        Mpm::Mpf(m) => N::V(mp::Value::Mpf(m)),
        Mpm::Mpc(re, im) => N::V(mp::Value::Mpc((re, im))),
    })
}

/// [`to_n`] for every argument, outside any `try` (the `ValueError` is
/// raised).
pub(crate) fn mpmath_args(args: &[Expr], prec: i64) -> Vec<N> {
    args.iter()
        .map(|x| match to_mpmath(x, prec, true) {
            Mpm::Int(i) => N::I(i),
            Mpm::Mpf(m) => N::V(mp::Value::Mpf(m)),
            Mpm::Mpc(re, im) => N::V(mp::Value::Mpc((re, im))),
        })
        .collect()
}

/// `with workprec(prec): res = mpmath.<name>(*args)`, then
/// `Expr._from_mpmath(res, prec)`.
pub(crate) fn mpmath_eval(name: &str, args: &[N], prec: i64) -> Expr {
    let r = mp::workprec(prec, || rsympy_mpf::special::call(name, args));
    let Some(r) = r else {
        raise(
            ErrorKind::AttributeError,
            format!("module 'mpmath' has no attribute '{name}'"),
        )
    };
    from_mpmath(&r.unwrap_or_else(|e| crate::error::raise_ctx(e)), prec)
}
