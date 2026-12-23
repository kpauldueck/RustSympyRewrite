//! `sympy.stats.drv_types`: the discrete distributions.

use super::distribution::{SingleDistribution, args, parameters};
use super::value::*;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::ClassId as C;
use crate::sets;

/// `DiscreteDistributionHandmade`.
struct Handmade;

impl SingleDistribution for Handmade {
    fn argnames(&self) -> &'static [&'static str] {
        &["pdf"]
    }
    fn set(&self, d: &Expr) -> V {
        v(d.arg(1))
    }
    fn check(&self, args: &[V]) {
        let [pdf, set] = parameters(args);
        let x = &dummy("x");
        let set = set.expr();
        let f = super::crv::call_density(&pdf.expr(), &[v(x)]);
        let val = sum(f, (x, sets::inf(&set), sets::sup(&set))).doit();
        let one = Some(truth(equality(val, 1)) != Some(false));
        value_check(&[one], "The pdf is incorrect on the given set.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        super::crv::call_density(d.arg(0), &[v(x)])
    }
}

/// `FlorySchulzDistribution`.
struct FlorySchulz;

impl SingleDistribution for FlorySchulz {
    fn argnames(&self) -> &'static [&'static str] {
        &["a"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals()
    }
    fn check(&self, args: &[V]) {
        let [a] = parameters(args);
        value_check(
            &[truth(lt(0, a)), truth(lt(a, 1))],
            "a must be between 0 and 1",
        );
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [a] = &args(d);
        a.pow(2) * k * (1 - a).pow(k - 1)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a] = &args(d);
        Some(a.pow(2) * exp(i() * t) / (1 + (a - 1) * exp(i() * t)).pow(2))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a] = &args(d);
        Some(a.pow(2) * exp(t) / (1 + (a - 1) * exp(t)).pow(2))
    }
}

/// `GeometricDistribution`.
struct Geometric;

impl SingleDistribution for Geometric {
    fn argnames(&self) -> &'static [&'static str] {
        &["p"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals()
    }
    fn check(&self, args: &[V]) {
        let [p] = parameters(args);
        value_check(
            &[truth(lt(0, p)), truth(le(p, 1))],
            "p must be between 0 and 1",
        );
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [p] = &args(d);
        (1 - p).pow(k - 1) * p
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [p] = &args(d);
        Some(p * exp(i() * t) / (1 - (1 - p) * exp(i() * t)))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [p] = &args(d);
        Some(p * exp(t) / (1 - (1 - p) * exp(t)))
    }
}

/// `HermiteDistribution`.
struct Hermite;

impl SingleDistribution for Hermite {
    fn argnames(&self) -> &'static [&'static str] {
        &["a1", "a2"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals0()
    }
    fn check(&self, args: &[V]) {
        let [a1, a2] = parameters(args);
        value_check(&[is(a1, Fact::Nonnegative)], "Parameter a1 must be >= 0.");
        value_check(&[is(a2, Fact::Nonnegative)], "Parameter a2 must be >= 0.");
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [a1, a2] = &args(d);
        let term1 = &(exp(-(a1 + a2)));
        let j = &integer_dummy("j");
        let num = &(a1.pow(k - 2 * j) * a2.pow(j));
        let den = &(factorial(k - 2 * j) * factorial(j));
        term1 * sum(num / den, (j, 0, floordiv(k, 2))).doit()
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a1, a2] = &args(d);
        let term1 = &(a1 * (exp(t) - 1));
        let term2 = &(a2 * (exp(2 * t) - 1));
        Some(exp(term1 + term2))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a1, a2] = &args(d);
        let term1 = &(a1 * (exp(i() * t) - 1));
        let term2 = &(a2 * (exp(2 * i() * t) - 1));
        Some(exp(term1 + term2))
    }
}

/// `LogarithmicDistribution`.
struct Logarithmic;

impl SingleDistribution for Logarithmic {
    fn argnames(&self) -> &'static [&'static str] {
        &["p"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals()
    }
    fn check(&self, args: &[V]) {
        let [p] = parameters(args);
        value_check(
            &[truth(gt(p, 0)), truth(lt(p, 1))],
            "p should be between 0 and 1",
        );
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [p] = &args(d);
        -1 * p.pow(k) / (k * log(1 - p))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [p] = &args(d);
        Some(log(1 - p * exp(i() * t)) / log(1 - p))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [p] = &args(d);
        Some(log(1 - p * exp(t)) / log(1 - p))
    }
}

/// `NegativeBinomialDistribution`.
struct NegativeBinomial;

impl SingleDistribution for NegativeBinomial {
    fn argnames(&self) -> &'static [&'static str] {
        &["r", "p"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals0()
    }
    fn check(&self, args: &[V]) {
        let [r, p] = parameters(args);
        value_check(&[truth(gt(r, 0))], "r should be positive");
        value_check(
            &[truth(gt(p, 0)), truth(lt(p, 1))],
            "p should be between 0 and 1",
        );
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [r, p] = &args(d);
        binomial(k + r - 1, k) * (1 - p).pow(k) * p.pow(r)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [r, p] = &args(d);
        Some((p / (1 - (1 - p) * exp(i() * t))).pow(r))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [r, p] = &args(d);
        Some((p / (1 - (1 - p) * exp(t))).pow(r))
    }
}

/// `PoissonDistribution`.
struct Poisson;

impl SingleDistribution for Poisson {
    fn argnames(&self) -> &'static [&'static str] {
        &["lamda"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals0()
    }
    fn check(&self, args: &[V]) {
        let [lamda] = parameters(args);
        value_check(&[truth(gt(lamda, 0))], "Lambda must be positive");
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [lamda] = &args(d);
        lamda.pow(k) / factorial(k) * exp(-lamda)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [lamda] = &args(d);
        Some(exp(lamda * (exp(i() * t) - 1)))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [lamda] = &args(d);
        Some(exp(lamda * (exp(t) - 1)))
    }

    fn expectation(&self, d: &Expr, expr: &Expr, var: &Expr, evaluate: bool) -> Option<V> {
        let [lamda] = &args(d);
        if !evaluate {
            return None;
        }
        if expr == var {
            return Some(v(lamda));
        }
        if expr.is_cls(C::FallingFactorial)
            && expr.arg(1).is(Fact::Integer) == Some(true)
            && expr.arg(1).is(Fact::Positive) == Some(true)
            && expr.arg(0) == var
        {
            return Some(lamda.pow(expr.arg(1)));
        }
        None
    }
}

/// `SkellamDistribution`.
struct Skellam;

impl SingleDistribution for Skellam {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu1", "mu2"]
    }
    fn set(&self, _d: &Expr) -> V {
        integers()
    }
    fn check(&self, args: &[V]) {
        let [mu1, mu2] = parameters(args);
        value_check(&[truth(ge(mu1, 0))], "Parameter mu1 must be >= 0");
        value_check(&[truth(ge(mu2, 0))], "Parameter mu2 must be >= 0");
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [mu1, mu2] = &args(d);
        let term1 = &(exp(-(mu1 + mu2)) * (mu1 / mu2).pow(k / 2));
        let term2 = &(besseli(k, 2 * sqrt(mu1 * mu2)));
        term1 * term2
    }
    fn closed_cdf(&self, _d: &Expr, _x: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "Skellam doesn't have closed form for the CDF.",
        )
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu1, mu2] = &args(d);
        Some(exp(-(mu1 + mu2) + mu1 * exp(i() * t) + mu2 * exp(-i() * t)))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu1, mu2] = &args(d);
        Some(exp(-(mu1 + mu2) + mu1 * exp(t) + mu2 * exp(-t)))
    }
}

/// `YuleSimonDistribution`.
struct YuleSimon;

impl SingleDistribution for YuleSimon {
    fn argnames(&self) -> &'static [&'static str] {
        &["rho"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals()
    }
    fn check(&self, args: &[V]) {
        let [rho] = parameters(args);
        value_check(&[truth(gt(rho, 0))], "rho should be positive");
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [rho] = &args(d);
        rho * beta_fn(k, rho + 1)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [rho] = &args(d);
        Some(piecewise(vec![
            (v(1 - floor(x) * beta_fn(floor(x), rho + 1)), v(ge(x, 1))),
            (v(0), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [rho] = &args(d);
        Some(
            rho * hyper(vec![v(1), v(1)], vec![v(rho + 2)], exp(i() * t)) * exp(i() * t)
                / (rho + 1),
        )
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [rho] = &args(d);
        Some(rho * hyper(vec![v(1), v(1)], vec![v(rho + 2)], exp(t)) * exp(t) / (rho + 1))
    }
}

/// `ZetaDistribution`.
struct Zeta;

impl SingleDistribution for Zeta {
    fn argnames(&self) -> &'static [&'static str] {
        &["s"]
    }
    fn set(&self, _d: &Expr) -> V {
        naturals()
    }
    fn check(&self, args: &[V]) {
        let [s] = parameters(args);
        value_check(&[truth(gt(s, 1))], "s should be greater than 1");
    }
    fn pdf(&self, d: &Expr, k: &V) -> V {
        let [s] = &args(d);
        1 / (k.pow(s) * zeta(s))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [s] = &args(d);
        Some(polylog(s, exp(i() * t)) / zeta(s))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [s] = &args(d);
        Some(polylog(s, exp(t)) / zeta(s))
    }
}

/// The formulas of each class.
pub(crate) static HEADS: &[(C, &dyn SingleDistribution)] = &[
    (C::DiscreteDistributionHandmade, &Handmade),
    (C::FlorySchulzDistribution, &FlorySchulz),
    (C::GeometricDistribution, &Geometric),
    (C::HermiteDistribution, &Hermite),
    (C::LogarithmicDistribution, &Logarithmic),
    (C::NegativeBinomialDistribution, &NegativeBinomial),
    (C::PoissonDistribution, &Poisson),
    (C::SkellamDistribution, &Skellam),
    (C::YuleSimonDistribution, &YuleSimon),
    (C::ZetaDistribution, &Zeta),
];
