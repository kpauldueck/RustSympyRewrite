//! `sympy.stats.crv_types`: the continuous distributions.
//!
//! Each class of SymPy is a unit struct with its formulas, written as SymPy
//! writes them, on Python values (see [`super::value`]).

use super::distribution::{SingleDistribution, args, checked, parameters};
use super::rv::{self, Kwargs};
use super::value::*;
use crate::basic::{self, SubsArgs};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{lambda, minmax};
use crate::generated::ClassId as C;
use crate::symbol;

/// `log(x/(1 - x))`: `LogitNormalDistribution._logit`.
fn logit(x: &V) -> V {
    log(x / (1 - x))
}

/// `cdf(Normal('x', mean, std))(at)`.
fn normal_cdf(mean: impl Into<V>, std: impl Into<V>, at: impl Into<V>) -> V {
    let x = rv::single_rv(
        C::SingleContinuousPSpace,
        &symbol::symbol("x"),
        &checked(C::NormalDistribution, vec![mean.into().expr(), std.into().expr()]),
    );
    let cdf = rv::cdf(&x, None, true, &Kwargs::default()).expr("a cdf");
    lambda::call(&cdf, &[at.into().expr()]).into()
}

/// `ContinuousDistributionHandmade`: `pdf` is what is called, usually a
/// Lambda.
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
        let x = symbol::dummy(Some("x"), &[]);
        let f = super::crv::call_density(&pdf.expr(), &[v(&x)]);
        let val = super::deps::integrate(&f.expr(), &[&x, &set.expr()], &Kwargs::default());
        let one = Some(truth(equality(val, 1)) != Some(false));
        value_check(&[one], "The pdf on the given set is incorrect.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        super::crv::call_density(d.arg(0), &[v(x)])
    }
}

/// `ArcsinDistribution`.
struct Arcsin;

impl SingleDistribution for Arcsin {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b"]
    }
    fn set(&self, d: &Expr) -> V {
        let [a, b] = &args(d);
        interval(a, b)
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b] = &args(d);
        1 / (pi() * sqrt((x - a) * (b - x)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(piecewise(vec![
            (v(zero()), v(lt(x, a))),
            (v(2 * asin(sqrt((x - a) / (b - a))) / pi()), v(le(x, b))),
            (v(one()), v(true)),
        ]))
    }
}

/// `BeniniDistribution`.
struct Benini;

impl SingleDistribution for Benini {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta", "sigma"]
    }
    fn set(&self, d: &Expr) -> V {
        let [_, _, sigma] = &args(d);
        interval(sigma, oo())
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta, sigma] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Shape parameter Alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter Beta must be positive.",
        );
        value_check(
            &[truth(gt(sigma, 0))],
            "Scale parameter Sigma must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta, sigma] = &args(d);
        exp(-alpha * log(x / sigma) - beta * log(x / sigma).pow(2))
            * (alpha / x + 2 * beta * log(x / sigma) / x)
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function of the Benini distribution does not exist.",
        )
    }
}

/// `BetaDistribution`.
struct Beta;

impl SingleDistribution for Beta {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, 1)
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Shape parameter Alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter Beta must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta] = &args(d);
        x.pow(alpha - 1) * (1 - x).pow(beta - 1) / beta_fn(alpha, beta)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [alpha, beta] = &args(d);
        Some(hyper(vec![v(alpha)], vec![v(alpha + beta)], i() * t))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [alpha, beta] = &args(d);
        Some(hyper(vec![v(alpha)], vec![v(alpha + beta)], t))
    }
}

/// `BetaNoncentralDistribution`.
struct BetaNoncentral;

impl SingleDistribution for BetaNoncentral {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta", "lamda"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, 1)
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta, lamda] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Shape parameter Alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter Beta must be positive.",
        );
        value_check(
            &[truth(ge(lamda, 0))],
            "Noncentrality parameter Lambda must be positive",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta, lamda] = &args(d);
        let k = &dummy("k");
        sum(
            exp(-lamda / 2) * (lamda / 2).pow(k) * x.pow(alpha + k - 1) * (1 - x).pow(beta - 1)
                / (factorial(k) * beta_fn(alpha + k, beta)),
            (k, 0, oo()),
        )
    }
}

/// `BetaPrimeDistribution`.
struct BetaPrime;

impl SingleDistribution for BetaPrime {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Shape parameter Alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter Beta must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta] = &args(d);
        x.pow(alpha - 1) * (1 + x).pow(-alpha - beta) / beta_fn(alpha, beta)
    }
}

/// `BoundedParetoDistribution`.
struct BoundedPareto;

impl SingleDistribution for BoundedPareto {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "left", "right"]
    }
    fn set(&self, d: &Expr) -> V {
        let [_, left, right] = &args(d);
        interval(left, right)
    }
    fn check(&self, args: &[V]) {
        let [alpha, left, right] = parameters(args);
        value_check(&[is(alpha, Fact::Positive)], "Shape must be positive.");
        value_check(
            &[is(left, Fact::Positive)],
            "Left value should be positive.",
        );
        value_check(
            &[truth(gt(right, left))],
            "Right should be greater than left.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, left, right] = &args(d);
        let num = &(alpha * left.pow(alpha) * x.pow(-alpha - 1));
        let den = &(1 - (left / right).pow(alpha));
        num / den
    }
}

/// `CauchyDistribution`.
struct Cauchy;

impl SingleDistribution for Cauchy {
    fn argnames(&self) -> &'static [&'static str] {
        &["x0", "gamma"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [x0, gamma] = parameters(args);
        value_check(
            &[truth(gt(gamma, 0))],
            "Scale parameter Gamma must be positive.",
        );
        value_check(&[is(x0, Fact::Real)], "Location parameter must be real.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [x0, gamma] = &args(d);
        1 / (pi() * gamma * (1 + ((x - x0) / gamma).pow(2)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [x0, gamma] = &args(d);
        Some(1 / pi() * atan((x - x0) / gamma) + half())
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [x0, gamma] = &args(d);
        Some(exp(x0 * i() * t - gamma * abs(t)))
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function for the Cauchy distribution does not exist.",
        )
    }
    fn closed_quantile(&self, d: &Expr, p: &V) -> Option<V> {
        let [x0, gamma] = &args(d);
        Some(x0 + gamma * tan(pi() * (p - half())))
    }
}

/// `ChiDistribution`.
struct Chi;

impl SingleDistribution for Chi {
    fn argnames(&self) -> &'static [&'static str] {
        &["k"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [k] = parameters(args);
        value_check(
            &[truth(gt(k, 0))],
            "Number of degrees of freedom (k) must be positive.",
        );
        value_check(
            &[is(k, Fact::Integer)],
            "Number of degrees of freedom (k) must be an integer.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [k] = &args(d);
        pow(2, 1 - k / 2) * x.pow(k - 1) * exp(-x.pow(2) / 2) / gamma(k / 2)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k] = &args(d);
        let part_1 = &(hyper(vec![v(k / 2)], vec![v(half())], -t.pow(2) / 2));
        let part_2 = &(i() * t * sqrt(2) * gamma((k + 1) / 2) / gamma(k / 2));
        let part_3 = &(hyper(vec![v((k + 1) / 2)], vec![v(rational(3, 2))], -t.pow(2) / 2));
        Some(part_1 + part_2 * part_3)
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k] = &args(d);
        let part_1 = &(hyper(vec![v(k / 2)], vec![v(half())], t.pow(2) / 2));
        let part_2 = &(t * sqrt(2) * gamma((k + 1) / 2) / gamma(k / 2));
        let part_3 = &(hyper(vec![v((k + 1) / 2)], vec![v(s(3) / 2)], t.pow(2) / 2));
        Some(part_1 + part_2 * part_3)
    }
}

/// `ChiNoncentralDistribution`.
struct ChiNoncentral;

impl SingleDistribution for ChiNoncentral {
    fn argnames(&self) -> &'static [&'static str] {
        &["k", "l"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [k, l] = parameters(args);
        value_check(
            &[truth(gt(k, 0))],
            "Number of degrees of freedom (k) must be positive.",
        );
        value_check(
            &[is(k, Fact::Integer)],
            "Number of degrees of freedom (k) must be an integer.",
        );
        value_check(
            &[truth(gt(l, 0))],
            "Shift parameter Lambda must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [k, l] = &args(d);
        exp(-(x.pow(2) + l.pow(2)) / 2) * x.pow(k) * l / (l * x).pow(k / 2)
            * besseli(k / 2 - 1, l * x)
    }
}

/// `ChiSquaredDistribution`.
struct ChiSquared;

impl SingleDistribution for ChiSquared {
    fn argnames(&self) -> &'static [&'static str] {
        &["k"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [k] = parameters(args);
        value_check(
            &[truth(gt(k, 0))],
            "Number of degrees of freedom (k) must be positive.",
        );
        value_check(
            &[is(k, Fact::Integer)],
            "Number of degrees of freedom (k) must be an integer.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [k] = &args(d);
        1 / (pow(2, k / 2) * gamma(k / 2)) * x.pow(k / 2 - 1) * exp(-x / 2)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [k] = &args(d);
        Some(piecewise(vec![
            (
                v(one() / gamma(k / 2) * lowergamma(k / 2, x / 2)),
                v(ge(x, 0)),
            ),
            (v(0), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k] = &args(d);
        Some((1 - 2 * i() * t).pow(-k / 2))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k] = &args(d);
        Some((1 - 2 * t).pow(-k / 2))
    }
}

/// `DagumDistribution`.
struct Dagum;

impl SingleDistribution for Dagum {
    fn argnames(&self) -> &'static [&'static str] {
        &["p", "a", "b"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [p, a, b] = parameters(args);
        value_check(&[truth(gt(p, 0))], "Shape parameter p must be positive.");
        value_check(&[truth(gt(a, 0))], "Shape parameter a must be positive.");
        value_check(&[truth(gt(b, 0))], "Scale parameter b must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [p, a, b] = &args(d);
        a * p / x * ((x / b).pow(a * p) / ((x / b).pow(a) + 1).pow(p + 1))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [p, a, b] = &args(d);
        Some(piecewise(vec![
            (v((one() + (s(x) / b).pow(-a)).pow(-p)), v(ge(x, 0))),
            (v(zero()), v(true)),
        ]))
    }
}

/// `DavisDistribution`.
struct Davis;

impl SingleDistribution for Davis {
    fn argnames(&self) -> &'static [&'static str] {
        &["b", "n", "mu"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [b, n, mu] = parameters(args);
        value_check(&[truth(gt(b, 0))], "Scale parameter b must be positive.");
        value_check(&[truth(gt(n, 1))], "Shape parameter n must be above 1.");
        value_check(
            &[truth(gt(mu, 0))],
            "Location parameter mu must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [b, n, mu] = &args(d);
        let dividend = &(b.pow(n) * (x - mu).pow(-1 - n));
        let divisor = &((exp(b / (x - mu)) - 1) * (gamma(n) * zeta(n)));
        dividend / divisor
    }
}

/// `ExGaussianDistribution`.
struct ExGaussian;

impl SingleDistribution for ExGaussian {
    fn argnames(&self) -> &'static [&'static str] {
        &["mean", "std", "rate"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [_, std, rate] = parameters(args);
        value_check(
            &[truth(gt(std, 0))],
            "Standard deviation of ExGaussian must be positive.",
        );
        value_check(
            &[truth(gt(rate, 0))],
            "Rate of ExGaussian must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mean, std, rate] = &args(d);
        let term1 = &(rate / 2);
        let term2 = &(exp(rate * (2 * mean + rate * std.pow(2) - 2 * x) / 2));
        let term3 = &(erfc((mean + rate * std.pow(2) - x) / (sqrt(2) * std)));
        term1 * term2 * term3
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mean, std, rate] = &args(d);
        let u = &(rate * (x - mean));
        let v = &(rate * std);
        let gaussian_cdf1 = &normal_cdf(0, v, u);
        let gaussian_cdf2 = &normal_cdf(v.pow(2), v, u);
        Some(gaussian_cdf1 - exp(-u + v.pow(2) / 2 + log(gaussian_cdf2)))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, std, rate] = &args(d);
        let term1 = &((1 - i() * t / rate).pow(-1));
        let term2 = &(exp(i() * mean * t - std.pow(2) * t.pow(2) / 2));
        Some(term1 * term2)
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, std, rate] = &args(d);
        let term1 = &((1 - t / rate).pow(-1));
        let term2 = &(exp(mean * t + std.pow(2) * t.pow(2) / 2));
        Some(term1 * term2)
    }
}

/// `ExponentialDistribution`.
struct Exponential;

impl SingleDistribution for Exponential {
    fn argnames(&self) -> &'static [&'static str] {
        &["rate"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [rate] = parameters(args);
        value_check(&[truth(gt(rate, 0))], "Rate must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [rate] = &args(d);
        rate * exp(-rate * x)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [rate] = &args(d);
        Some(piecewise(vec![
            (v(one() - exp(-rate * x)), v(ge(x, 0))),
            (v(0), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [rate] = &args(d);
        Some(rate / (rate - i() * t))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [rate] = &args(d);
        Some(rate / (rate - t))
    }
    fn closed_quantile(&self, d: &Expr, p: &V) -> Option<V> {
        let [rate] = &args(d);
        Some(-log(1 - p) / rate)
    }
}

/// `ExponentialPowerDistribution`.
struct ExponentialPower;

impl SingleDistribution for ExponentialPower {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "alpha", "beta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [_, alpha, beta] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Scale parameter alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter beta must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, alpha, beta] = &args(d);
        let num = &(beta * exp(-(abs(x - mu) / alpha).pow(beta)));
        let den = &(2 * alpha * gamma(1 / beta));
        num / den
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, alpha, beta] = &args(d);
        let num = &(lowergamma(1 / beta, (abs(x - mu) / alpha).pow(beta)));
        let den = &(2 * gamma(1 / beta));
        Some(sign(x - mu) * num / den + half())
    }
}

/// `FDistributionDistribution`.
struct FDistribution;

impl SingleDistribution for FDistribution {
    fn argnames(&self) -> &'static [&'static str] {
        &["d1", "d2"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [d1, d2] = parameters(args);
        value_check(
            &[truth(gt(d1, 0)), is(d1, Fact::Integer)],
            "Degrees of freedom d1 must be positive integer.",
        );
        value_check(
            &[truth(gt(d2, 0)), is(d2, Fact::Integer)],
            "Degrees of freedom d2 must be positive integer.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [d1, d2] = &args(d);
        sqrt((d1 * x).pow(d1) * d2.pow(d2) / (d1 * x + d2).pow(d1 + d2))
            / (x * beta_fn(d1 / 2, d2 / 2))
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function for the F-distribution does not exist.",
        )
    }
}

/// `FisherZDistribution`.
struct FisherZ;

impl SingleDistribution for FisherZ {
    fn argnames(&self) -> &'static [&'static str] {
        &["d1", "d2"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [d1, d2] = parameters(args);
        value_check(
            &[truth(gt(d1, 0))],
            "Degree of freedom d1 must be positive.",
        );
        value_check(
            &[truth(gt(d2, 0))],
            "Degree of freedom d2 must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [d1, d2] = &args(d);
        2 * d1.pow(d1 / 2) * d2.pow(d2 / 2) / beta_fn(d1 / 2, d2 / 2) * exp(d1 * x)
            / (d1 * exp(2 * x) + d2).pow((d1 + d2) / 2)
    }
}

/// `FrechetDistribution`.
struct Frechet;

impl SingleDistribution for Frechet {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "s", "m"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [a, s, _] = parameters(args);
        value_check(
            &[truth(gt(a, 0))],
            "Shape parameter alpha must be positive.",
        );
        value_check(&[truth(gt(s, 0))], "Scale parameter s must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, s, m] = &args(d);
        a / s * ((x - m) / s).pow(-1 - a) * exp(-((x - m) / s).pow(-a))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [a, s, m] = &args(d);
        Some(piecewise(vec![
            (v(exp(-((x - m) / s).pow(-a))), v(ge(x, m))),
            (v(zero()), v(true)),
        ]))
    }
}

/// `GammaDistribution`.
struct Gamma;

impl SingleDistribution for Gamma {
    fn argnames(&self) -> &'static [&'static str] {
        &["k", "theta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [k, theta] = parameters(args);
        value_check(&[truth(gt(k, 0))], "k must be positive");
        value_check(&[truth(gt(theta, 0))], "Theta must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [k, theta] = &args(d);
        x.pow(k - 1) * exp(-x / theta) / (gamma(k) * theta.pow(k))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [k, theta] = &args(d);
        Some(piecewise(vec![
            (v(lowergamma(k, s(x) / theta) / gamma(k)), v(gt(x, 0))),
            (v(zero()), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k, theta] = &args(d);
        Some((1 - theta * i() * t).pow(-k))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [k, theta] = &args(d);
        Some((1 - theta * t).pow(-k))
    }
}

/// `GammaInverseDistribution`.
struct GammaInverse;

impl SingleDistribution for GammaInverse {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [a, b] = parameters(args);
        value_check(&[truth(gt(a, 0))], "alpha must be positive");
        value_check(&[truth(gt(b, 0))], "beta must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b] = &args(d);
        b.pow(a) / gamma(a) * x.pow(-a - 1) * exp(-b / x)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(piecewise(vec![
            (v(uppergamma(a, b / x) / gamma(a)), v(gt(x, 0))),
            (v(zero()), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(2 * (-i() * b * t).pow(a / 2) * besselk(a, sqrt(-4 * i() * b * t)) / gamma(a))
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function for the gamma inverse distribution does not exist.",
        )
    }
}

/// `GumbelDistribution`.
struct Gumbel;

impl SingleDistribution for Gumbel {
    fn argnames(&self) -> &'static [&'static str] {
        &["beta", "mu", "minimum"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [beta, _, _] = parameters(args);
        value_check(
            &[truth(gt(beta, 0))],
            "Scale parameter beta must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [beta, mu, minimum] = &args(d);
        let z = &((x - mu) / beta);
        let f_max = &(1 / beta * exp(-z - exp(-z)));
        let f_min = &(1 / beta * exp(z - exp(z)));
        piecewise(vec![(v(f_min), v(minimum)), (v(f_max), v(not(minimum)))])
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [beta, mu, minimum] = &args(d);
        let z = &((x - mu) / beta);
        let F_max = &exp(-exp(-z));
        let F_min = &(1 - exp(-exp(z)));
        Some(piecewise(vec![
            (v(F_min), v(minimum)),
            (v(F_max), v(not(minimum))),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [beta, mu, minimum] = &args(d);
        let cf_max = &(gamma(1 - i() * beta * t) * exp(i() * mu * t));
        let cf_min = &(gamma(1 + i() * beta * t) * exp(i() * mu * t));
        Some(piecewise(vec![
            (v(cf_min), v(minimum)),
            (v(cf_max), v(not(minimum))),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [beta, mu, minimum] = &args(d);
        let mgf_max = &(gamma(1 - beta * t) * exp(mu * t));
        let mgf_min = &(gamma(1 + beta * t) * exp(mu * t));
        Some(piecewise(vec![
            (v(mgf_min), v(minimum)),
            (v(mgf_max), v(not(minimum))),
        ]))
    }
}

/// `GompertzDistribution`.
struct Gompertz;

impl SingleDistribution for Gompertz {
    fn argnames(&self) -> &'static [&'static str] {
        &["b", "eta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [b, eta] = parameters(args);
        value_check(&[truth(gt(b, 0))], "b must be positive");
        value_check(&[truth(gt(eta, 0))], "eta must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [b, eta] = &args(d);
        b * eta * exp(b * x) * exp(eta) * exp(-eta * exp(b * x))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [b, eta] = &args(d);
        Some(1 - exp(eta) * exp(-eta * exp(b * x)))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [b, eta] = &args(d);
        Some(eta * exp(eta) * expint(t / b, eta))
    }
}

/// `KumaraswamyDistribution`.
struct Kumaraswamy;

impl SingleDistribution for Kumaraswamy {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [a, b] = parameters(args);
        value_check(&[truth(gt(a, 0))], "a must be positive");
        value_check(&[truth(gt(b, 0))], "b must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b] = &args(d);
        a * b * x.pow(a - 1) * (1 - x.pow(a)).pow(b - 1)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(piecewise(vec![
            (v(zero()), v(lt(x, zero()))),
            (v(1 - (1 - x.pow(a)).pow(b)), v(le(x, one()))),
            (v(one()), v(true)),
        ]))
    }
}

/// `LaplaceDistribution`.
struct Laplace;

impl SingleDistribution for Laplace {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "b"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [mu, b] = parameters(args);
        value_check(&[truth(gt(b, 0))], "Scale parameter b must be positive.");
        value_check(
            &[is(mu, Fact::Real)],
            "Location parameter mu should be real",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, b] = &args(d);
        1 / (2 * b) * exp(-abs(x - mu) / b)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, b] = &args(d);
        Some(piecewise(vec![
            (v(half() * exp((x - mu) / b)), v(lt(x, mu))),
            (v(one() - half() * exp(-(x - mu) / b)), v(ge(x, mu))),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, b] = &args(d);
        Some(exp(mu * i() * t) / (1 + b.pow(2) * t.pow(2)))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, b] = &args(d);
        Some(exp(mu * t) / (1 - b.pow(2) * t.pow(2)))
    }
}

/// `LevyDistribution`.
struct Levy;

impl SingleDistribution for Levy {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "c"]
    }
    fn set(&self, d: &Expr) -> V {
        let [mu, _] = &args(d);
        interval(mu, oo())
    }
    fn check(&self, args: &[V]) {
        let [mu, c] = parameters(args);
        value_check(&[truth(gt(c, 0))], "c (scale parameter) must be positive");
        value_check(
            &[is(mu, Fact::Real)],
            "mu (location parameter) must be real",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, c] = &args(d);
        sqrt(c / (2 * pi())) * exp(-c / (2 * (x - mu))) / (x - mu).pow(one() + half())
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, c] = &args(d);
        Some(erfc(sqrt(c / (2 * (x - mu)))))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, c] = &args(d);
        Some(exp(i() * mu * t - sqrt(-2 * i() * c * t)))
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function of Levy distribution does not exist.",
        )
    }
}

/// `LogCauchyDistribution`.
struct LogCauchy;

impl SingleDistribution for LogCauchy {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "sigma"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval_open(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [mu, sigma] = parameters(args);
        value_check(
            &[Some(truth(gt(sigma, 0)) != Some(false))],
            "Scale parameter Gamma must be positive.",
        );
        value_check(
            &[Some(is(mu, Fact::Real) != Some(false))],
            "Location parameter must be real.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, sigma] = &args(d);
        1 / (x * pi()) * (sigma / ((log(x) - mu).pow(2) + sigma.pow(2)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, sigma] = &args(d);
        Some(1 / pi() * atan((log(x) - mu) / sigma) + half())
    }
    fn closed_characteristic_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The characteristic function for the Log-Cauchy distribution does not exist.",
        )
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function for the Log-Cauchy distribution does not exist.",
        )
    }
}

/// `LogisticDistribution`.
struct Logistic;

impl SingleDistribution for Logistic {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "s"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [_, s] = parameters(args);
        value_check(&[truth(gt(s, 0))], "Scale parameter s must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, s] = &args(d);
        exp(-(x - mu) / s) / (s * (1 + exp(-(x - mu) / s)).pow(2))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(one() / (1 + exp(-(x - mu) / s)))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(piecewise(vec![
            (
                v(exp(i() * t * mu) * pi() * s * t / sinh(pi() * s * t)),
                v(unequality(t, 0)),
            ),
            (v(one()), v(true)),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(exp(mu * t) * beta_fn(1 - s * t, 1 + s * t))
    }
    fn closed_quantile(&self, d: &Expr, p: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(mu - s * log(-one() + one() / p))
    }
}

/// `LogLogisticDistribution`.
struct LogLogistic;

impl SingleDistribution for LogLogistic {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta] = parameters(args);
        value_check(
            &[truth(gt(alpha, 0))],
            "Scale parameter Alpha must be positive.",
        );
        value_check(
            &[truth(gt(beta, 0))],
            "Shape parameter Beta must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta] = &args(d);
        let a = alpha;
        let b = beta;
        b / a * (x / a).pow(b - 1) / (1 + (x / a).pow(b)).pow(2)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [alpha, beta] = &args(d);
        let a = alpha;
        let b = beta;
        Some(1 / (1 + (x / a).pow(-b)))
    }
    fn closed_quantile(&self, d: &Expr, p: &V) -> Option<V> {
        let [alpha, beta] = &args(d);
        let a = alpha;
        let b = beta;
        Some(a * (p / (1 - p)).pow(1 / b))
    }
    fn expectation(&self, d: &Expr, _expr: &Expr, _var: &Expr, _evaluate: bool) -> Option<V> {
        let [a, b] = &args(d);
        Some(piecewise(vec![
            (v(nan()), v(le(b, 1))),
            (pi() * a / (b * sin(pi() / b)), v(true)),
        ]))
    }
}

/// `LogitNormalDistribution`.
struct LogitNormal;

impl SingleDistribution for LogitNormal {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "s"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval_open(0, 1)
    }
    fn check(&self, args: &[V]) {
        let [mu, s] = parameters(args);
        value_check(
            &[if is(&s.pow(2), Fact::Real) != Some(false) {
                truth(gt(s.pow(2), 0))
            } else {
                Some(false)
            }],
            "Squared scale parameter s must be positive.",
        );
        value_check(
            &[Some(is(mu, Fact::Real) != Some(false))],
            "Location parameter must be real",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, s] = &args(d);
        exp(-(logit(x) - mu).pow(2) / (2 * s.pow(2)))
            * (one() / sqrt(2 * pi() * s.pow(2)))
            * (1 / (x * (1 - x)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(one() / 2 * (1 + erf((logit(x) - mu) / sqrt(2 * s.pow(2)))))
    }
}

/// `LogNormalDistribution`.
struct LogNormal;

impl SingleDistribution for LogNormal {
    fn argnames(&self) -> &'static [&'static str] {
        &["mean", "std"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [_, std] = parameters(args);
        value_check(&[truth(gt(std, 0))], "Parameter std must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mean, std] = &args(d);
        exp(-(log(x) - mean).pow(2) / (2 * std.pow(2))) / (x * sqrt(2 * pi()) * std)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mean, std] = &args(d);
        Some(piecewise(vec![
            (
                v(half() + half() * erf((log(x) - mean) / sqrt(2) / std)),
                v(gt(x, 0)),
            ),
            (v(zero()), v(true)),
        ]))
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "Moment generating function of the log-normal distribution is not defined.",
        )
    }
}

/// `LomaxDistribution`.
struct Lomax;

impl SingleDistribution for Lomax {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "lamda"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [alpha, lamda] = parameters(args);
        value_check(&[is(alpha, Fact::Real)], "Shape parameter should be real.");
        value_check(&[is(lamda, Fact::Real)], "Scale parameter should be real.");
        value_check(
            &[is(alpha, Fact::Positive)],
            "Shape parameter should be positive.",
        );
        value_check(
            &[is(lamda, Fact::Positive)],
            "Scale parameter should be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, lamda] = &args(d);
        let lamba = lamda;
        alpha / lamba * (one() + x / lamba).pow(-alpha - 1)
    }
}

/// `MaxwellDistribution`.
struct Maxwell;

impl SingleDistribution for Maxwell {
    fn argnames(&self) -> &'static [&'static str] {
        &["a"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [a] = parameters(args);
        value_check(&[truth(gt(a, 0))], "Parameter a must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a] = &args(d);
        sqrt(2 / pi()) * x.pow(2) * exp(-x.pow(2) / (2 * a.pow(2))) / a.pow(3)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [a] = &args(d);
        Some(
            erf(sqrt(2) * x / (2 * a))
                - sqrt(2) * x * exp(-x.pow(2) / (2 * a.pow(2))) / (sqrt(pi()) * a),
        )
    }
}

/// `MoyalDistribution`.
struct Moyal;

impl SingleDistribution for Moyal {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "sigma"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [mu, sigma] = parameters(args);
        value_check(&[is(mu, Fact::Real)], "Location parameter must be real.");
        value_check(
            &[match is(sigma, Fact::Real) {
                Some(true) => truth(gt(sigma, 0)),
                r => r,
            }],
            "Scale parameter must be real and positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, sigma] = &args(d);
        let num = &(exp(-(exp(-(x - mu) / sigma) + (x - mu) / sigma) / 2));
        let den = &(sqrt(2 * pi()) * sigma);
        num / den
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, sigma] = &args(d);
        let term1 = &(exp(i() * t * mu));
        let term2 = &(pow(2, -i() * sigma * t) * gamma(rational(1, 2) - i() * t * sigma));
        Some(term1 * term2 / sqrt(pi()))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, sigma] = &args(d);
        let term1 = &(exp(t * mu));
        let term2 = &(pow(2, -1 * sigma * t) * gamma(rational(1, 2) - t * sigma));
        Some(term1 * term2 / sqrt(pi()))
    }
}

/// `NakagamiDistribution`.
struct Nakagami;

impl SingleDistribution for Nakagami {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "omega"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [mu, omega] = parameters(args);
        value_check(
            &[truth(ge(mu, half()))],
            "Shape parameter mu must be greater than equal to 1/2.",
        );
        value_check(
            &[truth(gt(omega, 0))],
            "Spread parameter omega must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, omega] = &args(d);
        2 * mu.pow(mu) / (gamma(mu) * omega.pow(mu))
            * x.pow(2 * mu - 1)
            * exp(-mu / omega * x.pow(2))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mu, omega] = &args(d);
        Some(piecewise(vec![
            (
                v(lowergamma(mu, mu / omega * x.pow(2)) / gamma(mu)),
                v(gt(x, 0)),
            ),
            (v(zero()), v(true)),
        ]))
    }
}

/// `NormalDistribution`.
struct Normal;

impl SingleDistribution for Normal {
    fn argnames(&self) -> &'static [&'static str] {
        &["mean", "std"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [_, std] = parameters(args);
        value_check(&[truth(gt(std, 0))], "Standard deviation must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mean, std] = &args(d);
        exp(-(x - mean).pow(2) / (2 * std.pow(2))) / (sqrt(2 * pi()) * std)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mean, std] = &args(d);
        Some(erf(sqrt(2) * (-mean + x) / (2 * std)) / 2 + half())
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, std] = &args(d);
        Some(exp(i() * mean * t - std.pow(2) * t.pow(2) / 2))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, std] = &args(d);
        Some(exp(mean * t + std.pow(2) * t.pow(2) / 2))
    }
    fn closed_quantile(&self, d: &Expr, p: &V) -> Option<V> {
        let [mean, std] = &args(d);
        Some(mean + std * sqrt(2) * erfinv(2 * p - 1))
    }
}

/// `GaussianInverseDistribution`.
struct GaussianInverse;

impl SingleDistribution for GaussianInverse {
    fn argnames(&self) -> &'static [&'static str] {
        &["mean", "shape"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [mean, shape] = parameters(args);
        value_check(&[truth(gt(shape, 0))], "Shape parameter must be positive");
        value_check(&[truth(gt(mean, 0))], "Mean must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mean, shape] = &args(d);
        let mu = mean;
        let s = shape;
        exp(-s * (x - mu).pow(2) / (2 * x * mu.pow(2))) * sqrt(s / (2 * pi() * x.pow(3)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [mean, shape] = &args(d);
        let mu = mean;
        let s = shape;
        let first_term = &(normal_cdf(0, 1, sqrt(s / x) * (x / mu - one())));
        let second_term = &(exp(2 * s / mu) * normal_cdf(0, 1, -sqrt(s / x) * (x / mu + one())));
        Some(first_term + second_term)
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, shape] = &args(d);
        let mu = mean;
        let s = shape;
        Some(exp(s / mu * (1 - sqrt(1 - 2 * mu.pow(2) * i() * t / s))))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mean, shape] = &args(d);
        let mu = mean;
        let s = shape;
        Some(exp(s / mu * (1 - sqrt(1 - 2 * mu.pow(2) * t / s))))
    }
}

/// `ParetoDistribution`.
struct Pareto;

impl SingleDistribution for Pareto {
    fn argnames(&self) -> &'static [&'static str] {
        &["xm", "alpha"]
    }
    fn set(&self, d: &Expr) -> V {
        let [xm, _] = &args(d);
        interval(xm, oo())
    }
    fn check(&self, args: &[V]) {
        let [xm, alpha] = parameters(args);
        value_check(&[truth(gt(xm, 0))], "Xm must be positive");
        value_check(&[truth(gt(alpha, 0))], "Alpha must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [xm, alpha] = &args(d);
        alpha * xm.pow(alpha) / x.pow(alpha + 1)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [xm, alpha] = &args(d);
        Some(piecewise(vec![
            (v(one() - xm.pow(alpha) / x.pow(alpha)), v(ge(x, xm))),
            (v(0), v(true)),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [xm, alpha] = &args(d);
        Some(alpha * (-xm * t).pow(alpha) * uppergamma(-alpha, -xm * t))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [xm, alpha] = &args(d);
        Some(alpha * (-i() * xm * t).pow(alpha) * uppergamma(-alpha, -i() * xm * t))
    }
}

/// `PowerFunctionDistribution`.
struct PowerFunction;

impl SingleDistribution for PowerFunction {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "a", "b"]
    }
    fn set(&self, d: &Expr) -> V {
        let [_, a, b] = &args(d);
        interval(a, b)
    }
    fn check(&self, args: &[V]) {
        let [alpha, a, b] = parameters(args);
        value_check(
            &[is(a, Fact::Real)],
            "Continuous Boundary parameter should be real.",
        );
        value_check(
            &[is(b, Fact::Real)],
            "Continuous Boundary parameter should be real.",
        );
        value_check(
            &[truth(lt(a, b))],
            " 'a' the left Boundary must be smaller than 'b' the right Boundary.",
        );
        value_check(
            &[is(alpha, Fact::Positive)],
            "Continuous Shape parameter should be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, a, b] = &args(d);
        let num = &(alpha * (x - a).pow(alpha - 1));
        let den = &((b - a).pow(alpha));
        num / den
    }
}

/// `QuadraticUDistribution`.
struct QuadraticU;

impl SingleDistribution for QuadraticU {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b"]
    }
    fn set(&self, d: &Expr) -> V {
        let [a, b] = &args(d);
        interval(a, b)
    }
    fn check(&self, args: &[V]) {
        let [a, b] = parameters(args);
        value_check(&[truth(gt(b, a))], "Parameter b must be in range (%s, oo).");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b] = &args(d);
        let alpha = &(12 / (b - a).pow(3));
        let beta = &((a + b) / 2);
        piecewise(vec![
            (v(alpha * (x - beta).pow(2)), v(and(le(a, x), le(x, b)))),
            (v(zero()), v(true)),
        ])
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(
            -3 * (exp(a * t) * (4 + (a.pow(2) + 2 * a * (-2 + b) + b.pow(2)) * t)
                - exp(b * t) * (4 + (-4 * b + (a + b).pow(2)) * t))
                / ((a - b).pow(3) * t.pow(2)),
        )
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a, b] = &args(d);
        Some(
            -3 * i()
                * (exp(i() * a * t * exp(i() * b * t)) * (4 * i() - (-4 * b + (a + b).pow(2)) * t))
                / ((a - b).pow(3) * t.pow(2)),
        )
    }
}

/// `RaisedCosineDistribution`.
struct RaisedCosine;

impl SingleDistribution for RaisedCosine {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "s"]
    }
    fn set(&self, d: &Expr) -> V {
        let [mu, s] = &args(d);
        interval(mu - s, mu + s)
    }
    fn check(&self, args: &[V]) {
        let [_, s] = parameters(args);
        value_check(&[truth(gt(s, 0))], "s must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, s] = &args(d);
        piecewise(vec![
            (
                v((1 + cos(pi() * (x - mu) / s)) / (2 * s)),
                v(and(le(mu - s, x), le(x, mu + s))),
            ),
            (v(zero()), v(true)),
        ])
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(piecewise(vec![
            (v(exp(-i() * pi() * mu / s) / 2), v(equality(t, -pi() / s))),
            (v(exp(i() * pi() * mu / s) / 2), v(equality(t, pi() / s))),
            (
                v(pi().pow(2) * sin(s * t) * exp(i() * mu * t)
                    / (s * t * (pi().pow(2) - s.pow(2) * t.pow(2)))),
                v(true),
            ),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [mu, s] = &args(d);
        Some(
            pi().pow(2) * sinh(s * t) * exp(mu * t) / (s * t * (pi().pow(2) + s.pow(2) * t.pow(2))),
        )
    }
}

/// `RayleighDistribution`.
struct Rayleigh;

impl SingleDistribution for Rayleigh {
    fn argnames(&self) -> &'static [&'static str] {
        &["sigma"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [sigma] = parameters(args);
        value_check(
            &[truth(gt(sigma, 0))],
            "Scale parameter sigma must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [sigma] = &args(d);
        x / sigma.pow(2) * exp(-x.pow(2) / (2 * sigma.pow(2)))
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [sigma] = &args(d);
        Some(1 - exp(-(x.pow(2) / (2 * sigma.pow(2)))))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [sigma] = &args(d);
        Some(
            1 - sigma
                * t
                * exp(-sigma.pow(2) * t.pow(2) / 2)
                * sqrt(pi() / 2)
                * (erfi(sigma * t / sqrt(2)) - i()),
        )
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [sigma] = &args(d);
        Some(
            1 + sigma
                * t
                * exp(sigma.pow(2) * t.pow(2) / 2)
                * sqrt(pi() / 2)
                * (erf(sigma * t / sqrt(2)) + 1),
        )
    }
}

/// `ReciprocalDistribution`.
struct Reciprocal;

impl SingleDistribution for Reciprocal {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b"]
    }
    fn set(&self, d: &Expr) -> V {
        let [a, b] = &args(d);
        interval(a, b)
    }
    fn check(&self, args: &[V]) {
        let [a, b] = parameters(args);
        value_check(&[truth(gt(a, 0))], "Parameter > 0. a = %s");
        value_check(
            &[truth(lt(a, b))],
            "Parameter b must be in range (%s, +oo]. b = %s",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b] = &args(d);
        1 / (x * (log(b) - log(a)))
    }
}

/// `ShiftedGompertzDistribution`.
struct ShiftedGompertz;

impl SingleDistribution for ShiftedGompertz {
    fn argnames(&self) -> &'static [&'static str] {
        &["b", "eta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [b, eta] = parameters(args);
        value_check(&[truth(gt(b, 0))], "b must be positive");
        value_check(&[truth(gt(eta, 0))], "eta must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [b, eta] = &args(d);
        b * exp(-b * x) * exp(-eta * exp(-b * x)) * (1 + eta * (1 - exp(-b * x)))
    }
}

/// `StudentTDistribution`.
struct StudentT;

impl SingleDistribution for StudentT {
    fn argnames(&self) -> &'static [&'static str] {
        &["nu"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(-oo(), oo())
    }
    fn check(&self, args: &[V]) {
        let [nu] = parameters(args);
        value_check(
            &[truth(gt(nu, 0))],
            "Degrees of freedom nu must be positive.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [nu] = &args(d);
        1 / (sqrt(nu) * beta_fn(half(), nu / 2)) * (1 + x.pow(2) / nu).pow(-(nu + 1) / 2)
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [nu] = &args(d);
        Some(
            half()
                + x * gamma((nu + 1) / 2)
                    * hyper(
                        vec![v(half()), v((nu + 1) / 2)],
                        vec![v(rational(3, 2))],
                        -x.pow(2) / nu,
                    )
                    / (sqrt(pi() * nu) * gamma(nu / 2)),
        )
    }
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        raise(
            ErrorKind::NotImplementedError,
            "The moment generating function for the Student-T distribution is undefined.",
        )
    }
}

/// `TrapezoidalDistribution`.
struct Trapezoidal;

impl SingleDistribution for Trapezoidal {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b", "c", "d"]
    }
    fn set(&self, d: &Expr) -> V {
        let [a, _, _, d] = &args(d);
        interval(a, d)
    }
    fn check(&self, args: &[V]) {
        let [a, b, c, d] = parameters(args);
        value_check(&[truth(lt(a, d))], "Lower bound parameter a < %s. a = %s");
        value_check(
            &[truth(le(a, b)), truth(lt(b, c))],
            "Level start parameter b must be in range [%s, %s). b = %s",
        );
        value_check(
            &[truth(lt(b, c)), truth(le(c, d))],
            "Level end parameter c must be in range (%s, %s]. c = %s",
        );
        value_check(&[truth(ge(d, c))], "Upper bound parameter d > %s. d = %s");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b, c, d] = &args(d);
        piecewise(vec![
            (
                v(2 * (x - a) / ((b - a) * (d + c - a - b))),
                v(and(le(a, x), lt(x, b))),
            ),
            (v(2 / (d + c - a - b)), v(and(le(b, x), lt(x, c)))),
            (
                v(2 * (d - x) / ((d - c) * (d + c - a - b))),
                v(and(le(c, x), le(x, d))),
            ),
            (v(zero()), v(true)),
        ])
    }
}

/// `TriangularDistribution`.
struct Triangular;

impl SingleDistribution for Triangular {
    fn argnames(&self) -> &'static [&'static str] {
        &["a", "b", "c"]
    }
    fn set(&self, d: &Expr) -> V {
        let [a, b, _] = &args(d);
        interval(a, b)
    }
    fn check(&self, args: &[V]) {
        let [a, b, c] = parameters(args);
        value_check(&[truth(gt(b, a))], "Parameter b > %s. b = %s");
        value_check(
            &[truth(le(a, c)), truth(le(c, b))],
            "Parameter c must be in range [%s, %s]. c = %s",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [a, b, c] = &args(d);
        piecewise(vec![
            (
                v(2 * (x - a) / ((b - a) * (c - a))),
                v(and(le(a, x), lt(x, c))),
            ),
            (v(2 / (b - a)), v(equality(x, c))),
            (
                v(2 * (b - x) / ((b - a) * (b - c))),
                v(and(lt(c, x), le(x, b))),
            ),
            (v(zero()), v(true)),
        ])
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a, b, c] = &args(d);
        Some(
            -2 * ((b - c) * exp(i() * a * t) - (b - a) * exp(i() * c * t)
                + (c - a) * exp(i() * b * t))
                / ((b - a) * (c - a) * (b - c) * t.pow(2)),
        )
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [a, b, c] = &args(d);
        Some(
            2 * ((b - c) * exp(a * t) - (b - a) * exp(c * t) + (c - a) * exp(b * t))
                / ((b - a) * (c - a) * (b - c) * t.pow(2)),
        )
    }
}

/// `UniformDistribution`.
struct Uniform;

impl SingleDistribution for Uniform {
    fn argnames(&self) -> &'static [&'static str] {
        &["left", "right"]
    }
    fn set(&self, d: &Expr) -> V {
        let [left, right] = &args(d);
        interval(left, right)
    }
    fn check(&self, args: &[V]) {
        let [left, right] = parameters(args);
        value_check(
            &[truth(lt(left, right))],
            "Lower limit should be less than Upper limit.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [left, right] = &args(d);
        piecewise(vec![
            (v(one() / (right - left)), v(and(le(left, x), le(x, right)))),
            (v(zero()), v(true)),
        ])
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [left, right] = &args(d);
        Some(piecewise(vec![
            (v(zero()), v(lt(x, left))),
            (v((x - left) / (right - left)), v(le(x, right))),
            (v(one()), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [left, right] = &args(d);
        Some(piecewise(vec![
            (
                v((exp(i() * t * right) - exp(i() * t * left)) / (i() * t * (right - left))),
                v(unequality(t, 0)),
            ),
            (v(one()), v(true)),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [left, right] = &args(d);
        Some(piecewise(vec![
            (
                v((exp(t * right) - exp(t * left)) / (t * (right - left))),
                v(unequality(t, 0)),
            ),
            (v(one()), v(true)),
        ]))
    }

    fn expectation(&self, d: &Expr, expr: &Expr, var: &Expr, _evaluate: bool) -> Option<V> {
        let [left, right] = &args(d);
        let result = super::crv::base_expectation(d, expr, var, true, &Kwargs::default());
        let ends = vec![left.expr(), right.expr()];
        let rule = SubsArgs::Unordered(vec![
            (minmax::max(ends.clone()), right.expr()),
            (minmax::min(ends), left.expr()),
        ]);
        Some(basic::subs(&result, rule, false).into())
    }
}

/// `UniformSumDistribution`.
struct UniformSum;

impl SingleDistribution for UniformSum {
    fn argnames(&self) -> &'static [&'static str] {
        &["n"]
    }
    fn set(&self, d: &Expr) -> V {
        let [n] = &args(d);
        interval(0, n)
    }
    fn check(&self, args: &[V]) {
        let [n] = parameters(args);
        value_check(
            &[truth(gt(n, 0)), is(n, Fact::Integer)],
            "Parameter n must be positive integer.",
        );
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [n] = &args(d);
        let k = &dummy("k");
        1 / factorial(n - 1)
            * sum(
                pow(-1, k) * binomial(n, k) * (x - k).pow(n - 1),
                (k, 0, floor(x)),
            )
    }
    fn closed_cdf(&self, d: &Expr, x: &V) -> Option<V> {
        let [n] = &args(d);
        let k = &dummy("k");
        Some(piecewise(vec![
            (v(zero()), v(lt(x, 0))),
            (
                v(1 / factorial(n)
                    * sum(
                        pow(-1, k) * binomial(n, k) * (x - k).pow(n),
                        (k, 0, floor(x)),
                    )),
                v(le(x, n)),
            ),
            (v(one()), v(true)),
        ]))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [n] = &args(d);
        Some(((exp(i() * t) - 1) / (i() * t)).pow(n))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [n] = &args(d);
        Some(((exp(t) - 1) / t).pow(n))
    }
}

/// `VonMisesDistribution`.
struct VonMises;

impl SingleDistribution for VonMises {
    fn argnames(&self) -> &'static [&'static str] {
        &["mu", "k"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, 2 * pi())
    }
    fn check(&self, args: &[V]) {
        let [_, k] = parameters(args);
        value_check(&[truth(gt(k, 0))], "k must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [mu, k] = &args(d);
        exp(k * cos(x - mu)) / (2 * pi() * besseli(0, k))
    }
}

/// `WeibullDistribution`.
struct Weibull;

impl SingleDistribution for Weibull {
    fn argnames(&self) -> &'static [&'static str] {
        &["alpha", "beta"]
    }
    fn set(&self, _d: &Expr) -> V {
        interval(0, oo())
    }
    fn check(&self, args: &[V]) {
        let [alpha, beta] = parameters(args);
        value_check(&[truth(gt(alpha, 0))], "Alpha must be positive");
        value_check(&[truth(gt(beta, 0))], "Beta must be positive");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [alpha, beta] = &args(d);
        beta * (x / alpha).pow(beta - 1) * exp(-(x / alpha).pow(beta)) / alpha
    }
}

/// `WignerSemicircleDistribution`.
struct WignerSemicircle;

impl SingleDistribution for WignerSemicircle {
    fn argnames(&self) -> &'static [&'static str] {
        &["R"]
    }
    fn set(&self, d: &Expr) -> V {
        let [r] = &args(d);
        interval(-r, r)
    }
    fn check(&self, args: &[V]) {
        let [r] = parameters(args);
        value_check(&[truth(gt(r, 0))], "Radius r must be positive.");
    }
    fn pdf(&self, d: &Expr, x: &V) -> V {
        let [r] = &args(d);
        2 / (pi() * r.pow(2)) * sqrt(r.pow(2) - x.pow(2))
    }
    fn closed_characteristic_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [r] = &args(d);
        Some(piecewise(vec![
            (v(2 * besselj(1, r * t) / (r * t)), v(unequality(t, 0))),
            (v(one()), v(true)),
        ]))
    }
    fn closed_moment_generating_function(&self, d: &Expr, t: &V) -> Option<V> {
        let [r] = &args(d);
        Some(piecewise(vec![
            (v(2 * besseli(1, r * t) / (r * t)), v(unequality(t, 0))),
            (v(one()), v(true)),
        ]))
    }
}

/// The formulas of each class.
pub(crate) static HEADS: &[(C, &dyn SingleDistribution)] = &[
    (C::ContinuousDistributionHandmade, &Handmade),
    (C::ArcsinDistribution, &Arcsin),
    (C::BeniniDistribution, &Benini),
    (C::BetaDistribution, &Beta),
    (C::BetaNoncentralDistribution, &BetaNoncentral),
    (C::BetaPrimeDistribution, &BetaPrime),
    (C::BoundedParetoDistribution, &BoundedPareto),
    (C::CauchyDistribution, &Cauchy),
    (C::ChiDistribution, &Chi),
    (C::ChiNoncentralDistribution, &ChiNoncentral),
    (C::ChiSquaredDistribution, &ChiSquared),
    (C::DagumDistribution, &Dagum),
    (C::DavisDistribution, &Davis),
    (C::ExGaussianDistribution, &ExGaussian),
    (C::ExponentialDistribution, &Exponential),
    (C::ExponentialPowerDistribution, &ExponentialPower),
    (C::FDistributionDistribution, &FDistribution),
    (C::FisherZDistribution, &FisherZ),
    (C::FrechetDistribution, &Frechet),
    (C::GammaDistribution, &Gamma),
    (C::GammaInverseDistribution, &GammaInverse),
    (C::GumbelDistribution, &Gumbel),
    (C::GompertzDistribution, &Gompertz),
    (C::KumaraswamyDistribution, &Kumaraswamy),
    (C::LaplaceDistribution, &Laplace),
    (C::LevyDistribution, &Levy),
    (C::LogCauchyDistribution, &LogCauchy),
    (C::LogisticDistribution, &Logistic),
    (C::LogLogisticDistribution, &LogLogistic),
    (C::LogitNormalDistribution, &LogitNormal),
    (C::LogNormalDistribution, &LogNormal),
    (C::LomaxDistribution, &Lomax),
    (C::MaxwellDistribution, &Maxwell),
    (C::MoyalDistribution, &Moyal),
    (C::NakagamiDistribution, &Nakagami),
    (C::NormalDistribution, &Normal),
    (C::GaussianInverseDistribution, &GaussianInverse),
    (C::ParetoDistribution, &Pareto),
    (C::PowerFunctionDistribution, &PowerFunction),
    (C::QuadraticUDistribution, &QuadraticU),
    (C::RaisedCosineDistribution, &RaisedCosine),
    (C::RayleighDistribution, &Rayleigh),
    (C::ReciprocalDistribution, &Reciprocal),
    (C::ShiftedGompertzDistribution, &ShiftedGompertz),
    (C::StudentTDistribution, &StudentT),
    (C::TrapezoidalDistribution, &Trapezoidal),
    (C::TriangularDistribution, &Triangular),
    (C::UniformDistribution, &Uniform),
    (C::UniformSumDistribution, &UniformSum),
    (C::VonMisesDistribution, &VonMises),
    (C::WeibullDistribution, &Weibull),
    (C::WignerSemicircleDistribution, &WignerSemicircle),
];
