//! Probability (`sympy.stats`). A random variable is an expression, so sums
//! and conditions of several work as one writes them.
//!
//! ```
//! use rsympy::stats::{die, expectation, probability, probability_given};
//! use rsympy::{eq, gt};
//!
//! let (a, b) = (die("A", 6)?, die("B", 6)?);
//! assert_eq!(probability(eq(&a + &b, 7)?)?.to_string(), "1/6");
//! assert_eq!(probability_given(gt(&a, 3)?, gt(&a, 2)?)?.to_string(), "3/4");
//! assert_eq!(expectation(&a + &b)?, 7.into());
//! # Ok::<(), rsympy::Error>(())
//! ```
//!
//! Other distributions: `call("stats.Beta", ["X".into(), 2.into(), 3.into()])`.

use rsympy_core::Expr;

use crate::calc::pairs;
use crate::error::Result;
use crate::value::{Value, attribute, call, call_expr};

macro_rules! variables {
    ($($(#[$doc:meta])* $name:ident $class:literal ($($arg:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name(name: &str, $($arg: impl Into<Expr>),*) -> Result<Expr> {
            call_expr($class, vec![name.into(), $($arg.into().into()),*], vec![])
        }
    )*};
}
variables! {
    /// A fair die.
    die "stats.Die" (sides);
    /// How often it succeeds in `n` attempts, each with probability `p`.
    binomial "stats.Binomial" (n, p);
    /// How many of `drawn` are good, of `total` things with `good` good ones,
    /// if none is put back.
    hypergeometric "stats.Hypergeometric" (total, good, drawn);
    /// At which attempt it succeeds first.
    geometric "stats.Geometric" (p);
    /// How often something happens that happens `mean` times on average.
    poisson "stats.Poisson" (mean);
    /// The bell curve.
    normal "stats.Normal" (mean, deviation);
    /// Any number between the two, each as probable.
    uniform "stats.Uniform" (from, to);
    /// How long one waits for what happens `rate` times per unit of time.
    exponential "stats.Exponential" (rate);
}

/// A variable with these values and their probabilities.
///
/// ```
/// # use rsympy::stats::{distribution, expectation, finite, standard_deviation};
/// use rsympy::rational;
///
/// let x = finite("X", &[(1.into(), rational(1, 4)), (2.into(), rational(3, 4))])?;
/// assert_eq!(expectation(&x)?.to_string(), "7/4");
/// assert_eq!(standard_deviation(&x)?.to_string(), "sqrt(3)/4");
/// assert_eq!(distribution(x)?.len(), 2);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn finite(name: &str, probabilities: &[(Expr, Expr)]) -> Result<Expr> {
    let entry = |(x, p): &(Expr, Expr)| (x.into(), p.into());
    let table = Value::Dict(probabilities.iter().map(entry).collect());
    call_expr("stats.FiniteRV", vec![name.into(), table], vec![])
}

/// The values of a variable that has finitely many, with their probabilities.
///
/// ```
/// # use rsympy::stats::{die, distribution};
/// let sum = distribution(die("A", 6)? + die("B", 6)?)?;
/// let seven = sum.iter().find(|(value, _)| *value == 7.into());
/// assert_eq!(seven.map(|(_, p)| p.to_string()), Some("1/6".into()));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn distribution(x: impl Into<Expr>) -> Result<Vec<(Expr, Expr)>> {
    let density = call("stats.density", [x.into().into()])?;
    match density {
        Value::Dict(_) => pairs(density),
        other => pairs(attribute(other, "dict")?),
    }
}

macro_rules! measures {
    ($($(#[$doc:meta])* $name:ident $function:literal ($($arg:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name($($arg: impl Into<Expr>),*) -> Result<Expr> {
            call_expr($function, vec![$($arg.into().into()),*], vec![])
        }
    )*};
}
measures! {
    /// How probable a condition is: `gt(&x, 3)?`.
    probability "stats.P" (condition);
    /// The same if `given` is known to be true.
    probability_given "stats.P" (condition, given);
    /// The mean.
    expectation "stats.E" (x);
    /// The mean if `given` is known to be true.
    expectation_given "stats.E" (x, given);
    /// The mean of the square of the distance to the mean.
    variance "stats.variance" (x);
    /// The square root of the variance.
    standard_deviation "stats.std" (x);
    /// How far two variables go up and down together.
    covariance "stats.covariance" (x, y);
}
