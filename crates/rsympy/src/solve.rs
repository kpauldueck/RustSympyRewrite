//! Equations.

use rsympy_core::Expr;

use crate::calc::exprs;
use crate::error::Result;
use crate::value::{Value, call_expr, call_with, values};

macro_rules! relations {
    ($($(#[$doc:meta])* $name:ident $class:literal;)*) => {$(
        $(#[$doc])*
        pub fn $name(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
            call_expr($class, vec![a.into().into(), b.into().into()], vec![])
        }
    )*};
}
relations! {
    /// The equation `a = b`; `true` or `false` if that is clear.
    ///
    /// ```
    /// use rsympy::{eq, solve, symbol};
    ///
    /// let x = symbol("x");
    /// assert_eq!(solve(eq(&x * 2, 6)?, &x)?, [3.into()]);
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    eq "Eq";
    /// `a ≠ b`
    ne "Ne";
    /// `a < b`
    lt "Lt";
    /// `a ≤ b`
    le "Le";
    /// `a > b`
    gt "Gt";
    /// `a ≥ b`
    ge "Ge";
}

/// `solve(equation, x)`: the solutions for `x` of an equation, or of
/// `expression = 0`. Raises `NotImplementedError` if SymPy has no way.
///
/// ```
/// use rsympy::{parse, solve, symbol};
///
/// let found = solve(parse("x**2 - x - 6")?, symbol("x"))?;
/// assert_eq!(found, [(-2).into(), 3.into()]);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn solve(equation: impl Into<Expr>, x: impl Into<Expr>) -> Result<Vec<Expr>> {
    let args = [equation.into().into(), x.into().into()];
    exprs(call_with("solve", args, [])?)
}

/// `solve(equation, x, simplify=False)`: the solutions as they are found.
///
/// For equations with a letter both in an exponent (or a logarithm) and
/// outside, [`solve`] can fail although the solution is short: its last step,
/// `simplify`, writes `n*log(5)` as `log(5**n)`, a number that can have millions
/// of digits. So this is the second attempt, when `solve` reached the time or
/// memory limit or [`text`](crate::text) of its answer is an error. It is not
/// the first one, as the same solution can look less tidy.
///
/// ```
/// use rsympy::{eq, parse, solve_unsimplified, symbol, text};
///
/// let equation = eq(parse("log(x, 5)")?, parse("10 - 3*x")?)?;
/// let found = solve_unsimplified(equation, symbol("x"))?;
/// assert_eq!(text(&found[0])?, "LambertW(29296875*log(5))/(3*log(5))");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn solve_unsimplified(equation: impl Into<Expr>, x: impl Into<Expr>) -> Result<Vec<Expr>> {
    let args = [equation.into().into(), x.into().into()];
    exprs(call_with("solve", args, [("simplify", false.into())])?)
}

/// One solution of a system: a value for each of its variables that is not
/// free.
#[derive(Clone, Debug, PartialEq)]
pub struct Solution(Vec<(Expr, Expr)>);

impl Solution {
    /// The value of `x`.
    pub fn get(&self, x: &Expr) -> Option<&Expr> {
        self.0
            .iter()
            .find(|(name, _)| name == x)
            .map(|(_, value)| value)
    }

    /// The variables and their values, as for [`subs_all`](crate::subs_all).
    pub fn pairs(&self) -> &[(Expr, Expr)] {
        &self.0
    }
}

/// `solve(equations, variables, dict=True)`: all solutions of a system.
///
/// ```
/// use rsympy::{parse, solve_system, symbols};
///
/// let [x, y] = symbols(["x", "y"]);
/// let found = solve_system([parse("x + y - 3")?, parse("x - y - 1")?], [&x, &y])?;
/// assert_eq!(found[0].get(&x), Some(&2.into()));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn solve_system(
    equations: impl IntoIterator<Item = impl Into<Expr>>,
    variables: impl IntoIterator<Item = impl Into<Expr>>,
) -> Result<Vec<Solution>> {
    let args = [
        Value::List(values(equations)),
        Value::List(values(variables)),
    ];
    let found = call_with("solve", args, [("dict", true.into())])?;
    let solution = |v: Value| match v {
        Value::Dict(pairs) => {
            let pair = |(k, v): (Value, Value)| Ok((k.into_expr()?, v.into_expr()?));
            Ok(Solution(
                pairs.into_iter().map(pair).collect::<Result<_>>()?,
            ))
        }
        other => Err(other.unexpected()),
    };
    found.into_items()?.into_iter().map(solution).collect()
}

/// `solveset(equation, x, domain)`: all solutions as a set, for inequalities
/// too.
///
/// ```
/// use rsympy::{parse, solveset, symbol, sets::reals};
///
/// let found = solveset(parse("x**2 < 4")?, symbol("x"), reals())?;
/// assert_eq!(found.to_string(), "Interval.open(-2, 2)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn solveset(
    equation: impl Into<Expr>,
    x: impl Into<Expr>,
    domain: impl Into<Expr>,
) -> Result<Expr> {
    let args = vec![
        equation.into().into(),
        x.into().into(),
        domain.into().into(),
    ];
    call_expr("solveset", args, vec![])
}

/// `nsolve(equation, x, near)`: one solution in numbers.
///
/// ```
/// use rsympy::{nsolve, parse, symbol, to_f64};
///
/// let root = nsolve(parse("cos(x) - x")?, symbol("x"), 1)?;
/// assert!((to_f64(root)? - 0.739085133215161).abs() < 1e-14);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn nsolve(
    equation: impl Into<Expr>,
    x: impl Into<Expr>,
    near: impl Into<Expr>,
) -> Result<Expr> {
    let args = vec![equation.into().into(), x.into().into(), near.into().into()];
    call_expr("nsolve", args, vec![])
}

/// `nsolve(equations, variables, near)`: one solution of a system in numbers,
/// in the order of the variables.
///
/// ```
/// use rsympy::{nsolve_system, parse, symbols, to_f64};
///
/// let [x, y] = symbols(["x", "y"]);
/// let system = [parse("x**2 + y**2 - 4")?, &x - &y];
/// let found = nsolve_system(system, [x, y], [1, 1])?;
/// assert!((to_f64(&found[0])? - 2f64.sqrt()).abs() < 1e-14);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn nsolve_system(
    equations: impl IntoIterator<Item = impl Into<Expr>>,
    variables: impl IntoIterator<Item = impl Into<Expr>>,
    near: impl IntoIterator<Item = impl Into<Expr>>,
) -> Result<Vec<Expr>> {
    let args = [values(equations), values(variables), values(near)].map(Value::Tuple);
    let found = call_with("nsolve", args, [])?.into_matrix()?;
    Ok((0..found.rows()).filter_map(|n| found.get(n, 0)).collect())
}

/// `rsolve(equation, y(n), init)`: a formula for a sequence, from an equation
/// between its terms and some of them as `(y(0), value)`.
///
/// ```
/// use rsympy::{apply, parse, rsolve, symbol};
///
/// let y = |n| apply("y", [n]);
/// let n = symbol("n");
/// let step = y(&n + 1)? - 2 * y(n.clone())?;
/// let found = rsolve(step, y(n)?, &[(y(0.into())?, 3.into())])?;
/// assert_eq!(found.to_string(), "3*2**n");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn rsolve(
    equation: impl Into<Expr>,
    y: impl Into<Expr>,
    init: &[(Expr, Expr)],
) -> Result<Expr> {
    let mut args = vec![equation.into().into(), y.into().into()];
    if !init.is_empty() {
        let pair = |(k, v): &(Expr, Expr)| (Value::from(k), Value::from(v));
        args.push(Value::Dict(init.iter().map(pair).collect()));
    }
    call_expr("rsolve", args, vec![])
}

/// The real roots of a polynomial, each as often as it counts.
pub fn real_roots(polynomial: impl Into<Expr>) -> Result<Vec<Expr>> {
    exprs(call_with("real_roots", [polynomial.into().into()], [])?)
}

/// All roots of a polynomial, in numbers with so many digits.
pub fn nroots(polynomial: impl Into<Expr>, digits: u32) -> Result<Vec<Expr>> {
    let options = [("n", i64::from(digits).into())];
    exprs(call_with("nroots", [polynomial.into().into()], options)?)
}

/// `dsolve(equation, f(x))`: a differential equation. There can be several
/// solutions.
///
/// ```
/// use rsympy::{dsolve, parse};
///
/// let f = parse("Function('f')(x)")?;
/// let found = dsolve(parse("Derivative(Function('f')(x), x) - Function('f')(x)")?, f)?;
/// assert_eq!(found[0].to_string(), "Eq(f(x), C1*exp(x))");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn dsolve(equation: impl Into<Expr>, f: impl Into<Expr>) -> Result<Vec<Expr>> {
    match call_with("dsolve", [equation.into().into(), f.into().into()], [])? {
        Value::Expr(e) => Ok(vec![e]),
        several => exprs(several),
    }
}
