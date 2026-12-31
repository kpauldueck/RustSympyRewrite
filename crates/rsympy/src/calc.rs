//! What one does with expressions. Each function is SymPy's function of the
//! same name, called as `name(e, ...)`; its other options are reached with
//! [`call_with`](crate::call_with).

use rsympy_core::error::{ErrorKind, catch_any};
use rsympy_core::functions::{call_undefined, undefined_function};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::symbol::{symbol as raw_symbol, symbol_with as raw_symbol_with};
use rsympy_core::{Expr, Fact};

use crate::error::{Error, Result};
use crate::value::{Value, call_expr, call_method, call_objects, call_with};
use crate::worker::run;

/// `Symbol(name)`: equal to the `name` that [`parse`](crate::parse) reads.
pub fn symbol(name: &str) -> Expr {
    raw_symbol(name)
}

/// Several symbols at once.
///
/// ```
/// use rsympy::symbols;
///
/// let [x, y] = symbols(["x", "y"]);
/// assert_eq!(((&x + 1) * &y).to_string(), "y*(x + 1)");
/// ```
pub fn symbols<const N: usize>(names: [&str; N]) -> [Expr; N] {
    names.map(raw_symbol)
}

/// `Symbol(name, positive=True, ...)`. It is another symbol than one with the
/// same name and other assumptions; [`Parser::name`](crate::Parser::name)
/// makes texts mean it.
///
/// ```
/// use rsympy::{Fact, functions::sqrt, symbol, symbol_with};
///
/// let x = symbol_with("x", &[(Fact::Positive, true)])?;
/// assert_eq!(sqrt(x.powi(2))?, x);
/// assert_eq!(sqrt(symbol("x").powi(2))?.to_string(), "sqrt(x**2)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn symbol_with(name: &str, assumptions: &[(Fact, bool)]) -> Result<Expr> {
    let (name, assumptions) = (name.to_string(), assumptions.to_vec());
    run(move || Ok(raw_symbol_with(&name, &assumptions)))
}

/// `p/q`; `zoo` if `q` is 0.
pub fn rational(p: i64, q: i64) -> Expr {
    Expr::integer(p) / Expr::integer(q)
}

/// `Function(name)(*args)`: a function without a meaning of its own, `f(x)` in
/// a differential equation, or a mark for [`Latex::print`](crate::Latex::print).
///
/// ```
/// use rsympy::{apply, diff, symbol};
///
/// let x = symbol("x");
/// assert_eq!(diff(apply("f", [&x])?, &x)?.to_string(), "Derivative(f(x), x)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn apply<E: Into<Expr>>(name: &str, args: impl IntoIterator<Item = E>) -> Result<Expr> {
    let name = name.to_string();
    let args: Vec<Expr> = args.into_iter().map(Into::into).collect();
    run(move || Ok(call_undefined(&undefined_function(&name, &[]), args)))
}

/// Changes parts of an expression: `change` sees every part, the smallest
/// first, and gives another one for it or `None`. What it is a part of is made
/// again, as if it was written that way.
///
/// ```
/// use rsympy::{parse, rewrite, symbol};
///
/// let got = rewrite(parse("sin(x) + x**2")?, |part| {
///     let is_sin = part.class_name() == "sin";
///     Ok(is_sin.then(|| symbol("s")))
/// })?;
/// assert_eq!(got.to_string(), "s + x**2");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn rewrite(
    e: impl Into<Expr>,
    change: impl Fn(&Expr) -> Result<Option<Expr>> + Send + 'static,
) -> Result<Expr> {
    fn parts(e: &Expr, change: &dyn Fn(&Expr) -> Result<Option<Expr>>) -> Result<Expr> {
        let mut again = e.clone();
        if !e.args().is_empty() {
            let args: Vec<Expr> = e
                .args()
                .iter()
                .map(|a| parts(a, change))
                .collect::<Result<_>>()?;
            if args != e.args() {
                again = e.func(args);
            }
        }
        Ok(change(&again)?.unwrap_or(again))
    }
    let e = e.into();
    run(move || parts(&e, &change))
}

macro_rules! path {
    ($name:ident) => {
        stringify!($name)
    };
    ($name:ident $path:literal) => {
        $path
    };
}

macro_rules! of_one {
    ($($(#[$doc:meta])* $name:ident $($path:literal)?;)*) => {$(
        $(#[$doc])*
        pub fn $name(e: impl Into<Expr>) -> Result<Expr> {
            call_expr(path!($name $($path)?), vec![Value::Expr(e.into())], vec![])
        }
    )*};
}
of_one! {
    /// The simplest form that SymPy finds.
    ///
    /// ```
    /// # use rsympy::{parse, simplify};
    /// assert_eq!(simplify(parse("sin(x)**2 + cos(x)**2")?)?.to_string(), "1");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    simplify;
    /// Multiplies everything out.
    ///
    /// ```
    /// # use rsympy::{expand, parse};
    /// assert_eq!(expand(parse("(x + 1)**2")?)?.to_string(), "x**2 + 2*x + 1");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    expand;
    /// Factors over the rational numbers.
    ///
    /// ```
    /// # use rsympy::{factor, parse};
    /// assert_eq!(factor(parse("x**2 - 5*x + 6")?)?.to_string(), "(x - 3)*(x - 2)");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    factor;
    /// One fraction in lowest terms.
    ///
    /// ```
    /// # use rsympy::{cancel, parse};
    /// assert_eq!(cancel(parse("(x**2 - 1)/(x - 1)")?)?.to_string(), "x + 1");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    cancel;
    /// One fraction, without multiplying out.
    together;
    /// Partial fractions, of an expression with one variable.
    ///
    /// ```
    /// # use rsympy::{apart, parse};
    /// assert_eq!(apart(parse("1/(x*(x + 1))")?)?.to_string(), "-1/(x + 1) + 1/x");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    apart;
    /// Simplifies trigonometric functions only: `sin(x)**2 + cos(x)**2` is 1.
    trigsimp;
    /// Joins powers: `x**a*x**b` is `x**(a + b)`.
    powsimp;
    /// Takes roots out of the denominator.
    radsimp;
    /// Closed forms for floats, such as `1/3` for `0.333333333333333`.
    nsimplify;
    /// Fu's rules for shorter trigonometric forms.
    fu "simplify.fu.fu";
    /// Functions of sums and multiples of angles: `sin(2*x)` is `2*sin(x)*cos(x)`.
    expand_trig;
    /// Logarithms of products and powers, where that holds for all values of the
    /// variables: `log(2*x)` is `log(x) + log(2)`.
    expand_log;
    /// The other way: sums of logarithms as one, where that holds for all values
    /// of the variables.
    logcombine;
    /// The numerator, as the expression is written.
    numer;
    /// The denominator, as the expression is written.
    denom;
}

/// Every float in it as the fraction that its digits say: `0.1` is `1/10`.
///
/// ```
/// use rsympy::{exact, parse};
///
/// assert_eq!(exact(parse("0.25*x")?)?.to_string(), "x/4");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn exact(e: impl Into<Expr>) -> Result<Expr> {
    call_expr(
        "nsimplify",
        vec![e.into().into()],
        vec![("rational", true.into())],
    )
}

/// `count_ops(e)`: how many operations it is written with.
pub fn count_ops(e: impl Into<Expr>) -> Result<usize> {
    let count = call_expr("count_ops", vec![e.into().into()], vec![])?;
    let small = count.as_int().and_then(|n| n.as_usize());
    small.ok_or_else(|| Value::from(count).unexpected())
}

/// `Poly(e, x).all_coeffs()`: the coefficients of a polynomial, that of the
/// highest power first. Raises `PolynomialError` if it is none.
///
/// ```
/// use rsympy::{coefficients, parse, symbol};
///
/// let found = coefficients(parse("(x + 1)*(x - 3)")?, symbol("x"))?;
/// assert_eq!(found, [1.into(), (-2).into(), (-3).into()]);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn coefficients(e: impl Into<Expr>, x: impl Into<Expr>) -> Result<Vec<Expr>> {
    let (e, x) = (e.into(), x.into());
    run(move || {
        let poly = call_objects("Poly", vec![Obj::Expr(e), Obj::Expr(x)], vec![]);
        let all = dispatch::method(&poly, "all_coeffs", vec![], vec![]);
        exprs(Value::from_obj(&all))
    })
}

/// Collects the powers of `x`.
pub fn collect(e: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr("collect", vec![e.into().into(), x.into().into()], vec![])
}

/// The greatest common divisor of two polynomials or numbers.
pub fn gcd(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
    call_expr("gcd", vec![a.into().into(), b.into().into()], vec![])
}

/// The least common multiple of two polynomials or numbers.
pub fn lcm(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
    call_expr("lcm", vec![a.into().into(), b.into().into()], vec![])
}

/// `e.subs(old, new)`.
///
/// ```
/// use rsympy::{parse, subs, symbol};
///
/// assert_eq!(subs(parse("x**2 + y")?, symbol("x"), 3)?.to_string(), "y + 9");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn subs(e: impl Into<Expr>, old: impl Into<Expr>, new: impl Into<Expr>) -> Result<Expr> {
    let args = [Value::Expr(old.into()), Value::Expr(new.into())];
    call_method(e.into(), "subs", args)?.into_expr()
}

/// `e.subs([(old, new), ...])`: one after the other, in SymPy's order.
pub fn subs_all(e: impl Into<Expr>, pairs: &[(Expr, Expr)]) -> Result<Expr> {
    let pair = |(old, new): &(Expr, Expr)| Value::Tuple(vec![old.into(), new.into()]);
    let pairs = Value::List(pairs.iter().map(pair).collect());
    call_method(e.into(), "subs", [pairs])?.into_expr()
}

/// Whether `simplify(a - b)` is 0, the usual test for the same answer in
/// another form. `true` is certain. `false` can also mean that SymPy does not
/// see it: then [`equals`] may.
///
/// ```
/// use rsympy::{equivalent, parse};
///
/// assert!(equivalent(parse("(x + 1)**2")?, parse("x**2 + 2*x + 1")?)?);
/// assert!(!equivalent(parse("x/2")?, parse("2*x")?)?);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn equivalent(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<bool> {
    let (a, b) = (a.into(), b.into());
    run(move || Ok(simplify(a - b)? == Expr::integer(0)))
}

/// `a.equals(b)`, which also compares numbers put in for the variables.
/// `None`: it cannot tell.
pub fn equals(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Option<bool>> {
    match call_method(a.into(), "equals", [b.into().into()])? {
        Value::None => Ok(None),
        other => other.into_bool().map(Some),
    }
}

/// The derivative by `x`.
///
/// ```
/// use rsympy::{diff, parse, symbol};
///
/// assert_eq!(diff(parse("x*sin(x)")?, symbol("x"))?.to_string(), "x*cos(x) + sin(x)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn diff(e: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr("diff", vec![e.into().into(), x.into().into()], vec![])
}

/// The `n`th derivative by `x`.
pub fn diff_n(e: impl Into<Expr>, x: impl Into<Expr>, n: u32) -> Result<Expr> {
    let args = vec![e.into().into(), x.into().into(), i64::from(n).into()];
    call_expr("diff", args, vec![])
}

/// An antiderivative, without a constant; an `Integral` if SymPy finds none.
///
/// ```
/// use rsympy::{integrate, parse, symbol};
///
/// assert_eq!(integrate(parse("x*exp(x)")?, symbol("x"))?.to_string(), "(x - 1)*exp(x)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn integrate(e: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr("integrate", vec![e.into().into(), x.into().into()], vec![])
}

fn range(x: Expr, from: Expr, to: Expr) -> Value {
    Value::Tuple(vec![x.into(), from.into(), to.into()])
}

/// The integral from `from` to `to`.
///
/// ```
/// use rsympy::{functions::infinity, integrate_between, parse, symbol};
///
/// let (e, x) = (parse("exp(-x**2)")?, symbol("x"));
/// assert_eq!(integrate_between(e, x, -infinity(), infinity())?.to_string(), "sqrt(pi)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn integrate_between(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    from: impl Into<Expr>,
    to: impl Into<Expr>,
) -> Result<Expr> {
    let args = vec![e.into().into(), range(x.into(), from.into(), to.into())];
    call_expr("integrate", args, vec![])
}

/// The sum for `n` from `from` to `to`, both included.
///
/// ```
/// use rsympy::{parse, summation, symbol};
///
/// assert_eq!(summation(parse("n**2")?, symbol("n"), 1, 10)?, 385.into());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn summation(
    e: impl Into<Expr>,
    n: impl Into<Expr>,
    from: impl Into<Expr>,
    to: impl Into<Expr>,
) -> Result<Expr> {
    let args = vec![e.into().into(), range(n.into(), from.into(), to.into())];
    call_expr("summation", args, vec![])
}

/// From where a limit comes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// `"+"`, as in SymPy without a side.
    Right,
    /// `"-"`
    Left,
    /// `"+-"`: raises `ValueError` if they differ.
    Both,
}

/// The limit for `x` to `to` from the right, as SymPy has it.
///
/// ```
/// use rsympy::{limit, parse, symbol};
///
/// assert_eq!(limit(parse("sin(x)/x")?, symbol("x"), 0)?.to_string(), "1");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn limit(e: impl Into<Expr>, x: impl Into<Expr>, to: impl Into<Expr>) -> Result<Expr> {
    limit_from(e, x, to, Side::Right)
}

/// The limit for `x` to `to` from one side or from both.
///
/// ```
/// use rsympy::{Side, limit_from, parse, symbol};
///
/// let (e, x) = (parse("Abs(x)/x")?, symbol("x"));
/// assert_eq!(limit_from(&e, &x, 0, Side::Left)?.to_string(), "-1");
/// assert!(limit_from(&e, &x, 0, Side::Both).is_err());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn limit_from(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    to: impl Into<Expr>,
    side: Side,
) -> Result<Expr> {
    let side = match side {
        Side::Right => "+",
        Side::Left => "-",
        Side::Both => "+-",
    };
    let args = vec![
        e.into().into(),
        x.into().into(),
        to.into().into(),
        side.into(),
    ];
    call_expr("limit", args, vec![])
}

/// The power series around `at` up to `x**n`, with its `O(x**n)`.
///
/// ```
/// use rsympy::{parse, series, symbol};
///
/// let got = series(parse("exp(x)")?, symbol("x"), 0, 3)?;
/// assert_eq!(got.to_string(), "1 + x + x**2/2 + O(x**3)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn series(e: impl Into<Expr>, x: impl Into<Expr>, at: impl Into<Expr>, n: u32) -> Result<Expr> {
    let args = vec![
        e.into().into(),
        x.into().into(),
        at.into().into(),
        i64::from(n).into(),
    ];
    call_expr("series", args, vec![])
}

/// `N(e, digits)`: every number in it as a float with so many digits.
///
/// ```
/// use rsympy::{evalf, functions::pi};
///
/// assert_eq!(evalf(pi(), 20)?.to_string(), "3.1415926535897932385");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn evalf(e: impl Into<Expr>, digits: u32) -> Result<Expr> {
    let args = vec![e.into().into(), i64::from(digits).into()];
    call_expr("N", args, vec![])
}

/// `float(e)`; an error if it is no real number.
///
/// ```
/// use rsympy::{parse, to_f64};
///
/// assert_eq!(to_f64(parse("sqrt(2)")?)?, 2f64.sqrt());
/// assert!(to_f64(parse("sqrt(2)*x")?).is_err());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn to_f64(e: impl Into<Expr>) -> Result<f64> {
    match call_with("builtins.float", [e.into().into()], [])? {
        Value::Float(x) => Ok(x),
        other => Err(other.unexpected()),
    }
}

/// `e.doit()`: works out what was only written down: a sum or root as it was
/// typed, an integral, a limit.
///
/// [`parse_latex`](crate::parse_latex) leaves an answer as it was typed, so
/// use this before comparing how expressions are built.
///
/// ```
/// use rsympy::{doit, factor, parse_latex};
///
/// let typed = parse_latex(r"(x + 1)^2 + \sqrt{50}")?;
/// assert_eq!(typed.to_string(), "(x + 1)**2 + sqrt(50)");
/// assert_eq!(doit(&typed)?.to_string(), "(x + 1)**2 + 5*sqrt(2)");
///
/// let square = doit(parse_latex("(x + 1)^2")?)?;
/// assert_eq!(factor(&square)?, square);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn doit(e: impl Into<Expr>) -> Result<Expr> {
    call_method(e.into(), "doit", [])?.into_expr()
}

/// The values of an expression at many places, for a plot: `lambdify`. `None`
/// where it has no real value. It is much faster than [`subs`] and [`to_f64`]
/// for each place.
///
/// ```
/// use rsympy::{parse, sample, symbol};
///
/// let y = sample(parse("sqrt(x) + 1/(x - 1)")?, symbol("x"), &[-1.0, 1.0, 4.0])?;
/// assert_eq!(y, [None, None, Some(2.0 + 1.0 / 3.0)]);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn sample(e: impl Into<Expr>, x: impl Into<Expr>, at: &[f64]) -> Result<Vec<Option<f64>>> {
    let (e, x, at) = (e.into(), x.into(), at.to_vec());
    if let Some(other) = e.free_symbols().iter().find(|s| **s != x) {
        return Err(Error::Raised {
            kind: ErrorKind::NameError,
            message: format!("name '{other}' is not defined"),
        });
    }
    run(move || {
        let f = call_objects("lambdify", vec![Obj::Expr(x), Obj::Expr(e)], vec![]);
        // (`math.sqrt(-1)`, `1/0` and `exp(1000)` are errors in Python)
        let none = [
            ErrorKind::ValueError,
            ErrorKind::ZeroDivisionError,
            ErrorKind::OverflowError,
            ErrorKind::TypeError,
        ];
        let value = |x: &f64| {
            let y = catch_any(&none, || dispatch::call(&f, vec![Obj::Float(*x)], vec![]));
            match y.ok()? {
                Obj::Float(y) => Some(y),
                Obj::Int(n) => n.to_f64(),
                _ => None,
            }
            .filter(|y| y.is_finite())
        };
        Ok(at.iter().map(value).collect())
    })
}

/// `str(e)`, like `e.to_string()`, but on the thread for calculations: with
/// the time limit, and for expressions of any depth.
pub fn text(e: impl Into<Expr>) -> Result<String> {
    let e = e.into();
    run(move || Ok(e.to_string()))
}

/// `latex(e)`.
///
/// ```
/// use rsympy::{latex, parse};
///
/// assert_eq!(latex(parse("sqrt(x)/2")?)?, r"\frac{\sqrt{x}}{2}");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn latex(e: impl Into<Value>) -> Result<String> {
    latex_with(e, [])
}

/// `latex(e, **settings)`. [`Latex`](crate::Latex) also changes how parts are
/// printed.
///
/// ```
/// use rsympy::{latex_with, parse};
///
/// let got = latex_with(parse("2*x")?, [("mul_symbol", "times".into())])?;
/// assert_eq!(got, r"2 \times x");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn latex_with<'a>(
    e: impl Into<Value>,
    settings: impl IntoIterator<Item = (&'a str, Value)>,
) -> Result<String> {
    into_text(call_with("latex", [e.into()], settings)?)
}

/// `pretty(e)`: with Unicode, over several lines.
pub fn pretty(e: impl Into<Value>) -> Result<String> {
    into_text(call_with(
        "pretty",
        [e.into()],
        [("use_unicode", true.into())],
    )?)
}

/// `srepr(e)`: the text that makes the same expression again.
pub fn srepr(e: impl Into<Value>) -> Result<String> {
    into_text(call_with("srepr", [e.into()], [])?)
}

fn into_text(v: Value) -> Result<String> {
    match v {
        Value::Text(s) => Ok(s),
        other => Err(other.unexpected()),
    }
}

/// `Error::OtherKind` for an answer that is a list where one is needed.
pub(crate) fn exprs(v: Value) -> Result<Vec<Expr>> {
    v.into_items()?
        .into_iter()
        .map(Value::into_expr)
        .collect::<Result<_, Error>>()
}

/// The entries of a dict of expressions.
pub(crate) fn pairs(v: Value) -> Result<Vec<(Expr, Expr)>> {
    let entries = match v {
        Value::Dict(entries) => entries,
        // (a `Dict` of SymPy holds each pair as a `Tuple`)
        Value::Expr(e) if e.class_name() == "Dict" => {
            let pair = |p: &Expr| (p.args()[0].clone(), p.args()[1].clone());
            return Ok(e.args().iter().map(pair).collect());
        }
        other => return Err(other.unexpected()),
    };
    let pair = |(k, v): (Value, Value)| Ok((k.into_expr()?, v.into_expr()?));
    entries.into_iter().map(pair).collect()
}
