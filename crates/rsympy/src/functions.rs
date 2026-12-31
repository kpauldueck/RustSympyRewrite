//! SymPy's elementary functions and constants. The rest is reached with
//! [`call`](crate::call) (`call("besselj", ...)`).

use rsympy_core::{Expr, s};

use crate::error::Result;
use crate::value::call_expr;

/// π
pub fn pi() -> Expr {
    s::pi()
}

/// Euler's number
pub fn e() -> Expr {
    s::exp1()
}

/// The imaginary unit
pub fn i() -> Expr {
    s::imaginary_unit()
}

/// ∞
pub fn infinity() -> Expr {
    s::infinity()
}

/// `nan`
pub fn not_a_number() -> Expr {
    s::nan()
}

/// `zoo`, what a division by 0 gives
pub fn complex_infinity() -> Expr {
    s::complex_infinity()
}

macro_rules! functions {
    ($($(#[$doc:meta])* $name:ident $class:literal;)*) => {$(
        $(#[$doc])*
        pub fn $name(x: impl Into<Expr>) -> Result<Expr> {
            call_expr($class, vec![x.into().into()], vec![])
        }
    )*};
}
functions! {
    /// The square root.
    sqrt "sqrt";
    /// The third root.
    cbrt "cbrt";
    /// `e` to the power of `x`.
    exp "exp";
    /// The natural logarithm.
    ln "log";
    /// The absolute value `|x|`.
    abs "Abs";
    /// -1, 0 or 1; `x/|x|` of a complex number.
    sign "sign";
    /// The next integer below or at `x`.
    floor "floor";
    /// The next integer above or at `x`.
    ceiling "ceiling";
    /// `x!`
    factorial "factorial";
    /// The sine, of radians.
    sin "sin";
    /// The cosine, of radians.
    cos "cos";
    /// The tangent, of radians.
    tan "tan";
    /// The cotangent, `cos(x)/sin(x)`.
    cot "cot";
    /// The secant, `1/cos(x)`.
    sec "sec";
    /// The cosecant, `1/sin(x)`.
    csc "csc";
    /// The angle whose sine is `x`, from -π/2 to π/2.
    asin "asin";
    /// The angle whose cosine is `x`, from 0 to π.
    acos "acos";
    /// The angle whose tangent is `x`, between -π/2 and π/2.
    atan "atan";
    /// The angle whose cotangent is `x`, from -π/2 to π/2.
    acot "acot";
    /// The hyperbolic sine.
    sinh "sinh";
    /// The hyperbolic cosine.
    cosh "cosh";
    /// The hyperbolic tangent.
    tanh "tanh";
    /// The inverse of `sinh`.
    asinh "asinh";
    /// The inverse of `cosh`.
    acosh "acosh";
    /// The inverse of `tanh`.
    atanh "atanh";
    /// The real part.
    re "re";
    /// The imaginary part.
    im "im";
    /// The complex conjugate.
    conjugate "conjugate";
}

/// The logarithm to a base.
///
/// ```
/// use rsympy::functions::log;
///
/// assert_eq!(log(8, 2)?.to_string(), "3");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn log(x: impl Into<Expr>, base: impl Into<Expr>) -> Result<Expr> {
    call_expr("log", vec![x.into().into(), base.into().into()], vec![])
}

/// The `n`th root.
pub fn root(x: impl Into<Expr>, n: impl Into<Expr>) -> Result<Expr> {
    call_expr("root", vec![x.into().into(), n.into().into()], vec![])
}

/// How many ways there are to choose `k` of `n`.
pub fn binomial(n: impl Into<Expr>, k: impl Into<Expr>) -> Result<Expr> {
    call_expr("binomial", vec![n.into().into(), k.into().into()], vec![])
}

/// The angle of the point (x, y), from -π to π.
pub fn atan2(y: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr("atan2", vec![y.into().into(), x.into().into()], vec![])
}
