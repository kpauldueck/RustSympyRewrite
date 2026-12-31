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
    sqrt "sqrt";
    cbrt "cbrt";
    exp "exp";
    /// The natural logarithm.
    ln "log";
    abs "Abs";
    sign "sign";
    floor "floor";
    ceiling "ceiling";
    factorial "factorial";
    sin "sin";
    cos "cos";
    tan "tan";
    cot "cot";
    sec "sec";
    csc "csc";
    asin "asin";
    acos "acos";
    atan "atan";
    acot "acot";
    sinh "sinh";
    cosh "cosh";
    tanh "tanh";
    asinh "asinh";
    acosh "acosh";
    atanh "atanh";
    re "re";
    im "im";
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

pub fn atan2(y: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr("atan2", vec![y.into().into(), x.into().into()], vec![])
}
