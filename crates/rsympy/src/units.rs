//! Quantities with units (`sympy.physics.units`).

use rsympy_core::Expr;
use rsympy_core::parsing::import_from;

use crate::error::Result;
use crate::value::{Value, call_with, expr_of};
use crate::worker::run;

/// A unit, prefix or constant by its name in `sympy.physics.units`:
/// `"meter"` or `"m"`, `"kilo"`, `"speed_of_light"`.
///
/// ```
/// use rsympy::units::{convert_to, unit};
///
/// let speed = unit("km")? * 36 / unit("hour")?;
/// let got = convert_to(speed, &[unit("m")?, unit("s")?])?;
/// assert_eq!(got.to_string(), "10*meter/second");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn unit(name: &str) -> Result<Expr> {
    let name = name.to_string();
    run(move || expr_of(&import_from("sympy.physics.units", &name)))
}

/// The same quantity in these units; as it is if they do not fit.
pub fn convert_to(quantity: impl Into<Expr>, units: &[Expr]) -> Result<Expr> {
    let args = [Value::Expr(quantity.into()), units.into()];
    call_with("physics.units.convert_to", args, [])?.into_expr()
}
