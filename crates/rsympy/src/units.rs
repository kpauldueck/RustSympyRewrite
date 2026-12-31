//! Quantities with units (`sympy.physics.units`).

use rsympy_core::Expr;
use rsympy_core::parsing::import_from;

use crate::error::Result;
use crate::value::{Value, call_with, expr_of, values};
use crate::worker::run;

/// A unit, prefix or constant by its name in `sympy.physics.units`:
/// `"meter"` or `"m"`, `"kilo"`, `"speed_of_light"`.
///
/// ```
/// use rsympy::units::{convert_to, unit};
///
/// let speed = unit("km")? * 36 / unit("hour")?;
/// let got = convert_to(speed, [unit("m")?, unit("s")?])?;
/// assert_eq!(got.to_string(), "10*meter/second");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn unit(name: &str) -> Result<Expr> {
    let name = name.to_string();
    run(move || expr_of(&import_from("sympy.physics.units", &name)))
}

/// The same quantity in these units; as it is if they do not fit.
pub fn convert_to(
    quantity: impl Into<Expr>,
    units: impl IntoIterator<Item = impl Into<Expr>>,
) -> Result<Expr> {
    let args = [Value::Expr(quantity.into()), Value::List(values(units))];
    call_with("physics.units.convert_to", args, [])?.into_expr()
}

/// How many `unit`s the quantity is, or `None` if it measures something else:
/// the difference between a wrong number and a wrong unit.
///
/// ```
/// use rsympy::{Parser, units::{amount, unit}};
///
/// // `m` is a meter here, not a variable, and nothing else is known.
/// let mut reader = Parser::new().implicit_multiplication().only([]);
/// for name in ["m", "s", "km", "h"] {
///     reader = reader.name(name, unit(name)?);
/// }
/// let speed = unit("m")? / unit("s")?;
/// assert_eq!(amount(reader.parse("36 km/h")?, &speed)?, Some(10.into()));
/// assert_eq!(amount(reader.parse("10 m")?, &speed)?, None);
/// assert_eq!(amount(reader.parse("10")?, &speed)?, None);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn amount(quantity: impl Into<Expr>, unit: impl Into<Expr>) -> Result<Option<Expr>> {
    let (quantity, unit) = (quantity.into(), unit.into());
    run(move || {
        // (what the two have in common goes, and a pure number is left)
        let base = ["m", "kg", "s", "ampere", "kelvin", "mole", "candela"];
        let base = base
            .into_iter()
            .map(self::unit)
            .collect::<Result<Vec<_>>>()?;
        let ratio = convert_to(quantity / unit, &base)?;
        let unit_left = ratio
            .preorder()
            .iter()
            .any(|e| e.class_name() == "Quantity");
        Ok((!unit_left).then_some(ratio))
    })
}
