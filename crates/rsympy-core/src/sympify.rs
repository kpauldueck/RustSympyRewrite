//! `sympy.core.sympify`.

use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::parsing::{Transformation, parse_expr};

/// The transformations `sympify` parses a string with: the standard ones
/// and, for its default `convert_xor=True`, `convert_xor`.
const SYMPIFY_TRANSFORMATIONS: [Transformation; 6] = [
    Transformation::LambdaNotation,
    Transformation::AutoSymbol,
    Transformation::RepeatedDecimals,
    Transformation::AutoNumber,
    Transformation::FactorialNotation,
    Transformation::ConvertXor,
];

/// `sympify(s, evaluate=evaluate)` for a string.
pub fn sympify_str(s: &str, evaluate: bool) -> Expr {
    let s = s.replace('\n', "");
    match catch(|| parse_expr(&s, &SYMPIFY_TRANSFORMATIONS, evaluate)) {
        Ok(e) => e,
        Err(e)
            if e.kind == ErrorKind::TokenError || e.kind.is_subclass_of(ErrorKind::SyntaxError) =>
        {
            raise(
                ErrorKind::SympifyError,
                format!("could not parse '{s}': {e}"),
            )
        }
        Err(e) => reraise(e),
    }
}
