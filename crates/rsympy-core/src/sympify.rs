//! `sympy.core.sympify`.

use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::parsing::{Obj, STANDARD_TRANSFORMATIONS, Transformation, parse_expr_with};
use crate::py::PyDict;

/// `sympify`'s keyword arguments for a string, with their defaults.
#[derive(Clone)]
pub struct SympifyOptions {
    /// `locals`: names the string may use.
    pub locals: Option<PyDict<String, Obj>>,
    /// `convert_xor`: read `^` as a power.
    pub convert_xor: bool,
    /// `rational`: read decimals as Rationals.
    pub rational: bool,
    /// `evaluate`; `None` means the global setting.
    pub evaluate: Option<bool>,
}

impl Default for SympifyOptions {
    fn default() -> Self {
        SympifyOptions {
            locals: None,
            convert_xor: true,
            rational: false,
            evaluate: None,
        }
    }
}

/// `sympify(s, **options)` for a string: whatever Python object the text
/// evaluates to (`"1, 2"` is a Python tuple).
pub fn sympify_str_with(s: &str, options: SympifyOptions) -> Obj {
    let mut transformations = STANDARD_TRANSFORMATIONS.to_vec();
    if options.rational {
        transformations.push(Transformation::Rationalize);
    }
    if options.convert_xor {
        transformations.push(Transformation::ConvertXor);
    }
    let evaluate = options.evaluate.unwrap_or_else(crate::ctx::evaluate);
    let s = s.replace('\n', "");
    match catch(|| parse_expr_with(&s, options.locals, &transformations, None, evaluate)) {
        Ok(v) => v,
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

/// `sympify(s, evaluate=evaluate)` for a string that gives a SymPy object;
/// any other result raises `NotPortedYet`.
pub fn sympify_str(s: &str, evaluate: bool) -> Expr {
    let options = SympifyOptions {
        evaluate: Some(evaluate),
        ..SympifyOptions::default()
    };
    match sympify_str_with(s, options) {
        Obj::Expr(e) => e,
        other => not_ported(format!(
            "sympify of a string giving a non-Basic object ({other:?})"
        )),
    }
}
