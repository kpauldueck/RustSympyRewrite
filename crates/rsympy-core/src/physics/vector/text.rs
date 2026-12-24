//! What `Vector` and `Dyadic` share when they print.

use crate::generated::ClassId as C;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::V;

/// Appends `" + coefficient<times>symbol"`, without a coefficient of 1 and
/// with the sign of a negative one in front; nothing if it is 0. `print`
/// gives the text of a coefficient; a sum gets parentheses.
pub(super) fn term(
    out: &mut String,
    coefficient: &V,
    symbol: &str,
    times: &str,
    print: &dyn Fn(&Obj) -> String,
) {
    if *coefficient == 1 {
        out.push_str(&format!(" + {symbol}"));
    } else if *coefficient == -1 {
        out.push_str(&format!(" - {symbol}"));
    } else if *coefficient != 0 {
        let mut arg_str = print(&coefficient.0);
        // (over several lines `print` has drawn them already)
        if !arg_str.contains('\n') && matches!(&coefficient.0, Obj::Expr(e) if e.is_cls(C::Add)) {
            arg_str = format!("({arg_str})");
        }
        let (sign, arg_str) = match arg_str.strip_prefix('-') {
            Some(rest) => ("-", rest),
            None => ("+", arg_str.as_str()),
        };
        out.push_str(&format!(" {sign} {arg_str}{times}{symbol}"));
    }
}

/// The text without `" + "` or the space at its start.
pub(super) fn without_plus(out: String) -> String {
    match out.strip_prefix(" + ").or_else(|| out.strip_prefix(' ')) {
        Some(rest) => rest.to_string(),
        None => out,
    }
}
