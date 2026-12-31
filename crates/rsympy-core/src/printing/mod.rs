//! `sympy.printing`: the str and repr printers.

pub mod precedence;
pub mod repr;
pub mod str;

use rsympy_num::Int;

/// `str(i)` for a Python int: CPython 3.13 refuses to convert an int of
/// more than `sys.get_int_max_str_digits()` (default 4300) decimal digits.
pub(crate) fn py_int_str(i: &Int) -> String {
    let s = i.to_string();
    let digits = s.len() - usize::from(s.starts_with('-'));
    if digits > 4300 {
        crate::error::raise(
            crate::error::ErrorKind::ValueError,
            "Exceeds the limit (4300 digits) for integer string conversion; use \
             sys.set_int_max_str_digits() to increase the limit",
        );
    }
    s
}

#[cfg(test)]
mod tests {
    use super::str::sstr;
    use crate::error::{ErrorKind, catch};
    use crate::expr::Expr;

    // Checked against SymPy 1.14 on CPython 3.13: str() of an Integer or
    // Rational with a part over 4300 digits raises ValueError; 4300 digits
    // (plus a sign) print.
    #[test]
    fn int_max_str_digits() {
        let ten = Int::from(10);
        let big = |k: u64| ten.pow(k);
        let ok = Expr::integer(big(4300) - Int::from(1));
        assert_eq!(sstr(&ok).len(), 4300);
        assert_eq!(
            sstr(&Expr::integer(-(big(4300) - Int::from(1)))).len(),
            4301
        );
        for e in [
            Expr::integer(big(4300)),
            Expr::rational(big(4300), 3),
            Expr::rational(3, big(4300)),
        ] {
            let err = catch(|| sstr(&e)).expect_err("ValueError");
            assert_eq!(err.kind, ErrorKind::ValueError);
        }
    }
    use rsympy_num::Int;
}
