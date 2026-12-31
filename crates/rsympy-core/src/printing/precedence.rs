//! `sympy.printing.precedence`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_printing::{
    PRECEDENCE_BY_NAME, PRECEDENCE_TRADITIONAL, PRINT_INFO, Precedence,
};

/// The entries of `PRECEDENCE` the printers name.
pub const PREC_BITWISE_OR: i32 = 36;
pub const PREC_BITWISE_XOR: i32 = 37;
pub const PREC_BITWISE_AND: i32 = 38;
pub const PREC_ADD: i32 = 40;
pub const PREC_MUL: i32 = 50;
pub const PREC_POW: i32 = 60;
pub const PREC_FUNC: i32 = 70;
pub const PREC_NOT: i32 = 100;
pub const PREC_ATOM: i32 = 1000;

/// `precedence(item)`.
///
/// It is an integer except for an undefined function a user named
/// `UnevaluatedExpr` (see [`prec`]), whose half is rounded down here.
pub fn precedence(e: &Expr) -> i32 {
    prec(e).floor() as i32
}

/// `precedence_traditional(item)`: the precedence for LaTeX (and pretty)
/// printing.
pub fn precedence_traditional(e: &Expr) -> i32 {
    prec_traditional(e).floor() as i32
}

/// `precedence(item)`.
///
/// SymPy looks the class names of the MRO up in its tables, and an
/// undefined function's class is named by the user: `Function('Add')(x)`
/// has the precedence of a sum.
pub(crate) fn prec(e: &Expr) -> f64 {
    if let Some(v) = crate::parsing::areas::python_attribute(e, "precedence") {
        return match v {
            crate::parsing::Obj::Int(n) => n.to_f64().unwrap_or(f64::MAX),
            _ => crate::error::not_ported("a precedence that is no int"),
        };
    }
    if e.is_cls(C::TypeCast) && super::rust::is_explicit(e) {
        return f64::from(PREC_FUNC + 10);
    }
    let mut entry = PRINT_INFO[e.cls() as usize].precedence;
    if e.is_cls(C::AppliedUndef)
        && let Some((_, p)) = PRECEDENCE_BY_NAME
            .iter()
            .find(|(n, _)| *n == e.class_name())
    {
        entry = *p;
    }
    by_entry(e, entry)
}

/// `precedence_Mul(e)` and the like.
pub(crate) fn by_entry(e: &Expr, entry: Precedence) -> f64 {
    let sign = |negative: bool, otherwise: i32| if negative { PREC_ADD } else { otherwise };
    f64::from(match entry {
        Precedence::Value(v) => v,
        Precedence::Default => PREC_ATOM,
        // precedence_Mul: a Function with a low `precedence` attribute, which
        // only a class of Python code has, comes before the sign
        Precedence::Mul
            if e.args().iter().any(|a| {
                a.python().is_some()
                    && a.is_a(Tag::Function)
                    && crate::parsing::areas::python_attribute(a, "precedence").is_some()
                    && prec(a) < f64::from(PREC_MUL)
            }) =>
        {
            PREC_MUL
        }
        Precedence::Mul => sign(e.could_extract_minus_sign(), PREC_MUL),
        Precedence::Rational => sign(rational_p_negative(e), PREC_MUL),
        Precedence::Integer => sign(rational_p_negative(e), PREC_ATOM),
        Precedence::Float => sign(super::lt_zero(e), PREC_ATOM),
        Precedence::UnevaluatedExpr => return prec(first(e.args())) - 0.5,
        Precedence::PolyElement => no_attribute(e, "is_generator"),
        Precedence::FracElement => no_attribute(e, "denom"),
    })
}

/// `item.p < 0`.
fn rational_p_negative(e: &Expr) -> bool {
    if !e.is_Rational() {
        no_attribute(e, "p");
    }
    e.p().is_negative()
}

fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

fn first(v: &[Expr]) -> &Expr {
    v.first()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `precedence_traditional(item)`.
pub(crate) fn prec_traditional(e: &Expr) -> f64 {
    if e.is_cls(C::UnevaluatedExpr) {
        return prec_traditional(first(e.args()));
    }
    let t = if e.is_cls(C::AppliedUndef) {
        PRECEDENCE_TRADITIONAL
            .iter()
            .find(|(n, _)| *n == e.class_name())
            .map(|(_, p)| *p)
    } else {
        PRINT_INFO[e.cls() as usize].traditional
    };
    match t {
        Some(p) => f64::from(p),
        None => prec(e),
    }
}
