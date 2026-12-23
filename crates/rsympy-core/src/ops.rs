//! Python's operators on SymPy objects.
//!
//! `a + b` in Python calls `a.__add__(b)`, chosen by the class of `a`
//! (Number subclasses evaluate number-with-number arithmetic directly;
//! everything else builds `Add(a, b)`). These functions reproduce that
//! dispatch, and the `std::ops` impls at the bottom route Rust's operators
//! through them.
//!
//! All `Expr`s share `_op_priority = 10.0`, so `call_highest_priority`
//! never hands the operation to the right operand.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{self, s};

/// Python's operator protocol when an operand is not an `Expr`.
/// `Expr.__add__` and friends (and Number's, which end there) return
/// `NotImplemented` for a non-`Expr` other (`@sympify_return`), so Python
/// asks `other.__radd__`. `BooleanAtom` defines every arithmetic dunder as
/// `_noop`, which raises TypeError; other Booleans (Relational, And, ...)
/// define none, so Python raises TypeError itself. Other non-`Expr`
/// objects (Tuple, sets) have their own operators, not ported yet.
fn check_operands(a: &Expr, b: &Expr, op: &str) {
    if a.is_a(Tag::Expr) && b.is_a(Tag::Expr) {
        return;
    }
    // Tuple's only arithmetic dunders are `__add__`/`__radd__` and
    // `__mul__`/`__rmul__`, so its other operators with an Expr or a Tuple
    // raise TypeError.
    if matches!(op, "sub" | "truediv" | "pow" | "mod")
        && (a.is_cls(C::Tuple) || b.is_cls(C::Tuple))
        && [a, b]
            .iter()
            .all(|x| x.is_a(Tag::Expr) || x.is_cls(C::Tuple))
    {
        raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for {op}: '{}' and '{}'",
                a.class_name(),
                b.class_name()
            ),
        );
    }
    for (x, other) in [(a, b), (b, a)] {
        if x.is_a(Tag::BooleanAtom) {
            raise(
                ErrorKind::TypeError,
                "BooleanAtom not allowed in this context.",
            );
        }
        // Sets and Tuples take each other for + and -, and are NotImplemented
        // against anything else.
        let scalar = |y: &Expr| y.is_a(Tag::Expr) || y.is_a(Tag::Boolean) || y.is_cls(C::Str);
        if !scalar(x) && !(matches!(op, "add" | "sub") && scalar(other)) {
            not_ported(format!("{}.__{op}__ / __r{op}__", x.class_name()));
        }
    }
    raise(
        ErrorKind::TypeError,
        format!(
            "unsupported operand type(s) for {op}: '{}' and '{}'",
            a.class_name(),
            b.class_name()
        ),
    )
}

/// Python's unary operators (`-a`, `abs(a)`) on a non-`Expr`: `Expr`
/// defines `__neg__` and `__abs__`, no other class of the class table does,
/// so Python raises TypeError.
fn check_unary(a: &Expr, op: &str) {
    if a.is_a(Tag::Expr) {
        return;
    }
    raise(
        ErrorKind::TypeError,
        format!("bad operand type for {op}: '{}'", a.class_name()),
    )
}

/// The classes whose `__add__` etc. are defined in `core.numbers` (Number
/// subclasses). `ComplexInfinity` and the NumberSymbols are not Numbers.
fn numeric(a: &Expr) -> bool {
    a.is_Number()
}

/// `a + b`.
pub fn add(a: &Expr, b: &Expr) -> Expr {
    if a.is_cls(C::NaN) {
        // NaN.__add__ returns self for anything sympify takes.
        return a.clone();
    }
    check_operands(a, b, "add");
    if numeric(a) {
        return numbers::add(a, b);
    }
    crate::add::add(vec![a.clone(), b.clone()])
}

/// `a - b`.
pub fn sub(a: &Expr, b: &Expr) -> Expr {
    if a.is_cls(C::NaN) {
        // NaN.__sub__ returns self for anything sympify takes.
        return a.clone();
    }
    check_operands(a, b, "sub");
    if numeric(a) {
        return numbers::sub(a, b);
    }
    crate::add::add(vec![a.clone(), neg(b)])
}

/// `a * b`.
pub fn mul(a: &Expr, b: &Expr) -> Expr {
    if a.is_cls(C::NaN) {
        // NaN.__mul__ returns self for anything sympify takes.
        return a.clone();
    }
    check_operands(a, b, "mul");
    if numeric(a) {
        return numbers::mul(a, b);
    }
    crate::mul::mul(vec![a.clone(), b.clone()])
}

/// `a / b`.
pub fn div(a: &Expr, b: &Expr) -> Expr {
    if a.is_cls(C::NaN) {
        // NaN.__truediv__ returns self for anything sympify takes.
        return a.clone();
    }
    check_operands(a, b, "truediv");
    if numeric(a) {
        return numbers::truediv(a, b);
    }
    let denom = crate::power::pow(b, &s::negative_one());
    if a.is_cls(C::One) {
        return denom;
    }
    crate::mul::mul(vec![a.clone(), denom])
}

/// `a ** b`.
pub fn pow(a: &Expr, b: &Expr) -> Expr {
    check_operands(a, b, "pow");
    crate::power::pow(a, b)
}

/// `-a`.
pub fn neg(a: &Expr) -> Expr {
    check_unary(a, "neg");
    match a.cls() {
        C::Integer
        | C::Zero
        | C::One
        | C::NegativeOne
        | C::Rational
        | C::Half
        | C::Float
        | C::Infinity
        | C::NegativeInfinity
        | C::NaN
        | C::ComplexInfinity => numbers::neg(a),
        C::Add => crate::add::neg(a),
        C::Mul => crate::mul::neg(a),
        // Order.__neg__
        C::Order => a.clone(),
        C::AccumulationBounds => not_ported("AccumulationBounds.__neg__"),
        // Expr.__neg__: a 2-arg Mul with -1 in the coefficient slot.
        _ => crate::mul::from_args(vec![s::negative_one(), a.clone()], Some(a.is_commutative())),
    }
}

/// `abs(a)`.
pub fn abs(a: &Expr) -> Expr {
    check_unary(a, "abs");
    if let Some(r) = numbers::abs(a) {
        return r;
    }
    crate::functions::call(C::Abs, vec![a.clone()])
}

/// `a % b`.
pub fn rem(a: &Expr, b: &Expr) -> Expr {
    check_operands(a, b, "mod");
    if numeric(a)
        && let Some(r) = numbers::rem(a, b)
    {
        return r;
    }
    crate::functions::call(C::Mod, vec![a.clone(), b.clone()])
}

/// `a // b`: `floor(a / b)`, or Python's `//` for two Integers.
pub fn floordiv(a: &Expr, b: &Expr) -> Expr {
    check_operands(a, b, "floordiv");
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
        let q = x.floor_div(y).unwrap_or_else(|_| {
            crate::error::raise(
                crate::error::ErrorKind::ZeroDivisionError,
                "integer division or modulo by zero",
            )
        });
        return Expr::integer(q);
    }
    if a.is_Integer() && b.is_Number() {
        return numbers::integer_floordiv(a, b);
    }
    crate::functions::call(C::Floor, vec![div(a, b)])
}

/// The reflected operators Python tries when the left operand is a Python
/// number: `e.__radd__(o)` and so on, with `o` already sympified. The
/// Numbers define some of them on their own, not always as the mirror of
/// the operator between two SymPy objects.
pub mod reflected {
    use super::*;
    use crate::ctx::evaluate;

    /// Where the two orders of the operands mean the same thing.
    fn boolean(o: &Expr, e: &Expr) -> bool {
        !o.is_a(Tag::Expr) || !e.is_a(Tag::Expr)
    }

    fn infinite(e: &Expr) -> bool {
        matches!(e.cls(), C::Infinity | C::NegativeInfinity)
    }

    /// `e.__radd__(o)`.
    pub fn add(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::add(o, e);
        }
        // __radd__ = __add__ in Rational and the infinities
        if e.is_Rational() && evaluate() || infinite(e) {
            return numbers::add(e, o);
        }
        crate::add::add(vec![o.clone(), e.clone()])
    }

    /// `e.__rsub__(o)`.
    pub fn sub(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::sub(o, e);
        }
        if e.is_Rational() && evaluate() && o.is_Rational() {
            return numbers::sub(o, e);
        }
        if e.is_Rational() && evaluate() && o.is_Float() || infinite(e) {
            return numbers::add(&neg(e), o);
        }
        crate::add::add(vec![o.clone(), neg(e)])
    }

    /// `e.__rmul__(o)`.
    pub fn mul(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::mul(o, e);
        }
        // __rmul__ = __mul__ in Rational and the infinities
        if e.is_Rational() && evaluate() || infinite(e) {
            return numbers::mul(e, o);
        }
        crate::mul::mul(vec![o.clone(), e.clone()])
    }

    /// `e.__rtruediv__(o)`.
    pub fn div(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::div(o, e);
        }
        if e.is_Rational() && evaluate() {
            if o.is_Rational() {
                return numbers::truediv(o, e);
            }
            if o.is_Float() {
                return super::mul(o, &super::div(&s::one(), e));
            }
        }
        let denom = crate::power::pow(e, &s::negative_one());
        if o.is_cls(C::One) {
            return denom;
        }
        crate::mul::mul(vec![o.clone(), denom])
    }

    /// `e.__rmod__(o)`.
    pub fn rem(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::rem(o, e);
        }
        // __rmod__ = __mod__ in the infinities
        if infinite(e) {
            return super::rem(e, o);
        }
        if e.is_Rational() && o.is_Rational() {
            return super::rem(o, e);
        }
        if e.is_Float() && o.is_Number() && evaluate() {
            return numbers::float_rmod(e, o);
        }
        crate::functions::call(C::Mod, vec![o.clone(), e.clone()])
    }

    /// `Expr.__rfloordiv__(e, o)` (`Integer`'s takes any Python object).
    pub fn floordiv(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::floordiv(o, e);
        }
        crate::functions::call(C::Floor, vec![super::div(o, e)])
    }
}

macro_rules! binop {
    ($trait:ident, $method:ident, $f:path) => {
        impl std::ops::$trait<&Expr> for &Expr {
            type Output = Expr;
            fn $method(self, rhs: &Expr) -> Expr {
                $f(self, rhs)
            }
        }
        impl std::ops::$trait<Expr> for Expr {
            type Output = Expr;
            fn $method(self, rhs: Expr) -> Expr {
                $f(&self, &rhs)
            }
        }
        impl std::ops::$trait<&Expr> for Expr {
            type Output = Expr;
            fn $method(self, rhs: &Expr) -> Expr {
                $f(&self, rhs)
            }
        }
        impl std::ops::$trait<Expr> for &Expr {
            type Output = Expr;
            fn $method(self, rhs: Expr) -> Expr {
                $f(self, &rhs)
            }
        }
        impl std::ops::$trait<i64> for &Expr {
            type Output = Expr;
            fn $method(self, rhs: i64) -> Expr {
                $f(self, &Expr::integer(rhs))
            }
        }
        impl std::ops::$trait<i64> for Expr {
            type Output = Expr;
            fn $method(self, rhs: i64) -> Expr {
                $f(&self, &Expr::integer(rhs))
            }
        }
    };
}

binop!(Add, add, add);
binop!(Sub, sub, sub);
binop!(Mul, mul, mul);
binop!(Div, div, div);
binop!(Rem, rem, rem);

/// `a < b`.
pub fn lt(a: &Expr, b: &Expr) -> Expr {
    crate::relational::lt(a, b)
}

/// `a <= b`.
pub fn le(a: &Expr, b: &Expr) -> Expr {
    crate::relational::le(a, b)
}

/// `a > b`.
pub fn gt(a: &Expr, b: &Expr) -> Expr {
    crate::relational::gt(a, b)
}

/// `a >= b`.
pub fn ge(a: &Expr, b: &Expr) -> Expr {
    crate::relational::ge(a, b)
}

/// `a & b`.
pub fn bitand(a: &Expr, b: &Expr) -> Expr {
    crate::logic::boolalg::bit_op(a, b, crate::logic::boolalg::BitOp::And)
}

/// `a | b`.
pub fn bitor(a: &Expr, b: &Expr) -> Expr {
    crate::logic::boolalg::bit_op(a, b, crate::logic::boolalg::BitOp::Or)
}

/// `a ^ b`.
pub fn bitxor(a: &Expr, b: &Expr) -> Expr {
    crate::logic::boolalg::bit_op(a, b, crate::logic::boolalg::BitOp::Xor)
}

/// `a >> b`.
pub fn shr(a: &Expr, b: &Expr) -> Expr {
    crate::logic::boolalg::bit_op(a, b, crate::logic::boolalg::BitOp::Rshift)
}

/// `a << b`.
pub fn shl(a: &Expr, b: &Expr) -> Expr {
    crate::logic::boolalg::bit_op(a, b, crate::logic::boolalg::BitOp::Lshift)
}

/// `~a`.
pub fn invert(a: &Expr) -> Expr {
    crate::logic::boolalg::invert(a)
}

binop!(BitAnd, bitand, bitand);
binop!(BitOr, bitor, bitor);
binop!(BitXor, bitxor, bitxor);
binop!(Shr, shr, shr);
binop!(Shl, shl, shl);

impl std::ops::Not for &Expr {
    type Output = Expr;
    fn not(self) -> Expr {
        invert(self)
    }
}

impl std::ops::Not for Expr {
    type Output = Expr;
    fn not(self) -> Expr {
        invert(&self)
    }
}

impl std::ops::Neg for &Expr {
    type Output = Expr;
    fn neg(self) -> Expr {
        neg(self)
    }
}

impl std::ops::Neg for Expr {
    type Output = Expr;
    fn neg(self) -> Expr {
        neg(&self)
    }
}

impl Expr {
    /// `self ** other`.
    pub fn pow(&self, other: &Expr) -> Expr {
        pow(self, other)
    }

    /// `self ** n`.
    pub fn powi(&self, n: i64) -> Expr {
        pow(self, &Expr::integer(n))
    }
}
