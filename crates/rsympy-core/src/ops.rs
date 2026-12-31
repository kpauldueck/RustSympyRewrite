//! Python's operators on SymPy objects.
//!
//! `a + b` in Python calls `a.__add__(b)`, chosen by the class of `a`
//! (Number subclasses evaluate number-with-number arithmetic directly;
//! everything else builds `Add(a, b)`). These functions reproduce that
//! dispatch, and the `std::ops` impls at the bottom route Rust's operators
//! through them.
//!
//! All `Expr`s but `AccumBounds` and `Quaternion` share `_op_priority = 10.0`, so
//! `call_highest_priority` hands the operation to the right operand only
//! when that is one (`accumbounds::binary`).

use std::cell::RefCell;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{self, s};
use crate::parsing::areas;
use crate::parsing::ast::Kind;
use crate::parsing::pyobj::Obj;

/// Python's operator protocol when an operand is not an `Expr`.
/// `Expr.__add__` and friends (and Number's, which end there) return
/// `NotImplemented` for a non-`Expr` other (`@sympify_return`), so Python
/// asks `other.__radd__`. `BooleanAtom` defines every arithmetic dunder as
/// `_noop`, which raises TypeError; other Booleans (Relational, And, ...)
/// define none, so Python raises TypeError itself. Tuples and sets have their own
/// operators, whose result is returned.
fn check_operands(a: &Expr, b: &Expr, op: &str) -> Option<Expr> {
    if [a, b].iter().any(|e| e.is_cls(C::Quaternion)) {
        if !(a.is_a(Tag::Expr) && b.is_a(Tag::Expr)) {
            crate::error::not_ported(format!(
                "a {} and a {} as operands",
                a.class_name(),
                b.class_name()
            ));
        }
        return crate::algebras::quaternion::binary(op, a, b);
    }
    if let r @ Some(_) = crate::tensor::tensor::binary(op, a, b) {
        return r;
    }
    if a.is_a(Tag::MatrixExpr) || b.is_a(Tag::MatrixExpr) {
        return Some(crate::matrices::operators::binary(op, a, b));
    }
    if a.is_a(Tag::Expr) && b.is_a(Tag::Expr) {
        if let r @ Some(_) = crate::vector::binary(op, a, b) {
            return r;
        }
        return crate::accumbounds::binary(op, a, b);
    }
    if let r @ Some(_) = containers_op(a, b, op) {
        return r;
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
    for x in [a, b] {
        if x.is_a(Tag::BooleanAtom) {
            raise(
                ErrorKind::TypeError,
                "BooleanAtom not allowed in this context.",
            );
        }
        // (Sets, Tuples, Dicts and Strs are NotImplemented here.)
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

/// The operators of `Set` and `Tuple`: `None` for `NotImplemented` (or
/// where they have none).
fn containers_op(a: &Expr, b: &Expr, op: &str) -> Option<Expr> {
    use crate::series::sequences;
    use crate::{containers, sets};
    if a.is_a(Tag::SeqBase) || b.is_a(Tag::SeqBase) {
        return sequences::binary(op, a, b);
    }
    let set = |e: &Expr| e.is_a(Tag::Set);
    if set(a) && set(b) {
        return match op {
            "add" => Some(sets::union(vec![a.clone(), b.clone()])),
            "sub" => Some(sets::complement(a, b)),
            "mul" => Some(sets::product_set(vec![a.clone(), b.clone()])),
            _ => None,
        };
    }
    if set(a) && b.is_a(Tag::Expr) && op == "pow" {
        let n = b
            .as_int()
            .filter(|n| n.signum() >= 0)
            .and_then(|n| usize::try_from(n.as_u64()?).ok());
        let Some(n) = n else {
            raise(
                ErrorKind::ValueError,
                format!("{b}: Exponent must be a positive Integer"),
            )
        };
        rsympy_num::limit::room_of::<Expr>(n);
        return Some(sets::product_set(vec![a.clone(); n]));
    }
    let tuple = |e: &Expr| e.is_cls(C::Tuple);
    match op {
        "add" if tuple(a) && tuple(b) => Some(containers::tuple_add(a, b)),
        // Tuple.__mul__ (as_int of whatever is there), Tuple.__rmul__
        "mul" if tuple(a) => Some(containers::tuple_mul(a, b)),
        "mul" if tuple(b) && (a.is_a(Tag::Expr) || !set(a) && !a.is_a(Tag::BooleanAtom)) => {
            Some(containers::tuple_mul(b, a))
        }
        _ => None,
    }
}

/// Python's unary operators (`-a`, `abs(a)`) on a non-`Expr`: `Expr`
/// defines `__neg__` and `__abs__`, no other class of the class table does,
/// so Python raises TypeError. (`SeqBase.__neg__` is handled by [`neg`].)
fn check_unary(a: &Expr, op: &str) {
    if a.is_a(Tag::Expr) {
        return;
    }
    raise(
        ErrorKind::TypeError,
        format!("bad operand type for {op}: '{}'", a.class_name()),
    )
}

thread_local! {
    /// The operations whose area is being asked.
    static ASKED: RefCell<Vec<(Kind, Expr, Expr)>> = const { RefCell::new(Vec::new()) };
}

/// `f()`, unless an area being asked for `a op b` calls for the same again:
/// it then wants the core's answer.
fn ask_area(op: Kind, a: &Expr, b: &Expr, f: impl FnOnce() -> Option<Obj>) -> Option<Expr> {
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            ASKED.with(|v| v.borrow_mut().pop());
        }
    }
    let again = ASKED.with(|v| {
        v.borrow()
            .iter()
            .any(|(o, x, y)| *o == op && x.ptr_eq(a) && y.ptr_eq(b))
    });
    if again {
        return None;
    }
    ASKED.with(|v| v.borrow_mut().push((op, a.clone(), b.clone())));
    let _done = Done;
    Some(crate::parsing::eval::sympify_strict(&f()?))
}

/// The operators that a class outside the core has for itself (`Dimension`,
/// a quantum operator, ...).
fn area_op(op: Kind, a: &Expr, b: &Expr) -> Option<Expr> {
    if !a.info().area && !b.info().area {
        return None;
    }
    ask_area(op, a, b, || {
        areas::binop(op, &Obj::Expr(a.clone()), &Obj::Expr(b.clone()))
    })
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
    if let Some(r) = area_op(Kind::Add, a, b) {
        return r;
    }
    if a.is_a(Tag::SeriesBase) {
        return crate::series::series_class::add(a, b);
    }
    if let Some(r) = check_operands(a, b, "add") {
        return r;
    }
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
    if let Some(r) = area_op(Kind::Sub, a, b) {
        return r;
    }
    if a.is_a(Tag::SeriesBase) {
        return crate::series::series_class::sub(a, b);
    }
    if let Some(r) = check_operands(a, b, "sub") {
        return r;
    }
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
    if let Some(r) = area_op(Kind::Mult, a, b) {
        return r;
    }
    if a.is_a(Tag::SeriesBase)
        && let Some(r) = crate::series::series_class::mul(a, b)
    {
        return r;
    }
    if let Some(r) = check_operands(a, b, "mul") {
        return r;
    }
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
    if let Some(r) = area_op(Kind::Div, a, b) {
        return r;
    }
    if let Some(r) = check_operands(a, b, "truediv") {
        return r;
    }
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
    if let Some(r) = area_op(Kind::Pow, a, b) {
        return r;
    }
    if let Some(r) = check_operands(a, b, "pow") {
        return r;
    }
    crate::power::pow(a, b)
}

/// `-a`.
pub fn neg(a: &Expr) -> Expr {
    if let Some(r) = crate::tensor::tensor::unary_minus(a) {
        return r;
    }
    if a.is_a(Tag::SeqBase) {
        return crate::series::sequences::neg(a);
    }
    if a.is_a(Tag::SeriesBase) {
        return crate::series::series_class::neg(a);
    }
    check_unary(a, "neg");
    if a.info().area
        && let Some(r) = ask_area(Kind::USub, a, a, || {
            areas::unary(Kind::USub, &Obj::Expr(a.clone()))
        })
    {
        return r;
    }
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
        C::AccumulationBounds => crate::accumbounds::neg(a),
        C::Quaternion => crate::algebras::quaternion::quaternion_neg(a),
        _ if a.info().area
            && let Some(r) = crate::vector::basisdependent::neg(a) =>
        {
            r
        }
        _ if a.is_a(Tag::MatrixExpr) => crate::matrices::operators::neg(a),
        // Expr.__neg__: a 2-arg Mul with -1 in the coefficient slot.
        _ => crate::mul::from_args(vec![s::negative_one(), a.clone()], Some(a.is_commutative())),
    }
}

/// `abs(a)`.
pub fn abs(a: &Expr) -> Expr {
    check_unary(a, "abs");
    if crate::tensor::tensor::is_tens_expr(a) {
        // TensExpr.__abs__
        raise(ErrorKind::NotImplementedError, "");
    }
    if a.is_cls(C::AccumulationBounds) {
        return crate::accumbounds::abs(a);
    }
    if a.is_a(Tag::MatrixExpr) {
        return crate::matrices::operators::abs(a);
    }
    if let Some(r) = numbers::abs(a) {
        return r;
    }
    crate::functions::call(C::Abs, vec![a.clone()])
}

/// `a % b`.
pub fn rem(a: &Expr, b: &Expr) -> Expr {
    if let Some(r) = check_operands(a, b, "mod") {
        return r;
    }
    if numeric(a)
        && let Some(r) = numbers::rem(a, b)
    {
        return r;
    }
    crate::functions::call(C::Mod, vec![a.clone(), b.clone()])
}

/// `a // b`: `floor(a / b)`, or Python's `//` for two Integers.
pub fn floordiv(a: &Expr, b: &Expr) -> Expr {
    if let Some(r) = check_operands(a, b, "floordiv") {
        return r;
    }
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
        !o.is_a(Tag::Expr)
            || !e.is_a(Tag::Expr)
            || e.is_cls(C::AccumulationBounds)
            || e.is_a(Tag::MatrixExpr)
    }

    /// The reflected operators of a FormalPowerSeries.
    fn series(o: &Expr, e: &Expr, op: &str) -> Option<Expr> {
        crate::series::series_class::reflected(op, o, e)
    }

    fn infinite(e: &Expr) -> bool {
        matches!(e.cls(), C::Infinity | C::NegativeInfinity)
    }

    /// `e.__radd__(o)`.
    pub fn add(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::add(o, e);
        }
        if e.is_a(Tag::SeriesBase)
            && let Some(r) = series(o, e, "add")
        {
            return r;
        }
        // __radd__ = __add__ in Rational and the infinities
        if e.is_Rational() || infinite(e) {
            return numbers::add(e, o);
        }
        crate::add::add(vec![o.clone(), e.clone()])
    }

    /// `e.__rsub__(o)`.
    pub fn sub(o: &Expr, e: &Expr) -> Expr {
        if boolean(o, e) {
            return super::sub(o, e);
        }
        if e.is_a(Tag::SeriesBase)
            && let Some(r) = series(o, e, "sub")
        {
            return r;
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
        if e.is_a(Tag::SeriesBase)
            && let Some(r) = series(o, e, "mul")
        {
            return r;
        }
        // __rmul__ = __mul__ in Rational and the infinities
        if e.is_Rational() || infinite(e) {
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
        impl std::ops::$trait<&Expr> for i64 {
            type Output = Expr;
            fn $method(self, rhs: &Expr) -> Expr {
                $f(&Expr::integer(self), rhs)
            }
        }
        impl std::ops::$trait<Expr> for i64 {
            type Output = Expr;
            fn $method(self, rhs: Expr) -> Expr {
                $f(&Expr::integer(self), &rhs)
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
