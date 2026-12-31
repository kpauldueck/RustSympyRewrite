//! `sympy.physics.paulialgebra`: Pauli algebra.
//!
//! `Pauli` is a `Symbol` that equals another by its index and label, and has
//! its own `__mul__`.

use std::cell::RefCell;
use std::sync::Arc;

use crate::add::add;
use crate::error::{ErrorKind, raise};
use crate::expr::{Expr, SymbolExtra};
use crate::facts::Fact;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, py_eq, sympify_expr};
use crate::parsing::instance::int;
use crate::parsing::protocol::ObjectArea;
use crate::physics::quantum::tensorproduct::tensor;
use crate::symbol::symbol_subclass;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    eq,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.paulialgebra.",
    ..ObjectArea::NONE
};

fn is_pauli(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.is_cls(C::Pauli))
}

/// `Pauli.i` and `Pauli.label`.
pub(crate) fn index_and_label(e: &Expr) -> Option<(i64, &Arc<str>)> {
    match e.symbol_data()?.extra.as_deref()? {
        SymbolExtra::Pauli { i, label } => Some((*i, label)),
        _ => None,
    }
}

thread_local! {
    /// `Symbol.__new__` is cached: two calls give the same object, which the
    /// texts with object numbers show.
    static MADE: RefCell<Vec<Expr>> = const { RefCell::new(Vec::new()) };
}

/// Forgets the cached objects.
pub(crate) fn reset() {
    MADE.with_borrow_mut(Vec::clear);
}

fn made(i: i64, label: &str) -> Option<Expr> {
    let same = |e: &&Expr| index_and_label(e).is_some_and(|(j, l)| j == i && **l == *label);
    MADE.with_borrow(|v| v.iter().find(same).cloned())
}

/// Takes a Pauli that was read from a text as the one that `Pauli(...)` gives.
pub(crate) fn remember(e: &Expr) {
    if index_and_label(e).is_some_and(|(i, label)| made(i, label).is_none()) {
        MADE.with_borrow_mut(|v| v.push(e.clone()));
    }
}

/// `Pauli(i, label)`
pub(crate) fn pauli(i: i64, label: &str) -> Expr {
    if !(1..=3).contains(&i) {
        raise(ErrorKind::IndexError, "Invalid Pauli index");
    }
    if let Some(e) = made(i, label) {
        return e;
    }
    let facts = [(Fact::Commutative, false), (Fact::Hermitian, true)];
    let extra = SymbolExtra::Pauli {
        i,
        label: Arc::from(label),
    };
    let e = symbol_subclass(C::Pauli, &format!("{label}{i}"), &facts, extra);
    remember(&e);
    e
}

/// `epsilon(i, j, k)`: 1 if (i, j, k) is an even permutation of (1, 2, 3),
/// -1 if it is an odd one, else 0.
fn epsilon(i: i64, j: i64, k: i64) -> i64 {
    match (i, j, k) {
        (1, 2, 3) | (2, 3, 1) | (3, 1, 2) => 1,
        (1, 3, 2) | (3, 2, 1) | (2, 1, 3) => -1,
        _ => 0,
    }
}

/// `a*b`, with `Pauli.__mul__`.
pub(crate) fn mul(a: &Expr, b: &Expr) -> Expr {
    let (Some((j, jlab)), Some((k, klab))) = (index_and_label(a), index_and_label(b)) else {
        return ops::mul(a, b);
    };
    if jlab != klab {
        return ops::mul(a, b);
    }
    (1..=3).fold(Expr::integer(i64::from(j == k)), |sum, l| {
        sum + s::imaginary_unit() * epsilon(j, k, l) * pauli(l, jlab)
    })
}

/// `evaluate_pauli_product(arg)`
pub(crate) fn evaluate_pauli_product(arg: &Expr) -> Expr {
    let is_pauli = |e: &Expr| e.is_cls(C::Pauli);
    let odd = |e: &Expr| e.is_odd() == Some(true);
    let all = |e: &Expr| -> Vec<Expr> { e.args().iter().map(evaluate_pauli_product).collect() };
    if arg.is_Pow() && is_pauli(arg.arg(0)) {
        return if odd(arg.arg(1)) {
            arg.arg(0).clone()
        } else {
            s::one()
        };
    }
    if arg.is_Add() {
        return add(all(arg));
    }
    if arg.is_cls(C::QuantumTensorProduct) {
        return tensor(&all(arg));
    }
    if !arg.is_Mul() {
        return arg.clone();
    }

    let mut start = arg.clone();
    let mut end = arg.clone();
    while start != end || start == *arg && end == *arg {
        start = end;
        let (coeff, factors) = start.as_coeff_mul();
        let mut sigma_product = s::one();
        let mut com_product = s::one();
        let mut keeper = s::one();
        for el in &factors {
            if is_pauli(el) {
                sigma_product = mul(&sigma_product, el);
            } else if el.is_commutative() != Some(true) {
                if el.is_Pow() && is_pauli(el.arg(0)) {
                    if odd(el.arg(1)) {
                        sigma_product = mul(&sigma_product, el.arg(0));
                    }
                    continue;
                }
                let other = if el.is_cls(C::QuantumTensorProduct) {
                    tensor(&all(el))
                } else {
                    el.clone()
                };
                keeper = mul(&mul(&keeper, &sigma_product), &other);
                sigma_product = s::one();
            } else {
                com_product = com_product * el;
            }
        }
        end = mul(&mul(&mul(&coeff, &keeper), &sigma_product), &com_product);
        if end == *arg {
            break;
        }
    }
    end
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        "sympy.physics.paulialgebra.Pauli" if !args.pos.is_empty() => {
            let [i, label] = args.bind(["i", "label"], 1);
            let i = i.expect("required");
            // i in [1, 2, 3]
            let index = (1..=3).find(|&n| py_eq(&i, &int(n))).unwrap_or(0);
            let label = match &label {
                None => "sigma".to_string(),
                Some(Obj::Str(label)) => label.to_string(),
                Some(_) => crate::error::not_ported("Pauli with a label that is no string"),
            };
            Ok(Obj::Expr(pauli(index, &label)))
        }
        "sympy.physics.paulialgebra.delta" => {
            let [i, j] = args.bind(["i", "j"], 2).map(|o| o.expect("required"));
            Ok(int(i64::from(py_eq(&i, &j))))
        }
        "sympy.physics.paulialgebra.epsilon" => {
            let index = args.bind(["i", "j", "k"], 3).map(|o| {
                let o = o.expect("required");
                (1..=3).find(|&n| py_eq(&o, &int(n))).unwrap_or(0)
            });
            Ok(int(epsilon(index[0], index[1], index[2])))
        }
        "sympy.physics.paulialgebra.evaluate_pauli_product" => {
            let [arg] = args.bind(["arg"], 1);
            let arg = arg.expect("required");
            let arg = match &arg {
                Obj::Expr(e) => e,
                _ => return Ok(arg),
            };
            let v = evaluate_pauli_product(arg);
            // (a Pauli squared gives the Python number)
            let squared = arg.is_Pow() && arg.arg(0).is_cls(C::Pauli);
            Ok(if squared && v.is_cls(C::One) {
                int(1)
            } else {
                Obj::Expr(v)
            })
        }
        _ => Err(args),
    }
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if !is_pauli(obj) || name != "_eval_power" {
        return Err(args);
    }
    let [Obj::Expr(e)] = args.pos.as_slice() else {
        return Err(args);
    };
    // sigma**n is 1 or sigma for a positive integer n
    let even = e.is_Integer() && e.is_positive() == Some(true) && e.is_even() == Some(true);
    if even {
        return Ok(Obj::Expr(s::one()));
    }
    if e.is_Integer() && e.is_positive() == Some(true) {
        return Ok(obj.clone());
    }
    Ok(Obj::None)
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = obj.as_expr()?;
    let (i, label) = index_and_label(e)?;
    Some(match name {
        "i" => int(i),
        "label" => Obj::str(label),
        "name" => Obj::str(e.name()?),
        "args" => Obj::tuple(vec![]),
        _ => {
            let fact = Fact::from_name(name.strip_prefix("is_")?)?;
            e.is(fact).map_or(Obj::None, Obj::Bool)
        }
    })
}

/// The arithmetic of a Pauli with a number or an expression.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !is_pauli(a) && !is_pauli(b) {
        return None;
    }
    let plain = |o: &Obj| match o {
        Obj::Expr(e) => e.is_cls(C::Pauli) || !e.info().area,
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) => true,
        _ => false,
    };
    if !plain(a) || !plain(b) {
        return None;
    }
    let (a, b) = (sympify_expr(a), sympify_expr(b));
    Some(Obj::Expr(match op {
        Kind::Add => ops::add(&a, &b),
        Kind::Sub => ops::sub(&a, &b),
        Kind::Mult => mul(&a, &b),
        Kind::Div => ops::div(&a, &b),
        Kind::Pow => ops::pow(&a, &b),
        _ => return None,
    }))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    match a {
        Obj::Expr(e) if is_pauli(a) && op == Kind::USub => Some(Obj::Expr(ops::neg(e))),
        _ => None,
    }
}

/// `Basic.__eq__`: `_hashable_content` is the index and the label.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if is_pauli(a) || is_pauli(b) => Some(x == y),
        _ => None,
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn products() {
        let [x, y, z] = [1, 2, 3].map(|i| pauli(i, "sigma"));
        assert_eq!(mul(&x, &y), s::imaginary_unit() * &z);
        assert_eq!(mul(&y, &x), s::imaginary_unit() * -1 * &z);
        assert_eq!(mul(&x, &x), s::one());
        assert_eq!(x.powi(3), x);
        assert_eq!(
            evaluate_pauli_product(&(s::imaginary_unit() * &y * &z)),
            -&x
        );
        assert_ne!(x, crate::symbol::symbol("sigma1"));
        assert_eq!(ops::mul(&x, &pauli(2, "sigma")), s::imaginary_unit() * &z);
    }
}
