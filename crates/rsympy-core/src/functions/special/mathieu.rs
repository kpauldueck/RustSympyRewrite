//! `sympy.functions.special.mathieu_functions`.

use super::*;
use crate::functions::{Head, conjugate, cos, sin};

/// `MathieuBase._eval_conjugate`.
fn mathieu_conjugate(e: &Expr) -> Option<Expr> {
    Some(call(e.cls(), e.args().iter().map(conjugate).collect()))
}

constructors! {
    /// `mathieus(a, q, z)`.
    mathieus(a, q, z) => Mathieus;
    /// `mathieuc(a, q, z)`.
    mathieuc(a, q, z) => Mathieuc;
    /// `mathieusprime(a, q, z)`.
    mathieusprime(a, q, z) => Mathieusprime;
    /// `mathieucprime(a, q, z)`.
    mathieucprime(a, q, z) => Mathieucprime;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Mathieus => &MathieusHead,
        C::Mathieuc => &MathieucHead,
        C::Mathieusprime => &MathieusprimeHead,
        C::Mathieucprime => &MathieucprimeHead,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// mathieus

/// The head of `mathieus`.
pub struct MathieusHead;

impl Head for MathieusHead {
    fn class_id(&self) -> C {
        C::Mathieus
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        mathieu_conjugate(e)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (a, q, z) = (e.arg(0), e.arg(1), e.arg(2));
            mathieusprime(a, q, z)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let a = &args[0];
        let q = &args[1];
        let z = &args[2];
        if q.is_Number() && yes(q.is_zero()) {
            return Some(sin(&(sqrt(a) * z)));
        }
        if z.could_extract_minus_sign() {
            return Some(-call(C::Mathieus, vec![a.clone(), q.clone(), -z]));
        }
        None
    }
}

// ---------------------------------------------------------------------------
// mathieuc

/// The head of `mathieuc`.
pub struct MathieucHead;

impl Head for MathieucHead {
    fn class_id(&self) -> C {
        C::Mathieuc
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        mathieu_conjugate(e)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (a, q, z) = (e.arg(0), e.arg(1), e.arg(2));
            mathieucprime(a, q, z)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let a = &args[0];
        let q = &args[1];
        let z = &args[2];
        if q.is_Number() && yes(q.is_zero()) {
            return Some(cos(&(sqrt(a) * z)));
        }
        if z.could_extract_minus_sign() {
            return Some(call(C::Mathieuc, vec![a.clone(), q.clone(), -z]));
        }
        None
    }
}

// ---------------------------------------------------------------------------
// mathieusprime

/// The head of `mathieusprime`.
pub struct MathieusprimeHead;

impl Head for MathieusprimeHead {
    fn class_id(&self) -> C {
        C::Mathieusprime
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        mathieu_conjugate(e)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (a, q, z) = (e.arg(0), e.arg(1), e.arg(2));
            (int(2) * q * cos(&(int(2) * z)) - a) * mathieus(a, q, z)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let a = &args[0];
        let q = &args[1];
        let z = &args[2];
        if q.is_Number() && yes(q.is_zero()) {
            return Some(sqrt(a) * cos(&(sqrt(a) * z)));
        }
        if z.could_extract_minus_sign() {
            return Some(call(C::Mathieusprime, vec![a.clone(), q.clone(), -z]));
        }
        None
    }
}

// ---------------------------------------------------------------------------
// mathieucprime

/// The head of `mathieucprime`.
pub struct MathieucprimeHead;

impl Head for MathieucprimeHead {
    fn class_id(&self) -> C {
        C::Mathieucprime
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        mathieu_conjugate(e)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (a, q, z) = (e.arg(0), e.arg(1), e.arg(2));
            (int(2) * q * cos(&(int(2) * z)) - a) * mathieuc(a, q, z)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let a = &args[0];
        let q = &args[1];
        let z = &args[2];
        if q.is_Number() && yes(q.is_zero()) {
            return Some(-sqrt(a) * sin(&(sqrt(a) * z)));
        }
        if z.could_extract_minus_sign() {
            return Some(-call(C::Mathieucprime, vec![a.clone(), q.clone(), -z]));
        }
        None
    }
}
