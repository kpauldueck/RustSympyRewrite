//! `sympy.liealgebras`: the simple Lie algebras, their roots and Weyl
//! groups, on plain data.
//!
//! | module | SymPy source |
//! |---|---|
//! | [`cartan_type`] | `cartan_type`, `type_a` ... `type_g`, `cartan_matrix`, `dynkin_diagram` |
//! | [`root_system`] | `root_system` |
//! | [`weyl_group`] | `weyl_group` |

pub mod cartan_type;
pub mod root_system;
pub(crate) mod routes;
pub mod weyl_group;

use rsympy_num::Int;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::{self, py_eq};
use crate::ops;

/// An entry of a root: SymPy has Python ints, floats and Rationals there.
#[derive(Clone, Debug)]
pub enum Coef {
    Int(Int),
    Float(f64),
    Expr(Expr),
}

impl Coef {
    pub fn int(i: i64) -> Coef {
        Coef::Int(Int::from(i))
    }

    /// `_sympify(self)`.
    pub fn to_expr(&self) -> Expr {
        match self {
            Coef::Int(i) => Expr::integer(i.clone()),
            Coef::Float(x) => numbers::float_from_f64(*x),
            Coef::Expr(e) => e.clone(),
        }
    }

    /// `self + other`.
    pub fn add(&self, other: &Coef) -> Coef {
        let float = |i: &Int| {
            i.to_f64().unwrap_or_else(|| {
                raise(
                    ErrorKind::OverflowError,
                    "int too large to convert to float",
                )
            })
        };
        match (self, other) {
            (Coef::Int(a), Coef::Int(b)) => Coef::Int(a + b),
            (Coef::Int(a), Coef::Float(b)) | (Coef::Float(b), Coef::Int(a)) => {
                Coef::Float(float(a) + b)
            }
            (Coef::Float(a), Coef::Float(b)) => Coef::Float(a + b),
            _ => Coef::Expr(ops::add(&self.to_expr(), &other.to_expr())),
        }
    }

    /// `-self`.
    pub fn neg(&self) -> Coef {
        match self {
            Coef::Int(i) => Coef::Int(-i),
            Coef::Float(x) => Coef::Float(-x),
            Coef::Expr(e) => Coef::Expr(ops::neg(e)),
        }
    }
}

/// Python's `==`.
impl PartialEq for Coef {
    fn eq(&self, other: &Coef) -> bool {
        match (self, other) {
            (Coef::Int(a), Coef::Int(b)) => a == b,
            (Coef::Float(a), Coef::Float(b)) => a == b,
            (Coef::Int(a), Coef::Float(b)) | (Coef::Float(b), Coef::Int(a)) => {
                Int::from_f64_trunc(*b).is_some_and(|i| i == *a) && b.fract() == 0.0
            }
            _ => py_eq(&self.to_expr(), &other.to_expr()),
        }
    }
}

/// A root: a vector.
pub type Root = Vec<Coef>;

/// `list[i]`'s place in a list of `n` items.
pub(crate) fn place(n: usize, i: i64) -> usize {
    let j = if i < 0 { i + n as i64 } else { i };
    match usize::try_from(j) {
        Ok(j) if j < n => j,
        _ => raise(ErrorKind::IndexError, "list index out of range"),
    }
}
