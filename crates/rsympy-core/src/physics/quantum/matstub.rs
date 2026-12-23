//! Dense matrices, until the branch that has them is merged: this has the
//! names of `crate::matrices` and `crate::parsing::matobj` that this package
//! uses, and none can be made. Then delete this file and import those.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::Obj;

/// Never made.
#[derive(Clone, PartialEq)]
pub(crate) struct Mat;

pub(crate) enum MatClass {
    Dense,
}

fn missing(what: &str) -> ! {
    not_ported(format!("matrices: {what}"))
}

#[allow(clippy::unused_self, clippy::len_without_is_empty)]
impl Mat {
    pub fn new(_: MatClass, _: usize, _: usize, _: Vec<Expr>) -> Mat {
        missing("Matrix")
    }
    pub fn rows(&self) -> usize {
        missing("a method")
    }
    pub fn cols(&self) -> usize {
        missing("a method")
    }
    pub fn shape(&self) -> (usize, usize) {
        missing("a method")
    }
    pub fn get(&self, _: usize, _: usize) -> Expr {
        missing("a method")
    }
    pub fn set(&mut self, _: usize, _: usize, _: Expr) {
        missing("a method")
    }
    pub fn nth(&self, _: usize) -> Expr {
        missing("a method")
    }
    pub fn flat(&self) -> Vec<Expr> {
        missing("a method")
    }
    pub fn add(&self, _: &Mat) -> Mat {
        missing("a method")
    }
    pub fn sub(&self, _: &Mat) -> Mat {
        missing("a method")
    }
    pub fn len(&self) -> usize {
        missing("a method")
    }
    pub fn as_immutable(&self) -> Mat {
        missing("a method")
    }
    pub fn to_expr(&self) -> Expr {
        missing("a method")
    }
    pub fn matmul(&self, _: &Mat) -> Mat {
        missing("a method")
    }
    pub fn scalar_mul(&self, _: &Expr) -> Mat {
        missing("a method")
    }
    pub fn trace(&self) -> Expr {
        missing("a method")
    }
    pub fn adjoint(&self) -> Mat {
        missing("a method")
    }
    pub fn normalized(&self) -> Mat {
        missing("a method")
    }
    pub fn is_diagonal(&self) -> Option<bool> {
        missing("a method")
    }
}

pub(crate) mod special {
    use super::{Mat, MatClass, missing};
    pub fn zeros(_: MatClass, _: usize, _: usize) -> Mat {
        missing("zeros")
    }
    pub fn eye(_: MatClass, _: usize, _: usize) -> Mat {
        missing("eye")
    }
}

pub(crate) fn matrix_kronecker_product(_: &[Mat]) -> Mat {
    missing("matrix_kronecker_product")
}

/// The matrix an object is.
pub(crate) fn matrix(_: &Obj) -> Option<Mat> {
    None
}

pub(crate) fn wrap(m: Mat) -> Obj {
    let _ = m;
    missing("an object")
}
