//! The part of NumPy that SymPy and its tests work with, in Rust alone:
//! arrays of any number of dimensions with views, broadcasting and numpy's
//! types, the functions on them, a little linear algebra, and numpy's random
//! numbers.
//!
//! Numbers are worked out one by one in numpy's order, with the C library's
//! functions, so they agree with numpy to the last bit wherever numpy itself
//! does not choose its code by the processor. Where it does (its own `exp`,
//! `sin`, ... for vectors, and everything that BLAS and LAPACK add up), the
//! last digits can differ, as they do between two computers with numpy.
//!
//! An array of `object`s holds values of a type of the caller's, which
//! implements [`Object`]; [`NoObject`] is for programs that need none.
//!
//! NumPy's own source (BSD licence, Copyright (c) 2005-2025, NumPy Developers)
//! was the model for the formulas and the text of arrays.

mod array;
pub mod cmath;
mod create;
mod dtype;
mod format;
mod index;
pub mod libm;
pub mod linalg;
pub mod random;
mod reduce;
mod room;
mod scalar;
mod svd;
mod ufunc;
mod ziggurat;

pub use array::{Buf, NdArray, broadcast_shapes};
pub use create::*;
pub use dtype::{COMPLEX128, DType, FLOAT64, INT64};
pub use format::{SETTINGS, Settings, float_text, set_settings, settings};
pub use index::{Got, Index};
pub use reduce::*;
pub use room::total;
pub use scalar::{NoObject, Object, Scalar};
pub use ufunc::{
    OnFloats, Operand, apply, apply_scalars, is_ufunc, makes_floats, number_of_arguments,
    on_floats, outer, reduce_items,
};

/// The class of Python's exceptions that numpy raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    Type,
    Value,
    Index,
    Overflow,
    /// `numpy.linalg.LinAlgError`, which is a `ValueError`.
    LinAlg,
    /// `numpy.exceptions.AxisError`, a `ValueError` and an `IndexError`.
    Axis,
    /// NumPy can do it, this crate cannot yet.
    NotPorted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub kind: ErrorKind,
    pub message: String,
}

impl Error {
    pub fn new(kind: ErrorKind, message: impl Into<String>) -> Error {
        Error {
            kind,
            message: message.into(),
        }
    }

    pub fn type_error(m: impl Into<String>) -> Error {
        Error::new(ErrorKind::Type, m)
    }

    pub fn value(m: impl Into<String>) -> Error {
        Error::new(ErrorKind::Value, m)
    }

    pub fn index(m: impl Into<String>) -> Error {
        Error::new(ErrorKind::Index, m)
    }

    pub fn overflow(m: impl Into<String>) -> Error {
        Error::new(ErrorKind::Overflow, m)
    }

    pub fn not_ported(m: impl Into<String>) -> Error {
        Error::new(ErrorKind::NotPorted, m)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}: {}", self.kind, self.message)
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;
