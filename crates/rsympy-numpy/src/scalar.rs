//! One item of an array.

use crate::cmath::C;
use crate::{DType, Error, Result};

/// One number, without the size of its type.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Scalar {
    Bool(bool),
    Int(i128),
    Float(f64),
    Complex(C),
}

impl Scalar {
    /// The type that Python's number has in numpy.
    pub fn dtype(self) -> DType {
        match self {
            Scalar::Bool(_) => DType::Bool,
            Scalar::Int(n) if n > i128::from(i64::MAX) => DType::UInt(64),
            Scalar::Int(_) => crate::INT64,
            Scalar::Float(_) => crate::FLOAT64,
            Scalar::Complex(_) => crate::COMPLEX128,
        }
    }

    /// The real part.
    pub fn float(self) -> f64 {
        match self {
            Scalar::Bool(b) => f64::from(b),
            Scalar::Int(n) => n as f64,
            Scalar::Float(x) => x,
            Scalar::Complex(z) => z.0,
        }
    }

    pub fn complex(self) -> C {
        match self {
            Scalar::Complex(z) => z,
            x => (x.float(), 0.0),
        }
    }

    pub fn truthy(self) -> bool {
        match self {
            Scalar::Bool(b) => b,
            Scalar::Int(n) => n != 0,
            Scalar::Float(x) => x != 0.0,
            Scalar::Complex(z) => z != (0.0, 0.0),
        }
    }
}

/// What the items of an array of `object`s can do. The operators are
/// Python's; one that raises an exception may do so in the caller's way (a
/// panic) or as an [`Error`].
pub trait Object: Clone {
    /// Python's own number.
    fn from_scalar(x: Scalar) -> Self;

    /// `float(self)`, `int(self)`, `complex(self)`, `bool(self)`, as `to` says.
    fn to_scalar(&self, to: DType) -> Result<Scalar>;

    /// `self op other`: `op` is the name of the function of numpy's (`add`,
    /// `less`, ...).
    fn binary(op: &str, a: &Self, b: &Self) -> Result<Self>;

    /// `-self`, `abs(self)`, and `self.sin()` for the other names.
    fn unary(op: &str, a: &Self) -> Result<Self>;

    fn truthy(&self) -> bool;

    fn repr(&self) -> String;

    fn str(&self) -> String;
}

/// The items of no array.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum NoObject {}

impl Object for NoObject {
    fn from_scalar(_: Scalar) -> Self {
        panic!("an array of objects in a program that has none")
    }

    fn to_scalar(&self, _: DType) -> Result<Scalar> {
        match *self {}
    }

    fn binary(_: &str, a: &Self, _: &Self) -> Result<Self> {
        match *a {}
    }

    fn unary(_: &str, a: &Self) -> Result<Self> {
        match *a {}
    }

    fn truthy(&self) -> bool {
        match *self {}
    }

    fn repr(&self) -> String {
        match *self {}
    }

    fn str(&self) -> String {
        match *self {}
    }
}

impl DType {
    /// `x` as this type has it. `python`: a number of Python's own, which has
    /// to fit into an integer type.
    pub fn cast(self, x: Scalar, python: bool) -> Result<Scalar> {
        Ok(match self {
            DType::Bool => Scalar::Bool(x.truthy()),
            DType::Int(_) | DType::UInt(_) => match x {
                Scalar::Bool(b) => Scalar::Int(i128::from(b)),
                Scalar::Int(n) if python => Scalar::Int(self.int_value(self.check(n)?)),
                Scalar::Int(n) => Scalar::Int(self.int_value(self.wrap(n as i64))),
                Scalar::Complex(_) if python => {
                    return Err(Error::type_error(
                        "int() argument must be a string, a bytes-like object or a real number, not 'complex'",
                    ));
                }
                x => {
                    let x = x.float();
                    if python && x.is_nan() {
                        return Err(Error::value("cannot convert float NaN to integer"));
                    }
                    if python && x.is_infinite() {
                        return Err(Error::overflow("cannot convert float infinity to integer"));
                    }
                    // (the processor gives the smallest for what does not fit)
                    let n = match self {
                        DType::UInt(64) if x >= 9.3e18 => x as u64 as i64,
                        _ if x.is_nan() || x.abs() >= 9_223_372_036_854_775_808.0 => i64::MIN,
                        _ => x as i64,
                    };
                    Scalar::Int(self.int_value(self.wrap(n)))
                }
            },
            DType::Float(_) => match x {
                Scalar::Complex(_) if python => {
                    return Err(Error::type_error(
                        "float() argument must be a string or a real number, not 'complex'",
                    ));
                }
                x => Scalar::Float(self.round(x.float())),
            },
            DType::Complex(_) => {
                let (a, b) = x.complex();
                Scalar::Complex((self.round(a), self.round(b)))
            }
            DType::Object => x,
        })
    }
}
