//! `numpy.dtype`: the types of the items of an array, and which type two of
//! them have in common.

use crate::{Error, Result};

/// The type of an array's items.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DType {
    Bool,
    /// A signed integer of this many bits: 8, 16, 32 or 64.
    Int(u8),
    /// An unsigned integer.
    UInt(u8),
    /// 16, 32 or 64 bits.
    Float(u8),
    /// 64 or 128 bits.
    Complex(u8),
    /// Objects of the program that uses the array.
    Object,
}

pub const INT64: DType = DType::Int(64);
pub const FLOAT64: DType = DType::Float(64);
pub const COMPLEX128: DType = DType::Complex(128);

impl DType {
    /// `dtype.name`.
    pub fn name(self) -> &'static str {
        match self {
            DType::Bool => "bool",
            DType::Int(8) => "int8",
            DType::Int(16) => "int16",
            DType::Int(32) => "int32",
            DType::Int(_) => "int64",
            DType::UInt(8) => "uint8",
            DType::UInt(16) => "uint16",
            DType::UInt(32) => "uint32",
            DType::UInt(_) => "uint64",
            DType::Float(16) => "float16",
            DType::Float(32) => "float32",
            DType::Float(_) => "float64",
            DType::Complex(64) => "complex64",
            DType::Complex(_) => "complex128",
            DType::Object => "object",
        }
    }

    /// `numpy.dtype(name)`: the names of the types, of Python's own, and the
    /// codes of one letter.
    pub fn from_name(name: &str) -> Option<DType> {
        Some(match name.trim_start_matches(['<', '=', '|']) {
            "bool" | "bool_" | "?" | "b1" => DType::Bool,
            "int8" | "byte" | "b" | "i1" => DType::Int(8),
            "int16" | "short" | "h" | "i2" => DType::Int(16),
            "int32" | "intc" | "i" | "i4" => DType::Int(32),
            "int64" | "int" | "int_" | "intp" | "long" | "longlong" | "l" | "q" | "i8" => INT64,
            "uint8" | "ubyte" | "B" | "u1" => DType::UInt(8),
            "uint16" | "ushort" | "H" | "u2" => DType::UInt(16),
            "uint32" | "uintc" | "I" | "u4" => DType::UInt(32),
            "uint64" | "uint" | "uintp" | "ulong" | "ulonglong" | "L" | "Q" | "u8" => {
                DType::UInt(64)
            }
            "float16" | "half" | "e" | "f2" => DType::Float(16),
            "float32" | "single" | "f" | "f4" => DType::Float(32),
            "float64" | "float" | "double" | "d" | "f8" => FLOAT64,
            "complex64" | "csingle" | "F" | "c8" => DType::Complex(64),
            "complex128" | "complex" | "cdouble" | "D" | "c16" => COMPLEX128,
            "object" | "object_" | "O" => DType::Object,
            _ => return None,
        })
    }

    /// `dtype.kind`.
    pub fn kind(self) -> char {
        match self {
            DType::Bool => 'b',
            DType::Int(_) => 'i',
            DType::UInt(_) => 'u',
            DType::Float(_) => 'f',
            DType::Complex(_) => 'c',
            DType::Object => 'O',
        }
    }

    /// `dtype.itemsize`.
    pub fn itemsize(self) -> usize {
        match self {
            DType::Bool => 1,
            DType::Int(b) | DType::UInt(b) | DType::Float(b) | DType::Complex(b) => {
                usize::from(b) / 8
            }
            DType::Object => 8,
        }
    }

    pub fn is_integer(self) -> bool {
        matches!(self, DType::Int(_) | DType::UInt(_))
    }

    pub fn is_inexact(self) -> bool {
        matches!(self, DType::Float(_) | DType::Complex(_))
    }

    /// The type of the real and imaginary parts.
    pub fn real(self) -> DType {
        match self {
            DType::Complex(b) => DType::Float(b / 2),
            t => t,
        }
    }

    /// The floating type that `sin` and the like use for items of this type.
    pub fn floating(self) -> DType {
        match self {
            DType::Bool | DType::Int(8) | DType::UInt(8) => DType::Float(16),
            DType::Int(16) | DType::UInt(16) => DType::Float(32),
            DType::Int(_) | DType::UInt(_) => FLOAT64,
            t => t,
        }
    }

    /// `numpy.promote_types(self, other)`.
    pub fn promote(self, other: DType) -> DType {
        use DType::*;
        // (the smallest float that has all of an integer type)
        let room = |t: DType| match t {
            Bool | Int(8) | UInt(8) => 16,
            Int(16) | UInt(16) => 32,
            Int(_) | UInt(_) => 64,
            Float(b) => b,
            Complex(b) => b / 2,
            Object => unreachable!("handled before"),
        };
        match (self, other) {
            (a, b) if a == b => a,
            (Object, _) | (_, Object) => Object,
            (Bool, t) | (t, Bool) => t,
            (Complex(_), _) | (_, Complex(_)) => Complex(2 * room(self).max(room(other)).max(32)),
            (Float(_), _) | (_, Float(_)) => Float(room(self).max(room(other))),
            (Int(a), Int(b)) => Int(a.max(b)),
            (UInt(a), UInt(b)) => UInt(a.max(b)),
            (Int(a), UInt(b)) | (UInt(b), Int(a)) => match b {
                64 => FLOAT64,
                _ => Int(a.max(b * 2)),
            },
        }
    }

    /// The type an operation of this type and one of Python's own numbers has
    /// (`other` is `int64`, `float64` or `complex128`): numpy keeps its own
    /// type unless the number is of a higher kind.
    pub fn promote_python(self, other: DType) -> DType {
        use DType::*;
        match (self, other) {
            (Object, _) | (_, Object) => Object,
            (t, Bool) => t,
            (Bool, t) => t,
            (t, Int(_)) => t,
            (Int(_) | UInt(_), Float(_)) => FLOAT64,
            (Int(_) | UInt(_), Complex(_)) => COMPLEX128,
            (t @ (Float(_) | Complex(_)), Float(_)) => t,
            (Float(b), Complex(_)) => Complex((2 * b).max(64)),
            (t, _) => t,
        }
    }

    /// `x` as this floating type has it.
    pub fn round(self, x: f64) -> f64 {
        match self {
            DType::Float(16) => half(x),
            DType::Float(32) | DType::Complex(64) => f64::from(x as f32),
            _ => x,
        }
    }

    /// The low bits of `x`, as an integer of this type has them.
    pub fn wrap(self, x: i64) -> i64 {
        match self {
            DType::Int(8) => i64::from(x as i8),
            DType::Int(16) => i64::from(x as i16),
            DType::Int(32) => i64::from(x as i32),
            DType::UInt(8) => i64::from(x as u8),
            DType::UInt(16) => i64::from(x as u16),
            DType::UInt(32) => i64::from(x as u32),
            // (a uint64 is kept as the int64 of the same bits)
            _ => x,
        }
    }

    /// The smallest and the largest integer of this type.
    pub fn limits(self) -> Option<(i128, i128)> {
        match self {
            DType::Int(b) => Some((-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1)),
            DType::UInt(b) => Some((0, (1i128 << b) - 1)),
            _ => None,
        }
    }

    /// The integer that the kept number `x` stands for.
    pub fn int_value(self, x: i64) -> i128 {
        match self {
            DType::UInt(64) => i128::from(x as u64),
            _ => i128::from(x),
        }
    }

    /// Python's `x` as an integer of this type.
    pub fn check(self, x: i128) -> Result<i64> {
        match self.limits() {
            Some((low, high)) if x < low || x > high => Err(Error::overflow(format!(
                "Python integer {x} out of bounds for {}",
                self.name()
            ))),
            _ => Ok(x as i64),
        }
    }
}

/// The nearest number of half precision (10 bits after the first, exponents
/// from -14 to 15), to even where two are as near.
fn half(x: f64) -> f64 {
    let a = x.abs();
    if a == 0.0 || !a.is_finite() {
        return x;
    }
    // (halfway to the next power of two is even up there)
    if a >= 65520.0 {
        return f64::INFINITY.copysign(x);
    }
    let exponent = ((a.to_bits() >> 52) as i32 - 1023).max(-14);
    let unit = 2f64.powi(exponent - 10);
    ((a / unit).round_ties_even() * unit).copysign(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn halves() {
        for (x, h) in [
            (0.1, 0.0999755859375),
            (1.0 / 3.0, 0.333251953125),
            (65519.0, 65504.0),
            (65520.0, f64::INFINITY),
            (6e-8, 5.960464477539063e-08),
            (2e-8, 0.0),
            (-2049.0, -2048.0),
        ] {
            assert_eq!(DType::Float(16).round(x), h, "{x}");
        }
    }
}
