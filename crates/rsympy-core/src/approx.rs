//! Certified floating-point values of simple real numbers.
//!
//! `Basic.is_comparable` and `RoundFunction.eval` ask `core.evalf` a
//! question with a robust answer: is this real number nonzero, and what is
//! its integer part? For numbers built from rationals, constants, powers,
//! sums, products and elementary functions a double with an error bound
//! settles it, whenever the bound excludes the borderline. Where it does
//! not, [`approx`] or its caller gives no answer (and the caller raises
//! `NotPortedYet`), so nothing is ever guessed.

use rsympy_num::Int;

use crate::expr::Expr;
use crate::generated::ClassId as C;

/// A double and a bound on its absolute error.
#[derive(Clone, Copy, Debug)]
pub struct Approx {
    pub value: f64,
    pub error: f64,
}

/// Relative error allowed for one rounded library operation.
const ULP: f64 = 4e-16;

impl Approx {
    fn exact(value: f64) -> Approx {
        Approx { value, error: 0.0 }
    }

    /// `value`, with the propagated error plus one rounding.
    fn new(value: f64, error: f64) -> Option<Approx> {
        let error = error * 1.01 + value.abs() * ULP;
        (value.is_finite() && error.is_finite() && value.abs() < 1e200)
            .then_some(Approx { value, error })
    }

    /// Whether the number is certainly not zero (by a wide margin).
    pub fn is_nonzero(self) -> bool {
        self.value.abs() > 4.0 * self.error && self.value.abs() > 1e-200
    }

    /// `floor(self)`, when the bound decides it.
    pub fn floor(self) -> Option<Int> {
        let (lo, hi) = (
            (self.value - 4.0 * self.error).floor(),
            (self.value + 4.0 * self.error).floor(),
        );
        (lo == hi && lo.abs() < 1e15).then(|| Int::from(lo as i64))
    }
}

/// The value of `e`, a real number built from the classes named above, all
/// of whose parts are real (so that `as_real_imag` gives `(e, 0)`).
pub fn approx(e: &Expr) -> Option<Approx> {
    if e.is_extended_real() != Some(true) {
        return None;
    }
    let args = |f: &dyn Fn(f64, f64) -> (f64, f64)| {
        let a = approx(e.arg(0))?;
        let (value, error) = f(a.value, a.error);
        Approx::new(value, error + 1e-16)
    };
    match e.cls() {
        C::Integer | C::Zero | C::One | C::NegativeOne | C::Rational | C::Half => {
            Approx::new(crate::numbers::number_float(e), 0.0)
        }
        C::Float => {
            let (_, prec) = e.as_float()?;
            if prec < 53 {
                return None;
            }
            Approx::new(crate::numbers::number_float(e), 0.0)
        }
        C::Pi => Some(Approx::new(std::f64::consts::PI, 0.0)?),
        C::Exp1 => Some(Approx::new(std::f64::consts::E, 0.0)?),
        C::GoldenRatio => Approx::new(1.618_033_988_749_895, 0.0),
        C::EulerGamma => Approx::new(0.577_215_664_901_532_9, 0.0),
        C::Catalan => Approx::new(0.915_965_594_177_219, 0.0),
        C::Add => {
            let mut sum = Approx::exact(0.0);
            for a in e.args() {
                let a = approx(a)?;
                sum = Approx::new(sum.value + a.value, sum.error + a.error)?;
            }
            Some(sum)
        }
        C::Mul => {
            let mut product = Approx::exact(1.0);
            for a in e.args() {
                let a = approx(a)?;
                product = Approx::new(
                    product.value * a.value,
                    product.error * (a.value.abs() + a.error) + product.value.abs() * a.error,
                )?;
            }
            Some(product)
        }
        C::Pow | C::Exp => {
            let (b, x) = if e.is_cls(C::Exp) {
                (approx(&crate::numbers::s::exp1())?, approx(e.arg(0))?)
            } else {
                (approx(e.arg(0))?, approx(e.arg(1))?)
            };
            if !b.is_nonzero() {
                return None;
            }
            if b.value < 0.0 {
                if !e.arg(1).is_Integer() {
                    return None;
                }
            } else if !e.is_cls(C::Exp) && e.arg(0).is_positive() != Some(true) {
                return None;
            }
            let ln = b.value.abs().ln();
            let value = b.value.powf(x.value);
            let relative = x.value.abs() * b.error / (b.value.abs() - b.error)
                + (ln.abs() + 1.0) * x.error
                + ULP * (1.0 + (x.value * ln).abs());
            if relative > 1e-3 {
                return None;
            }
            Approx::new(value, value.abs() * relative)
        }
        C::Log => {
            if e.args().len() != 1 || e.arg(0).is_positive() != Some(true) {
                return None;
            }
            let a = approx(e.arg(0))?;
            if !a.is_nonzero() {
                return None;
            }
            Approx::new(a.value.ln(), a.error / (a.value - a.error) + 1e-16)
        }
        C::Sin | C::Cos => {
            let a = approx(e.arg(0))?;
            if a.value.abs() > 1e6 {
                return None;
            }
            let v = if e.is_cls(C::Sin) {
                a.value.sin()
            } else {
                a.value.cos()
            };
            Approx::new(v, a.error + 1e-16)
        }
        C::Atan => args(&|v, err| (v.atan(), err)),
        C::Abs => args(&|v, err| (v.abs(), err)),
        _ => None,
    }
}
