//! `sympy.functions.special.polynomials`: `chebyshevt` and `chebyshevu`.
//! (The rewrites are in [`super::special::orthogonal`].)

use crate::expr::Expr;
use crate::functions::exponential::argument_index_error;
use crate::functions::factorials::{int, minus_one_to, small, yes};
use crate::functions::{Head, call, conjugate, cos};
use crate::generated::ClassId as C;
use crate::numbers::{number_int, py_eq, s};
use crate::ops;
use crate::polys::specialpolys::{Family, named_poly};

/// The head of `chebyshevt` or `chebyshevu`.
pub struct ChebyshevHead(pub C);

impl ChebyshevHead {
    fn call(&self, n: &Expr, x: &Expr) -> Expr {
        call(self.0, vec![n.clone(), x.clone()])
    }

    /// `cls._eval_at_order(n, x)`: the polynomial in a Dummy, with `x`
    /// substituted.
    fn eval_at_order(&self, n: &Expr, x: &Expr) -> Option<Expr> {
        if !(yes(n.is_integer()) && ops::ge(n, &s::zero()).truthy()) {
            return None;
        }
        let n = small(
            &number_int(n).unwrap_or_else(|| {
                crate::error::raise(
                    crate::error::ErrorKind::TypeError,
                    format!("Cannot convert {n} to int"),
                )
            }),
            "a Chebyshev polynomial",
        );
        let d = crate::symbol::dummy(Some("x"), &[]);
        let family = if self.0 == C::Chebyshevt {
            Family::ChebyshevT
        } else {
            Family::ChebyshevU
        };
        Some(named_poly(n, family, Some(&d), &[]).as_expr().subs(&d, x))
    }
}

/// `chebyshevt(n, x)`.
pub(crate) fn chebyshevt(n: &Expr, x: &Expr) -> Expr {
    ChebyshevHead(C::Chebyshevt).call(n, x)
}

/// `chebyshevu(n, x)`.
pub(crate) fn chebyshevu(n: &Expr, x: &Expr) -> Expr {
    ChebyshevHead(C::Chebyshevu).call(n, x)
}

impl Head for ChebyshevHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (n, x) = (&args[0], &args[1]);
        let first = self.0 == C::Chebyshevt;
        if n.is_Number() {
            // n is a given fixed integer, evaluate into polynomial
            if !yes(n.is_negative()) {
                return self.eval_at_order(n, x);
            }
            if first {
                // T_{-n}(x) == T_n(x)
                return self.eval_at_order(&-n, x);
            }
            // U_{-n}(x)  --->  -U_{n-2}(x)
            if py_eq(n, &s::negative_one()) {
                return Some(s::zero());
            }
            // (`-None` is a TypeError)
            return Some(-self.eval_at_order(&(-n - 2), x).unwrap_or_else(|| {
                crate::error::raise(
                    crate::error::ErrorKind::TypeError,
                    "bad operand type for unary -: 'NoneType'",
                )
            }));
        }
        // T_n(-x)  --->  (-1)**n * T_n(x)
        if x.could_extract_minus_sign() {
            return Some(minus_one_to(n) * self.call(n, &-x));
        }
        if n.could_extract_minus_sign() {
            if first {
                // T_{-n}(x)  --->  T_n(x)
                return Some(self.call(&-n, x));
            }
            // U_{-n}(x)  --->  -U_{n-2}(x)
            let m = -n - 2;
            if !m.could_extract_minus_sign() {
                return Some(-self.call(&m, x));
            }
        }
        // We can evaluate for some special values of x
        if yes(x.is_zero()) {
            return Some(cos(&(s::half() * s::pi() * n)));
        }
        if py_eq(x, &s::one()) {
            return Some(if first { s::one() } else { s::one() + n });
        } else if x.is_cls(C::Infinity) {
            return Some(s::infinity());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        // (argindex 1: diff wrt n)
        if argindex != 2 {
            argument_index_error(e, argindex);
        }
        let (n, x) = (e.arg(0), e.arg(1));
        if self.0 == C::Chebyshevt {
            return n * chebyshevu(&(n - 1), x);
        }
        let n1 = n + 1;
        (&n1 * chebyshevt(&n1, x) - x * chebyshevu(n, x)) / (ops::pow(x, &int(2)) - 1)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(self.call(e.arg(0), &conjugate(e.arg(1))))
    }
}
