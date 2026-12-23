//! `sympy.functions.elementary.miscellaneous`: `IdentityFunction` (`Id`),
//! `sqrt`, `cbrt`, `root`, `real_root` and `Rem`. `Min` and `Max` are in
//! [`super::minmax`].

use std::sync::LazyLock;

use crate::basic::{Transform, xreplace_with};
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::functions::{Head, abs, im, mod_, sign};
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, or};
use crate::numbers::s;
use crate::ops;
use crate::power::{pow, pow_with};
use crate::relational::equality;

/// `IdentityFunction._symbol`: `Dummy('x')`, made once when SymPy imports
/// the module. Its index is random in SymPy, so it must not appear in any
/// result the oracle compares; it only has to differ from every other
/// Dummy's.
static ID_SYMBOL: LazyLock<Expr> =
    LazyLock::new(|| crate::symbol::dummy_with_index("x", (i64::MAX - 1) as u64, &[]));

/// `S.IdentityFunction`: `Basic.__new__(IdentityFunction)`, with no args.
static IDENTITY: LazyLock<Expr> =
    LazyLock::new(|| Expr::make(C::IdentityFunction, Data::None, vec![]));

/// `S.IdentityFunction` (`Id`).
pub fn identity_function() -> Expr {
    IDENTITY.clone()
}

/// `IdentityFunction._symbol`.
pub fn identity_symbol() -> Expr {
    ID_SYMBOL.clone()
}

/// `IdentityFunction.signature`: `Tuple(self._symbol)`.
pub fn identity_signature() -> Expr {
    crate::construct::raw(C::Tuple, vec![identity_symbol()])
}

/// `IdentityFunction.expr`: `self._symbol`.
pub fn identity_expr() -> Expr {
    identity_symbol()
}

// ---------------------------------------------------------------------------
// roots

/// `Pow(b, e, evaluate=evaluate)`.
fn pow_eval(b: &Expr, e: &Expr, evaluate: Option<bool>) -> Expr {
    pow_with(b, e, evaluate.unwrap_or_else(ctx::evaluate))
}

/// `Mul(a, b, evaluate=evaluate)`.
fn mul_eval(a: Expr, b: Expr, evaluate: Option<bool>) -> Expr {
    crate::mul::mul_with(vec![a, b], evaluate.unwrap_or_else(ctx::evaluate))
}

/// `sqrt(arg, evaluate=evaluate)`.
pub fn sqrt(arg: &Expr, evaluate: Option<bool>) -> Expr {
    pow_eval(arg, &s::half(), evaluate)
}

/// `cbrt(arg, evaluate=evaluate)`.
pub fn cbrt(arg: &Expr, evaluate: Option<bool>) -> Expr {
    pow_eval(arg, &Expr::rational(1, 3), evaluate)
}

/// `root(arg, n, k, evaluate=evaluate)`: the `k`-th `n`-th root of `arg`.
pub fn root(arg: &Expr, n: &Expr, k: &Expr, evaluate: Option<bool>) -> Expr {
    let inverse = ops::div(&s::one(), n);
    if k.truthy() {
        let turns = ops::div(&ops::mul(&Expr::integer(2), k), n);
        return mul_eval(
            pow_eval(arg, &inverse, evaluate),
            pow(&s::negative_one(), &turns),
            evaluate,
        );
    }
    pow_eval(arg, &inverse, evaluate)
}

/// `real_root(arg, n, evaluate=evaluate)`: the real `n`-th root of `arg`
/// if possible; with no `n`, `arg` with the principal roots of negative
/// numbers made real where the index is odd.
pub fn real_root(arg: &Expr, n: Option<&Expr>, evaluate: Option<bool>) -> Expr {
    if let Some(n) = n {
        let zero = s::zero();
        let principal = || root(arg, n, &zero, evaluate);
        return super::piecewise::piecewise(vec![
            (
                principal(),
                or(vec![
                    equality(n, &s::one()),
                    equality(n, &s::negative_one()),
                ]),
            ),
            (
                mul_eval(sign(arg), root(&abs(arg), n, &zero, evaluate), evaluate),
                and(vec![
                    equality(&im(arg), &zero),
                    equality(&mod_(n, &Expr::integer(2)), &s::one()),
                ]),
            ),
            (principal(), s::true_()),
        ]);
    }
    let n1pow = Transform {
        transform: &|x| ops::neg(&pow(&ops::neg(x.arg(0)), x.arg(1))),
        filter: &|x| {
            x.is_Pow()
                && x.arg(0).is_negative() == Some(true)
                && x.arg(1).is_Rational()
                && x.arg(1).p().is_one()
                && x.arg(1).q().is_odd()
        },
    };
    xreplace_with(arg, &n1pow)
}

// ---------------------------------------------------------------------------
// Rem

/// The head of `Rem`.
pub struct RemHead;

impl Head for RemHead {
    fn class_id(&self) -> C {
        C::Rem
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (p, q) = (&args[0], &args[1]);
        if q.is_zero() == Some(true) {
            raise(ErrorKind::ZeroDivisionError, "Division by zero");
        }
        if p.is_cls(C::NaN)
            || q.is_cls(C::NaN)
            || p.is_finite() == Some(false)
            || q.is_finite() == Some(false)
        {
            return Some(s::nan());
        }
        if p.is_cls(C::Zero)
            || p == q
            || *p == ops::neg(q)
            || (p.is_integer() == Some(true) && *q == s::one())
        {
            return Some(s::zero());
        }
        if q.is_Number() && p.is_Number() {
            // p - Integer(p/q)*q
            let n = crate::numbers::number_int(&ops::div(p, q))
                .unwrap_or_else(|| raise(ErrorKind::ValueError, "cannot convert to an integer"));
            return Some(ops::sub(p, &ops::mul(&Expr::integer(n), q)));
        }
        None
    }
}
