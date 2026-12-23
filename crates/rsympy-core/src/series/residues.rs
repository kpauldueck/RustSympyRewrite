//! `sympy.series.residues`.

use crate::basic::Pattern;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::py_ge;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::series::protocol;
use crate::simptools::collect;

/// `residue(expr, x, x0)`: the coefficient of `1/(x - x0)` in the series of
/// `expr` about `x = x0`.
pub fn residue(expr: &Expr, x: &Expr, x0: &Expr) -> Expr {
    let zero = s::zero();
    let mut expr = expr.clone();
    if *x0 != zero {
        expr = expr.subs(x, &ops::add(x, x0));
    }
    let mut series = expr.clone();
    for n in [0, 1, 2, 4, 8, 16, 32] {
        series = protocol::nseries(&expr, x, n, None, &zero);
        if !series.has_cls(C::Order) {
            break;
        }
        let Some(n) = protocol::getn(&series) else {
            raise(
                ErrorKind::TypeError,
                "'>=' not supported between instances of 'NoneType' and 'int'",
            )
        };
        if py_ge(&n, &zero) {
            break;
        }
    }
    let series = collect(
        &protocol::remove_o(&series),
        std::slice::from_ref(x),
        None,
        false,
    );
    let mut res = zero;
    let inverse = ops::div(&s::one(), x);
    for arg in series.add_args() {
        let (c, m) = arg.as_coeff_mul_deps(&[Pattern::Expr(x.clone())]);
        let m = crate::mul::mul(m);
        if !(m == s::one() || m == *x || (m.is_Pow() && m.arg(1).is_Integer())) {
            raise(
                ErrorKind::NotImplementedError,
                format!("term of unexpected form: {m}"),
            );
        }
        if m == inverse {
            res = ops::add(&res, &c);
        }
    }
    res
}
