//! The eigenvalues of a matrix of numbers with Floats, which SymPy asks
//! mpmath for (`_eigenvals_eigenvects_mpmath` of `matrices/eigen.py`).

use rsympy_mpf::ctx::{self, Value};
use rsympy_mpf::pynum::{N, py_sum, sqrt};

use super::eigen::Eigenvects;
use super::{Mat, MatClass};
use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{evalf, from_mpmath};
use crate::expr::Expr;
use crate::generated::ClassId as C;

const DEFAULT_MAXPREC: i64 = 333;

/// `mp.convert(e)`.
fn convert(e: &Expr) -> Value {
    if let Some((m, _)) = e.as_float() {
        return Value::Mpf(m.clone());
    }
    if e.is_Integer() {
        return ctx::convert_int(&e.p());
    }
    mpc(e).unwrap_or_else(|| not_ported("a number that mpmath does not convert"))
}

/// `e._mpc_` of `Number + Number*I`.
pub(crate) fn mpc(e: &Expr) -> Option<Value> {
    let (re, rest) = e.as_coeff_Add(false);
    let (im, unit) = rest.as_coeff_Mul(false);
    if !unit.is_cls(C::ImaginaryUnit) {
        return None;
    }
    let float = |x: &Expr| {
        let x = crate::numbers::float_of_number(x, 53);
        x.as_float().expect("a Float").0.clone()
    };
    Some(Value::Mpc((float(&re), float(&im))))
}

/// `_eigenvals_eigenvects_mpmath(M)`.
fn solve(m: &Mat) -> (Vec<Value>, Vec<Vec<Value>>) {
    let floats = m.atoms(&[Pattern::Class(C::Float)]);
    let precs = floats.iter().filter_map(|x| Some(x.as_float()?.1));
    let mut prec = precs.max().unwrap_or(53);
    // eps = 2**-prec
    let eps = N::from(ctx::workprec(53, || {
        ctx::ldexp(&ctx::one(), -prec).expect("a power of 2")
    }));
    let mut before: Option<N> = None;
    while prec < DEFAULT_MAXPREC {
        let found = ctx::workprec(prec, || {
            let dps = rsympy_mpf::prec_to_dps(prec);
            let a: Vec<Vec<Value>> = m
                .tolist()
                .iter()
                .map(|r| r.iter().map(|x| convert(&evalf(x, dps))).collect())
                .collect();
            let (e, er) =
                rsympy_mpf::ctx_eig::eig(&a).unwrap_or_else(|e| crate::error::raise_ctx(e));
            let squares: Vec<N> = e
                .iter()
                .flat_map(|e| [ctx::re(e), ctx::im(e)])
                .map(|x| N::from(x).pow(2))
                .collect();
            let v2 = sqrt(&py_sum(&squares));
            let done = before.as_ref().is_some_and(|v1| (v1 - &v2).abs() < eps);
            before = Some(v2);
            done.then_some((e, er))
        });
        if let Some(v) = found {
            return v;
        }
        prec *= 2;
    }
    raise(ErrorKind::PrecisionExhausted, "")
}

/// `_eigenvals_mpmath(M, multiple=True)`.
pub(super) fn eigenvals(m: &Mat) -> Vec<Expr> {
    solve(m).0.iter().map(sympify).collect()
}

/// `_sympify(x)`, outside of the `workprec`.
fn sympify(x: &Value) -> Expr {
    from_mpmath(x, ctx::prec())
}

/// `_eigenvects_mpmath(M)`.
pub(super) fn eigenvects(m: &Mat) -> Eigenvects {
    let (e, er) = solve(m);
    let col = |i: usize| {
        let v = er.iter().map(|r| sympify(&r[i])).collect();
        Mat::new(MatClass::ImmutableDense, er.len(), 1, v)
    };
    e.iter()
        .enumerate()
        .map(|(i, x)| (sympify(x), 1, vec![col(i)]))
        .collect()
}
