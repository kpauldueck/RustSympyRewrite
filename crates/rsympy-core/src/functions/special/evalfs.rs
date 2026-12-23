//! The `_eval_evalf` methods of the gamma functions and the Bernoulli-like
//! numbers that go through mpmath's zeta functions, in Python's arithmetic
//! on mpmath numbers ([`rsympy_mpf::pynum`]).

use rsympy_mpf::ctx_expint::gammainc;
use rsympy_mpf::ctx_zeta::{bernpoly, eulerpoly, zeta};
use rsympy_mpf::pynum::{self as py, N};

use super::*;

/// `with workprec(prec): res = f()`, then `Expr._from_mpmath(res, to)`.
fn eval_at(prec: i64, to: i64, f: impl FnOnce() -> N) -> Expr {
    let r = mp::workprec(prec, || py::attempt(f));
    let v = r.unwrap_or_else(|e| crate::error::raise_ctx(e));
    from_mpmath(&v.value(), to)
}

/// `x._to_mpmath(prec)` for each argument, unless one is no number.
fn numbers(e: &Expr, prec: i64) -> Option<Vec<N>> {
    e.args()
        .iter()
        .all(Expr::is_number)
        .then(|| mpmath_args(e.args(), prec))
}

/// `lowergamma._eval_evalf` and `uppergamma._eval_evalf`: the expression
/// itself unless every argument is a number.
pub(crate) fn incomplete_gamma(e: &Expr, prec: i64) -> Expr {
    let Some(v) = numbers(e, prec) else {
        return e.clone();
    };
    eval_at(prec, prec, || {
        if e.is_cls(C::Lowergamma) {
            gammainc(&v[0], &N::from(0), Some(&v[1]), false)
        } else {
            gammainc(&v[0], &v[1], Some(&py::inf()), false)
        }
    })
}

/// `polygamma._eval_evalf` for an order that is no nonnegative integer.
pub(crate) fn polygamma(order: &Expr, z: &Expr, prec: i64) -> Expr {
    let v = mpmath_args(&[order.clone(), z.clone()], prec + 12);
    eval_at(prec + 12, prec, || {
        let s1 = &v[0] + 1;
        let zt = zeta(&s1, &v[1], 0);
        let dzt = zeta(&s1, &v[1], 1);
        let m = -&v[0];
        (dzt + (py::euler() + py::psi(0, &m)) * zt) * py::rgamma(&m)
    })
}

/// `bernoulli._eval_evalf` at an order `n` other than 0 and 1.
pub(crate) fn bernoulli(e: &Expr, prec: i64) -> Expr {
    let mut v = mpmath_args(e.args(), prec);
    let x = if v.len() > 1 { v.remove(1) } else { 1.into() };
    let n = v.remove(0);
    eval_at(prec, prec, || {
        if py::isint(&n) && py::sign(&n) == 1 {
            bernpoly(&n, &x)
        } else {
            -&n * zeta(&(N::from(1) - &n), &x, 0)
        }
    })
}

/// `harmonic._eval_evalf` for an order other than 1.
pub(crate) fn harmonic(e: &Expr, prec: i64) -> Expr {
    let v = mpmath_args(e.args(), prec);
    eval_at(prec, prec, || {
        zeta(&v[1], &1.into(), 0) - zeta(&v[1], &(&v[0] + 1), 0)
    })
}

/// `euler._eval_evalf` where neither `eulernum` nor `digamma` gives it.
pub(crate) fn euler(e: &Expr, prec: i64) -> Expr {
    let v = mpmath_args(e.args(), prec);
    let (m, x) = (&v[0], v.get(1));
    eval_at(prec, prec, || {
        if let Some(x) = x.filter(|_| py::isint(m) && py::sign(m) != -1) {
            return eulerpoly(m, x);
        }
        let y = x.cloned().unwrap_or(0.5.into());
        let s_ = -m;
        let two = N::from(2);
        let shifted = two.pow(m + 1) * zeta(&s_, &((&y + 1) / 2), 0);
        let res = N::from(2) * (zeta(&s_, &y, 0) - shifted);
        match x {
            None => res * two.pow(m),
            Some(_) => res,
        }
    })
}

/// `andre._eval_evalf`.
pub(crate) fn andre(e: &Expr, prec: i64) -> Expr {
    let s_ = mpmath_args(e.args(), prec + 12).remove(0);
    eval_at(prec + 12, prec, || {
        let half = &s_ / 2;
        let (sp, cp) = (py::sinpi(&half), py::cospi(&half));
        N::from(2) * dirichlet(&-&s_, &[-&sp, cp.clone(), sp, -cp])
    })
}

/// `mpmath.dirichlet(s, chi)`.
fn dirichlet(s_: &N, chi: &[N]) -> N {
    let mut s_ = s_.conv();
    let q = chi.len() as i64;
    let prec = mp::prec();
    let z = mp::workprec(prec + 10, || {
        let mut bits = prec + 10;
        if s_ == 1 {
            let mut have_pole = true;
            for x in chi {
                if x.truthy() && *x != 1 {
                    have_pole = false;
                    let h = mp::workprec(bits, py::eps);
                    bits *= 2;
                    s_ = mp::workprec(bits, || &s_ + &h);
                }
            }
            if have_pole {
                return py::inf();
            }
        }
        mp::workprec(bits, || {
            let mut z = py::zero();
            for p in 1..=q {
                let c = &chi[(p % q) as usize];
                if c.truthy() {
                    z = z + c * zeta(&s_, &N::from((p, q)), 0);
                }
            }
            z / N::from(q).pow(&s_)
        })
    });
    z.pos()
}

/// `mpmath.eulerpoly(n, x)` for `x` with Floats and Integers as its parts
/// `re` and `im`, at the precision of the less precise Float
/// (`euler.eval`).
pub(crate) fn euler_poly_at(n: i64, re: &Expr, im: &Expr) -> Expr {
    let prec = [re, im]
        .iter()
        .filter_map(|x| x.as_float().map(|(_, p)| p))
        .min()
        .expect("a Float");
    // Add._mpc_ and Mul._mpc_: Float(part)._mpf_
    let part = |x: &Expr| match x.as_float() {
        Some((m, _)) => m.clone(),
        None => crate::numbers::as_mpf_val(x, 53),
    };
    let x = if im.truthy() || im.is_Float() {
        N::V(mp::Value::Mpc((part(re), part(im))))
    } else {
        N::from(part(re))
    };
    eval_at(prec, prec, || eulerpoly(&n.into(), &x))
}
