//! `DMFsubs`, `_extend_y0` and `_find_conditions`: values of the functions
//! and of their derivatives.

use rsympy_poly::{Dom, El};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::polys::domains;

use super::function::Function;
use super::operators::derivate_diff_eq;
use super::py::{self, num};
use super::ring::Dmf;

/// `DMFsubs(frac, x0)`.
pub(super) fn dmf_subs(f: &Dmf, x0: &Obj) -> Expr {
    let k = &f.dom;
    let value = |c: &[El]| -> Expr {
        if !matches!(k, Dom::Poly(_) | Dom::Frac(_)) {
            return c.iter().enumerate().fold(s::zero(), |sum, (i, j)| {
                let power = py::pow(x0, &num(i as i64));
                let j = Obj::Expr(domains::to_sympy(k, j));
                ops::add(&sum, &py::sym(&py::mul(&j, &power)))
            });
        }
        if c.is_empty() {
            return s::zero();
        }
        // the sum is an element of the domain until `as_expr()`
        let x0 = match py::sym(x0) {
            e if e.is_Integer() => domains::from_sympy(k, &e),
            _ => not_ported("DMFsubs at a point that is no integer, over a domain with symbols"),
        };
        let sum = c.iter().enumerate().fold(k.zero(), |sum, (i, j)| {
            // (`0**0` is 1, as for ints)
            let power = if i == 0 {
                k.one()
            } else {
                k.pow(&x0, i as i64)
            };
            k.add(&sum, &k.mul(j, &power))
        });
        domains::to_sympy(k, &sum)
    };
    let (p, q) = f.coefficients();
    ops::div(&value(&p), &value(&q))
}

/// `_extend_y0(Holonomic, n)`: more initial values, from the equation; the
/// object's own `y0` when there is nothing to add.
pub(super) fn extend_y0(h: &Function, n: i64) -> Obj {
    let ann = h.annihilator();
    if ann.is_singular(&h.x0()) || h.is_singularics() == Some(true) {
        return h.y0();
    }
    let a = ann.order();
    let y0 = h.y0();
    let fractions = ann.fractions(&ann.parent().base());
    let have = py::len(&y0);
    if have < a || n <= have as i64 {
        return y0;
    }
    let y0_list = py::items(&y0);
    let mut red: Vec<Dmf> = fractions[..a]
        .iter()
        .map(|f| f.neg().div(&fractions[a]))
        .collect();
    let mut y1: Vec<Obj> = y0_list[..have.min(a)].to_vec();
    for _ in 0..n - a as i64 {
        let mut sol = num(0);
        for (a, b) in y1.iter().zip(&red) {
            let r = dmf_subs(b, &h.x0());
            if r.is_finite() != Some(true) {
                return y0;
            }
            sol = py::add(&sol, &py::mul(a, &Obj::Expr(r)));
        }
        y1.push(sol);
        red = derivate_diff_eq(&red);
    }
    let mut out = y0_list;
    out.extend_from_slice(&y1[have.min(y1.len())..]);
    Obj::list(out)
}

/// `_find_conditions(func, x, x0, order, evalf, use_limit)`: the values of
/// `func` and its derivatives at `x0`; `None` if one is not finite.
pub(super) fn find_conditions(
    func: &Expr,
    x: &Expr,
    x0: &Obj,
    order: i64,
    evalf: bool,
    use_limit: bool,
) -> Option<Vec<Obj>> {
    let x0 = py::sym(x0);
    let mut func = func.clone();
    let mut y0 = Vec::new();
    for _ in 0..order {
        let mut val = func.subs(x, &x0);
        if evalf {
            val = crate::evalf::evalf(&val, 15);
        }
        if use_limit && val.is_cls(C::NaN) {
            val = crate::integrals::needs::limit(&func, x, &x0, "+");
        }
        if val.is_finite() == Some(false) || val.is_cls(C::NaN) {
            return None;
        }
        y0.push(Obj::Expr(val));
        func = func.diff(x);
    }
    Some(y0)
}
