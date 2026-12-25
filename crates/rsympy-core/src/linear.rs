//! `sympy.solvers.solveset.linear_coeffs`.

use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// `linear_coeffs(eq, *syms)` for distinct `syms`: the coefficient of each
/// symbol, then the constant term. `None` where SymPy raises
/// `NonlinearError` (a `ValueError`).
pub fn linear_coeffs(eq: &Expr, syms: &[Expr]) -> Option<Vec<Expr>> {
    let (c, mut d) = eq_to_dict(eq, syms)?;
    let mut rv: Vec<Expr> = syms
        .iter()
        .map(|k| d.remove(k).unwrap_or_else(s::zero))
        .collect();
    rv.push(c);
    Some(rv)
}

/// What `_linear_eq_to_dict` gives for one equation: the part without the
/// symbols, and their coefficients.
pub(crate) fn eq_to_dict(e: &Expr, syms: &[Expr]) -> Option<(Expr, PyDict<Expr, Expr>)> {
    if !e.is_cls(crate::ClassId::Equality) {
        return lin_eq2dict(e, syms);
    }
    let (coeff, mut terms) = lin_eq2dict(e.arg(0), syms)?;
    let (c_r, t_r) = lin_eq2dict(e.arg(1), syms)?;
    // there were no nonlinear errors so now
    // cancellation is allowed
    let coeff = ops::sub(&coeff, &c_r);
    for (k, v) in t_r {
        let new = match terms.get(&k) {
            Some(old) => ops::sub(old, &v),
            None => ops::neg(&v),
        };
        terms.insert(k, new);
    }
    // don't store coefficients of 0, however
    let terms = terms.into_iter().filter(|(_, v)| v.truthy()).collect();
    Some((coeff, terms))
}

/// `_lin_eq2dict(a, symset)`: the part of `a` without the symbols, and the
/// coefficients of those it has. `None` where SymPy raises
/// `PolyNonlinearError`.
pub fn lin_eq2dict(a: &Expr, symset: &[Expr]) -> Option<(Expr, PyDict<Expr, Expr>)> {
    let mut terms: PyDict<Expr, Expr> = PyDict::new();
    if symset.contains(a) {
        terms.insert(a.clone(), s::one());
        return Some((s::zero(), terms));
    }
    if a.is_Add() {
        let mut terms_list: PyDict<Expr, Vec<Expr>> = PyDict::new();
        let mut coeff_list = Vec::new();
        for ai in a.args() {
            let (ci, ti) = lin_eq2dict(ai, symset)?;
            coeff_list.push(ci);
            for (mij, cij) in ti {
                terms_list.setdefault_with(mij, Vec::new).push(cij);
            }
        }
        let coeff = crate::add::add(coeff_list);
        for (sym, coeffs) in terms_list {
            terms.insert(sym, crate::add::add(coeffs));
        }
        return Some((coeff, terms));
    }
    if a.is_Mul() {
        let mut found: Option<(Expr, PyDict<Expr, Expr>)> = None;
        let mut coeff_list = Vec::new();
        for ai in a.args() {
            let (ci, ti) = lin_eq2dict(ai, symset)?;
            if ti.is_empty() {
                coeff_list.push(ci);
            } else if found.is_none() {
                found = Some((ci, ti));
            } else {
                // since ti is not null and we already have
                // a term, this is a cross term
                return None;
            }
        }
        let coeff = crate::mul::from_args(coeff_list, None);
        let Some((terms_coeff, ti)) = found else {
            return Some((coeff, terms));
        };
        for (sym, c) in ti {
            terms.insert(sym, ops::mul(&coeff, &c));
        }
        return Some((ops::mul(&coeff, &terms_coeff), terms));
    }
    if !crate::basic::has_xfree(a, symset) {
        return Some((a.clone(), terms));
    }
    None
}
