//! `sympy.polys.matrices.linsolve`: systems of linear equations in
//! symbols, solved over the domain that their coefficients have.

use rsympy_poly::El;

use super::SDM;
use super::sdm::{Row, Rows, sdm_irref, sdm_nullspace_from_rref, sdm_particular_from_rref};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::polys::constructor::construct_domain;
use crate::polys::domains::to_sympy;
use crate::polys::options::{Extension, Options};
use crate::py::PyDict;

/// `{symbol: coefficient}`.
pub type Terms = PyDict<Expr, Expr>;

/// `_linsolve(eqs, syms)`: the value of each symbol, in terms of those that
/// are free; `None` if there is no solution. Raises `PolyNonlinearError`.
pub fn linsolve(eqs: &[Expr], syms: &[Expr]) -> Option<Terms> {
    let nsyms = syms.len();
    let (eqsdict, rhs) = linear_eq_to_dict(eqs, syms);
    let mut aug = sympy_dict_to_dm(&eqsdict, &rhs, syms);
    let k = aug.domain.clone();
    if k.is_rr() || k.is_cc() {
        aug = SDM::from_ddm(&aug.to_ddm().rref().0);
    }
    let (rref, pivots, nzcols) = sdm_irref(&aug.map, &k);
    if pivots.last() == Some(&nsyms) {
        return None;
    }
    let p = sdm_particular_from_rref(&rref, &k, nsyms + 1, &pivots);
    let (v, nonpivots) = sdm_nullspace_from_rref(&rref, &k, nsyms, &pivots, &nzcols);
    let mut sol: PyDict<&Expr, Vec<Expr>> = PyDict::new();
    for (i, v) in p.iter() {
        sol.setdefault_with(&syms[*i], Vec::new)
            .push(to_sympy(&k, v));
    }
    for (npi, vi) in nonpivots.iter().zip(&v) {
        for (i, v) in vi.iter() {
            sol.setdefault_with(&syms[*i], Vec::new)
                .push(ops::mul(&syms[*npi], &to_sympy(&k, v)));
        }
    }
    let mut out = Terms::new();
    for (s, terms) in sol.iter() {
        out.insert((*s).clone(), crate::add::add(terms.clone()));
    }
    for s in syms {
        out.setdefault_with(s.clone(), s::zero);
    }
    Some(out)
}

/// `sympy_dict_to_dm(eqs_coeffs, eqs_rhs, syms)`: the augmented matrix.
pub fn sympy_dict_to_dm(eqs_coeffs: &[Terms], eqs_rhs: &[Expr], syms: &[Expr]) -> SDM {
    let mut elems: PyDict<Expr, usize> = PyDict::new();
    for e in eqs_rhs
        .iter()
        .chain(eqs_coeffs.iter().flat_map(PyDict::values))
    {
        let n = elems.len();
        elems.setdefault_with(e.clone(), || n);
    }
    let list: Vec<Expr> = elems.keys().cloned().collect();
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::default()
    };
    let (k, items) = construct_domain(&list, &opt);
    let elem = |e: &Expr| -> El { items[elems[e]].clone() };
    let mut map = Rows::new();
    for (eq, rhs) in eqs_coeffs.iter().zip(eqs_rhs) {
        let mut row = Row::new();
        for (sym, c) in eq.iter() {
            let at = syms.iter().rposition(|x| x == sym).expect("a symbol");
            row.insert(at, elem(c));
        }
        if rhs.truthy() {
            row.insert(syms.len(), k.neg(&elem(rhs)));
        }
        if !row.is_empty() {
            map.insert(map.len(), row);
        }
    }
    SDM::new(map, (eqs_coeffs.len(), syms.len() + 1), &k)
}

/// `_linear_eq_to_dict(eqs, syms)`: for each equation the coefficients of
/// the symbols, and the part without them.
pub fn linear_eq_to_dict(eqs: &[Expr], syms: &[Expr]) -> (Vec<Terms>, Vec<Expr>) {
    eqs.iter()
        .map(|e| {
            let (coeff, terms) = eq_to_dict(e, syms);
            (terms, coeff)
        })
        .unzip()
}

/// One equation of [`linear_eq_to_dict`], as `(constant, coefficients)`.
pub fn eq_to_dict(e: &Expr, syms: &[Expr]) -> (Expr, Terms) {
    if !e.is_cls(crate::ClassId::Equality) {
        return lin_eq2dict(e, syms);
    }
    let (coeff, mut terms) = lin_eq2dict(e.arg(0), syms);
    let (c_r, t_r) = lin_eq2dict(e.arg(1), syms);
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
    (coeff, terms)
}

/// `_lin_eq2dict(a, symset)`: the part of `a` without the symbols, and the
/// coefficients of those it has.
pub fn lin_eq2dict(a: &Expr, symset: &[Expr]) -> (Expr, Terms) {
    let mut terms = Terms::new();
    if symset.contains(a) {
        terms.insert(a.clone(), s::one());
        return (s::zero(), terms);
    }
    if a.is_Add() {
        let mut terms_list: PyDict<Expr, Vec<Expr>> = PyDict::new();
        let mut coeff_list = Vec::new();
        for ai in a.args() {
            let (ci, ti) = lin_eq2dict(ai, symset);
            coeff_list.push(ci);
            for (mij, cij) in ti {
                terms_list.setdefault_with(mij, Vec::new).push(cij);
            }
        }
        let coeff = crate::add::add(coeff_list);
        for (sym, coeffs) in terms_list {
            terms.insert(sym, crate::add::add(coeffs));
        }
        return (coeff, terms);
    }
    if a.is_Mul() {
        let mut found: Option<(Expr, Terms)> = None;
        let mut coeff_list = Vec::new();
        for ai in a.args() {
            let (ci, ti) = lin_eq2dict(ai, symset);
            if ti.is_empty() {
                coeff_list.push(ci);
            } else if found.is_none() {
                found = Some((ci, ti));
            } else {
                // since ti is not null and we already have
                // a term, this is a cross term
                raise(
                    ErrorKind::PolyNonlinearError,
                    format!("nonlinear cross-term: {a}"),
                );
            }
        }
        let coeff = crate::mul::from_args(coeff_list, None);
        let Some((terms_coeff, ti)) = found else {
            return (coeff, terms);
        };
        for (sym, c) in ti {
            terms.insert(sym, ops::mul(&coeff, &c));
        }
        return (ops::mul(&coeff, &terms_coeff), terms);
    }
    if !crate::basic::has_xfree(a, symset) {
        return (a.clone(), terms);
    }
    raise(
        ErrorKind::PolyNonlinearError,
        format!("nonlinear term: {a}"),
    )
}
