//! `sympy.polys.matrices.eigen`: eigenvectors from the irreducible factors
//! of the characteristic polynomial.

use rsympy_poly::densebasic::dup_strip;
use rsympy_poly::domain::FiniteExtension;
use rsympy_poly::factortools::dup_factor_list;
use rsympy_poly::{Dom, Dup, El};

use super::DomainMatrix;
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::polys::domains::{to_sympy, unwrap, wrap};
use crate::polys::poly::Poly;
use crate::polys::polyroots::{RootsOptions, roots};
use crate::polys::rootoftools::{RootOfOptions, rootof};

/// `(field, eigenvalue, multiplicity, basis)`.
pub type Rational = (Dom, El, i64, DomainMatrix);
/// `(field, minpoly, multiplicity, basis)`; the field is a
/// `FiniteExtension`, in whose symbol `minpoly` is.
pub type Algebraic = (Dom, Dup, i64, DomainMatrix);

/// `dom_eigenvects(A, l)`.
pub fn dom_eigenvects(a: &DomainMatrix, l: &Expr) -> (Vec<Rational>, Vec<Algebraic>) {
    let charpoly = a.charpoly();
    let (rows, cols) = a.shape();
    let domain = a.domain().clone();
    let (_, factors) = dup_factor_list(&charpoly, &domain);
    let scalar = |v: &El, k: &Dom| {
        let list = (0..rows)
            .map(|i| {
                let entry = |j| if i == j { v.clone() } else { k.zero() };
                (0..cols).map(entry).collect()
            })
            .collect();
        DomainMatrix::dense(list, (rows, cols), k)
    };
    let mut rational = Vec::new();
    let mut algebraic = Vec::new();
    for (base, exp) in factors {
        if base.len() == 2 {
            let eigenval = domain.truediv(&domain.neg(&base[1]), &base[0]);
            let basis = a.minus(&scalar(&eigenval, &domain)).nullspace(true);
            rational.push((domain.clone(), eigenval, exp, basis));
        } else {
            let field = FiniteExtension::domain_of(&base, wrap(l), &domain);
            let Dom::Ext(ext) = &field else {
                unreachable!("an extension")
            };
            let eigenval = ext.element(vec![domain.one(), domain.zero()]);
            let list = a
                .to_list()
                .into_iter()
                .map(|row| {
                    row.into_iter()
                        .map(|x| ext.element(dup_strip(vec![x])))
                        .collect()
                })
                .collect();
            let aa = DomainMatrix::dense(list, (rows, cols), &field);
            let basis = aa.minus(&scalar(&eigenval, &field)).nullspace(true);
            algebraic.push((field, base, exp, basis));
        }
    }
    (rational, algebraic)
}

/// `Poly.from_list(minpoly, l, domain=domain)` in the symbol of a
/// `FiniteExtension`.
pub fn minpoly_of(field: &Dom, minpoly: &[El]) -> Poly {
    let Dom::Ext(ext) = field else {
        unreachable!("an extension")
    };
    let degree = minpoly.len() - 1;
    let terms = minpoly.iter().enumerate().filter(|(_, c)| c.truthy());
    let terms = terms.map(|(i, c)| (vec![(degree - i) as i64], c.clone()));
    Poly::from_terms(terms.collect(), &ext.domain, &[unwrap(&ext.symbol)])
}

/// `dom_eigenvects_to_sympy(rational, algebraic, Matrix, **kwargs)`: each
/// eigenvalue with its multiplicity and the entries of its vectors.
pub fn dom_eigenvects_to_sympy(
    rational: &[Rational],
    algebraic: &[Algebraic],
    o: &RootsOptions,
) -> Vec<(Expr, i64, Vec<Vec<Expr>>)> {
    let mut result = Vec::new();
    let entries = |k: &Dom, basis: &DomainMatrix| -> Vec<Vec<Expr>> {
        let row = |v: Vec<El>| v.iter().map(|x| to_sympy(k, x)).collect();
        basis.to_list().into_iter().map(row).collect()
    };
    for (field, eigenvalue, multiplicity, basis) in rational {
        let vects = entries(field, basis);
        result.push((to_sympy(field, eigenvalue), *multiplicity, vects));
    }
    for (field, minpoly, multiplicity, basis) in algebraic {
        let Dom::Ext(ext) = field else {
            unreachable!("an extension")
        };
        let vects = entries(field, basis);
        let l = unwrap(&ext.symbol);
        let degree = minpoly.len() - 1;
        let poly = minpoly_of(field, minpoly);
        let minpoly = poly.as_expr();
        let found = roots(&minpoly, &[Obj::Expr(l.clone())], o);
        let mut eigenvals: Vec<Expr> = found.keys().cloned().collect();
        if eigenvals.len() != degree {
            let options = RootOfOptions {
                radicals: false,
                expand: true,
            };
            eigenvals = (0..degree)
                .map(|i| rootof(&minpoly, Some(&l), &Expr::integer(i as i64), options))
                .collect();
        }
        for value in &eigenvals {
            let put = |v: &Vec<Expr>| v.iter().map(|x| x.subs(&l, value)).collect();
            let vects = vects.iter().map(put).collect();
            result.push((value.clone(), *multiplicity, vects));
        }
    }
    result
}
