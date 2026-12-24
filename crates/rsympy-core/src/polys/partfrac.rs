//! `sympy.polys.partfrac`: partial fraction decomposition.

use rsympy_poly::El;

use super::dmp::DMP;
use super::options::{Keywords, Options};
use super::poly::Poly;
use super::polytools::{self, parallel_poly_from_expr};
use super::solvers::{Row, sdm_irref};
use crate::add::add;
use crate::error::{ErrorKind, catch_any, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::py::PyDict;
use crate::traversal::{Keys, PreorderTraversal, preorder_traversal};

/// The arguments of `apart` other than the function.
pub struct Apart {
    pub x: Option<Obj>,
    pub full: bool,
    pub options: Keywords,
}

impl Apart {
    /// `apart(f, x, full, **options)`.
    ///
    /// It is `@xthreaded`: a matrix, an iterable or a relation is taken
    /// apart item by item.
    pub fn apart(&self, f: &Expr) -> Expr {
        if let Some(m) = f.as_mat() {
            return m.applyfunc(&mut |e| self.apart(e)).to_expr();
        }
        if f.is_cls(C::Tuple) || f.is_a(Tag::Relational) {
            return f.func(f.args().iter().map(|e| self.apart(e)).collect());
        }
        self.apart_one(f)
    }

    fn apart_one(&self, f: &Expr) -> Expr {
        if f.is_Atom() {
            return f.clone();
        }
        let (p, q) = f.as_numer_denom();
        let gens: Vec<Obj> = self.x.iter().cloned().collect();
        let polys = catch_any(&[ErrorKind::PolynomialError], || {
            // set_defaults(options, extension=True)
            let default = Some(("extension", Obj::Bool(true)));
            let opt = Options::build_with(&gens, &self.options, default);
            match parallel_poly_from_expr(&[p, q], &opt) {
                Ok((v, _)) => v,
                Err(e) => e.raise(),
            }
        });
        let v = match polys {
            Ok(v) => v,
            Err(e) if f.is_commutative() == Some(true) => {
                if e.kind == ErrorKind::PolificationFailed {
                    raise(ErrorKind::PolynomialError, e.message.clone());
                }
                reraise(e)
            }
            Err(_) => return self.non_commutative(f),
        };
        let (p, q) = (&v[0], &v[1]);
        if !p.is_univariate() {
            let fc = polytools::cancel(f);
            if fc != *f {
                return self.apart(&fc);
            }
            raise(
                ErrorKind::NotImplementedError,
                "multivariate partial fraction decomposition",
            );
        }
        let (common, p, q) = p.cancel(q);
        let (poly, p) = p.div(&q, true);
        let (p, q) = p.rat_clear_denoms(&q);
        let partial = if q.degree(0).is_none_or(|d| d <= 1) {
            ops::div(&p.as_expr(), &q.as_expr())
        } else if self.full {
            not_ported("apart(full=True): RootSum")
        } else {
            undetermined_coeffs(&p, &q)
        };
        let terms: Vec<Expr> = super::domains::add_args(&partial)
            .iter()
            .map(polytools::factor)
            .collect();
        // terms = S.Zero; terms += factor(term)
        let terms = terms.iter().fold(s::zero(), |t, a| ops::add(&t, a));
        ops::mul(&common, &ops::add(&poly.as_expr(), &terms))
    }

    /// Where `f` is no rational function: its parts.
    fn non_commutative(&self, f: &Expr) -> Expr {
        if f.is_cls(C::MatMul) {
            // (is_Mul, and all of it is in the second part)
            if f.args().iter().any(|a| a.is_commutative() == Some(true)) {
                not_ported("apart of a matrix product with a coefficient");
            }
            return f.clone();
        }
        if f.is_cls(C::MatAdd) {
            // (is_Add; the terms with commutative factors are an empty sum)
            let tried = |e: &Expr| {
                catch_any(&[ErrorKind::NotImplementedError], || self.apart(e))
                    .unwrap_or_else(|_| e.clone())
            };
            return f.func(f.args().iter().map(tried).collect());
        }
        if f.is_Mul() {
            let (c, nc) = f.args_cnc(false);
            let nc = mul(nc);
            if c.is_empty() {
                return nc;
            }
            let c = self.apart(&crate::construct::raw(f.cls(), c));
            return ops::mul(&c, &nc);
        }
        let tried = |e: &Expr| catch_any(&[ErrorKind::NotImplementedError], || self.apart(e));
        if f.is_Add() {
            let (mut c, mut nc) = (vec![], vec![]);
            for i in f.args() {
                if i.is_commutative() == Some(true) {
                    c.push(i.clone());
                } else {
                    nc.push(tried(i).unwrap_or_else(|_| i.clone()));
                }
            }
            return ops::add(&self.apart(&add(c)), &add(nc));
        }
        let mut reps = PyDict::new();
        let mut pot = preorder_traversal(f, Keys::None);
        pot.next();
        while let Some(e) = pot.next() {
            if let Ok(r) = tried(&e) {
                reps.insert(e, r);
                PreorderTraversal::skip(&mut pot); // this was handled successfully
            }
        }
        f.xreplace(&reps)
    }
}

/// `apart_undetermined_coeffs(P, Q)`: the numerators over the powers of
/// `Q`'s factors solve a linear system over `Q`'s domain.
fn undetermined_coeffs(p: &Poly, q: &Poly) -> Expr {
    let dom = q.dom();
    if dom.is_rr() || dom.is_cc() || dom.is_ex() {
        not_ported("apart over an inexact domain");
    }
    if matches!(dom, rsympy_poly::Dom::FF(..)) {
        // Poly(P, dom[X]): GF(p)[X] takes no element of GF(p)
        raise(
            ErrorKind::CoercionFailed,
            format!("Cannot convert from {dom:?} to {dom:?}[X]"),
        );
    }
    let field = &dom.get_field();
    let gen_ = std::slice::from_ref(&q.gens[0]);
    // (the factor, its power, the unknowns: the first of n)
    let mut partial: Vec<(Poly, i64, usize)> = Vec::new();
    let mut unknowns = 0;
    let mut rows: Vec<Row> = Vec::new();
    let (_, factors) = q.factor_list();
    for (f, k) in &factors {
        let n = f.degree(0).expect("a factor") as usize;
        let mut cofactor = q.clone();
        for i in 1..=*k {
            cofactor = cofactor.quo(f, true);
            // coeffs[j]*x**(n-1-j)*cofactor
            let rep: &Vec<El> = &cofactor.rep.rep;
            let from = &cofactor.rep.dom;
            for j in 0..n {
                for (d, c) in rep.iter().rev().enumerate() {
                    if c.truthy() {
                        let power = d + n - 1 - j;
                        if rows.len() <= power {
                            rows.resize(power + 1, Row::new());
                        }
                        rows[power].insert(unknowns + j, field.convert_from(c, from));
                    }
                }
            }
            partial.push((f.clone(), i, unknowns));
            unknowns += n;
        }
    }
    for (power, c) in p.rep.rep.iter().rev().enumerate() {
        if c.truthy() {
            if rows.len() <= power {
                rows.resize(power + 1, Row::new());
            }
            rows[power].insert(unknowns, field.convert_from(c, &p.rep.dom));
        }
    }
    let solved = sdm_irref(rows, field);
    if solved.pivots.len() != unknowns || solved.pivots.last() == Some(&unknowns) {
        not_ported("apart: a system without a unique solution");
    }
    let value = |i: usize| {
        let row: &Row = &solved.rows[i];
        row.get(&unknowns).cloned().unwrap_or_else(|| field.zero())
    };
    let terms = partial.iter().map(|(f, k, first)| {
        let n = f.degree(0).expect("a factor") as usize;
        let h: Vec<El> = (*first..first + n).map(value).collect();
        let h = Poly::new(
            DMP::new(rsympy_poly::densebasic::dup_strip(h), field, 0),
            gen_.to_vec(),
        );
        let power = ops::pow(&f.as_expr(), &Expr::integer(*k));
        ops::div(&h.as_expr(), &power)
    });
    terms.fold(s::zero(), |r, t| ops::add(&r, &t))
}
