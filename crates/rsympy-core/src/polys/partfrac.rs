//! `sympy.polys.partfrac`: partial fraction decomposition.

use rsympy_poly::El;

use super::dmp::DMP;
use super::options::{Keywords, Options};
use super::poly::Poly;
use super::polytools::{self, parallel_poly_from_expr};
use super::rootoftools::root_sum;
use super::solvers::{Row, sdm_irref};
use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch_any, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::functions::lambda::{call, expr as lambda_expr, lambda, variables};
use crate::functions::{call_undefined, undefined_function};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::py::PyDict;
use crate::symbol::dummy;
use crate::traversal::{Keys, PreorderTraversal, preorder_traversal};

/// The arguments of `apart` other than the function.
pub struct Apart {
    pub x: Option<Obj>,
    pub full: bool,
    pub options: Keywords,
}

/// `apart(f, x)`.
pub fn apart(f: &Expr, x: &Expr) -> Expr {
    let args = Apart {
        x: Some(Obj::Expr(x.clone())),
        full: false,
        options: vec![],
    };
    args.apart(f)
}

impl Apart {
    /// `apart(f, x, full, **options)`, with its `@xthreaded`: over the
    /// entries of a matrix and both sides of a relation.
    pub fn apart(&self, f: &Expr) -> Expr {
        if let Some(m) = f.as_mat() {
            return m.applyfunc(&mut |e| self.apart(e)).to_expr();
        }
        if f.is_a(Tag::Relational) {
            return f.func(f.args().iter().map(|e| self.apart(e)).collect());
        }
        // an iterable would have its items taken apart
        let plain = f.is_a(Tag::Expr) || f.is_Atom() && !f.is_a(Tag::Set);
        if !plain {
            not_ported("apart of this object");
        }
        self.decompose(f)
    }

    fn decompose(&self, f: &Expr) -> Expr {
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
            full_decomposition(&p, &q)
        } else {
            undetermined_coeffs(&p, &q)
        };
        let terms: Vec<Expr> = super::domains::add_args(&partial)
            .iter()
            .map(|t| match has(t, &[Pattern::Class(C::RootSum)]) {
                true => t.clone(),
                false => polytools::factor(t),
            })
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
            let nc = f.func(nc);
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
            let nc = f.func(nc);
            if f.is_Matrix() && c.is_empty() {
                // GenericZeroMatrix() + nc
                return nc.doit(&crate::functions::Hints::default());
            }
            return ops::add(&self.apart(&f.func(c)), &nc);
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

/// A term of a full decomposition: the sum of
/// `numer(w)/denom(w)**exponent` over the roots `w` of a polynomial.
pub struct Part {
    pub roots: Poly,
    pub numer: Expr,
    pub denom: Expr,
    pub exponent: i64,
}

/// `apart_list(f, x, dummies, **options)` for an `f` that is no atom: the
/// common factor, the polynomial part and the rational parts. `dummies`
/// gives the generators of the parts' polynomials.
pub fn apart_list(
    f: &Expr,
    gens: &[Obj],
    options: &Keywords,
    dummies: &mut dyn FnMut() -> Expr,
) -> (Expr, Poly, Vec<Part>) {
    let (p, q) = f.as_numer_denom();
    let opt = Options::build_with(gens, options, Some(("extension", Obj::Bool(true))));
    let v = match parallel_poly_from_expr(&[p, q], &opt) {
        Ok((v, _)) => v,
        Err(e) => e.raise(),
    };
    if !v[0].is_univariate() {
        raise(
            ErrorKind::NotImplementedError,
            "multivariate partial fraction decomposition",
        );
    }
    let (common, p, q) = v[0].cancel(&v[1]);
    let (poly, p) = p.div(&q, true);
    let (p, q) = p.rat_clear_denoms(&q);
    let parts = full_decomposition_list(&p, &q, dummies);
    (common, poly, parts)
}

/// `apart_list_full_decomposition(P, Q, dummygen)`: Bronstein's algorithm.
fn full_decomposition_list(p: &Poly, q: &Poly, dummies: &mut dyn FnMut() -> Expr) -> Vec<Part> {
    let x = p.generator();
    let gens = std::slice::from_ref(x);
    let u = call_undefined(&undefined_function("u", &[]), vec![x.clone()]);
    let a = dummy(Some("a"), &[]);
    let nth = |e: &Expr, n: i64| (0..n).fold(e.clone(), |e, _| e.diff(x));
    let int = |n: i64| Expr::integer(n);
    let mut us: Vec<Expr> = vec![];
    let mut partial = vec![];
    for (d, n) in q.sqf_list_include(true) {
        let b = d.as_expr();
        us.push(nth(&u, n - 1));
        let h = polytools::cancel(&p.truediv(&q.quo(&d.pow(n), true)));
        let mut hs = vec![ops::div(&h, &ops::pow(&u, &int(n)))];
        for j in 1..n {
            let h = hs.last().expect("the first").diff(x);
            hs.push(ops::div(&h, &int(j)));
        }
        let subs: Vec<(Expr, Expr)> = (1..=n)
            .map(|j| {
                let value = ops::div(&nth(&b, j), &int(j));
                (us[j as usize - 1].clone(), value)
            })
            .collect();
        for j in 0..n as usize {
            let (mut num, den) = polytools::cancel(&hs[j]).as_numer_denom();
            for i in 0..=j {
                let (old, new) = &subs[j - i];
                num = num.subs(old, new);
            }
            let den = den.subs(&subs[0].0, &subs[0].1);
            let (num, den) = (Poly::with_gens(&num, gens), Poly::with_gens(&den, gens));
            let g = num.gcd(&d);
            let big = d.quo(&g, true);
            let (inverse, g) = den.half_gcdex(&big, true);
            let b = num.mul(&inverse.quo(&g, true)).rem(&big, true);
            partial.push(Part {
                roots: big.replace(x, &dummies()),
                numer: lambda(&a, &b.as_expr().subs(x, &a)),
                denom: lambda(&a, &ops::sub(x, &a)),
                exponent: n - j as i64,
            });
        }
    }
    partial
}

/// The roots a part sums over.
pub enum Roots {
    Of(Poly),
    List(Vec<Expr>),
}

/// `assemble_partfrac_list((common, polypart, parts))`, a part as
/// `(roots, numer, denom, exponent)`.
pub fn assemble(common: &Expr, poly: &Expr, parts: &[(Roots, Expr, Expr, Expr)]) -> Expr {
    let mut pfd = poly.clone();
    for (r, nf, df, ex) in parts {
        match r {
            Roots::Of(r) => {
                // Assemble in case the roots are given implicitly by a polynomials
                let (an, ad) = (variables(nf), variables(df));
                // Hack to make dummies equal because Lambda created new Dummies
                let de = lambda_expr(df).subs(&ad[0], &an[0]);
                let body = ops::div(&lambda_expr(nf), &ops::pow(&de, ex));
                let func = lambda(&crate::construct::raw(C::Tuple, an), &body);
                let sum = root_sum(&r.expr(), Some(&|_| func.clone()), None, false, false);
                pfd = pfd + sum;
            }
            Roots::List(v) => {
                // Assemble in case the roots are given explicitly by a list
                // of algebraic numbers
                for root in v {
                    let at = |l: &Expr| call(l, std::slice::from_ref(root));
                    pfd = pfd + ops::div(&at(nf), &ops::pow(&at(df), ex));
                }
            }
        }
    }
    ops::mul(common, &pfd)
}

/// `apart_full_decomposition(P, Q)`.
fn full_decomposition(p: &Poly, q: &Poly) -> Expr {
    let w = dummy(Some("w"), &[]);
    let parts = full_decomposition_list(p, q, &mut || w.clone());
    let parts: Vec<_> = parts
        .into_iter()
        .map(|p| {
            (
                Roots::Of(p.roots),
                p.numer,
                p.denom,
                Expr::integer(p.exponent),
            )
        })
        .collect();
    assemble(&s::one(), &s::zero(), &parts)
}

/// `apart_undetermined_coeffs(P, Q)`: the numerators over the powers of
/// `Q`'s factors solve a linear system over `Q`'s domain.
pub fn undetermined_coeffs(p: &Poly, q: &Poly) -> Expr {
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
