//! `sympy.polys.polyclasses.DMP`: a dense polynomial that knows its
//! domain and its number of generators.

use rsympy_poly::densearith::*;
use rsympy_poly::densebasic::*;
use rsympy_poly::densetools::*;
use rsympy_poly::euclidtools::*;
use rsympy_poly::factortools::*;
use rsympy_poly::sqfreetools::*;
use rsympy_poly::{Dmp, Dom, El, Monom, Order};
use std::borrow::Cow;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;

use super::domains::to_sympy;
use super::polyutils::polynomial_error;

/// `DMP(rep, dom, lev)`. `==` here is `_strict_eq`; SymPy's own `==`
/// ([`DMP::py_eq`]) unifies the domains first.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DMP {
    pub rep: Dmp,
    pub dom: Dom,
    pub lev: usize,
}

/// Factors and their multiplicities.
pub type Factors = Vec<(DMP, i64)>;

/// What evaluating leaves: a polynomial in the other generators, or an
/// element of the domain.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Poly(DMP),
    Ground(El),
}

fn univariate(lev: usize) {
    if lev != 0 {
        raise(ErrorKind::ValueError, "univariate polynomial expected");
    }
}

impl DMP {
    pub fn new(rep: Dmp, dom: &Dom, lev: usize) -> DMP {
        DMP {
            rep,
            dom: dom.clone(),
            lev,
        }
    }

    pub fn per(&self, rep: Dmp) -> DMP {
        DMP::new(rep, &self.dom, self.lev)
    }

    /// A polynomial of one level less, from what the `_in` functions give.
    fn lower(&self, c: El) -> Value {
        if self.lev == 0 {
            Value::Ground(c)
        } else {
            Value::Poly(DMP::new(c.into_list(), &self.dom, self.lev - 1))
        }
    }

    fn per_all(&self, v: Vec<Dmp>) -> Vec<DMP> {
        v.into_iter().map(|g| self.per(g)).collect()
    }

    fn per_factors(&self, v: Vec<(Dmp, i64)>) -> Factors {
        v.into_iter().map(|(g, k)| (self.per(g), k)).collect()
    }

    /// `DMP.from_dict(rep, lev, dom)`.
    pub fn from_dict(rep: &Terms, lev: usize, dom: &Dom) -> DMP {
        DMP::new(dmp_from_dict(rep, lev, dom), dom, lev)
    }

    pub fn zero(lev: usize, dom: &Dom) -> DMP {
        DMP::new(dmp_zero(lev), dom, lev)
    }

    pub fn one(lev: usize, dom: &Dom) -> DMP {
        DMP::new(dmp_one(lev, dom), dom, lev)
    }

    pub fn ground_new(&self, c: El) -> DMP {
        self.per(dmp_ground(c, self.lev))
    }

    pub fn convert(&self, dom: &Dom) -> DMP {
        if self.dom == *dom {
            return self.clone();
        }
        DMP::new(
            dmp_convert(&self.rep, self.lev, &self.dom, dom),
            dom,
            self.lev,
        )
    }

    /// [`DMP::convert`], borrowing `self` when it is in `dom` already.
    pub fn convert_cow(&self, dom: &Dom) -> Cow<'_, DMP> {
        if self.dom == *dom {
            Cow::Borrowed(self)
        } else {
            Cow::Owned(self.convert(dom))
        }
    }

    /// `f.unify_DMP(g)`.
    /// Borrows both when their domains agree already.
    pub fn unify<'a>(&'a self, g: &'a DMP) -> (Cow<'a, DMP>, Cow<'a, DMP>) {
        if self.lev != g.lev {
            raise(
                ErrorKind::UnificationFailed,
                "Cannot unify polynomials of different levels",
            );
        }
        if self.dom == g.dom {
            return (Cow::Borrowed(self), Cow::Borrowed(g));
        }
        let dom = self.dom.unify(&g.dom);
        (self.convert_cow(&dom), g.convert_cow(&dom))
    }

    /// `f == g`.
    pub fn py_eq(&self, g: &DMP) -> bool {
        match crate::error::catch_any(&[ErrorKind::UnificationFailed], || self.unify(g)) {
            Ok((f, g)) => f == g,
            Err(_) => false,
        }
    }

    /// `f.to_dict(zero)`.
    pub fn to_dict(&self, zero: bool) -> Terms {
        let mut d = dmp_to_dict(&self.rep, self.lev);
        if zero && d.is_empty() {
            d.insert(vec![0; self.lev + 1], self.dom.zero());
        }
        d
    }

    pub fn to_sympy_dict(&self, zero: bool) -> super::polyutils::Rep {
        self.to_dict(zero)
            .iter()
            .map(|(m, c)| (m.clone(), to_sympy(&self.dom, c)))
            .collect()
    }

    pub fn to_ring(&self) -> DMP {
        self.convert(&self.dom.get_ring())
    }

    pub fn to_field(&self) -> DMP {
        self.convert(&self.dom.get_field())
    }

    pub fn to_exact(&self) -> DMP {
        self.convert(&self.dom.get_exact())
    }

    pub fn slice(&self, m: i64, n: i64, j: i64) -> DMP {
        if self.lev == 0 && j == 0 {
            // (a Python slice: negative ends count from the other side)
            if m < 0 || n < 0 {
                crate::error::not_ported("Poly.slice with a negative end");
            }
            return self.per(dup_slice(&self.rep, m as usize, n as usize, &self.dom));
        }
        self.per(dmp_slice_in(&self.rep, m, n, j, self.lev, &self.dom))
    }

    pub fn terms(&self, order: Option<&Order>) -> Vec<(Monom, El)> {
        if self.is_zero() {
            return vec![(vec![0; self.lev + 1], self.dom.zero())];
        }
        dmp_list_terms(&self.rep, self.lev, &self.dom, order)
    }

    /// [`DMP::terms`] with each coefficient as `conv` makes it.
    pub fn terms_with<T>(&self, order: Option<&Order>, conv: impl Fn(&El) -> T) -> Vec<(Monom, T)> {
        if self.is_zero() {
            return vec![(vec![0; self.lev + 1], conv(&self.dom.zero()))];
        }
        // (a rep with only zeros, not stripped, as quo_ground leaves it)
        let terms = dmp_list_terms_with(&self.rep, self.lev, order, &conv);
        if terms.is_empty() {
            return vec![(vec![0; self.lev + 1], conv(&self.dom.zero()))];
        }
        terms
    }

    pub fn coeffs(&self, order: Option<&Order>) -> Vec<El> {
        self.terms(order).into_iter().map(|(_, c)| c).collect()
    }

    pub fn monoms(&self, order: Option<&Order>) -> Vec<Monom> {
        self.terms(order).into_iter().map(|(m, _)| m).collect()
    }

    /// `f.all_terms()`.
    pub fn all_terms(&self) -> Vec<(Monom, El)> {
        if self.lev != 0 {
            polynomial_error("multivariate polynomials not supported");
        }
        if self.rep.is_empty() {
            return vec![(vec![0], self.dom.zero())];
        }
        let n = self.rep.len() as i64 - 1;
        self.rep
            .iter()
            .enumerate()
            .map(|(i, c)| (vec![n - i as i64], c.clone()))
            .collect()
    }

    pub fn lift(&self) -> DMP {
        let rep = dmp_lift(&self.rep, self.lev, &self.dom).into_list();
        DMP::new(rep, &self.dom.dom(), self.lev)
    }

    pub fn deflate(&self) -> (Monom, DMP) {
        let (j, f) = dmp_deflate(&self.rep, self.lev, &self.dom);
        (j, self.per(f))
    }

    pub fn inject(&self, front: bool) -> DMP {
        let (f, lev) = dmp_inject(&self.rep, self.lev, &self.dom, front);
        DMP::new(f, &self.dom.dom(), lev)
    }

    pub fn eject(&self, dom: &Dom, front: bool) -> DMP {
        let f = dmp_eject(&self.rep, self.lev, dom, front);
        DMP::new(f, dom, self.lev - dom.ngens())
    }

    pub fn exclude(&self) -> (Vec<usize>, DMP) {
        let (j, f, u) = dmp_exclude(&self.rep, self.lev, &self.dom);
        (j, DMP::new(f, &self.dom, u))
    }

    pub fn permute(&self, order: &[usize]) -> DMP {
        self.per(dmp_permute(&self.rep, order, self.lev, &self.dom))
    }

    pub fn terms_gcd(&self) -> (Monom, DMP) {
        let (j, f) = dmp_terms_gcd(&self.rep, self.lev, &self.dom);
        (j, self.per(f))
    }

    pub fn pow(&self, n: i64) -> DMP {
        self.per(dmp_pow(&self.rep, n, self.lev, &self.dom))
    }

    pub fn degree(&self, j: i64) -> i64 {
        dmp_degree_in(&self.rep, j, self.lev)
    }

    pub fn degree_list(&self) -> Vec<i64> {
        dmp_degree_list(&self.rep, self.lev)
    }

    pub fn total_degree(&self) -> i64 {
        let sums = self.monoms(None).into_iter().map(|m| m.iter().sum());
        sums.max().expect("a term")
    }

    pub fn homogenize(&self, i: usize) -> DMP {
        let td = self.total_degree();
        let new_symbol = i == self.lev + 1;
        let mut d = Terms::new();
        for (mut m, c) in self.terms(None) {
            let e = (td - m.iter().sum::<i64>()).max(0);
            if new_symbol {
                m.push(e);
            } else {
                m[i] += e;
            }
            d.insert(m, c);
        }
        DMP::from_dict(&d, self.lev + usize::from(new_symbol), &self.dom)
    }

    /// `f.homogeneous_order()`: `Some(NINF)` for zero.
    pub fn homogeneous_order(&self) -> Option<i64> {
        if self.is_zero() {
            return Some(NINF);
        }
        let mut sums = self.monoms(None).into_iter().map(|m| m.iter().sum::<i64>());
        let first = sums.next().expect("a term");
        sums.all(|s| s == first).then_some(first)
    }

    pub fn nth(&self, n: &[i64]) -> El {
        dmp_ground_nth(&self.rep, n, self.lev, &self.dom)
    }

    pub fn clear_denoms(&self) -> (El, DMP) {
        let (c, f) = dmp_clear_denoms(&self.rep, self.lev, &self.dom, None, false);
        (c, self.per(f))
    }

    pub fn integrate(&self, m: i64, j: usize) -> DMP {
        self.per(dmp_integrate_in(&self.rep, m, j, self.lev, &self.dom))
    }

    pub fn diff(&self, m: i64, j: usize) -> DMP {
        self.per(dmp_diff_in(&self.rep, m, j, self.lev, &self.dom))
    }

    /// `f.eval(a, j)`, for an element `a` of the domain.
    pub fn eval(&self, a: &El, j: usize) -> Value {
        self.lower(dmp_eval_in(&self.rep, a, j, self.lev, &self.dom))
    }

    pub fn half_gcdex(&self, g: &DMP) -> (DMP, DMP) {
        let (f, g) = self.unify(g);
        univariate(f.lev);
        let (s, h) = dup_half_gcdex(&f.rep, &g.rep, &f.dom);
        (f.per(s), f.per(h))
    }

    pub fn gcdex(&self, g: &DMP) -> (DMP, DMP, DMP) {
        let (f, g) = self.unify(g);
        univariate(f.lev);
        if !f.dom.is_field() {
            raise(ErrorKind::DomainError, "ground domain must be a field");
        }
        let (s, t, h) = dup_gcdex(&f.rep, &g.rep, &f.dom);
        (f.per(s), f.per(t), f.per(h))
    }

    pub fn invert(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        univariate(f.lev);
        f.per(dup_invert(&f.rep, &g.rep, &f.dom))
    }

    pub fn revert(&self, n: i64) -> DMP {
        univariate(self.lev);
        self.per(dup_revert(&self.rep, n, &self.dom))
    }

    pub fn sturm(&self) -> Vec<DMP> {
        univariate(self.lev);
        self.per_all(rsympy_poly::rootisolation::dup_sturm(&self.rep, &self.dom))
    }

    pub fn subresultants(&self, g: &DMP) -> Vec<DMP> {
        let (f, g) = self.unify(g);
        f.per_all(dmp_subresultants(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn resultant(&self, g: &DMP) -> Value {
        let (f, g) = self.unify(g);
        f.lower(dmp_resultant(&f.rep, &g.rep, f.lev, &f.dom))
    }

    /// `f.resultant(g, includePRS=True)`.
    pub fn resultant_prs(&self, g: &DMP) -> (Value, Vec<DMP>) {
        let (f, g) = self.unify(g);
        let (r, prs) = dmp_prs_resultant(&f.rep, &g.rep, f.lev, &f.dom);
        (f.lower(r), f.per_all(prs))
    }

    pub fn discriminant(&self) -> Value {
        self.lower(dmp_discriminant(&self.rep, self.lev, &self.dom))
    }

    pub fn cofactors(&self, g: &DMP) -> (DMP, DMP, DMP) {
        let (f, g) = self.unify(g);
        let (h, a, b) = dmp_inner_gcd(&f.rep, &g.rep, f.lev, &f.dom);
        (f.per(h), f.per(a), f.per(b))
    }

    /// `f.cancel(g, include=False)`.
    pub fn cancel(&self, g: &DMP) -> (El, El, DMP, DMP) {
        let (f, g) = self.unify(g);
        let (cf, cg, p, q) = dmp_cancel(&f.rep, &g.rep, f.lev, &f.dom);
        (cf, cg, f.per(p), f.per(q))
    }

    /// `f.cancel(g, include=True)`.
    pub fn cancel_include(&self, g: &DMP) -> (DMP, DMP) {
        let (f, g) = self.unify(g);
        let (p, q) = dmp_cancel_include(&f.rep, &g.rep, f.lev, &f.dom);
        (f.per(p), f.per(q))
    }

    pub fn primitive(&self) -> (El, DMP) {
        let (c, f) = dmp_ground_primitive(&self.rep, self.lev, &self.dom);
        (c, self.per(f))
    }

    pub fn decompose(&self) -> Vec<DMP> {
        univariate(self.lev);
        self.per_all(dup_decompose(&self.rep, &self.dom))
    }

    pub fn shift(&self, a: &El) -> DMP {
        univariate(self.lev);
        self.per(dup_shift(&self.rep, a, &self.dom))
    }

    pub fn shift_list(&self, a: &[El]) -> DMP {
        self.per(dmp_shift(&self.rep, a, self.lev, &self.dom))
    }

    pub fn transform(&self, p: &DMP, q: &DMP) -> DMP {
        univariate(self.lev);
        let (p, q) = p.unify(q);
        let (f, p) = self.unify(&p);
        let (f, q) = f.unify(&q);
        f.per(dup_transform(&f.rep, &p.rep, &q.rep, &f.dom))
    }

    pub fn gff_list(&self) -> Factors {
        univariate(self.lev);
        self.per_factors(dup_gff_list(&self.rep, &self.dom))
    }

    pub fn norm(&self) -> DMP {
        let r = dmp_norm(&self.rep, self.lev, &self.dom);
        DMP::new(r, &self.dom.dom(), self.lev)
    }

    pub fn sqf_norm(&self) -> (Vec<i64>, DMP, DMP) {
        let (s, g, r) = dmp_sqf_norm(&self.rep, self.lev, &self.dom);
        (s, self.per(g), DMP::new(r, &self.dom.dom(), self.lev))
    }

    pub fn sqf_list(&self, all: bool) -> (El, Factors) {
        let (c, v) = dmp_sqf_list(&self.rep, self.lev, &self.dom, all);
        (c, self.per_factors(v))
    }

    pub fn sqf_list_include(&self, all: bool) -> Factors {
        self.per_factors(dmp_sqf_list_include(&self.rep, self.lev, &self.dom, all))
    }

    pub fn factor_list(&self) -> (El, Factors) {
        let (c, v) = dmp_factor_list(&self.rep, self.lev, &self.dom);
        (c, self.per_factors(v))
    }

    pub fn factor_list_include(&self) -> Factors {
        self.per_factors(dmp_factor_list_include(&self.rep, self.lev, &self.dom))
    }

    pub fn is_zero(&self) -> bool {
        dmp_zero_p(&self.rep, self.lev)
    }

    pub fn is_one(&self) -> bool {
        dmp_one_p(&self.rep, self.lev, &self.dom)
    }

    pub fn is_ground(&self) -> bool {
        dmp_ground_p(&self.rep, None, self.lev)
    }

    pub fn is_sqf(&self) -> bool {
        dmp_sqf_p(&self.rep, self.lev, &self.dom)
    }

    pub fn is_monic(&self) -> bool {
        self.dom.is_one(&self.lc())
    }

    pub fn is_primitive(&self) -> bool {
        self.dom.is_one(&self.content())
    }

    /// `is_linear` (`n` = 1) and `is_quadratic` (2).
    pub fn is_of_degree(&self, n: i64) -> bool {
        self.to_dict(false)
            .keys()
            .all(|m| m.iter().sum::<i64>() <= n)
    }

    pub fn is_monomial(&self) -> bool {
        self.to_dict(false).len() <= 1
    }

    pub fn is_homogeneous(&self) -> bool {
        self.homogeneous_order().is_some()
    }

    pub fn is_irreducible(&self) -> bool {
        dmp_irreducible_p(&self.rep, self.lev, &self.dom)
    }

    pub fn is_cyclotomic(&self) -> bool {
        self.lev == 0 && dup_cyclotomic_p(&self.rep, &self.dom, false)
    }

    /// `f.to_sympy_list()`.
    pub fn sympy_coeffs(&self) -> Vec<Expr> {
        self.coeffs(None)
            .iter()
            .map(|c| to_sympy(&self.dom, c))
            .collect()
    }

    pub fn add(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_add(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn sub(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_sub(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn mul(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_mul(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn prem(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_prem(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn pquo(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_pquo(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn pexquo(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_pexquo(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn rem(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_rem(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn quo(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_quo(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn exquo(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_exquo(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn gcd(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_gcd(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn lcm(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_lcm(&f.rep, &g.rep, f.lev, &f.dom))
    }

    pub fn compose(&self, g: &DMP) -> DMP {
        let (f, g) = self.unify(g);
        f.per(dmp_compose(&f.rep, &g.rep, f.lev, &f.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn add_ground(&self, c: &El) -> DMP {
        self.per(dmp_add_ground(&self.rep, c, self.lev, &self.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn sub_ground(&self, c: &El) -> DMP {
        if self.lev == 0 && !c.truthy() && !rsympy_num::fixes::on() {
            // (a mistake of SymPy: `dmp_ground(0, -1)` is a list)
            raise(ErrorKind::TypeError, "bad operand type for unary -: 'list'");
        }
        self.per(dmp_sub_ground(&self.rep, c, self.lev, &self.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn mul_ground(&self, c: &El) -> DMP {
        self.per(dmp_mul_ground(&self.rep, c, self.lev, &self.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn quo_ground(&self, c: &El) -> DMP {
        self.per(dmp_quo_ground(&self.rep, c, self.lev, &self.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn exquo_ground(&self, c: &El) -> DMP {
        self.per(dmp_exquo_ground(&self.rep, c, self.lev, &self.dom))
    }

    /// (`c` is an element of the domain.)
    pub fn trunc(&self, c: &El) -> DMP {
        self.per(dmp_ground_trunc(&self.rep, c, self.lev, &self.dom))
    }

    pub fn abs(&self) -> DMP {
        self.per(dmp_abs(&self.rep, self.lev, &self.dom))
    }

    pub fn neg(&self) -> DMP {
        self.per(dmp_neg(&self.rep, self.lev, &self.dom))
    }

    pub fn sqr(&self) -> DMP {
        self.per(dmp_sqr(&self.rep, self.lev, &self.dom))
    }

    pub fn monic(&self) -> DMP {
        self.per(dmp_ground_monic(&self.rep, self.lev, &self.dom))
    }

    pub fn sqf_part(&self) -> DMP {
        self.per(dmp_sqf_part(&self.rep, self.lev, &self.dom))
    }

    pub fn pdiv(&self, g: &DMP) -> (DMP, DMP) {
        let (f, g) = self.unify(g);
        let (a, b) = dmp_pdiv(&f.rep, &g.rep, f.lev, &f.dom);
        (f.per(a), f.per(b))
    }

    pub fn div(&self, g: &DMP) -> (DMP, DMP) {
        let (f, g) = self.unify(g);
        let (a, b) = dmp_div(&f.rep, &g.rep, f.lev, &f.dom);
        (f.per(a), f.per(b))
    }

    pub fn lc(&self) -> El {
        dmp_ground_lc(&self.rep, self.lev, &self.dom)
    }

    pub fn tc(&self) -> El {
        dmp_ground_tc(&self.rep, self.lev, &self.dom)
    }

    pub fn max_norm(&self) -> El {
        dmp_max_norm(&self.rep, self.lev, &self.dom)
    }

    pub fn l1_norm(&self) -> El {
        dmp_l1_norm(&self.rep, self.lev, &self.dom)
    }

    pub fn l2_norm_squared(&self) -> El {
        dmp_l2_norm_squared(&self.rep, self.lev, &self.dom)
    }

    pub fn content(&self) -> El {
        dmp_ground_content(&self.rep, self.lev, &self.dom)
    }
}
