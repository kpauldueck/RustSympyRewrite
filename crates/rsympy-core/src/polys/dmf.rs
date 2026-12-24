//! `sympy.polys.polyclasses.DMF`: a fraction of dense polynomials, the
//! element of the old fraction fields and the local polynomial rings.

use std::cmp::Ordering;

use rsympy_poly::densearith::*;
use rsympy_poly::densebasic::*;
use rsympy_poly::domain::cmp_nested;
use rsympy_poly::euclidtools::dmp_cancel_include;
use rsympy_poly::{Dmp, Dom, El};

use crate::error::{ErrorKind, catch_any, not_ported, raise};

use super::dmp::DMP;

/// `DMF((num, den), dom, lev)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dmf {
    pub num: Dmp,
    pub den: Dmp,
    pub lev: usize,
    pub dom: Dom,
}

/// The second operand of a DMF's operators.
#[derive(Clone, Copy)]
pub enum Operand<'a> {
    Dmf(&'a Dmf),
    Dmp(&'a DMP),
}

fn cannot_unify() -> ! {
    raise(
        ErrorKind::UnificationFailed,
        "Cannot unify fractions of different levels",
    )
}

impl Dmf {
    /// `DMF.new((num, den), dom, lev)`; no `den` stands for one.
    pub fn raw(num: Dmp, den: Option<Dmp>, lev: usize, dom: &Dom) -> Dmf {
        let (num, den) = match den {
            None => (num, dmp_one(lev, dom)),
            Some(den) => {
                if dmp_zero_p(&den, lev) {
                    raise(ErrorKind::ZeroDivisionError, "fraction denominator");
                }
                if dmp_zero_p(&num, lev) {
                    (num, dmp_one(lev, dom))
                } else if dom.is_negative(&dmp_ground_lc(&den, lev, dom)) {
                    (dmp_neg(&num, lev, dom), dmp_neg(&den, lev, dom))
                } else {
                    (num, den)
                }
            }
        };
        Dmf {
            num,
            den,
            lev,
            dom: dom.clone(),
        }
    }

    /// `DMF((num, den), dom, lev)`.
    pub fn make(num: Dmp, den: Option<Dmp>, lev: usize, dom: &Dom) -> Dmf {
        let f = Dmf::raw(num, den, lev, dom);
        let (num, den) = dmp_cancel_include(&f.num, &f.den, lev, dom);
        Dmf { num, den, ..f }
    }

    pub fn zero(lev: usize, dom: &Dom) -> Dmf {
        Dmf::raw(dmp_zero(lev), None, lev, dom)
    }

    pub fn one(lev: usize, dom: &Dom) -> Dmf {
        Dmf::raw(dmp_one(lev, dom), None, lev, dom)
    }

    /// `f.ground_new(c)` for an element of the domain.
    pub fn ground_new(&self, c: El) -> Dmf {
        Dmf::raw(dmp_ground(c, self.lev), None, self.lev, &self.dom)
    }

    /// `f.per(num, den)`.
    pub fn per(&self, num: Dmp, den: Dmp) -> Dmf {
        per(num, den, self.lev, &self.dom)
    }

    fn poly(&self, rep: &Dmp) -> DMP {
        DMP::new(rep.clone(), &self.dom, self.lev)
    }

    pub fn numer(&self) -> DMP {
        self.poly(&self.num)
    }

    pub fn denom(&self) -> DMP {
        self.poly(&self.den)
    }

    pub fn is_zero(&self) -> bool {
        dmp_zero_p(&self.num, self.lev)
    }

    pub fn is_one(&self) -> bool {
        dmp_one_p(&self.num, self.lev, &self.dom) && dmp_one_p(&self.den, self.lev, &self.dom)
    }

    pub fn cancel(&self) -> Dmf {
        self.per(self.num.clone(), self.den.clone())
    }

    fn convert(&self, dom: &Dom) -> Dmf {
        let c = |p: &Dmp| dmp_convert(p, self.lev, &self.dom, dom);
        Dmf {
            num: c(&self.num),
            den: c(&self.den),
            lev: self.lev,
            dom: dom.clone(),
        }
    }

    /// `f.frac_unify(g)`.
    fn unify(&self, g: &Dmf) -> (Dmf, Dmf) {
        if self.lev != g.lev {
            cannot_unify();
        }
        if self.dom == g.dom {
            return (self.clone(), g.clone());
        }
        let dom = self.dom.unify(&g.dom);
        (self.convert(&dom), g.convert(&dom))
    }

    /// `f.poly_unify(g)`.
    fn unify_poly(&self, g: &DMP) -> (Dmf, Dmp) {
        if self.lev != g.lev {
            cannot_unify();
        }
        if self.dom == g.dom {
            return (self.clone(), g.rep.clone());
        }
        let dom = self.dom.unify(&g.dom);
        (self.convert(&dom), g.convert(&dom).rep)
    }

    pub fn neg(&self) -> Dmf {
        let num = dmp_neg(&self.num, self.lev, &self.dom);
        Dmf::raw(num, Some(self.den.clone()), self.lev, &self.dom)
    }

    /// `f.add(g)`, `sub`, `mul` and `quo`, by `+`, `-`, `*` and `/`.
    pub fn arith(&self, op: char, g: Operand<'_>) -> Dmf {
        match g {
            Operand::Dmp(g) => {
                let (f, g) = self.unify_poly(g);
                let (u, k) = (f.lev, &f.dom);
                let (num, den) = match op {
                    '+' => (dmp_add_mul(&f.num, &f.den, &g, u, k), f.den.clone()),
                    '-' => (dmp_sub_mul(&f.num, &f.den, &g, u, k), f.den.clone()),
                    '*' => (dmp_mul(&f.num, &g, u, k), f.den.clone()),
                    _ => (f.num.clone(), dmp_mul(&f.den, &g, u, k)),
                };
                per(num, den, u, k)
            }
            Operand::Dmf(g) => {
                let (f, g) = self.unify(g);
                let (u, k) = (f.lev, &f.dom);
                let mul = |a: &Dmp, b: &Dmp| dmp_mul(a, b, u, k);
                let (num, den) = match op {
                    '*' => (mul(&f.num, &g.num), mul(&f.den, &g.den)),
                    '/' => (mul(&f.num, &g.den), mul(&f.den, &g.num)),
                    _ => {
                        let (a, b) = (mul(&f.num, &g.den), mul(&f.den, &g.num));
                        let num = match op {
                            '+' => dmp_add(&a, &b, u, k),
                            _ => dmp_sub(&a, &b, u, k),
                        };
                        (num, mul(&f.den, &g.den))
                    }
                };
                per(num, den, u, k)
            }
        }
    }

    pub fn add(&self, g: &Dmf) -> Dmf {
        self.arith('+', Operand::Dmf(g))
    }

    pub fn sub(&self, g: &Dmf) -> Dmf {
        self.arith('-', Operand::Dmf(g))
    }

    pub fn mul(&self, g: &Dmf) -> Dmf {
        self.arith('*', Operand::Dmf(g))
    }

    pub fn div(&self, g: &Dmf) -> Dmf {
        self.arith('/', Operand::Dmf(g))
    }

    pub fn pow(&self, n: i64) -> Dmf {
        let (num, den) = match n < 0 {
            true => (&self.den, &self.num),
            false => (&self.num, &self.den),
        };
        let pow = |p: &Dmp| dmp_pow(p, n.abs(), self.lev, &self.dom);
        Dmf::raw(pow(num), Some(pow(den)), self.lev, &self.dom)
    }

    /// `f.invert()`.
    pub fn inv(&self) -> Dmf {
        Dmf::raw(
            self.den.clone(),
            Some(self.num.clone()),
            self.lev,
            &self.dom,
        )
    }

    /// `DMFdiff(self, K)` of `sympy.holonomic`.
    pub fn diff(&self) -> Dmf {
        let (p, q) = (self.numer(), self.denom());
        let num = p.neg().mul(&q.diff(1, 0)).add(&q.mul(&p.diff(1, 0)));
        Dmf::make(num.rep, Some(q.pow(2).rep), self.lev, &self.dom)
    }

    /// The coefficients of numerator and denominator from the constant
    /// ones up.
    pub fn coefficients(&self) -> (Vec<El>, Vec<El>) {
        if self.lev != 0 {
            not_ported("DMFsubs of a fraction in more than one variable");
        }
        let up = |p: &Dmp| p.iter().rev().cloned().collect();
        (up(&self.num), up(&self.den))
    }

    /// `f == g`.
    pub fn py_eq(&self, g: Operand<'_>) -> bool {
        // The denominator, an element of the unified domain, is compared with
        // the 1 of f.dom, and in Python these are not equal in every pair.
        let one = |k: &Dom| {
            *k == self.dom
                || match k {
                    Dom::ZZI | Dom::QQI | Dom::Alg(_) => false,
                    Dom::RR(_) | Dom::CC(_) => self.dom != Dom::QQ,
                    _ => true,
                }
        };
        let same = || match g {
            Operand::Dmp(g) => {
                let (f, g) = self.unify_poly(g);
                one(&f.dom) && dmp_one_p(&f.den, self.lev, &f.dom) && f.num == g
            }
            Operand::Dmf(g) => {
                let (f, g) = self.unify(g);
                f.num == g.num && f.den == g.den
            }
        };
        catch_any(&[ErrorKind::UnificationFailed], same).unwrap_or(false)
    }

    /// Compares the pairs of lists, as `f < g` does.
    pub fn order(&self, g: &Dmf) -> Ordering {
        let (f, g) = self.unify(g);
        cmp_nested(&f.dom, &f.num, &g.num).then_with(|| cmp_nested(&f.dom, &f.den, &g.den))
    }
}

fn per(num: Dmp, den: Dmp, lev: usize, dom: &Dom) -> Dmf {
    if dmp_zero_p(&den, lev) {
        raise(ErrorKind::ZeroDivisionError, "fraction denominator");
    }
    let (num, den) = dmp_cancel_include(&num, &den, lev, dom);
    Dmf::raw(num, Some(den), lev, dom)
}
