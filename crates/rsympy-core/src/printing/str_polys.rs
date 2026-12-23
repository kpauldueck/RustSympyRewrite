//! `StrPrinter` for the objects of `sympy.polys`.

use std::sync::Arc;

use rsympy_poly::{Dom, El, FracElem, Order, PolyElem, PolyRing, Sign};

use super::precedence::{PREC_ADD, PREC_ATOM, PREC_MUL};
use super::str::StrPrinter;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::polys::domains::{self, to_sympy, unwrap_all};
use crate::polys::poly::Poly;

/// `str(order)`.
fn order_str(o: &Order) -> String {
    match o {
        Order::Inverse(o) => format!("i{}", order_str(o)),
        o => o.name().to_string(),
    }
}

#[allow(non_snake_case)]
impl StrPrinter {
    /// `_print_Poly`.
    pub(super) fn print_Poly(&self, p: &Poly) -> String {
        let mut gens: Vec<String> = (p.gens.iter())
            .map(|s| self.parenthesize(s, PREC_ATOM - 1, false))
            .collect();
        // (sign, term)
        let mut terms: Vec<(bool, String)> = Vec::new();
        for (monom, coeff) in p.terms(None) {
            let factors: Vec<String> = (monom.iter().zip(&gens))
                .filter(|(e, _)| **e > 0)
                .map(|(e, g)| match e {
                    1 => g.clone(),
                    e => format!("{g}**{e}"),
                })
                .collect();
            let s_monom = factors.join("*");
            let mut s_coeff = self.print(&coeff);
            if !s_monom.is_empty() {
                if coeff.is_Add() {
                    s_coeff = format!("({s_coeff})");
                } else if coeff.is_cls(C::One) || coeff.is_cls(C::NegativeOne) {
                    terms.push((coeff.is_cls(C::NegativeOne), s_monom));
                    continue;
                }
                s_coeff = format!("{s_coeff}*{s_monom}");
            }
            terms.push(match s_coeff.strip_prefix('-') {
                Some(t) => (true, t.to_string()),
                None => (false, s_coeff),
            });
        }
        let mut out = String::new();
        for (i, (negative, t)) in terms.iter().enumerate() {
            out.push_str(match (i, negative) {
                (0, true) => "-",
                (0, false) => "",
                (_, true) => " - ",
                (_, false) => " + ",
            });
            out.push_str(t);
        }
        let domain = match p.dom() {
            Dom::FF(f) => format!("modulus={}", f.modulus),
            k => format!("domain='{}'", domains::name(k)),
        };
        for g in &mut gens {
            if g.len() > 2 && g.starts_with('(') && g.ends_with(')') {
                *g = g[1..g.len() - 1].to_string();
            }
        }
        let class = if p.pure { "PurePoly" } else { "Poly" };
        format!("{class}({out}, {}, {domain})", gens.join(", "))
    }

    /// `_print_PolyRing` and `_print_FracField`.
    fn print_ring(&self, what: &str, r: &PolyRing) -> String {
        let symbols: Vec<String> = (unwrap_all(&r.symbols).iter())
            .map(|s| self.print(s))
            .collect();
        format!(
            "{what} in {} over {} with {} order",
            symbols.join(", "),
            domains::name(&r.domain),
            order_str(&r.order)
        )
    }

    /// `self._print(c)` for an element of `k`.
    fn print_elem(&self, k: &Dom, c: &El) -> String {
        match c {
            El::Int(n) => n.to_string(),
            El::Ff(n) => {
                let Dom::FF(f) = k else {
                    unreachable!("an element of GF(p)")
                };
                format!("{n} mod {}", f.modulus)
            }
            El::Rat(q) if q.denom().is_one() => q.numer().to_string(),
            El::Rat(q) => format!("{}/{}", q.numer(), q.denom()),
            El::GaussZ(z) => format!("({} + {}*I)", z.0, z.1),
            El::GaussQ(z) => {
                let part = |q| self.print_elem(&Dom::QQ, &El::Rat(q));
                format!("({} + {}*I)", part(z.0.clone()), part(z.1.clone()))
            }
            El::Ex(_) if k.is_ex() => format!("EX({})", domains::ex(c)),
            El::Ex(_) => self.print(&to_sympy(k, c)),
            El::Poly(p) => self.print_PolyElement(p),
            El::Frac(f) => self.print_FracElement(f),
            El::Real(_) | El::Cplx(_) => not_ported("str() of an mpmath number"),
            El::Alg(_) | El::List(_) => not_ported("str() of an ANP"),
        }
    }

    /// `parenthesize(c, level, strict=True)`.
    fn parenthesize_elem(&self, k: &Dom, c: &El, level: i32) -> String {
        let s = self.print_elem(k, c);
        if elem_precedence(k, c) < f64::from(level) {
            format!("({s})")
        } else {
            s
        }
    }

    /// `_print_PolyElement`: `poly.str(self, PRECEDENCE, "%s**%s", "*")`.
    fn print_PolyElement(&self, p: &PolyElem) -> String {
        let k = &p.ring.domain;
        if p.is_zero() {
            return self.print_elem(k, &k.zero());
        }
        let symbols: Vec<String> = (unwrap_all(&p.ring.symbols).iter())
            .map(|s| self.parenthesize(s, PREC_ATOM, true))
            .collect();
        let mut out = String::new();
        for (i, (m, c)) in p.terms(None).into_iter().enumerate() {
            let negative = k.sign(Sign::Negative, &c);
            out.push_str(match (i, negative) {
                (0, true) => "-",
                (0, false) => "",
                (_, true) => " - ",
                (_, false) => " + ",
            });
            let mut factors = vec![];
            if m.iter().all(|e| *e == 0) {
                let s = self.print_elem(k, &c);
                factors.push(match s.strip_prefix('-') {
                    Some(t) if negative => t.to_string(),
                    _ => s,
                });
            } else {
                let c = if negative { k.neg(&c) } else { c };
                if !k.is_one(&c) {
                    factors.push(self.parenthesize_elem(k, &c, PREC_MUL));
                }
            }
            for (e, s) in m.iter().zip(&symbols) {
                match e {
                    0 => {}
                    1 => factors.push(s.clone()),
                    e if *e < 0 => factors.push(format!("{s}**({e})")),
                    e => factors.push(format!("{s}**{e}")),
                }
            }
            out.push_str(&factors.join("*"));
        }
        out
    }

    /// `_print_FracElement`.
    fn print_FracElement(&self, f: &FracElem) -> String {
        if f.denom.is_one() {
            return self.print_PolyElement(&f.numer);
        }
        let ring = Dom::Poly(Arc::clone(&f.ring));
        let part = |p: &PolyElem, level| {
            self.parenthesize_elem(&ring, &El::Poly(Box::new(p.clone())), level)
        };
        format!("{}/{}", part(&f.numer, PREC_MUL), part(&f.denom, PREC_ATOM))
    }

    /// The text of a domain, a ring or an element.
    pub(super) fn print_polys(&self, o: &Obj) -> String {
        match o {
            Obj::Domain(k) => domains::name(k),
            Obj::Ring(r) => self.print_ring("Polynomial ring", r),
            Obj::Field(r) => self.print_ring("Rational function field", r),
            Obj::Order(o) => order_str(o),
            Obj::Elem(e) => self.print_elem(&e.0, &e.1),
            Obj::Dmp(p) => {
                fn nested(printer: &StrPrinter, k: &Dom, v: &[El]) -> String {
                    let v: Vec<String> = (v.iter())
                        .map(|c| match c {
                            El::List(v) => nested(printer, k, v),
                            c => printer.print_elem(k, c),
                        })
                        .collect();
                    format!("[{}]", v.join(", "))
                }
                format!(
                    "DMP_Python({}, {})",
                    nested(self, &p.dom, &p.rep),
                    domains::name(&p.dom)
                )
            }
            _ => not_ported("printing this object of sympy.polys"),
        }
    }
}

/// `precedence(c)` for an element of `k`.
fn elem_precedence(k: &Dom, c: &El) -> f64 {
    let of_poly = |p: &PolyElem| -> f64 {
        let zero = p.ring.zero_monom();
        let one = |(m, c): (&Vec<i64>, &El)| m.iter().sum::<i64>() == 1 && p.ring.domain.is_one(c);
        match p.d.len() {
            0 => elem_precedence(&p.ring.domain, &p.ring.domain.zero()),
            1 => match p.d.get(&zero) {
                Some(c) => elem_precedence(&p.ring.domain, c),
                None if p.d.iter().next().is_some_and(one) => f64::from(PREC_ATOM),
                None => f64::from(PREC_MUL),
            },
            _ => f64::from(PREC_ADD),
        }
    };
    match c {
        El::Poly(p) => of_poly(p),
        El::Frac(f) if f.denom.is_one() => of_poly(&f.numer),
        El::Frac(_) => f64::from(PREC_MUL),
        El::Ex(_) if !k.is_ex() => {
            let e: Expr = to_sympy(k, c);
            super::precedence::prec(&e)
        }
        // (no class of theirs is in PRECEDENCE_VALUES; an int is an Atom too)
        _ => f64::from(PREC_ATOM),
    }
}
