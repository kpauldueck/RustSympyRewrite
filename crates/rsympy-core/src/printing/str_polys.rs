//! The printers for the objects of `sympy.polys`, and for a `Cycle`.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_poly::{Dom, El, FracElem, Order, PolyElem, PolyRing, Sign};

use super::latex::LatexPrinter;
use super::modules;
use super::obj_from_py;
use super::others;
use super::precedence::{PREC_ADD, PREC_ATOM, PREC_MUL};
use super::pretty::{Item, PrettyPrinter, SEQ, Seq};
use super::str::{StrPrinter, StrSettings};
use super::stringpict::Pict;
use crate::categories::grids;
use crate::combinatorics::perm;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::holonomic::ring::Ring;
use crate::parsing::Obj;
use crate::parsing::objects::perm::{cycle_array, cycle_text};
use crate::parsing::protocol::{self, handles};
use crate::parsing::pyop::P;
use crate::parsing::routes_agca;
use crate::physics::py;
use crate::polys::domains::{self, to_sympy, unwrap_all};
use crate::polys::groebner::GroebnerBasis;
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
    /// `_print_GroebnerBasis`.
    pub(super) fn print_GroebnerBasis(&self, e: &Expr) -> String {
        let g = GroebnerBasis::of(e).expect("a GroebnerBasis");
        let order = order_str(&g.opt.order());
        let exprs: Vec<String> = (g.exprs().iter())
            .map(|a| self.print_Add(a, Some(&order)))
            .collect();
        let mut args = vec![format!("[{}]", exprs.join(", "))];
        args.extend(g.opt.gens.iter().map(|x| self.print(x)));
        args.push(format!("domain='{}'", domains::name(g.opt.dom())));
        args.push(format!("order='{order}'"));
        format!("GroebnerBasis({})", args.join(", "))
    }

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
            El::Real(x) if let Dom::RR(prec) = k => {
                // `str(mpf)`, with the digits of the element's context
                let digits = rsympy_mpf::prec_to_dps(*prec);
                rsympy_mpf::to_str(x, digits, true, None, None, false)
            }
            El::Cplx(z) if let Dom::CC(prec) = k => {
                let digits = rsympy_mpf::prec_to_dps(*prec);
                let text = rsympy_mpf::mpc_to_str(z, digits, true, None, None, false);
                format!("({text})")
            }
            El::Real(_) | El::Cplx(_) => not_ported("str() of an mpmath number"),
            El::Ext(_) => self.print(&to_sympy(k, c)),
            El::Alg(v) if let Dom::Alg(f) = k => routes_agca::anp_repr(&Dom::QQ, v, &f.modulus),
            El::Alg(_) | El::List(_) => not_ported("str() of an ANP"),
        }
    }

    /// `parenthesize(c, level, strict=True)`.
    fn parenthesize_elem(&self, k: &Dom, c: &El, level: i32) -> String {
        let s = self.print_elem(k, c);
        match elem_precedence(k, c) < f64::from(level) {
            true => format!("({s})"),
            false => s,
        }
    }

    /// `_print_PolyElement`: `poly.str(self, PRECEDENCE, "%s**%s", "*")`.
    fn print_PolyElement(&self, p: &PolyElem) -> String {
        poly_text(
            p,
            &Printer {
                elem: &|k, c| self.print_elem(k, c),
                parens: &|s| format!("({s})"),
                symbol: &|s| self.parenthesize(s, PREC_ATOM, true),
                power: &|s, e| match e {
                    e if e < 0 => format!("{s}**({e})"),
                    e => format!("{s}**{e}"),
                },
                mul: "*",
            },
        )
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
            // PolynomialRingBase.__str__
            o if let Some(r) = Ring::of(o) => {
                let gens: Vec<String> = r.gens.iter().map(super::str_of).collect();
                format!("{}[{}]", domains::name(&r.dom), gens.join(","))
            }
            Obj::Array(a) => a.borrow().text(&|o| self.print_obj(&super::obj_from_py(o))),
            // `DiagramGrid.__str__`: the lists of its objects
            Obj::Inst(i) if let Some(rows) = grids::cells(i) => {
                let cell = |c: &Option<Expr>| c.as_ref().map_or("None".into(), |c| self.print(c));
                let row = |r: &Vec<Option<Expr>>| {
                    let cells: Vec<String> = r.iter().map(cell).collect();
                    format!("[{}]", cells.join(", "))
                };
                let rows: Vec<String> = rows.iter().map(row).collect();
                format!("[{}]", rows.join(", "))
            }
            Obj::Inst(i) if let Some(m) = protocol::matrix_of(i) => {
                self.print_obj(&obj_from_py(&m))
            }
            Obj::Inst(i) if handles(o).is_some() => {
                let print = |x: &Obj| self.print_obj(&obj_from_py(x));
                protocol::print(i, "_sympystr", &print).unwrap_or_else(|| py::str(o))
            }
            o if let Some(f) = routes_agca::as_dmf(o) => crate::polys::agca::modules::dmf_str(f),
            o if modules::is_ours(o) => P(o.clone()).text(false),
            o if let Some(e) = others::as_integral(o) => self.print(&e),
            // _print_Cycle
            o => match cycle_text(o) {
                Some(t) => t.replace(',', ""),
                None => others::str(o),
            },
        }
    }
}

/// How a printer writes the parts of a `PolyElement`.
pub(super) struct Printer<'a> {
    /// `printer._print(c)`.
    pub(super) elem: &'a dyn Fn(&Dom, &El) -> String,
    /// The text in parentheses.
    pub(super) parens: &'a dyn Fn(&str) -> String,
    pub(super) symbol: &'a dyn Fn(&Expr) -> String,
    pub(super) power: &'a dyn Fn(&str, i64) -> String,
    pub(super) mul: &'a str,
}

/// `poly.str(printer, PRECEDENCE, exp_pattern, mul_symbol)`.
pub(super) fn poly_text(p: &PolyElem, how: &Printer<'_>) -> String {
    let k = &p.ring.domain;
    if p.is_zero() {
        return (how.elem)(k, &k.zero());
    }
    let symbols: Vec<String> = unwrap_all(&p.ring.symbols).iter().map(how.symbol).collect();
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
            let s = (how.elem)(k, &c);
            factors.push(match s.strip_prefix('-') {
                Some(t) if negative => t.to_string(),
                _ => s,
            });
        } else {
            let c = if negative { k.neg(&c) } else { c };
            if !k.is_one(&c) {
                let s = (how.elem)(k, &c);
                factors.push(match elem_precedence(k, &c) < f64::from(PREC_MUL) {
                    true => (how.parens)(&s),
                    false => s,
                });
            }
        }
        for (e, s) in m.iter().zip(&symbols) {
            match e {
                0 => {}
                1 => factors.push(s.clone()),
                e => factors.push((how.power)(s, *e)),
            }
        }
        out.push_str(&factors.join(how.mul));
    }
    out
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

/// The objects of `sympy.polys` in LaTeX.
#[allow(non_snake_case)]
impl LatexPrinter {
    fn latex_elem(&self, k: &Dom, c: &El) -> String {
        match c {
            El::Int(n) => n.to_string(),
            // emptyPrinter
            El::Ff(n) if let Dom::FF(f) = k => {
                format!(r"\mathtt{{\text{{{n} mod {}}}}}", f.modulus)
            }
            El::Ex(_) if !k.is_ex() => self.print(&to_sympy(k, c)),
            El::Poly(p) => poly_text(
                p,
                &Printer {
                    elem: &|k, c| self.latex_elem(k, c),
                    parens: &|s| self.add_parens(s),
                    symbol: &|s| self.parenthesize(s, PREC_ATOM, true),
                    power: &|s, e| match e {
                        // (a text for `%d`)
                        e if e < 0 => raise(
                            ErrorKind::TypeError,
                            "%d format: a real number is required, not str",
                        ),
                        e => format!("{{{s}}}^{{{e}}}"),
                    },
                    mul: &self.mul_symbol_latex,
                },
            ),
            El::Frac(f) => {
                let ring = Dom::Poly(Arc::clone(&f.ring));
                let part = |p: &PolyElem| self.latex_elem(&ring, &El::Poly(Box::new(p.clone())));
                match f.denom.is_one() {
                    true => part(&f.numer),
                    false => format!(r"\frac{{{}}}{{{}}}", part(&f.numer), part(&f.denom)),
                }
            }
            // emptyPrinter
            c => {
                let c = (k.clone(), c.clone());
                let text = super::Obj::Other(Obj::Elem(Rc::new(c))).py_str();
                self.print_obj(&super::Obj::Str(text))
            }
        }
    }

    fn latex_domain(&self, k: &Dom) -> String {
        let over = |r: &PolyRing| {
            let v: Vec<String> = (unwrap_all(&r.symbols).iter())
                .map(|s| self.print(s))
                .collect();
            (self.latex_domain(&r.domain), v.join(", "))
        };
        match k {
            Dom::FF(f) => format!(r"\mathbb{{F}}_{{{}}}", f.modulus),
            Dom::ZZ => r"\mathbb{Z}".to_string(),
            Dom::QQ => r"\mathbb{Q}".to_string(),
            Dom::RR(_) => r"\mathbb{R}".to_string(),
            Dom::CC(_) => r"\mathbb{C}".to_string(),
            Dom::Poly(r) => {
                let (k, v) = over(r);
                format!(r"{k}\left[{v}\right]")
            }
            Dom::Frac(r) => {
                let (k, v) = over(r);
                format!(r"{k}\left({v}\right)")
            }
            // emptyPrinter
            k => self.print_obj(&super::Obj::Str(domains::name(k))),
        }
    }

    /// The text of a domain, an element or a `Cycle`.
    pub(super) fn print_other(&self, o: &Obj) -> String {
        match o {
            Obj::Domain(k) => self.latex_domain(k),
            Obj::Dmp(_) => no_ring(),
            Obj::Elem(e) => self.latex_elem(&e.0, &e.1),
            // _print_PolynomialRingBase
            o if let Some(r) = Ring::of(o) => {
                let gens: Vec<String> = r.gens.iter().map(|g| self.print(g)).collect();
                let domain = self.latex_domain(&r.dom);
                format!(r"{domain}\left[{}\right]", gens.join(", "))
            }
            Obj::Array(a) => self.print(&a.borrow().to_expr()),
            // _print_DiagramGrid
            Obj::Inst(i) if let Some(rows) = grids::cells(i) => {
                let columns = "c".repeat(rows.first().map_or(0, Vec::len));
                let row = |r: &Vec<Option<Expr>>| {
                    let cell = |c: &Option<Expr>| c.as_ref().map(|c| self.print(c));
                    let cells: Vec<String> = r
                        .iter()
                        .map(|c| cell(c).unwrap_or_default() + " ")
                        .collect();
                    cells.join("& ")
                };
                let rows: Vec<String> = rows.iter().map(row).collect();
                format!(
                    "\\begin{{array}}{{{columns}}}\n{}\n\\end{{array}}\n",
                    rows.join("\\\\\n")
                )
            }
            Obj::Inst(i) if let Some(m) = protocol::matrix_of(i) => {
                self.print_obj(&obj_from_py(&m))
            }
            Obj::Inst(i) if handles(o).is_some() => {
                let print = |x: &Obj| self.print_obj(&obj_from_py(x));
                protocol::print(i, "_latex", &print)
                    // emptyPrinter
                    .unwrap_or_else(|| self.print_obj(&super::Obj::Str(py::str(o))))
            }
            o if modules::is_ours(o) => self.print_module(o),
            o if let Some(p) = others::partition(o) => self.print(&p),
            o if let Some(t) = others::latex_basic(o, &|x| self.print_obj(&obj_from_py(x))) => t,
            Obj::Inst(i) if i.class_name() == "FreeGroupElement" => {
                let items = others::word_items(i);
                let items: Vec<String> = items
                    .iter()
                    .map(|x| self.print_obj(&obj_from_py(x)))
                    .collect();
                format!(r"\left( {}\right)", items.join(r", \  "))
            }
            o if let Some(e) = others::as_integral(o) => self.print(&e),
            // _print_Cycle
            o => match cycle_array(o) {
                Some(a) => perm::cycles_latex(&a),
                None => self.print_obj(&super::Obj::Str(others::latex(o))),
            },
        }
    }

    /// `_print_Poly`.
    pub(super) fn print_Poly(&self, p: &Poly) -> String {
        let mut terms: Vec<String> = Vec::new();
        let mut push = |sign: &str, t: &str| terms.extend([sign.to_string(), t.to_string()]);
        for (monom, coeff) in p.terms(None) {
            let s_monom: String = (monom.iter().zip(&p.gens))
                .filter(|(e, _)| **e > 0)
                .map(|(e, g)| match e {
                    1 => self.print(g),
                    e => self.print(&crate::ops::pow(g, &Expr::integer(*e))),
                })
                .collect();
            let mut s_term = self.print(&coeff);
            if !s_monom.is_empty() {
                if coeff.is_Add() {
                    s_term = self.add_parens(&s_term);
                } else if coeff.is_cls(C::One) {
                    push("+", &s_monom);
                    continue;
                } else if coeff.is_cls(C::NegativeOne) {
                    push("-", &s_monom);
                    continue;
                }
                s_term = format!("{s_term} {s_monom}");
            }
            match s_term.strip_prefix('-') {
                Some(t) => push("-", t),
                None => push("+", &s_term),
            }
        }
        if terms.remove(0) == "-" {
            terms[0].insert(0, '-');
        }
        let mut args = vec![terms.join(" ")];
        args.extend(p.gens.iter().map(|g| self.print(g)));
        args.push(format!("domain={}", self.latex_domain(p.dom())));
        let class = if p.pure { "PurePoly" } else { "Poly" };
        format!(
            r"\operatorname{{{class}}}{{\left( {} \right)}}",
            args.join(", ")
        )
    }
}

/// The objects of `sympy.polys` in two dimensions.
impl PrettyPrinter {
    /// `_print_GroebnerBasis`.
    #[allow(non_snake_case)]
    pub(super) fn print_GroebnerBasis(&self, e: &Expr) -> Pict {
        let g = GroebnerBasis::of(e).expect("a GroebnerBasis");
        let order = order_str(&g.opt.order());
        let exprs = g.exprs();
        let exprs = exprs
            .iter()
            .map(|a| Item::P(self.print_Add(a, Some(&order))))
            .collect();
        let exprs = self.print_seq(exprs, &SEQ);
        let mut args = vec![Item::P(exprs.brackets(self.sym, "[", "]", false))];
        args.extend(g.opt.gens.iter().map(Item::E));
        args.push(Item::P(
            Pict::from("domain=").right(self.pretty_domain(g.opt.dom())),
        ));
        args.push(Item::P(Pict::from(format!("order={order}"))));
        let args = self.print_seq(args, &SEQ).parens(self.sym);
        args.left("GroebnerBasis")
    }

    fn pretty_domain(&self, k: &Dom) -> Pict {
        let (sym, unicode) = (self.sym, self.sym.unicode);
        let atom = |name: &str, ascii: &'static str| match unicode {
            true => sym.atom_or(name, ""),
            false => ascii,
        };
        let float = |name: &str, ascii: &'static str, precision: i64| match precision {
            53 => Pict::from(atom(name, ascii)),
            p => Pict::from(sym.pretty_symbol(&format!("{}_{p}", atom(name, ascii)), false)),
        };
        let over = |r: &PolyRing, left: &'static str, right: &'static str| {
            let symbols = unwrap_all(&r.symbols);
            let mut args: Vec<Item<'_>> = symbols.iter().map(Item::E).collect();
            if r.order != Order::Lex {
                let order = Pict::from("order=").right(Pict::from(order_str(&r.order)));
                args.push(Item::P(order));
            }
            let how = Seq { left, right, ..SEQ };
            self.print_seq(args, &how)
                .left(self.pretty_domain(&r.domain))
        };
        match k {
            Dom::FF(f) => {
                let name = match unicode {
                    true => format!("{}_{}", atom("Integers", ""), f.modulus),
                    false => format!("GF({})", f.modulus),
                };
                Pict::from(sym.pretty_symbol(&name, false))
            }
            Dom::ZZ => Pict::from(atom("Integers", "ZZ")),
            Dom::QQ => Pict::from(atom("Rationals", "QQ")),
            Dom::RR(p) => float("Reals", "RR", *p),
            Dom::CC(p) => float("Complexes", "CC", *p),
            Dom::Poly(r) => over(r, "[", "]"),
            Dom::Frac(r) => over(r, "(", ")"),
            // emptyPrinter
            k => Pict::from(domains::name(k)),
        }
    }

    /// `_print_Cycle` for the array form of what the `Cycle` is.
    pub(super) fn pretty_cycle(&self, a: &[usize]) -> Pict {
        let cycles = perm::cyclic_form(a);
        if cycles.is_empty() {
            let last = a
                .len()
                .checked_sub(1)
                .map_or(String::new(), |n| n.to_string());
            return Pict::from(last).parens(self.sym);
        }
        let text = |c: &Vec<usize>| {
            let v: Vec<String> = c.iter().map(ToString::to_string).collect();
            format!("({})", v.join(" "))
        };
        Pict::from(cycles.iter().map(text).collect::<String>())
    }

    /// The text of a domain, a ring, an element or a `Cycle`.
    pub(super) fn print_other(&self, o: &Obj) -> Pict {
        match o {
            Obj::Domain(k) => self.pretty_domain(k),
            Obj::Dmp(_) => no_ring(),
            // emptyPrinter
            Obj::Elem(e) if !matches!(e.1, El::Poly(_) | El::Frac(_)) => {
                Pict::from(super::Obj::Other(o.clone()).py_str())
            }
            Obj::Ring(_) | Obj::Field(_) | Obj::Order(_) | Obj::Elem(_) => {
                Pict::from(StrPrinter::new(StrSettings::default()).print_polys(o))
            }
            // _print_PolynomialRingBase
            o if let Some(r) = Ring::of(o) => {
                let gens = r.gens.iter().map(Item::from).collect();
                let how = Seq {
                    left: "[",
                    right: "]",
                    ..SEQ
                };
                self.print_seq(gens, &how).left(self.pretty_domain(&r.dom))
            }
            Obj::Array(a) => self.print(&a.borrow().to_expr()),
            // _print_DiagramGrid
            Obj::Inst(i) if let Some(rows) = grids::cells(i) => {
                let cell = |c: &Option<Expr>| match c {
                    Some(c) => self.print(c),
                    None => Pict::from(" "),
                };
                let rows: Vec<Vec<Pict>> = (rows.iter())
                    .map(|r| r.iter().map(cell).collect())
                    .collect();
                self.grid(&rows)
            }
            Obj::Inst(i) if let Some(m) = protocol::matrix_of(i) => {
                self.print_obj(&obj_from_py(&m))
            }
            Obj::Inst(i) if handles(o).is_some() => {
                protocol::pretty(i, self).unwrap_or_else(|| Pict::from(py::str(o)))
            }
            o if let Some(p) = others::partition(o) => self.print(&p),
            o if modules::is_ours(o) => self.print_module(o),
            o if let Some(e) = others::as_integral(o) => self.print(&e),
            o => match cycle_array(o) {
                Some(a) => self.pretty_cycle(&a),
                None => Pict::from(others::pretty(o)),
            },
        }
    }
}

/// `_print_DMP` of the LaTeX and pretty printers: `if p.ring is not None`.
fn no_ring() -> ! {
    raise(
        ErrorKind::AttributeError,
        "'DMP_Python' object has no attribute 'ring'",
    )
}
