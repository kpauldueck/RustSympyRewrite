//! The objects of `sympy.polys` in the oracle's encoding: `Poly` among the
//! expressions, and the domains, rings and elements that are no `Basic`
//! (`_structured` in `oracle/suite/codec.py`).

use rsympy_num::InOrder;
use std::fmt::Write;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_mpf::Mpf;
use rsympy_num::Rational;
use rsympy_poly::fields::FracElem;
use rsympy_poly::{Dom, El, Order, PolyElem, PolyRing};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::{Obj, anp, domainmatrix, routes_agca, routes_modules};
use crate::polys::agca::extensions;
use crate::polys::dmf::Dmf;
use crate::polys::domains::{self, ex, ex_el, unwrap, wrap_all};
use crate::polys::matrices::ddm::Ddm;
use crate::polys::matrices::sdm::Sdm;
use crate::polys::matrices::{DomainMatrix, Rep, Shape};
use crate::polys::options::{Extension, Value};
use crate::polys::{DMP, Poly};

use super::Parser;

/// The text of `ANP(rep, mod, dom)`.
pub(crate) fn anp_text(rep: &DMP, modulus: &DMP) -> String {
    let mut out = String::from("ANP_(");
    write_nested(&mut out, &rep.dom, &rep.rep);
    out.push_str(", ");
    write_nested(&mut out, &modulus.dom, &modulus.rep);
    out.push_str(", ");
    write_domain(&mut out, &rep.dom);
    out.push(')');
    out
}

/// The text of a `DMF`.
pub(crate) fn dmf_text(f: &Dmf) -> String {
    let mut out = String::from("DMF_(");
    write_nested(&mut out, &f.dom, &f.num);
    out.push_str(", ");
    write_nested(&mut out, &f.dom, &f.den);
    out.push_str(", ");
    write_domain(&mut out, &f.dom);
    let _ = write!(out, ", {})", f.lev);
    out
}

/// The object of `{"obj": [type, text]}`; `None` for a class of another
/// area.
pub fn parse_obj(text: &str) -> Option<Obj> {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let o = p.poly_object()?;
    p.skip_ws();
    if p.pos != p.src.len() {
        p.fail("trailing text");
    }
    Some(o)
}

/// Python lets a polynomial over QQ hold an `int`; the coefficients here
/// have the type of their domain.
fn in_domain(k: &Dom, rep: Vec<El>) -> Vec<El> {
    rep.into_iter()
        .map(|c| match c {
            El::List(v) => El::List(in_domain(k, v)),
            c => own(k, c),
        })
        .collect()
}

fn own(k: &Dom, c: El) -> El {
    if std::mem::discriminant(&c) == std::mem::discriminant(&k.zero()) {
        return c;
    }
    not_ported(format!(
        "a polynomial over {} with coefficients of another type",
        domains::name(k)
    ))
}

impl Parser<'_> {
    /// A polynomial object at this place, or `None` if there is another
    /// thing.
    pub(super) fn poly_object(&mut self) -> Option<Obj> {
        let start = self.pos;
        let name = self.ident();
        self.pos = start;
        let o = match name.as_str() {
            "PolyRing_" => Obj::Ring(self.ring("PolyRing_")),
            "PuiseuxRing_" => {
                self.ident();
                self.expect(b'(');
                let symbols = wrap_all(&self.tuple_of(Self::expr));
                self.expect(b',');
                let domain = self.domain();
                self.expect(b')');
                let r = PolyRing::new(symbols, domain, Order::Lex);
                crate::parsing::routes_puiseux::ring_obj(&r)
            }
            "MutableDenseNDimArray" | "MutableSparseNDimArray" => {
                self.ident();
                let class = super::array_class(&name).expect("one of the arrays");
                let args = self.args();
                self.array(class, args).into_obj()
            }
            "FracField_" => Obj::Field(self.ring("FracField_")),
            "DMP_" => {
                self.ident();
                self.expect(b'(');
                let rep = self.nested();
                self.expect(b',');
                let dom = self.domain();
                self.expect(b',');
                let lev = self.int().as_usize().unwrap_or_else(|| self.fail("lev"));
                self.expect(b')');
                Obj::Dmp(Rc::new(DMP::new(in_domain(&dom, rep), &dom, lev)))
            }
            "PolyElement_" | "FracElement_" | "MPQ_" | "FF_" | "GaussianInteger_"
            | "GaussianRational_" | "EXElement_" | "RealElement_" | "ComplexElement_"
            | "ExtElement_" => Obj::Elem(Rc::new(self.elem())),
            "ANP_" => {
                self.ident();
                self.expect(b'(');
                let (rep, modulus, dom) = self.anp();
                self.expect(b')');
                anp::anp_over(rep, modulus, &dom)
            }
            "DMF_" => {
                self.ident();
                self.expect(b'(');
                let num = self.nested();
                self.expect(b',');
                let den = self.nested();
                self.expect(b',');
                let dom = self.domain();
                self.expect(b',');
                let lev = self.int().as_usize().unwrap_or_else(|| self.fail("lev"));
                self.expect(b')');
                let (num, den) = (in_domain(&dom, num), in_domain(&dom, den));
                Obj::Py(Rc::new(Dmf { num, den, lev, dom }))
            }
            "ZZ" | "QQ" | "ZZ_I" | "QQ_I" | "EX" | "EXRAW" | "GF_" | "RR_" | "CC_"
            | "PolyDomain_" | "FracDomain_" | "AlgField_" | "ExtField_" => {
                Obj::Domain(self.domain())
            }
            "DomainMatrix_" => {
                self.ident();
                self.expect(b'(');
                let m = self.domain_matrix();
                self.expect(b')');
                domainmatrix::wrap(m)
            }
            "DDM_" | "SDM_" => domainmatrix::wrap_rep(self.domain_matrix()),
            _ => return None,
        };
        Some(o)
    }

    fn keyword(&mut self, name: &str) {
        if self.ident() != name {
            self.fail(&format!("expected {name}"));
        }
    }

    /// `(a, b, )`.
    fn tuple_of<T>(&mut self, mut item: impl FnMut(&mut Self) -> T) -> Vec<T> {
        self.items(b'(', b')', &mut item)
    }

    fn items<T>(&mut self, open: u8, close: u8, item: &mut dyn FnMut(&mut Self) -> T) -> Vec<T> {
        self.expect(open);
        let mut out = Vec::new();
        while !self.eat(close) {
            out.push(item(self));
            if !self.eat(b',') {
                self.expect(close);
                break;
            }
        }
        out
    }

    fn small(&mut self) -> i64 {
        let i = self.int().as_i64();
        i.unwrap_or_else(|| self.fail("a small number"))
    }

    fn bool(&mut self) -> bool {
        self.ident() == "True"
    }

    /// `Poly(nested, domain, gens)`, after the name.
    pub(super) fn poly(&mut self, pure: bool) -> Expr {
        self.expect(b'(');
        let rep = self.nested();
        self.expect(b',');
        let dom = self.domain();
        self.expect(b',');
        let gens = self.tuple_of(Self::expr);
        self.expect(b')');
        let rep = DMP::new(in_domain(&dom, rep), &dom, gens.len() - 1);
        Poly {
            pure,
            ..Poly::new(rep, gens)
        }
        .expr()
    }

    fn nested(&mut self) -> Vec<El> {
        self.items(b'[', b']', &mut |p| {
            if p.peek() == Some(b'[') {
                El::List(p.nested())
            } else {
                p.elem().1
            }
        })
    }

    fn ring(&mut self, name: &str) -> Arc<PolyRing> {
        self.keyword(name);
        self.expect(b'(');
        let symbols = self.tuple_of(Self::expr);
        self.expect(b',');
        let dom = self.domain();
        self.expect(b',');
        let order = self.string();
        self.expect(b')');
        let order = match order.rsplit('.').next() {
            Some(n @ ("lex" | "grlex" | "grevlex" | "ilex" | "igrlex" | "igrevlex")) => {
                Order::from_name(n)
            }
            _ => not_ported(format!("the monomial order {order}")),
        };
        PolyRing::new(wrap_all(&symbols), dom, order)
    }

    fn domain(&mut self) -> Dom {
        let save = self.pos;
        let name = self.ident();
        match name.as_str() {
            "ZZ" => return Dom::ZZ,
            "QQ" => return Dom::QQ,
            "ZZ_I" => return Dom::ZZI,
            "QQ_I" => return Dom::QQI,
            "EX" => return domains::ex_domain(),
            "EXRAW" => return domains::exraw_domain(),
            "PolyDomain_" => {
                self.expect(b'(');
                let r = self.ring("PolyRing_");
                self.expect(b')');
                return Dom::Poly(r);
            }
            "FracDomain_" => {
                self.expect(b'(');
                let r = self.ring("FracField_");
                self.expect(b')');
                return Dom::Frac(r);
            }
            "GF_" => {
                self.expect(b'(');
                let n = self.int();
                self.expect(b',');
                let sym = self.bool();
                self.expect(b')');
                return Dom::gf(n, sym);
            }
            "RR_" | "CC_" => {
                self.expect(b'(');
                let n = self.small();
                self.expect(b')');
                return if name == "RR_" {
                    Dom::RR(n)
                } else {
                    Dom::CC(n)
                };
            }
            "AlgField_" => {
                self.expect(b'(');
                if self.domain() != Dom::QQ {
                    not_ported("an algebraic field over another field");
                }
                self.expect(b',');
                let ext = self.tuple_of(Self::expr);
                self.expect(b',');
                let save = self.pos;
                let alias = match self.ident().as_str() {
                    "None" => None,
                    _ => {
                        self.pos = save;
                        Some(self.expr())
                    }
                };
                self.expect(b')');
                return domains::algebraic_field_as(&ext, alias);
            }
            "ExtField_" => {
                self.expect(b'(');
                let modulus = self.expr();
                self.expect(b')');
                let modulus = Poly::of(&modulus).unwrap_or_else(|| self.fail("a Poly"));
                return extensions::finite_extension(modulus);
            }
            _ => {}
        }
        self.pos = save;
        not_ported(format!("the domain {name}"))
    }

    /// `(sign, man, exp, bc)`.
    fn mpf(&mut self) -> Mpf {
        self.expect(b'(');
        let sign = self.small() as u8;
        self.expect(b',');
        let man = self.int();
        self.expect(b',');
        let exp = self.int();
        self.expect(b',');
        let bc = self.small();
        self.expect(b')');
        Mpf { sign, man, exp, bc }
    }

    /// An element, and the domain its type tells. (EXRAW's elements are
    /// expressions.)
    fn elem(&mut self) -> (Dom, El) {
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == b'-')
            && self.src.get(self.pos..self.pos + 2) != Some(b"-o")
        {
            return (Dom::ZZ, El::Int(self.int()));
        }
        let save = self.pos;
        let name = self.ident();
        if !name.ends_with('_') || name == "New_" {
            self.pos = save;
            let e = self.expr();
            return (domains::exraw_domain(), ex_el(&e));
        }
        self.expect(b'(');
        let r = match name.as_str() {
            "MPQ_" => (Dom::QQ, El::Rat(self.fraction())),
            "FF_" => {
                let v = self.int();
                self.expect(b',');
                let n = self.int();
                self.expect(b',');
                let d = Dom::gf(n, self.bool());
                (d, El::Ff(v))
            }
            "GaussianInteger_" => {
                let x = self.int();
                self.expect(b',');
                let y = self.int();
                (Dom::ZZI, El::GaussZ(Box::new((x, y))))
            }
            "GaussianRational_" => {
                let mut part = || {
                    self.keyword("MPQ_");
                    self.expect(b'(');
                    let q = self.fraction();
                    self.expect(b')');
                    self.eat(b',');
                    q
                };
                let z = (part(), part());
                (Dom::QQI, El::GaussQ(Box::new(z)))
            }
            "EXElement_" => {
                let e = self.expr();
                (domains::ex_domain(), ex_el(&e))
            }
            "RealElement_" => {
                let x = self.mpf();
                self.expect(b',');
                (Dom::RR(self.small()), El::real(x))
            }
            "ComplexElement_" => {
                let v = self.tuple_of(Self::mpf);
                self.expect(b',');
                let [re, im] = <[Mpf; 2]>::try_from(v).unwrap_or_else(|_| self.fail("(re, im)"));
                (Dom::CC(self.small()), El::Cplx(Box::new((re, im))))
            }
            "PolyElement_" => {
                let r = self.ring("PolyRing_");
                self.expect(b',');
                let p = self.terms(&r);
                (Dom::Poly(r), El::Poly(Box::new(p)))
            }
            "FracElement_" => {
                let r = self.ring("FracField_");
                self.expect(b',');
                let (_, n) = self.elem();
                self.expect(b',');
                let (_, d) = self.elem();
                let f = FracElem::new_raw(&r, n.as_poly().clone(), d.as_poly().clone());
                (Dom::Frac(r), El::Frac(Box::new(f)))
            }
            "ANP_" => {
                // (its field is known where the element stands)
                (Dom::QQ, El::Alg(self.anp().0))
            }
            "ExtElement_" => {
                let rep = self.nested();
                self.expect(b',');
                let k = self.domain();
                let Dom::Ext(f) = &k else {
                    self.fail("an extension")
                };
                let rep = in_domain(&f.domain, rep);
                (k, El::Ext(rep))
            }
            _ => not_ported(format!("objects written {name}")),
        };
        self.expect(b')');
        r
    }

    /// `rep, mod, QQ`, the arguments of `ANP`.
    fn anp(&mut self) -> (Vec<El>, Vec<El>, Dom) {
        let rep = self.nested();
        self.expect(b',');
        let modulus = self.nested();
        self.expect(b',');
        (rep, modulus, self.domain())
    }

    /// `DDM_([[..], ..], (m, n), domain)` or `SDM_({i: {j: ..}}, ..)`.
    fn domain_matrix(&mut self) -> DomainMatrix {
        let dense = self.ident() == "DDM_";
        self.expect(b'(');
        if dense {
            let rows = self.items(b'[', b']', &mut |p| {
                p.items(b'[', b']', &mut |p| p.elem().1)
            });
            let (shape, k) = self.shape_and_domain();
            return Ddm::new(rows, shape, &k).into();
        }
        let rows = self.items(b'{', b'}', &mut |p| {
            let i = p.key();
            let row = p.items(b'{', b'}', &mut |p| (p.key(), p.elem().1));
            (i, row)
        });
        let (shape, k) = self.shape_and_domain();
        let map = rows
            .into_iter()
            .map(|(i, r)| (i, r.into_iter().collect()))
            .collect();
        Sdm::new(map, shape, &k).into()
    }

    /// `i:` in a dict.
    fn key(&mut self) -> usize {
        let i = self.int().as_usize();
        self.expect(b':');
        i.unwrap_or_else(|| self.fail("an index"))
    }

    /// `, (m, n), domain)`.
    fn shape_and_domain(&mut self) -> (Shape, Dom) {
        self.expect(b',');
        let shape = self.tuple_of(|p| p.small() as usize);
        self.expect(b',');
        let k = self.domain();
        self.expect(b')');
        ((shape[0], shape[1]), k)
    }

    fn fraction(&mut self) -> Rational {
        let n = self.int();
        self.expect(b',');
        let d = self.int();
        Rational::new(n, d).unwrap_or_else(|_| self.fail("a denominator"))
    }

    fn terms(&mut self, r: &Arc<PolyRing>) -> PolyElem {
        let terms = self.tuple_of(|p| {
            p.expect(b'(');
            let m = p.tuple_of(Self::small);
            p.expect(b',');
            let c = own(&r.domain, p.elem().1);
            p.expect(b')');
            (m.into_iter().collect(), c)
        });
        r.raw(terms.into_iter().collect())
    }
}

// ---------------------------------------------------------------------------
// encoding

fn write_tuple<T>(out: &mut String, v: &[T], mut item: impl FnMut(&mut String, &T)) {
    out.push('(');
    for x in v {
        item(out, x);
        out.push_str(", ");
    }
    out.push(')');
}

fn write_symbols(out: &mut String, r: &PolyRing) {
    write_tuple(out, &r.symbols, |out, s| super::write_expr(out, &unwrap(s)));
}

fn write_ring(out: &mut String, name: &str, r: &PolyRing) {
    out.push_str(name);
    out.push('(');
    write_symbols(out, r);
    out.push_str(", ");
    write_domain(out, &r.domain);
    let _ = write!(out, ", 'sympy.{}')", r.order.name());
}

/// The text of the `PuiseuxRing` with these symbols and this domain.
pub(crate) fn puiseux_ring_text(r: &PolyRing) -> String {
    let mut out = "PuiseuxRing_(".to_string();
    write_symbols(&mut out, r);
    out.push_str(", ");
    write_domain(&mut out, &r.domain);
    out.push(')');
    out
}

/// The text of a `PuiseuxPoly`.
pub(crate) fn puiseux_text(p: &crate::polys::puiseux::PuiseuxPoly) -> String {
    let ints = |m: &Option<Vec<i64>>| match m {
        None => "None".to_string(),
        Some(m) => {
            let v: Vec<String> = m.iter().map(|e| format!("{e}, ")).collect();
            format!("({})", v.concat())
        }
    };
    let mut poly = String::new();
    write_poly_elem(&mut poly, &p.poly);
    format!(
        "New_(1, 'sympy.polys.puiseux.PuiseuxPoly', None, {{'ring': {}, 'poly': {poly}, \
         'monom': {}, 'ns': {}}})",
        puiseux_ring_text(p.ring()),
        ints(&p.monom),
        ints(&p.ns),
    )
}

fn write_domain(out: &mut String, k: &Dom) {
    match k {
        Dom::ZZ => out.push_str("ZZ"),
        Dom::QQ => out.push_str("QQ"),
        Dom::ZZI => out.push_str("ZZ_I"),
        Dom::QQI => out.push_str("QQ_I"),
        Dom::EX(_) => out.push_str("EX"),
        Dom::EXRAW(_) => out.push_str("EXRAW"),
        Dom::FF(f) => {
            let _ = write!(out, "GF_({}, {})", f.modulus, super::py_bool(f.symmetric));
        }
        Dom::RR(p) => {
            let _ = write!(out, "RR_({p})");
        }
        Dom::CC(p) => {
            let _ = write!(out, "CC_({p})");
        }
        Dom::Alg(a) => {
            out.push_str("AlgField_(QQ, ");
            write_tuple(out, &a.orig_ext, |out, e| {
                super::write_expr(out, &unwrap(e))
            });
            out.push_str(", ");
            match &a.alias {
                Some(x) => super::write_expr(out, &unwrap(x)),
                None => out.push_str("None"),
            }
            out.push(')');
        }
        Dom::Ext(f) => {
            out.push_str("ExtField_(");
            super::write_expr(out, &extensions::modulus(f).into_expr());
            out.push(')');
        }
        Dom::Poly(r) => {
            out.push_str("PolyDomain_(");
            write_ring(out, "PolyRing_", r);
            out.push(')');
        }
        Dom::Frac(r) => {
            out.push_str("FracDomain_(");
            write_ring(out, "FracField_", r);
            out.push(')');
        }
    }
}

fn write_mpq(out: &mut String, q: &Rational) {
    let _ = write!(out, "MPQ_({}, {})", q.numer(), q.denom());
}

fn write_nested(out: &mut String, k: &Dom, v: &[El]) {
    out.push('[');
    for (i, c) in v.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        match c {
            El::List(v) => write_nested(out, k, v),
            c => write_elem(out, k, c),
        }
    }
    out.push(']');
}

thread_local! {
    static DICT_ORDER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` with the terms of every `PolyElement` that is written in sorted
/// order. A `PolyElement` is a dict: two that hold the same terms in another
/// order are equal, and each has its own text.
pub fn with_sorted_terms<T>(f: impl FnOnce() -> T) -> T {
    let old = DICT_ORDER.replace(true);
    let r = f();
    DICT_ORDER.set(old);
    r
}

/// Whether [`with_sorted_terms`] is at work: texts to compare by value.
pub(crate) fn by_value() -> bool {
    DICT_ORDER.get()
}

fn write_poly_elem(out: &mut String, p: &PolyElem) {
    out.push_str("PolyElement_(");
    write_ring(out, "PolyRing_", &p.ring);
    out.push_str(", (");
    let mut terms: Vec<_> = p.d.iter().collect();
    if DICT_ORDER.get() {
        terms.in_order_by(|a, b| a.0.cmp(b.0));
    }
    for (m, c) in terms {
        out.push_str("((");
        for (i, e) in m.iter().enumerate() {
            let _ = write!(out, "{}{e}", if i > 0 { ", " } else { "" });
        }
        out.push_str(if m.len() == 1 { ",), " } else { "), " });
        write_elem(out, &p.ring.domain, c);
        out.push_str("), ");
    }
    out.push_str("))");
}

fn write_elem(out: &mut String, k: &Dom, a: &El) {
    match a {
        El::Int(n) => {
            let _ = write!(out, "{n}");
        }
        El::Rat(q) => write_mpq(out, q),
        El::Ff(v) => {
            let Dom::FF(f) = k else {
                unreachable!("an element of GF(p)")
            };
            let _ = write!(
                out,
                "FF_({v}, {}, {})",
                f.modulus,
                super::py_bool(f.symmetric)
            );
        }
        El::GaussZ(z) => {
            let _ = write!(out, "GaussianInteger_({}, {})", z.0, z.1);
        }
        El::GaussQ(z) => {
            out.push_str("GaussianRational_(");
            write_mpq(out, &z.0);
            out.push_str(", ");
            write_mpq(out, &z.1);
            out.push(')');
        }
        El::Real(x) => {
            let _ = write!(out, "RealElement_({x:?}, {})", precision(k));
        }
        El::Cplx(z) => {
            let _ = write!(
                out,
                "ComplexElement_(({:?}, {:?}), {})",
                z.0,
                z.1,
                precision(k)
            );
        }
        El::Alg(v) => {
            let Dom::Alg(f) = k else {
                unreachable!("an element of an algebraic field")
            };
            let of = |v: &[El]| DMP::new(v.to_vec(), &Dom::QQ, 0);
            out.push_str(&anp_text(&of(v), &of(&f.modulus)));
        }
        El::Ext(v) => {
            let Dom::Ext(f) = k else {
                unreachable!("an element of an extension")
            };
            out.push_str("ExtElement_(");
            write_nested(out, &f.domain, v);
            out.push_str(", ");
            write_domain(out, k);
            out.push(')');
        }
        El::Poly(p) => write_poly_elem(out, p),
        El::Frac(f) => {
            out.push_str("FracElement_(");
            write_ring(out, "FracField_", &f.ring);
            out.push_str(", ");
            write_poly_elem(out, &f.numer);
            out.push_str(", ");
            write_poly_elem(out, &f.denom);
            out.push(')');
        }
        El::Ex(_) if k.is_ex() => {
            out.push_str("EXElement_(");
            super::write_expr(out, &ex(a));
            out.push(')');
        }
        El::Ex(_) => super::write_expr(out, &ex(a)),
        El::List(v) => write_nested(out, k, v),
    }
}

fn precision(k: &Dom) -> i64 {
    match k {
        Dom::RR(p) | Dom::CC(p) => *p,
        _ => unreachable!("an element of RR or CC"),
    }
}

pub(super) fn write_poly(out: &mut String, e: &Expr) {
    let p = Poly::of(e).expect("a Poly");
    out.push_str(e.class_name());
    out.push('(');
    write_nested(out, p.dom(), &p.rep.rep);
    out.push_str(", ");
    write_domain(out, p.dom());
    out.push_str(", ");
    write_tuple(out, &p.gens, super::write_expr);
    out.push(')');
}

/// The text of a `DomainMatrix`, or of its `rep`.
pub fn matrix_text(m: &DomainMatrix, whole: bool) -> String {
    let mut out = String::new();
    let k = m.domain();
    let (rows, cols) = m.shape();
    // (the codec has no text for the elements of EXRAW)
    let by_parts = k.is_exraw() && m.nnz() > 0;
    if whole {
        out.push_str(if by_parts {
            "New_(1, 'sympy.polys.matrices.domainmatrix.DomainMatrix', None, {'rep': "
        } else {
            "DomainMatrix_("
        });
    }
    let (short, class) = match &m.rep {
        Rep::Dense(_) => ("DDM_(", domainmatrix::DDM),
        Rep::Sparse(_) => ("SDM_(", domainmatrix::SDM),
    };
    if by_parts {
        let _ = write!(out, "New_({}, '{class}', ", 1 + i32::from(whole));
    } else {
        out.push_str(short);
    }
    match &m.rep {
        Rep::Dense(m) => {
            let list = |out: &mut String, r: &Vec<El>| write_nested(out, k, r);
            out.push('[');
            for (i, r) in m.rows.iter().enumerate() {
                out.push_str(if i > 0 { ", " } else { "" });
                list(&mut out, r);
            }
            out.push(']');
        }
        Rep::Sparse(m) => write_dict(&mut out, m.map.iter(), &mut |out, r| {
            write_dict(out, r.iter(), &mut |out, e| write_elem(out, k, e));
        }),
    }
    if by_parts {
        let _ = write!(
            out,
            ", {{'shape': ({rows}, {cols}, ), 'rows': {rows}, 'cols': {cols}, 'domain': EXRAW}})"
        );
    } else {
        let _ = write!(out, ", ({rows}, {cols}), ");
        write_domain(&mut out, k);
        out.push(')');
    }
    if whole && by_parts {
        let _ = write!(out, ", 'shape': ({rows}, {cols}, ), 'domain': EXRAW}})");
    } else if whole {
        out.push(')');
    }
    out
}

/// `{i: item, ...}`.
fn write_dict<'a, T: 'a>(
    out: &mut String,
    items: impl Iterator<Item = (&'a usize, &'a T)>,
    item: &mut dyn FnMut(&mut String, &T),
) {
    let mut items: Vec<_> = items.collect();
    if DICT_ORDER.get() {
        items.in_order_by_key(|(i, _)| **i);
    }
    out.push('{');
    for (n, (i, x)) in items.into_iter().enumerate() {
        let _ = write!(out, "{}{i}: ", if n > 0 { ", " } else { "" });
        item(out, x);
    }
    out.push('}');
}

/// The text of a `DomainScalar`.
pub fn scalar_text(element: &El, k: &Dom) -> String {
    let mut out = format!(
        "New_(1, '{}', None, {{'element': ",
        domainmatrix::DOMAIN_SCALAR
    );
    write_elem(&mut out, k, element);
    out.push_str(", 'domain': ");
    write_domain(&mut out, k);
    out.push_str("})");
    out
}

/// A value of an `Options`.
fn write_option(out: &mut String, v: Value) {
    match v {
        Value::Flag(b) => out.push_str(if b { "True" } else { "False" }),
        Value::Gens([]) => out.push_str("()"),
        Value::Gens(v) => {
            out.push('(');
            for g in v {
                out.push_str(&super::encode(g));
                out.push_str(", ");
            }
            out.push(')');
        }
        Value::Domain(k) => write_domain(out, k),
        Value::Names(v) => {
            let v: Vec<String> = v.iter().map(|n| crate::py::repr_str(n)).collect();
            let _ = write!(out, "[{}]", v.join(", "));
        }
        Value::Int(n) => {
            let _ = write!(out, "{n}");
        }
        Value::Str(t) => {
            let _ = write!(out, "'{t}'");
        }
        Value::Extension(Extension::True) => out.push_str("True"),
        Value::Extension(Extension::Of(v)) => {
            let mut v: Vec<String> = v.iter().map(super::encode).collect();
            v.in_order();
            let _ = write!(out, "Set_([{}])", v.join(", "));
        }
        Value::Order(_) => crate::error::not_ported("the text of Options with an order"),
    }
}

/// The type and the text of an object that is no `Basic`; `None` for the
/// objects with an encoding of their own.
pub fn encode_obj(o: &Obj) -> Option<(&'static str, String)> {
    let mut out = String::new();
    if let Obj::Py(p) = o
        && routes_modules::is_ours(o)
    {
        return Some((p.class(), routes_modules::state_text(o)));
    }
    let kind = match o {
        Obj::Array(a) => {
            let a = a.borrow();
            out.push_str(&super::encode_array(&a));
            a.class().path()
        }
        Obj::Domain(k) => {
            write_domain(&mut out, k);
            domain_type(k)
        }
        Obj::Ring(r) => {
            write_ring(&mut out, "PolyRing_", r);
            "sympy.polys.rings.PolyRing"
        }
        Obj::Field(r) => {
            write_ring(&mut out, "FracField_", r);
            "sympy.polys.fields.FracField"
        }
        Obj::Elem(e) => {
            write_elem(&mut out, &e.0, &e.1);
            element_type(&e.0)
        }
        Obj::Dmp(p) => {
            out.push_str("DMP_(");
            write_nested(&mut out, &p.dom, &p.rep);
            out.push_str(", ");
            write_domain(&mut out, &p.dom);
            let _ = write!(out, ", {})", p.lev);
            "sympy.polys.polyclasses.DMP_Python"
        }
        Obj::Py(p)
            if domainmatrix::is_ours(o)
                || crate::parsing::routes_puiseux::is_ours(o)
                || [anp::ANP, routes_agca::DMF].contains(&p.class()) =>
        {
            out = p.text();
            p.class()
        }
        // (the text of a bound method)
        Obj::Method(m) if matches!(m.0, Obj::Inst(_)) => {
            out = crate::parsing::instance::encode(o);
            "builtins.method"
        }
        Obj::Options(o) => {
            out.push_str("New_(1, 'sympy.polys.polyoptions.Options', {");
            for (i, (k, v)) in o.items().into_iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "'{k}': ");
                write_option(&mut out, v);
            }
            out.push_str("}, {})");
            "sympy.polys.polyoptions.Options"
        }
        _ => return None,
    };
    Some((kind, out))
}

/// `type(K)`, with its module.
pub fn domain_type(k: &Dom) -> &'static str {
    match k {
        Dom::ZZ => "sympy.polys.domains.integerring.IntegerRing",
        Dom::QQ => "sympy.polys.domains.rationalfield.RationalField",
        Dom::FF(_) => "sympy.polys.domains.finitefield.FiniteField",
        Dom::ZZI => "sympy.polys.domains.gaussiandomains.GaussianIntegerRing",
        Dom::QQI => "sympy.polys.domains.gaussiandomains.GaussianRationalField",
        Dom::RR(_) => "sympy.polys.domains.realfield.RealField",
        Dom::CC(_) => "sympy.polys.domains.complexfield.ComplexField",
        Dom::Alg(_) => "sympy.polys.domains.algebraicfield.AlgebraicField",
        Dom::Ext(_) => routes_agca::EXTENSION,
        Dom::Poly(_) => "sympy.polys.domains.polynomialring.PolynomialRing",
        Dom::Frac(_) => "sympy.polys.domains.fractionfield.FractionField",
        Dom::EX(_) => "sympy.polys.domains.expressiondomain.ExpressionDomain",
        Dom::EXRAW(_) => "sympy.polys.domains.expressionrawdomain.ExpressionRawDomain",
    }
}

/// `type(a)` for the elements of `k`, with its module.
pub fn element_type(k: &Dom) -> &'static str {
    match k {
        Dom::ZZ => "builtins.int",
        Dom::QQ => "sympy.external.pythonmpq.PythonMPQ",
        Dom::FF(_) => "sympy.polys.domains.modularinteger.ModularIntegerFactory.<locals>.cls",
        Dom::ZZI => "sympy.polys.domains.gaussiandomains.GaussianInteger",
        Dom::QQI => "sympy.polys.domains.gaussiandomains.GaussianRational",
        Dom::RR(_) => "mpmath.ctx_mp_python.mpf",
        Dom::CC(_) => "mpmath.ctx_mp_python.mpc",
        Dom::Alg(_) => "sympy.polys.polyclasses.ANP",
        Dom::Ext(_) => routes_agca::EXT_ELEMENT,
        Dom::Poly(_) => "sympy.polys.rings.PolyElement",
        Dom::Frac(_) => "sympy.polys.fields.FracElement",
        Dom::EX(_) => "sympy.polys.domains.expressiondomain.ExpressionDomain.Expression",
        Dom::EXRAW(_) => "sympy.core.expr.Expr",
    }
}
