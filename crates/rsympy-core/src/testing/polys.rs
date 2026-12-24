//! The objects of `sympy.polys` in the oracle's encoding: `Poly` among the
//! expressions, and the domains, rings and elements that are no `Basic`
//! (`_structured` in `oracle/suite/codec.py`).

use std::fmt::Write;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_mpf::Mpf;
use rsympy_num::Rational;
use rsympy_poly::fields::FracElem;
use rsympy_poly::{Dom, El, Order, PolyElem, PolyRing};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::parsing::instance;
use crate::polys::domains::{self, ex, ex_el, unwrap, wrap_all};
use crate::polys::{DMP, Poly};

use super::{Parser, Val};

/// The object of `{"obj": [type, text]}`; `None` for a class of another
/// area.
pub fn parse_obj(text: &str) -> Option<Obj> {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let name = p.ident();
    p.pos = 0;
    let o = match name.as_str() {
        "PolyRing_" => Obj::Ring(p.ring("PolyRing_")),
        "FracField_" => Obj::Field(p.ring("FracField_")),
        "DMP_" => {
            p.ident();
            p.expect(b'(');
            let rep = p.nested();
            p.expect(b',');
            let dom = p.domain();
            p.expect(b',');
            let lev = p.int().as_usize().unwrap_or_else(|| p.fail("lev"));
            p.expect(b')');
            Obj::Dmp(Rc::new(DMP::new(in_domain(&dom, rep), &dom, lev)))
        }
        "PolyElement_" | "FracElement_" | "MPQ_" | "FF_" | "GaussianInteger_"
        | "GaussianRational_" | "EXElement_" | "RealElement_" | "ComplexElement_" | "ANP_" => {
            let (d, e) = p.elem();
            if name == "ANP_" {
                not_ported("an ANP outside its field");
            }
            Obj::Elem(Rc::new((d, e)))
        }
        "ZZ" | "QQ" | "ZZ_I" | "QQ_I" | "EX" | "EXRAW" | "GF_" | "RR_" | "CC_" | "PolyDomain_"
        | "FracDomain_" | "AlgField_" => Obj::Domain(p.domain()),
        _ => return None,
    };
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
                if self.ident() != "None" {
                    not_ported("an algebraic field with an alias");
                }
                self.expect(b')');
                return domains::algebraic_field(&ext);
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
        let exp = self.small();
        self.expect(b',');
        let bc = self.small();
        self.expect(b')');
        Mpf { sign, man, exp, bc }
    }

    /// The `DomainMatrix` in the attribute `_rep` of a matrix, as that
    /// matrix, if one comes next. (Only there: anywhere else it would pass
    /// for a `Matrix`.)
    pub(super) fn matrix_rep(&mut self) -> Option<Obj> {
        let start = self.pos;
        self.skip_ws();
        if self.src[self.pos..].starts_with(b"DomainMatrix_(") {
            self.ident();
            return Some(self.domain_matrix());
        }
        if self.src[self.pos..].starts_with(b"New_(") {
            self.ident();
            self.expect(b'(');
            let n = self.small();
            self.expect(b',');
            if self.peek() == Some(b'\'') && self.string() == instance::DOMAIN_MATRIX {
                let o = self.domain_matrix_object();
                self.expect(b')');
                let n = u64::try_from(n).unwrap_or_else(|_| self.fail("an object's number"));
                let known = instance::decoded(n);
                if known.is_none() {
                    instance::set_decoded(n, o.clone());
                }
                return Some(known.unwrap_or(o));
            }
        }
        self.pos = start;
        None
    }

    /// `DomainMatrix_(SDM_({row: {column: element}}, (rows, cols), domain))`,
    /// after the name.
    fn domain_matrix(&mut self) -> Obj {
        self.expect(b'(');
        self.keyword("SDM_");
        self.expect(b'(');
        let rows = self.sdm_rows();
        self.expect(b',');
        let shape = self.value();
        self.expect(b',');
        let o = self.sdm_matrix(rows, shape);
        self.expect(b')');
        self.expect(b')');
        o
    }

    /// The same, over EXRAW: `, None, {'rep': New_(n, 'SDM', rows,
    /// {attributes}), 'shape': ..., 'domain': EXRAW}` of its `New_`.
    fn domain_matrix_object(&mut self) -> Obj {
        self.expect(b',');
        self.keyword("None");
        self.expect(b',');
        self.expect(b'{');
        self.key("rep");
        self.keyword("New_");
        self.expect(b'(');
        self.int();
        self.expect(b',');
        if self.string() != instance::SDM {
            not_ported("a DomainMatrix that holds no SDM");
        }
        self.expect(b',');
        let rows = self.sdm_rows();
        self.expect(b',');
        self.expect(b'{');
        self.key("shape");
        let shape = self.value();
        self.expect(b',');
        for name in ["rows", "cols"] {
            self.key(name);
            self.int();
            self.expect(b',');
        }
        self.key("domain");
        let o = self.sdm_matrix(rows, shape);
        self.expect(b'}');
        self.expect(b')');
        self.expect(b',');
        self.key("shape");
        self.value();
        self.expect(b',');
        self.key("domain");
        self.keyword("EXRAW");
        self.expect(b'}');
        o
    }

    fn key(&mut self, name: &str) {
        if self.string() != name {
            self.fail("the attributes of a DomainMatrix");
        }
        self.expect(b':');
    }

    fn sdm_rows(&mut self) -> Vec<((usize, usize), Expr)> {
        let mut items = vec![];
        self.expect(b'{');
        while !self.eat(b'}') {
            let i = self.small() as usize;
            self.expect(b':');
            self.expect(b'{');
            while !self.eat(b'}') {
                let j = self.small() as usize;
                self.expect(b':');
                let (dom, e) = self.elem();
                items.push(((i, j), domains::to_sympy(&dom, &e)));
                self.eat(b',');
            }
            self.eat(b',');
        }
        items
    }

    /// The matrix, reading its domain.
    fn sdm_matrix(&mut self, items: Vec<((usize, usize), Expr)>, shape: Val) -> Obj {
        use crate::matrices::{Dom, Mat, MatClass, Sdm};
        let Val::Tuple(shape) = shape else {
            self.fail("a shape")
        };
        let size = |v: &Val| match v {
            Val::Int(i) => i.as_i64().and_then(|i| usize::try_from(i).ok()),
            _ => None,
        };
        let [Some(rows), Some(cols)] = [0, 1].map(|i| shape.get(i).and_then(size)) else {
            self.fail("a shape")
        };
        let mut rep = Sdm::from_items(rows, cols, items);
        rep.dom = match self.ident().as_str() {
            "ZZ" => Dom::ZZ,
            "QQ" => Dom::QQ,
            "EXRAW" => Dom::EXRAW,
            k => not_ported(format!("the DomainMatrix of a matrix over {k}")),
        };
        crate::parsing::matobj::wrap(Mat::from_rep(MatClass::Dense, rep))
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
                (Dom::RR(self.small()), El::Real(x))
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
                let v = self.nested();
                self.expect(b',');
                self.nested();
                self.expect(b',');
                (self.domain(), El::Alg(v))
            }
            _ => not_ported(format!("objects written {name}")),
        };
        self.expect(b')');
        r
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
            out.push_str(", None)");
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

fn write_poly_elem(out: &mut String, p: &PolyElem) {
    out.push_str("PolyElement_(");
    write_ring(out, "PolyRing_", &p.ring);
    out.push_str(", (");
    let mut terms: Vec<_> = p.d.iter().collect();
    if DICT_ORDER.get() {
        terms.sort_by(|a, b| a.0.cmp(b.0));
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
            out.push_str("ANP_(");
            write_nested(out, &Dom::QQ, v);
            out.push_str(", ");
            write_nested(out, &Dom::QQ, &f.modulus);
            out.push_str(", QQ)");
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

/// The type and the text of an object that is no `Basic`; `None` for the
/// objects with an encoding of their own.
pub fn encode_obj(o: &Obj) -> Option<(&'static str, String)> {
    let mut out = String::new();
    let kind = match o {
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
        Dom::Poly(_) => "sympy.polys.rings.PolyElement",
        Dom::Frac(_) => "sympy.polys.fields.FracElement",
        Dom::EX(_) => "sympy.polys.domains.expressiondomain.ExpressionDomain.Expression",
        Dom::EXRAW(_) => "sympy.core.expr.Expr",
    }
}
