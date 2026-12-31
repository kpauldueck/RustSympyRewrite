//! `sympy.polys.puiseux` for the evaluator: the rings of Puiseux series and
//! their elements, and the functions of `ring_series` on them.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El, PolyElem, PolyRing};

use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::domains::unwrap_all;
use crate::polys::puiseux::{Exponents, PuiseuxPoly};

use super::anp::in_field;
use super::areas::Area;
use super::ast::Kind;
use super::eval::{self, Args, type_name};
use super::ext::PyObject;
use super::polyobj::{convert, elem, mpq, own_domain, poly_elem, py_eq, rational};
use super::pyobj::Obj;
use super::routes_domains::ring_of;
use super::routes_poly::{int, small};

const MODULE: &str = "sympy.polys.puiseux.";
const RING: &str = "sympy.polys.puiseux.PuiseuxRing";
pub(crate) const POLY: &str = "sympy.polys.puiseux.PuiseuxPoly";

pub(super) const AREA: Area = Area {
    call,
    method,
    binop,
    unary,
    ..Area::NONE
};

/// `PuiseuxRing`, known by its polynomial ring.
struct PuiseuxRing(Arc<PolyRing>);

pub(crate) fn ring_obj(r: &Arc<PolyRing>) -> Obj {
    Obj::Py(Rc::new(PuiseuxRing(r.clone())))
}

fn poly_obj(p: PuiseuxPoly) -> Obj {
    Obj::Py(Rc::new(p))
}

fn as_ring(o: &Obj) -> Option<&Arc<PolyRing>> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref::<PuiseuxRing>().map(|r| &r.0),
        _ => None,
    }
}

fn as_poly(o: &Obj) -> Option<&PuiseuxPoly> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

pub(crate) fn is_ours(o: &Obj) -> bool {
    as_ring(o).is_some() || as_poly(o).is_some()
}

fn need(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// A `PolyElement`.
fn polynomial(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        o => not_ported(format!("a Puiseux polynomial of a {}", type_name(o))),
    }
}

/// The object with the attributes that a recording gives.
pub(crate) fn from_attributes(attributes: &[(String, Obj)]) -> Obj {
    let get = |name: &str| {
        let found = attributes.iter().find(|(k, _)| k == name);
        found.map(|(_, v)| v).expect("one of its slots")
    };
    let ints = |o: &Obj| match o {
        Obj::Tuple(v) => Some(v.iter().map(small).collect()),
        _ => None,
    };
    poly_obj(PuiseuxPoly {
        poly: polynomial(get("poly")),
        monom: ints(get("monom")),
        ns: ints(get("ns")),
    })
}

fn monom_obj(m: Option<&Vec<i64>>) -> Obj {
    m.map_or(Obj::None, |m| {
        Obj::tuple(m.iter().map(|&e| int(e)).collect())
    })
}

fn ratio(q: &Rational) -> Obj {
    mpq(&[Obj::Int(q.numer().clone()), Obj::Int(q.denom().clone())])
}

fn exponents_obj(m: &[Rational]) -> Obj {
    Obj::tuple(m.iter().map(ratio).collect())
}

/// An `int` or a `PythonMPQ`.
fn exponent(o: &Obj) -> Option<Rational> {
    match o {
        Obj::Int(n) => Some(Rational::from(n.clone())),
        o => rational(o),
    }
}

fn exponents(o: &Obj) -> Exponents {
    let exponent = |o: &Obj| {
        exponent(o).unwrap_or_else(|| not_ported(format!("a {} as an exponent", type_name(o))))
    };
    match o {
        Obj::Tuple(v) => v.iter().map(exponent).collect(),
        o => not_ported(format!("a {} as a monomial", type_name(o))),
    }
}

/// `PuiseuxPoly.from_dict(terms, ring)`.
fn from_dict(r: &Arc<PolyRing>, terms: &Obj) -> PuiseuxPoly {
    let Obj::Dict(d) = terms else {
        not_ported(format!("the terms of a {}", type_name(terms)));
    };
    let term = |(m, c): &(Obj, Obj)| (exponents(m), convert(&r.domain, c));
    let terms: Vec<_> = d.borrow().iter().map(term).collect();
    if terms.iter().any(|(m, _)| m.len() != r.ngens()) {
        not_ported("monomials of another length than the ring's");
    }
    PuiseuxPoly::from_terms(r, &terms)
}

fn gens(r: &Arc<PolyRing>) -> Vec<Obj> {
    let gens = r.gens().into_iter();
    gens.map(|g| poly_obj(PuiseuxPoly::from_poly(g))).collect()
}

/// `ring.gens.index(x)`.
fn index(r: &Arc<PolyRing>, x: &Obj) -> usize {
    let at = gens(r).iter().position(|g| eval::py_eq(g, x));
    at.unwrap_or_else(|| raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple"))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.polys.ring_series.")
        && args.pos.iter().any(|o| as_poly(o).is_some())
    {
        // The functions do by themselves what `rs_puiseux` does for them.
        if name == "rs_puiseux" {
            let [f, p, x, prec] = args.bind(["f", "p", "x", "prec"], 4);
            let target = match &f {
                Some(Obj::Entry(f)) if f.target.starts_with("sympy.polys.ring_series.rs_") => {
                    f.target.to_string()
                }
                _ => not_ported("rs_puiseux of this function"),
            };
            let name = target.rsplit('.').next().expect("a name").to_string();
            args.pos = [p, x, prec].into_iter().flatten().collect();
            return Ok(series(&target, &name, args));
        }
        return Ok(series(target, name, args));
    }
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    Ok(match name {
        "puiseux_ring" | "PuiseuxRing" => {
            let [symbols, domain] = args.bind(["symbols", "domain"], 2).map(need);
            let r = ring_of(&symbols, &domain);
            if name == "PuiseuxRing" {
                return Ok(ring_obj(&r));
            }
            let all = std::iter::once(ring_obj(&r)).chain(gens(&r));
            Obj::tuple(all.collect())
        }
        "PuiseuxPoly" => {
            let [poly, ring] = args.bind(["poly", "ring"], 2).map(need);
            let poly = polynomial(&poly);
            if as_ring(&ring) != Some(&poly.ring) {
                not_ported("a Puiseux polynomial with another ring than its own");
            }
            poly_obj(PuiseuxPoly::from_poly(poly))
        }
        "PuiseuxPoly.from_dict" => {
            let [terms, ring] = args.bind(["terms", "ring"], 2).map(need);
            match as_ring(&ring) {
                Some(r) => poly_obj(from_dict(r, &terms)),
                None => not_ported("PuiseuxPoly.from_dict in this ring"),
            }
        }
        _ => return Err(args),
    })
}

/// `PuiseuxPoly.from_dict(...)`.
fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Entry(e) if e.target == POLY && name == "from_dict" => {
            call("sympy.polys.puiseux.PuiseuxPoly.from_dict", args)
        }
        _ => Err(args),
    }
}

/// `isinstance(o, class)` for the objects and classes here.
pub(super) fn isinstance(o: &Obj, class: &str) -> Option<bool> {
    match o {
        Obj::Py(p) if is_ours(o) => Some(p.class() == class),
        _ if class == RING || class == POLY => Some(false),
        _ => None,
    }
}

/// `PolyElement.__eq__(a, b)` where `b` is a `PuiseuxPoly`.
pub(super) fn element_eq(a: &(Dom, El), b: &Obj) -> Option<bool> {
    let q = as_poly(b)?;
    if !a.0.is_poly() {
        return None;
    }
    let p = a.1.as_poly();
    if q.poly.is_zero() {
        return Some(p.is_zero());
    }
    if p.d.len() > 1 {
        return Some(false);
    }
    let c = p.d.get(&p.ring.zero_monom());
    Some(c.is_some_and(|c| eval::py_eq(b, &elem(&p.ring.domain, c.clone()))))
}

/// `domain.convert_from(QQ(p, q), QQ)`.
fn ground(k: &Dom, p: &Int, q: &Obj) -> El {
    let v = mpq(&[Obj::Int(p.clone()), q.clone()]);
    k.convert_from(&El::Rat(rational(&v).expect("one")), &Dom::QQ)
}

/// The number that an operator takes, in the ground domain. An `int` that
/// divides (`inverse`) gives 1 over it.
fn number(k: &Dom, o: &Obj, inverse: bool) -> Option<El> {
    match o {
        Obj::Bool(b) => number(k, &int(i64::from(*b)), inverse),
        Obj::Int(_) if inverse => Some(ground(k, &Int::from(1), o)),
        Obj::Int(n) => Some(ground(k, n, &int(1))),
        o => match own_domain(o) {
            // (`domain.of_type(o)`)
            _ if let Some(a) = in_field(k, o) => {
                Some(if inverse { k.quo(&k.one(), &a) } else { a })
            }
            Some((k0, a)) if k0 == *k => Some(if inverse { k.quo(&k.one(), &a) } else { a }),
            _ => None,
        },
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let unsupported = || -> ! { eval::unsupported(op, a, b) };
    let constant = |r: &Arc<PolyRing>, c: El| PuiseuxPoly::from_poly(r.ground_new(c));
    let out = match (as_poly(a), as_poly(b)) {
        (None, None) if is_ours(a) || is_ours(b) => unsupported(),
        (None, None) => return None,
        (Some(p), Some(q)) => {
            let what = match op {
                Kind::Add => "add",
                Kind::Sub => "subtract",
                Kind::Mult => "multiply",
                Kind::Div => "divide",
                _ => unsupported(),
            };
            if p.ring() != q.ring() {
                let message = format!("Cannot {what} Puiseux polynomials from different rings");
                raise(ErrorKind::ValueError, message);
            }
            match op {
                Kind::Add => p.add(q),
                Kind::Sub => p.sub(q),
                Kind::Mult => p.mul(q),
                _ => p.mul(&q.inverse()),
            }
        }
        (Some(p), None) if matches!(op, Kind::Pow) => match (b, rational(b)) {
            (Obj::Int(_), _) => p.pow(small(b)),
            (_, Some(q)) => p.pow_rational(&q),
            _ => unsupported(),
        },
        (Some(p), None) => {
            let r = p.ring();
            let inverse = matches!(op, Kind::Div);
            if inverse && !matches!(b, Obj::Int(_)) && !r.domain.is_field() {
                not_ported("a Puiseux polynomial over no field divided by a number");
            }
            let c = number(&r.domain, b, inverse).unwrap_or_else(|| unsupported());
            match op {
                Kind::Add => p.add(&constant(r, c)),
                Kind::Sub => p.sub(&constant(r, c)),
                Kind::Mult | Kind::Div => p.with(p.poly.mul_ground(&c)),
                _ => unsupported(),
            }
        }
        (None, Some(p)) => {
            let r = p.ring();
            let c = number(&r.domain, a, false).unwrap_or_else(|| unsupported());
            let times = |p: PuiseuxPoly| p.with(p.poly.mul_ground(&c));
            match op {
                Kind::Add => p.add(&constant(r, c)),
                Kind::Sub => constant(r, c).sub(p),
                Kind::Mult => times(p.clone()),
                Kind::Div => times(p.inverse()),
                _ => unsupported(),
            }
        }
    };
    Some(poly_obj(out))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let p = as_poly(a)?;
    match op {
        Kind::UAdd => Some(a.clone()),
        Kind::USub => Some(poly_obj(p.with(p.poly.neg()))),
        _ => None,
    }
}

/// `str(o)` and `repr(o)`, if it is one of these.
pub(super) fn text(o: &Obj) -> Option<String> {
    if let Some(r) = as_ring(o) {
        let symbols = unwrap_all(&r.symbols);
        let symbols: Vec<String> = symbols.iter().map(ToString::to_string).collect();
        let symbols = match symbols.as_slice() {
            [x] => format!("({x},)"),
            v => format!("({})", v.join(", ")),
        };
        let domain = crate::physics::py::str(&Obj::Domain(r.domain.clone()));
        return Some(format!("PuiseuxRing({symbols}, {domain})"));
    }
    let p = as_poly(o)?;
    let k = &p.ring().domain;
    let symbols: Vec<String> = unwrap_all(&p.ring().symbols)
        .iter()
        .map(ToString::to_string)
        .collect();
    Some(p.text(&symbols, |c| crate::physics::py::str(&elem(k, c.clone()))))
}

impl PyObject for PuiseuxRing {
    fn class(&self) -> &'static str {
        RING
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::testing::puiseux_ring_text(&self.0)
    }

    fn eq(&self, other: &Obj) -> bool {
        as_ring(other).is_some_and(|r| self.0 == *r)
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let r = &self.0;
        let poly = |p| poly_obj(PuiseuxPoly::from_poly(p));
        Some(match name {
            "poly_ring" => Obj::Ring(r.clone()),
            "domain" => Obj::Domain(r.domain.clone()),
            "symbols" => Obj::tuple(unwrap_all(&r.symbols).into_iter().map(Obj::Expr).collect()),
            "gens" => Obj::tuple(gens(r)),
            "ngens" => int(r.ngens() as i64),
            "zero" => poly(r.zero()),
            "one" => poly(r.one()),
            "zero_monom" => monom_obj(Some(&r.zero_monom())),
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        let r = &self.0;
        let new = |o: &Obj| super::polyobj::ring_new(r, o);
        match name {
            "from_poly" => {
                let [poly] = args.bind(["poly"], 1).map(need);
                poly_obj(PuiseuxPoly::from_poly(polynomial(&poly)))
            }
            "from_dict" => {
                let [terms] = args.bind(["terms"], 1).map(need);
                poly_obj(from_dict(r, &terms))
            }
            "from_int" => {
                let [n] = args.bind(["n"], 1).map(need);
                poly_obj(PuiseuxPoly::from_poly(polynomial(&new(&n))))
            }
            "domain_new" => {
                let [arg] = args.bind(["arg"], 1).map(need);
                elem(&r.domain, convert(&r.domain, &arg))
            }
            "ground_new" => {
                let [arg] = args.bind(["arg"], 1).map(need);
                let c = convert(&r.domain, &arg);
                poly_obj(PuiseuxPoly::from_poly(r.ground_new(c)))
            }
            "index" => {
                let [x] = args.bind(["x"], 1).map(need);
                int(index(r, &x) as i64)
            }
            // (a function that the ring of polynomials has)
            "monomial_mul" => {
                let [a, b] = args.bind(["A", "B"], 2).map(need);
                let items = |o: &Obj| super::dispatch::iterate(o);
                let sums = items(&a).into_iter().zip(items(&b));
                Obj::tuple(
                    sums.map(|(a, b)| super::eval::binop(super::ast::Kind::Add, &a, &b))
                        .collect(),
                )
            }
            _ => not_ported(format!("the method {name} of a PuiseuxRing")),
        }
    }

    fn call(&self, mut args: Args) -> Obj {
        let [arg] = args.bind(["arg"], 1).map(need);
        if matches!(arg, Obj::Dict(_)) {
            return poly_obj(from_dict(&self.0, &arg));
        }
        let p = polynomial(&super::polyobj::ring_new(&self.0, &arg));
        poly_obj(PuiseuxPoly::from_poly(p))
    }
}

impl PuiseuxPoly {
    fn terms_obj(&self) -> Vec<(Obj, Obj)> {
        let k = &self.ring().domain;
        let term = |(m, c): (Exponents, El)| (exponents_obj(&m), elem(k, c));
        self.terms().into_iter().map(term).collect()
    }
}

impl PyObject for PuiseuxPoly {
    fn class(&self) -> &'static str {
        POLY
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::testing::puiseux_text(self)
    }

    fn eq(&self, other: &Obj) -> bool {
        match as_poly(other) {
            Some(p) => self == p,
            None if self.monom.is_none() && self.ns.is_none() => {
                !is_ours(other) && py_eq(&poly_elem(self.poly.clone()), other)
            }
            None => false,
        }
    }

    fn truthy(&self) -> bool {
        !self.poly.is_zero()
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match name {
            "ring" => ring_obj(self.ring()),
            "poly" => poly_elem(self.poly.clone()),
            "monom" => monom_obj(self.monom.as_ref()),
            "ns" => monom_obj(self.ns.as_ref()),
            "is_term" => Obj::Bool(self.poly.d.len() <= 1),
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        if !name.starts_with('_')
            && !matches!(
                name,
                "diff"
                    | "monoms"
                    | "itermonoms"
                    | "terms"
                    | "iterterms"
                    | "to_dict"
                    | "from_dict"
                    | "as_expr"
            )
        {
            raise(
                ErrorKind::AttributeError,
                format!("'PuiseuxPoly' object has no attribute '{name}'"),
            );
        }
        if name == "diff" {
            let [x] = args.bind(["x"], 1).map(need);
            return poly_obj(self.diff(index(self.ring(), &x)));
        }
        args.bind::<0>([], 0);
        let pairs = || {
            let pair = |(m, c)| Obj::tuple(vec![m, c]);
            self.terms_obj().into_iter().map(pair).collect()
        };
        match name {
            "monoms" => Obj::list(self.iterate()),
            "itermonoms" => super::utilities::generator(self.iterate()),
            "terms" => Obj::list(pairs()),
            "iterterms" => super::utilities::generator(pairs()),
            "to_dict" => Obj::dict(self.terms_obj()),
            "as_expr" => Obj::Expr(self.as_expr()),
            _ => not_ported(format!("the method {name} of a PuiseuxPoly")),
        }
    }

    fn subscript(&self, monom: &Obj) -> Obj {
        match self.coeff(&exponents(monom)) {
            Some(c) => elem(&self.ring().domain, c.clone()),
            None => raise(ErrorKind::KeyError, ""),
        }
    }

    fn length(&self) -> usize {
        self.poly.d.len()
    }

    fn iterate(&self) -> Vec<Obj> {
        self.terms_obj().into_iter().map(|x| x.0).collect()
    }
}

// ---------------------------------------------------------------------------
// ring_series

/// A function of `ring_series` on a Puiseux series: SymPy's `rs_puiseux`
/// takes the series in a root of the variable, where all its exponents are
/// integers, and puts the variable back into the result.
fn series(target: &str, name: &str, mut args: Args) -> Obj {
    args.no_more_keywords();
    let first = args.pos.iter().find_map(as_poly).expect("one").clone();
    let r = first.ring();
    // Where the variable is; the precision follows it.
    let at = match name {
        "mul_xin" | "pow_xin" => return scaled(name, &first, &args.pos),
        "rs_puiseux" => {
            // (these functions take a root of the variable by themselves)
            let f = args.pos.remove(0);
            return super::eval::call(&f, args.pos, vec![]);
        }
        "rs_mul" | "rs_pow" | "rs_nth_root" | "_nth_root1" => 2,
        "rs_mulsquare"
        | "rs_subs"
        | "rs_series_reversion"
        | "rs_diff"
        | "rs_integrate"
        | "rs_hadamard_exp"
        | "rs_compose_add"
        | "rs_fun"
        | "rs_series_from_list" => not_ported(format!("{name} of a Puiseux series")),
        _ => 1,
    };
    let Some(x) = args.pos.get(at) else {
        not_ported(format!("{name} of a Puiseux series"));
    };
    let i = index(r, x);
    if name == "rs_is_puiseux" {
        let terms = first.terms();
        if terms.iter().any(|(m, _)| m[i].is_negative()) {
            raise(ErrorKind::ValueError, "The series is not regular");
        }
        return Obj::Bool(terms.iter().any(|(m, _)| !m[i].is_integer()));
    }

    let mut ns = vec![1; r.ngens()];
    let denominators = |ns: &mut Vec<i64>, p: &PuiseuxPoly| {
        for (n, m) in ns.iter_mut().zip(p.ns.iter().flatten()) {
            let g = Int::from(*n).gcd(&Int::from(*m)).as_i64().expect("small");
            *n *= m / g;
        }
    };
    for (_, o) in args.pos.iter().enumerate().filter(|(j, _)| *j != at) {
        if let Some(p) = as_poly(o) {
            denominators(&mut ns, p);
        }
    }
    // A root of the series has roots of the variables in it.
    let root = match (name, args.pos.get(1)) {
        ("rs_nth_root" | "_nth_root1", Some(n @ Obj::Int(_))) => small(n).abs().max(1),
        ("rs_pow", Some(Obj::Expr(n))) => {
            let q = n.as_rational().map(|q| Obj::Int(q.denom().clone()));
            q.map_or(1, |q| small(&q))
        }
        _ => 1,
    };
    ns.iter_mut().for_each(|n| *n *= root);

    for (j, o) in args.pos.iter_mut().enumerate() {
        if j == at {
            *o = poly_elem(r.gens().swap_remove(i));
        } else if j == at + 1 && matches!(o, Obj::Int(_)) {
            *o = int(small(o) * ns[i]);
        } else if let Some(p) = as_poly(o) {
            *o = poly_elem(p.in_roots(&ns));
        }
    }
    let back = |o: &Obj| match o {
        Obj::Elem(e) if e.0.is_poly() => {
            let p = e.1.as_poly();
            if p.ring != *r {
                not_ported("a Puiseux series in another ring");
            }
            poly_obj(PuiseuxPoly::from_roots(p, &ns))
        }
        o => o.clone(),
    };
    match super::dispatch::call(&super::dispatch::object(target, false), args.pos, vec![]) {
        Obj::Tuple(v) => Obj::tuple(v.iter().map(back).collect()),
        o => back(&o),
    }
}

/// `mul_xin(p, i, n)` and `pow_xin(p, i, n)`.
fn scaled(name: &str, p: &PuiseuxPoly, args: &[Obj]) -> Obj {
    let [_, i, n] = args else {
        not_ported(format!("{name} with other arguments"));
    };
    let i = usize::try_from(small(i)).unwrap_or(usize::MAX);
    let (true, Some(n)) = (i < p.ring().ngens(), exponent(n)) else {
        not_ported(format!("{name} with other arguments"));
    };
    let change = |(mut m, c): (Exponents, El)| {
        m[i] = if name == "mul_xin" {
            &m[i] + &n
        } else {
            &m[i] * &n
        };
        (m, c)
    };
    let terms: Vec<_> = p.terms().into_iter().map(change).collect();
    poly_obj(PuiseuxPoly::from_terms(p.ring(), &terms))
}
