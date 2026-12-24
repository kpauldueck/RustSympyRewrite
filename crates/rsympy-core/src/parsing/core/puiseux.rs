//! `sympy.polys.puiseux`: polynomials with rational and negative exponents,
//! and the functions of `ring_series` on them.

use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::rings::deflate;
use rsympy_poly::{Dom, El, Obj as Symbol, PolyElem, PolyRing};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::ops;
use crate::polys::ring_series as rs;

use super::super::ast::Kind;
use super::super::dispatch;
use super::super::eval::{self, Args, py_eq, type_error, type_name};
use super::super::instance::Instance;
use super::super::polyobj::{convert, elem, own_domain, poly_elem, ring_new};
use super::super::pyobj::Obj;
use super::super::routes_domains::items;
use super::{int, required};

pub(crate) const RING: &str = "sympy.polys.puiseux.PuiseuxRing";
const POLY: &str = "sympy.polys.puiseux.PuiseuxPoly";

pub(super) const CLASSES: &[&str] = &[RING, POLY];

type Exponents = Option<Vec<i64>>;

/// A `PuiseuxPoly`: `poly` at `x_i**(1/ns[i])`, divided by the monomial
/// `monom` in these.
#[derive(Clone)]
struct Puiseux {
    poly: PolyElem,
    monom: Exponents,
    ns: Exponents,
}

/// The object `PuiseuxRing(symbols, domain)`.
pub(crate) fn ring_obj(r: &Arc<PolyRing>) -> Obj {
    Obj::Inst(Instance::with_base(RING, Obj::Ring(r.clone())))
}

fn ring_of(o: &Obj) -> Option<Arc<PolyRing>> {
    match o {
        Obj::Inst(i) if i.path() == RING => match i.base() {
            Obj::Ring(r) => Some(r),
            _ => not_ported("a PuiseuxRing of another ring"),
        },
        _ => None,
    }
}

fn poly_of(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        o => not_ported(format!("a PuiseuxPoly of a {}", type_name(o))),
    }
}

fn puiseux_of(o: &Obj) -> Option<Puiseux> {
    let Obj::Inst(i) = o else { return None };
    if i.path() != POLY {
        return None;
    }
    let exponents = |o: &Obj| {
        let v = items(o)?;
        let one = |o: &Obj| match o {
            Obj::Int(i) => i.as_i64(),
            _ => None,
        };
        let v: Option<Vec<i64>> = v.iter().map(one).collect();
        Some(v.unwrap_or_else(|| not_ported("an exponent past 64 bits")))
    };
    Some(Puiseux {
        poly: poly_of(&i.get("poly")),
        monom: exponents(&i.get("monom")),
        ns: exponents(&i.get("ns")),
    })
}

fn gcd(a: i64, b: i64) -> i64 {
    let g = Int::from(a).gcd(&Int::from(b));
    g.as_i64().expect("no larger than the two")
}

fn lcm(a: i64, b: i64) -> i64 {
    a / gcd(a, b) * b
}

fn zip(a: &[i64], b: &[i64], f: impl Fn(i64, i64) -> i64) -> Vec<i64> {
    a.iter().zip(b).map(|(a, b)| f(*a, *b)).collect()
}

/// `_mul_poly_monom(poly, monom)`.
fn shifted(p: &PolyElem, by: &[i64]) -> PolyElem {
    let terms =
        p.d.iter()
            .map(|(m, c)| (zip(m, by, |a, b| a + b), c.clone()));
    p.ring.raw(terms.collect())
}

fn small(n: &Int) -> i64 {
    let n = n.as_i64();
    n.unwrap_or_else(|| not_ported("an exponent past 64 bits"))
}

/// An exponent as a number.
fn exponent(o: &Obj) -> Rational {
    let q = match o {
        Obj::Int(n) => Some(Rational::from(n.clone())),
        Obj::Expr(e) => e.as_rational(),
        o => super::super::polyobj::rational(o),
    };
    q.unwrap_or_else(|| not_ported(format!("a {} for an exponent", type_name(o))))
}

fn ratio(n: i64, d: i64) -> Rational {
    Rational::new(Int::from(n), Int::from(d)).expect("no zero")
}

fn mpq(q: Rational) -> Obj {
    elem(&Dom::QQ, El::Rat(q))
}

impl Puiseux {
    /// `PuiseuxPoly._new(ring, poly, monom, ns)`.
    fn new(poly: PolyElem, monom: Exponents, ns: Exponents) -> Puiseux {
        let (mut poly, mut monom, mut ns) = (poly, monom, ns);
        if let Some(m) = &monom {
            let degs: Vec<i64> = (0..m.len()).map(|i| poly.tail_degree(i).max(0)).collect();
            if degs.iter().zip(m).all(|(d, m)| d >= m) {
                poly = shifted(&poly, &zip(m, m, |a, _| -a));
                monom = None;
            } else if degs.iter().any(|d| *d != 0) {
                poly = shifted(&poly, &zip(&degs, m, |a, _| -a));
                monom = Some(zip(m, &degs, |a, b| a - b));
            }
        }
        if let Some(n) = &ns {
            let (factors, down) = deflate(std::slice::from_ref(&poly));
            let degrees = poly.degrees();
            let zeros = vec![0; n.len()];
            let m = monom.as_ref().unwrap_or(&zeros);
            let g: Vec<i64> = (0..n.len())
                .map(|i| match degrees[i] {
                    0 => gcd(n[i], m[i]),
                    _ => gcd(gcd(factors[i], n[i]), m[i]),
                })
                .collect();
            let up = zip(&factors, &g, |f, g| f / g);
            let less = zip(n, &g, |n, g| n / g);
            let down = &down[0];
            poly = if up.iter().any(|i| *i > 1) {
                down.inflate(&up)
            } else {
                down.clone()
            };
            monom = monom.as_ref().map(|m| zip(m, &g, |m, g| m / g));
            ns = less.iter().any(|n| *n != 1).then_some(less);
        }
        Puiseux { poly, monom, ns }
    }

    fn of_poly(poly: PolyElem) -> Puiseux {
        Puiseux {
            poly,
            monom: None,
            ns: None,
        }
    }

    fn ring(&self) -> &Arc<PolyRing> {
        &self.poly.ring
    }

    fn obj(&self) -> Obj {
        let v = |e: &Exponents| match e {
            Some(e) => Obj::tuple(e.iter().map(|e| int(*e)).collect()),
            None => Obj::None,
        };
        let state = vec![
            ("ring", ring_obj(self.ring())),
            ("poly", poly_elem(self.poly.clone())),
            ("monom", v(&self.monom)),
            ("ns", v(&self.ns)),
        ];
        Obj::Inst(Instance::new(POLY, Obj::None, state))
    }

    /// `f.terms()`.
    fn terms(&self) -> Vec<(Vec<Rational>, El)> {
        let one = |m: &[i64]| {
            let part = |(i, e): (usize, &i64)| {
                let e = e - self.monom.as_ref().map_or(0, |m| m[i]);
                ratio(e, self.ns.as_ref().map_or(1, |n| n[i]))
            };
            m.iter().enumerate().map(part).collect()
        };
        let terms = self.poly.d.iter();
        terms.map(|(m, c)| (one(m), c.clone())).collect()
    }

    /// `PuiseuxPoly.from_dict(terms, ring)`.
    fn from_terms(r: &Arc<PolyRing>, terms: &[(Vec<Rational>, Obj)]) -> Puiseux {
        let n = r.ngens();
        let mut ns = vec![1; n];
        let mut low = vec![Rational::from(Int::from(0)); n];
        for (m, _) in terms {
            for (i, e) in m.iter().enumerate().take(n) {
                ns[i] = lcm(ns[i], small(e.denom()));
                if *e < low[i] {
                    low[i] = e.clone();
                }
            }
        }
        // (`(m * n).numerator`)
        let scaled = |e: &Rational, n: i64| small((e * &ratio(n, 1)).numer());
        let monom: Vec<i64> = low.iter().zip(&ns).map(|(e, n)| -scaled(e, *n)).collect();
        let mut p = r.zero();
        for (m, c) in terms {
            let m: Vec<i64> = (m.iter().enumerate())
                .map(|(i, e)| scaled(e, ns[i]) + monom[i])
                .collect();
            let c = convert(&r.domain, c);
            if c.truthy() {
                p.d.insert(m, c);
            }
        }
        let monom = monom.iter().any(|m| *m != 0).then_some(monom);
        let ns = ns.iter().any(|n| *n != 1).then_some(ns);
        Puiseux::new(p, monom, ns)
    }

    /// `f._unify(g)`.
    fn unify(&self, g: &Puiseux) -> (PolyElem, PolyElem, Exponents, Exponents) {
        let (mut p1, mut m1, n1) = (self.poly.clone(), self.monom.clone(), &self.ns);
        let (mut p2, mut m2, n2) = (g.poly.clone(), g.monom.clone(), &g.ns);
        let times = |a: i64, b: i64| a * b;
        let up = |p: &mut PolyElem, m: &mut Exponents, f: &[i64]| {
            *p = p.inflate(f);
            *m = m.as_ref().map(|m| zip(m, f, times));
        };
        let ns = match (n1, n2) {
            (a, b) if a == b => a.clone(),
            (Some(a), Some(b)) => {
                let ns = zip(a, b, lcm);
                up(&mut p1, &mut m1, &zip(&ns, a, |n, a| n / a));
                up(&mut p2, &mut m2, &zip(&ns, b, |n, b| n / b));
                Some(ns)
            }
            (None, Some(b)) => {
                up(&mut p1, &mut m1, b);
                Some(b.clone())
            }
            (Some(a), None) => {
                up(&mut p2, &mut m2, a);
                Some(a.clone())
            }
            (None, None) => unreachable!("equal"),
        };
        let monom = match (&m1, &m2) {
            (a, b) if a == b => a.clone(),
            (Some(a), Some(b)) => {
                let m = zip(a, b, i64::max);
                p1 = shifted(&p1, &zip(&m, a, |m, a| m - a));
                p2 = shifted(&p2, &zip(&m, b, |m, b| m - b));
                Some(m)
            }
            (None, Some(b)) => {
                p1 = shifted(&p1, b);
                Some(b.clone())
            }
            (Some(a), None) => {
                p2 = shifted(&p2, a);
                Some(a.clone())
            }
            (None, None) => unreachable!("equal"),
        };
        (p1, p2, monom, ns)
    }

    fn add(&self, g: &Puiseux) -> Puiseux {
        let (a, b, monom, ns) = self.unify(g);
        Puiseux::new(a.add(&b), monom, ns)
    }

    fn sub(&self, g: &Puiseux) -> Puiseux {
        let (a, b, monom, ns) = self.unify(g);
        Puiseux::new(a.sub(&b), monom, ns)
    }

    fn mul(&self, g: &Puiseux) -> Puiseux {
        let (a, b, monom, ns) = self.unify(g);
        let monom = monom.map(|m| m.iter().map(|e| 2 * e).collect());
        Puiseux::new(a.mul(&b), monom, ns)
    }

    /// `_new_raw(ring, poly, monom, ns)`.
    fn with(&self, poly: PolyElem) -> Puiseux {
        Puiseux {
            poly,
            ..self.clone()
        }
    }

    fn mul_ground(&self, c: &El) -> Puiseux {
        self.with(self.poly.mul_ground(c))
    }

    /// The only term.
    fn term(&self, message: &str) -> (Vec<Rational>, El) {
        let mut terms = self.terms();
        if terms.len() != 1 {
            raise(ErrorKind::ValueError, message);
        }
        terms.remove(0)
    }

    /// `f._inv()`.
    fn inverse(&self) -> Puiseux {
        // (`is_term`: also of 0, which has no term)
        if self.poly.is_zero() {
            raise(ErrorKind::ValueError, "not enough values to unpack");
        }
        let (m, c) = self.term("Only terms can be inverted");
        let r = self.ring();
        let k = &r.domain;
        if !k.is_field() && c != k.one() {
            raise(ErrorKind::ValueError, "Cannot invert non-unit coefficient");
        }
        let c = eval::binop(Kind::Div, &int(1), &elem(k, c));
        Puiseux::from_terms(r, &[(m.iter().map(|e| -e).collect(), c)])
    }

    /// `f**n` for an `int`.
    fn pow(&self, n: i64) -> Puiseux {
        if n < 0 {
            return self.inverse().pow(-n);
        }
        let monom = self.monom.as_ref();
        let monom = monom.map(|m| m.iter().map(|e| e * n).collect());
        Puiseux::new(self.poly.pow(n), monom, self.ns.clone())
    }

    /// `f**q` for a rational number.
    fn pow_rational(&self, q: &Rational) -> Puiseux {
        let message = "Only monomials can be raised to a rational power";
        if self.poly.is_zero() {
            raise(ErrorKind::ValueError, "not enough values to unpack");
        }
        let (m, c) = self.term(message);
        let r = self.ring();
        if c != r.domain.one() {
            raise(ErrorKind::ValueError, message);
        }
        let one = elem(&r.domain, r.domain.one());
        Puiseux::from_terms(r, &[(m.iter().map(|e| e * q).collect(), one)])
    }

    /// `ring.index(x)`.
    fn index(&self, x: &Obj) -> usize {
        generator(self.ring(), x)
    }

    fn eq(&self, g: &Puiseux) -> bool {
        self.poly == g.poly && self.monom == g.monom && self.ns == g.ns
    }

    /// `repr(f)`.
    fn text(&self) -> String {
        let r = self.ring();
        let str_of = |o: Obj| match super::function("builtins.str", vec![o]) {
            Obj::Str(s) => s.to_string(),
            _ => unreachable!("a str"),
        };
        let symbols: Vec<String> = symbols(r).into_iter().map(str_of).collect();
        let mut terms = self.terms();
        terms.sort_by(|a, b| a.0.cmp(&b.0));
        let one = |(m, c): &(Vec<Rational>, El)| {
            let powers = symbols.iter().zip(m).filter(|(_, e)| !e.is_zero());
            let powers = powers.map(|(s, e)| {
                if *e == ratio(1, 1) {
                    s.clone()
                } else if e.is_integer() && !e.is_negative() {
                    format!("{s}**{e}")
                } else {
                    format!("{s}**({e})")
                }
            });
            let powers = powers.collect::<Vec<_>>().join("*");
            let coeff = || str_of(elem(&r.domain, c.clone()));
            match (*c == r.domain.one(), powers.is_empty()) {
                (true, true) => "1".to_string(),
                (true, false) => powers,
                (false, true) => coeff(),
                (false, false) => format!("{}*{powers}", coeff()),
            }
        };
        terms.iter().map(one).collect::<Vec<_>>().join(" + ")
    }

    fn as_expr(&self) -> Expr {
        let r = self.ring();
        let symbols: Vec<Expr> = symbols(r).iter().map(eval::sympify_expr).collect();
        let term = |(m, c): (Vec<Rational>, El)| {
            let mut factors = vec![crate::polys::domains::to_sympy(&r.domain, &c)];
            for (s, e) in symbols.iter().zip(&m) {
                factors.push(ops::pow(s, &Expr::from_rational(e)));
            }
            crate::mul::mul(factors)
        };
        crate::add::add(self.terms().into_iter().map(term).collect())
    }

    /// `f.diff(x)`.
    fn diff(&self, x: &Obj) -> Puiseux {
        let r = self.ring();
        let i = self.index(x);
        let terms = self.terms().into_iter().filter(|(m, _)| !m[i].is_zero());
        let terms = terms.map(|(mut m, c)| {
            let c = eval::binop(Kind::Mult, &elem(&r.domain, c), &mpq(m[i].clone()));
            m[i] = &m[i] - &ratio(1, 1);
            (m, c)
        });
        Puiseux::from_terms(r, &terms.collect::<Vec<_>>())
    }
}

fn symbols(r: &Arc<PolyRing>) -> Vec<Obj> {
    let v = dispatch::attribute(&Obj::Ring(r.clone()), "symbols");
    items(&v).expect("a tuple")
}

/// `ring.gens.index(x)`.
fn generator(r: &Arc<PolyRing>, x: &Obj) -> usize {
    let at = puiseux_of(x).and_then(|x| {
        let mut gens = r.gens().into_iter();
        gens.position(|g| Puiseux::of_poly(g).eq(&x))
    });
    at.unwrap_or_else(|| raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple"))
}

/// The monomials and coefficients of a dict.
fn from_dict(r: &Arc<PolyRing>, d: &Obj) -> Puiseux {
    let Obj::Dict(d) = d else {
        not_ported("a PuiseuxPoly from what is no dict");
    };
    let terms = d.borrow();
    let terms = terms.iter().map(|(m, c)| {
        let m = items(m).unwrap_or_else(|| not_ported("a monomial that is no tuple"));
        (m.iter().map(exponent).collect(), c.clone())
    });
    Puiseux::from_terms(r, &terms.collect::<Vec<_>>())
}

fn new_ring(args: Args) -> Arc<PolyRing> {
    match super::function_kw("sympy.polys.rings.PolyRing", args) {
        Obj::Ring(r) => r,
        _ => unreachable!("a ring"),
    }
}

fn gens(r: &Arc<PolyRing>) -> Vec<Obj> {
    let gens = r.gens().into_iter();
    gens.map(|g| Puiseux::of_poly(g).obj()).collect()
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.polys.ring_series.") {
        return match args.pos.first().and_then(puiseux_of) {
            Some(p) => series(name, &p, args),
            None => Err(args),
        };
    }
    if let ("builtins.str" | "builtins.repr", [o]) = (target, args.pos.as_slice()) {
        if let Some(p) = puiseux_of(o) {
            return Ok(Obj::str(&p.text()));
        }
        if let Some(r) = ring_of(o) {
            let v = [Obj::tuple(symbols(&r)), Obj::Domain(r.domain.clone())];
            let [s, d] = v.map(|o| match super::function("builtins.str", vec![o]) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("a str"),
            });
            return Ok(Obj::str(&format!("PuiseuxRing({s}, {d})")));
        }
        return Err(args);
    }
    Ok(match target {
        "sympy.polys.puiseux.puiseux_ring" => {
            let r = new_ring(args);
            let mut v = vec![ring_obj(&r)];
            v.extend(gens(&r));
            Obj::tuple(v)
        }
        RING => ring_obj(&new_ring(args)),
        POLY => {
            let [poly, ring] = args.bind(["poly", "ring"], 2).map(required);
            let p = poly_of(&poly);
            if ring_of(&ring).is_none_or(|r| r != p.ring) {
                not_ported("a PuiseuxPoly in another ring");
            }
            Puiseux::of_poly(p).obj()
        }
        "sympy.polys.puiseux.PuiseuxPoly.from_dict" => {
            let [terms, ring] = args.bind(["terms", "ring"], 2).map(required);
            let r = ring_of(&ring).unwrap_or_else(|| not_ported("a ring of this type"));
            from_dict(&r, &terms).obj()
        }
        _ => return Err(args),
    })
}

/// `ring(arg)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    match (ring_of(o), args.pos.as_slice()) {
        (Some(r), [d @ Obj::Dict(_)]) => Ok(from_dict(&r, d).obj()),
        (Some(r), [a]) => Ok(Puiseux::of_poly(poly_of(&ring_new(&r, a))).obj()),
        _ => Err(args),
    }
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(r) = ring_of(o) {
        let mut one = |name: &'static str| required(args.bind([name], 1)[0].take());
        let of = |p: PolyElem| Puiseux::of_poly(p).obj();
        return Ok(match name {
            "from_poly" => of(poly_of(&one("poly"))),
            "from_dict" => from_dict(&r, &one("terms")).obj(),
            "from_int" => of(poly_of(&ring_new(&r, &one("n")))),
            "domain_new" => elem(&r.domain, convert(&r.domain, &one("arg"))),
            "ground_new" => of(r.ground_new(convert(&r.domain, &one("arg")))),
            "index" => int(generator(&r, &one("x")) as i64),
            _ => return Err(args),
        });
    }
    let Some(p) = puiseux_of(o) else {
        return Err(args);
    };
    let k = &p.ring().domain;
    let monom = |m: Vec<Rational>| Obj::tuple(m.into_iter().map(mpq).collect());
    if let ("diff", [x]) = (name, args.pos.as_slice()) {
        return Ok(p.diff(x).obj());
    }
    if !args.pos.is_empty() {
        return Err(args);
    }
    let terms = || p.terms().into_iter();
    Ok(match name {
        "monoms" => Obj::list(terms().map(|(m, _)| monom(m)).collect()),
        "terms" => {
            let one = |(m, c)| Obj::tuple(vec![monom(m), elem(k, c)]);
            Obj::list(terms().map(one).collect())
        }
        "to_dict" => dict(terms().map(|(m, c)| (monom(m), elem(k, c))).collect()),
        "as_expr" => Obj::Expr(p.as_expr()),
        _ => return Err(args),
    })
}

fn dict(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(items)))
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    if let Some(r) = ring_of(o) {
        return Some(match name {
            "poly_ring" => Obj::Ring(r),
            "gens" => Obj::tuple(gens(&r)),
            "zero" => Puiseux::of_poly(r.zero()).obj(),
            "one" => Puiseux::of_poly(r.one()).obj(),
            "domain" | "symbols" | "ngens" | "zero_monom" | "monomial_mul" => {
                dispatch::attribute(&Obj::Ring(r), name)
            }
            _ => return None,
        });
    }
    let p = puiseux_of(o)?;
    let Obj::Inst(i) = o else { return None };
    Some(match name {
        "ring" | "poly" | "monom" | "ns" => i.get(name),
        // (`len(p) <= 1`)
        "is_term" => Obj::Bool(p.poly.d.len() <= 1),
        _ => return None,
    })
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Some(a), Some(b)) = (ring_of(a), ring_of(b)) {
        return Some(a.symbols == b.symbols && a.domain == b.domain);
    }
    match (puiseux_of(a), puiseux_of(b)) {
        (Some(p), Some(q)) => Some(p.eq(&q)),
        // PolyElement.__eq__: with a constant only
        (None, Some(q)) if matches!(a, Obj::Elem(e) if e.0.is_poly()) => {
            let a = poly_of(a);
            Some(match a.is_ground() {
                _ if q.poly.is_zero() => a.is_zero(),
                false => false,
                true if q.monom.is_some() || q.ns.is_some() => false,
                true if a.is_zero() => false,
                true => {
                    let c = elem(&a.ring.domain, a.constant());
                    py_eq(&poly_elem(q.poly), &c)
                }
            })
        }
        (Some(p), None) | (None, Some(p)) => {
            let other = if puiseux_of(a).is_some() { b } else { a };
            Some(p.monom.is_none() && p.ns.is_none() && py_eq(&poly_elem(p.poly), other))
        }
        (None, None) => None,
    }
}

pub(super) fn subscript(o: &Obj, i: &Obj) -> Option<Obj> {
    let p = puiseux_of(o)?;
    let m = items(i).unwrap_or_else(|| not_ported("a monomial that is no tuple"));
    let place = |(i, e): (usize, &Obj)| {
        let n = p.ns.as_ref().map_or(1, |n| n[i]);
        let e = small((&exponent(e) * &ratio(n, 1)).numer());
        int(e + p.monom.as_ref().map_or(0, |m| m[i]))
    };
    let m = Obj::tuple(m.iter().enumerate().map(place).collect());
    Some(eval::subscript(&poly_elem(p.poly.clone()), &m))
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    let p = puiseux_of(o)?;
    let monom = |(m, _): (Vec<Rational>, El)| Obj::tuple(m.into_iter().map(mpq).collect());
    Some(p.terms().into_iter().map(monom).collect())
}

pub(super) fn len(o: &Obj) -> Option<usize> {
    Some(puiseux_of(o)?.poly.d.len())
}

pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let p = puiseux_of(a)?;
    match op {
        Kind::USub => Some(p.with(p.poly.neg()).obj()),
        Kind::UAdd => Some(a.clone()),
        _ => None,
    }
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (p, q) = (puiseux_of(a), puiseux_of(b));
    let unsupported = || -> ! {
        type_error(format!(
            "unsupported operand type(s): '{}' and '{}'",
            type_name(a),
            type_name(b)
        ))
    };
    if let (Some(p), Some(q)) = (&p, &q) {
        if p.ring() != q.ring() {
            raise(
                ErrorKind::ValueError,
                "Puiseux polynomials from different rings",
            );
        }
        let v = match op {
            Kind::Add => p.add(q),
            Kind::Sub => p.sub(q),
            Kind::Mult => p.mul(q),
            Kind::Div => p.mul(&q.inverse()),
            _ => unsupported(),
        };
        return Some(v.obj());
    }
    let (p, other) = match (p, q) {
        (Some(p), None) => (p, b),
        (None, Some(q)) => (q, a),
        _ => return None,
    };
    let reflected = puiseux_of(a).is_none();
    let r = p.ring().clone();
    let k = &r.domain;
    if op == Kind::Pow {
        let v = match other {
            Obj::Int(n) if !reflected => p.pow(small(n)),
            Obj::Bool(n) if !reflected => p.pow(i64::from(*n)),
            Obj::Elem(e) if !reflected && e.0.is_qq() => p.pow_rational(&exponent(other)),
            _ => unsupported(),
        };
        return Some(v.obj());
    }
    // `isinstance(other, int)`, or `domain.of_type(other)`
    let whole = matches!(other, Obj::Int(_) | Obj::Bool(_));
    let own = own_domain(other).filter(|(k0, _)| whole || k0 == k);
    let own = own
        .map(|(_, c)| c)
        .or_else(|| super::super::numberfields::in_field(k, other));
    let Some(c) = own else { unsupported() };
    let ground = || match whole {
        true => convert(k, other),
        false => c.clone(),
    };
    let constant = || Puiseux::of_poly(r.ground_new(ground()));
    let v = match (op, reflected) {
        (Kind::Add, _) => p.add(&constant()),
        (Kind::Sub, false) => p.sub(&constant()),
        (Kind::Sub, true) => constant().sub(&p),
        (Kind::Mult, _) => p.mul_ground(&ground()),
        (Kind::Div, true) => p.inverse().mul_ground(&ground()),
        (Kind::Div, false) if whole => {
            let q = super::super::polyobj::mpq(&[int(1), other.clone()]);
            p.mul_ground(&convert(k, &q))
        }
        (Kind::Div, false) => {
            let poly = eval::binop(op, &poly_elem(p.poly.clone()), other);
            p.with(poly_of(&poly))
        }
        _ => unsupported(),
    };
    Some(v.obj())
}

/// A function of `ring_series`. Those for regular series get the polynomial
/// in the roots of the generators that its exponents need, as `rs_puiseux`
/// has it for the generator of the series.
fn series(name: &str, p: &Puiseux, mut args: Args) -> Result<Obj, Args> {
    let r = p.ring().clone();
    let terms = p.terms();
    if name == "rs_is_puiseux" {
        let [_, x] = args.bind(["p", "x"], 2).map(required);
        return Ok(Obj::Bool(is_puiseux(&terms, generator(&r, &x))));
    }
    // the polynomial in the roots
    let ns: Vec<i64> = (0..r.ngens())
        .map(|i| {
            terms
                .iter()
                .fold(1, |n, (m, _)| lcm(n, small(m[i].denom())))
        })
        .collect();
    let scaled = r.raw(
        (terms.iter())
            .map(|(m, c)| {
                let m = m.iter().zip(&ns).map(|(e, n)| (e, ratio(*n, 1)));
                (m.map(|(e, n)| small((e * &n).numer())).collect(), c.clone())
            })
            .collect(),
    );
    // `f` of the ring's symbol, back at the roots, times `x_i**by`
    let back = |q: PolyElem, i: usize, by: &Rational| {
        if q.ring != r {
            not_ported("a Puiseux series in a ring with more generators");
        }
        let terms = q.d.iter().map(|(m, c)| {
            let m = m.iter().zip(&ns).map(|(e, n)| ratio(*e, *n));
            let mut m: Vec<Rational> = m.collect();
            m[i] = &m[i] + by;
            (m, elem(&r.domain, c.clone()))
        });
        Puiseux::from_terms(&r, &terms.collect::<Vec<_>>()).obj()
    };
    let precision = |prec: &Obj, i: usize| {
        let q = &exponent(prec) * &ratio(ns[i], 1);
        if !q.is_integer() {
            not_ported("a precision between the exponents");
        }
        small(q.numer())
    };
    let zero = ratio(0, 1);
    type Pair = fn(&PolyElem, &Symbol, i64) -> (Option<PolyElem>, Option<PolyElem>);
    let pair: Option<Pair> = match name {
        "rs_cos_sin" => Some(rs::rs_cos_sin),
        "rs_cosh_sinh" => Some(rs::rs_cosh_sinh),
        _ => None,
    };
    if let Some(f) = pair {
        let [_, x, prec] = args.bind(["p", "x", "prec"], 3).map(required);
        let i = generator(&r, &x);
        is_puiseux(&terms, i);
        let (a, b) = f(&scaled, &r.symbols[i], precision(&prec, i));
        let both = [a, b].into_iter().flatten();
        return Ok(Obj::tuple(both.map(|q| back(q, i, &zero)).collect()));
    }
    if name == "rs_nth_root" {
        let [_, n, x, prec] = args.bind(["p", "n", "x", "prec"], 4).map(required);
        let n = super::super::routes_poly::small(&n);
        let i = generator(&r, &x);
        if n == 0 || n == 1 || p.poly.is_zero() {
            not_ported("rs_nth_root of a Puiseux series with this n");
        }
        // (its lowest power of x goes out first)
        let low = scaled.tail_degree(i);
        let q = rs::mul_xin(&scaled, i, -low);
        let q = rs::rs_nth_root(&q, n, &r.symbols[i], precision(&prec, i) - low);
        return Ok(back(q, i, &ratio(low, n * ns[i])));
    }
    let Some(f) = rs::function(name) else {
        not_ported(format!("{name} of a Puiseux series"));
    };
    let [_, x, prec] = args.bind(["p", "x", "prec"], 3).map(required);
    let i = generator(&r, &x);
    if name != "rs_trunc" {
        is_puiseux(&terms, i);
    }
    let q = f(&scaled, &r.symbols[i], precision(&prec, i));
    Ok(back(q, i, &zero))
}

/// `rs_is_puiseux(p, x)`. The functions refuse a negative power of `x` also
/// where another one is a fraction, once they have the regular series.
fn is_puiseux(terms: &[(Vec<Rational>, El)], i: usize) -> bool {
    if terms.iter().any(|(m, _)| m[i].is_negative()) {
        raise(ErrorKind::ValueError, "The series is not regular in x");
    }
    terms.iter().any(|(m, _)| !m[i].is_integer())
}
