//! `sympy.polys.polyclasses.ANP`: the elements of algebraic fields as objects
//! that do not say which field they are of.

use std::rc::Rc;

use rsympy_num::Rational;
use rsympy_poly::densearith::{
    dup_add, dup_mul, dup_neg, dup_pow, dup_quo_ground, dup_rem, dup_sub,
};
use rsympy_poly::densebasic::dup_strip;
use rsympy_poly::euclidtools::{dup_half_gcdex, dup_invert};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::polys::{DMP, domains};

use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, type_error};
use super::ext::PyObject;
use super::polyobj::{self, elem, own_domain};
use super::pyobj::Obj;
use super::pyrun::Native;
use super::routes_domains::items;
use super::routes_poly::int;

pub(crate) const ANP: &str = "sympy.polys.polyclasses.ANP";

/// `ANP(rep, mod, dom)`.
#[derive(Clone)]
pub(super) struct Anp {
    pub rep: DMP,
    pub modulus: DMP,
}

/// `ANP(rep, mod, dom)`.
pub(crate) fn anp_over(rep: Vec<El>, modulus: Vec<El>, dom: &Dom) -> Obj {
    let (rep, modulus) = (dup_strip(rep), dup_strip(modulus));
    let of = |v| DMP::new(v, dom, 0);
    let (rep, modulus) = (of(rep), of(modulus));
    Anp { rep, modulus }.obj()
}

/// `ANP(rep, mod, QQ)`.
pub(crate) fn anp(rep: Vec<El>, modulus: Vec<El>) -> Obj {
    anp_over(rep, modulus, &Dom::QQ)
}

pub(super) fn as_anp(o: &Obj) -> Option<&Anp> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// An `ANP` as such, or an element of a field as an `ANP`.
fn parts(o: &Obj) -> Option<Anp> {
    if let Some(a) = as_anp(o) {
        return Some(a.clone());
    }
    let (rep, modulus) = to_anp(o)?;
    let of = |v| DMP::new(v, &Dom::QQ, 0);
    Some(Anp {
        rep: of(rep),
        modulus: of(modulus),
    })
}

/// An element of a field as the `ANP` that it is.
pub(super) fn of_element(o: &Obj) -> Option<Obj> {
    parts(o).map(Anp::obj)
}

/// `f._mod == g._mod`, where the integers of QQ may be of ZZ.
fn same_modulus(m: &DMP, n: &DMP) -> bool {
    match m.dom.is_qq() && n.dom.is_qq() {
        true => rationals(&m.rep) == rationals(&n.rep),
        false => m.py_eq(n),
    }
}

impl Anp {
    fn dom(&self) -> &Dom {
        &self.rep.dom
    }

    fn convert(&self, k: &Dom) -> Anp {
        Anp {
            rep: self.rep.convert(k),
            modulus: self.modulus.convert(k),
        }
    }

    /// The modulus to compute with: its integers are rational numbers.
    fn divisor(&self) -> DMP {
        match self.modulus.dom.is_qq() {
            true => DMP::new(rationals(&self.modulus.rep), &Dom::QQ, 0),
            false => self.modulus.clone(),
        }
    }

    fn per(&self, rep: DMP) -> Anp {
        Anp {
            rep,
            modulus: self.modulus.clone(),
        }
    }

    pub fn obj(self) -> Obj {
        Obj::Py(Rc::new(self))
    }

    /// `f.unify_ANP(g)`.
    fn unify(&self, g: &Obj) -> (Anp, Anp) {
        let g = parts(g).filter(|g| same_modulus(&self.modulus, &g.modulus));
        let Some(g) = g else {
            raise(
                ErrorKind::UnificationFailed,
                "Cannot unify an ANP with this",
            )
        };
        if self.dom() == g.dom() {
            return (self.clone(), g);
        }
        let k = self.dom().unify(g.dom());
        (self.convert(&k), g.convert(&k))
    }

    fn exquo(&self, g: &Obj) -> Anp {
        let (f, g) = self.unify(g);
        let m = f.divisor();
        f.per(f.rep.mul(&g.rep.invert(&m)).rem(&m))
    }

    fn zero(&self) -> Anp {
        self.per(DMP::zero(0, self.dom()))
    }

    fn pow(&self, n: i64) -> Anp {
        let m = &self.divisor();
        let f = if n < 0 {
            self.rep.invert(m)
        } else {
            self.rep.clone()
        };
        self.per(f.pow(n.abs()).rem(m))
    }

    fn rem(&self, g: &Obj) -> Anp {
        let (f, g) = self.unify(g);
        let (_, h) = f.rep.half_gcdex(&g.rep);
        if !h.is_one() {
            raise(ErrorKind::NotInvertible, "zero divisor");
        }
        f.zero()
    }
}

/// An `ANP` as such, or as an element of its field.
pub(super) fn to_anp(o: &Obj) -> Option<(Vec<El>, Vec<El>)> {
    if let Some(a) = as_anp(o) {
        return Some((a.rep.rep.clone(), a.modulus.rep.clone()));
    }
    match o {
        Obj::Elem(e) => match (&e.0, &e.1) {
            (Dom::Alg(f), El::Alg(v)) => Some((v.clone(), f.modulus.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// The coefficients of a modulus, which may have been given as integers.
fn rationals(modulus: &[El]) -> Vec<El> {
    let q = |c: &El| match c {
        El::Int(n) => El::Rat(Rational::from_int(n.clone())),
        c => c.clone(),
    };
    modulus.iter().map(q).collect()
}

/// `o` as an element of the algebraic field `k`, if it is an `ANP` with the
/// modulus of `k`.
pub(super) fn in_field(k: &Dom, o: &Obj) -> Option<El> {
    match (k, as_anp(o)) {
        (Dom::Alg(f), Some(a)) if a.dom().is_qq() && rationals(&a.modulus.rep) == f.modulus => {
            Some(El::Alg(a.rep.rep.clone()))
        }
        (_, Some(a)) if k.is_numerical() && !matches!(k, Dom::Alg(_)) && a.rep.is_ground() => {
            Some(polyobj::convert(k, &elem(a.dom(), a.rep.lc())))
        }
        _ => None,
    }
}

/// `f.unify_ANP(g)`: the representations and the modulus in QQ.
fn unify_anp(f: &Obj, g: &Obj) -> (Vec<El>, Vec<El>, Vec<El>) {
    if let (Some((f, m)), Some((g, n))) = (to_anp(f), to_anp(g))
        && rationals(&m) == rationals(&n)
    {
        return (f, g, rationals(&m));
    }
    raise(ErrorKind::UnificationFailed, "Cannot unify");
}

/// The operators of `ANP`, where one operand at least is an [`Anp`].
pub(super) fn anp_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let k = &Dom::QQ;
    if [a, b]
        .iter()
        .any(|o| as_anp(o).is_some_and(|f| !f.dom().is_qq()))
    {
        return other_binop(op, a, b);
    }
    // an element of a ring over the field takes it as a coefficient
    let ring = |o: &Obj| match own_domain(o) {
        Some((Dom::Poly(r) | Dom::Frac(r), _)) => Some(r.domain.clone()),
        _ => None,
    };
    for (x, first) in [(a, true), (b, false)] {
        let y = if first { b } else { a };
        if as_anp(x).is_some()
            && let Some(d) = ring(y)
        {
            if first && op == Kind::Sub && !y.truthy() && !rsympy_num::fixes::on() {
                // (converted to a rational number first)
                type_error("bad operand type for unary -: 'list'");
            }
            let Some(e) = in_field(&d, x) else {
                not_ported("an ANP and a polynomial over another domain");
            };
            let x = Obj::Elem(Rc::new((d, e)));
            let (a, b) = if first { (&x, b) } else { (a, &x) };
            return Some(eval::binop(op, a, b));
        }
    }
    let rational = |o: &Obj| {
        catch_any(&[ErrorKind::CoercionFailed], || {
            super::polyobj::convert(k, o)
        })
        .ok()
        .map(|c| dup_strip(vec![c]))
    };
    let (Some((f, m)), Some((g, _))) = (to_anp(a), to_anp(b)) else {
        // one of them is a number
        let Some((f, m)) = to_anp(a) else {
            let (g, m) = to_anp(b)?;
            let v = match op {
                Kind::Add => dup_add(&g, &rational(a)?, k),
                Kind::Sub => dup_add(&dup_neg(&g, k), &rational(a)?, k),
                Kind::Mult => dup_mul(&g, &rational(a)?, k),
                _ => return None,
            };
            return Some(anp(v, m));
        };
        let v = match op {
            Kind::Add => dup_add(&f, &rational(b)?, k),
            Kind::Sub => {
                let c = rational(b)?;
                if c.is_empty() && !rsympy_num::fixes::on() {
                    // (as `DMP::sub_ground`)
                    type_error("bad operand type for unary -: 'list'");
                }
                dup_sub(&f, &c, k)
            }
            Kind::Mult => dup_mul(&f, &rational(b)?, k),
            Kind::Div => {
                let c = rational(b)?;
                let c = c.first().cloned().unwrap_or_else(|| k.zero());
                dup_quo_ground(&f, &c, k)
            }
            Kind::Mod => unify_anp(a, b).0,
            Kind::Pow => {
                let Obj::Int(n) = b else {
                    type_error("``int`` expected");
                };
                let n = n.as_i64().unwrap_or_else(|| not_ported("a huge exponent"));
                let q = rationals(&m);
                let f = if n < 0 { dup_invert(&f, &q, k) } else { f };
                dup_rem(&dup_pow(&f, n.abs(), k), &q, k)
            }
            _ => return None,
        };
        return Some(anp(v, m));
    };
    if !matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::Mod
    ) {
        if op == Kind::Pow {
            type_error("``int`` expected");
        }
        return None;
    }
    let (_, _, q) = unify_anp(a, b);
    let v = match op {
        Kind::Add => dup_add(&f, &g, k),
        Kind::Sub => dup_sub(&f, &g, k),
        Kind::Mult => dup_rem(&dup_mul(&f, &g, k), &q, k),
        Kind::Div => dup_rem(&dup_mul(&f, &dup_invert(&g, &q, k), k), &q, k),
        _ => {
            let (_, h) = dup_half_gcdex(&f, &g, k);
            if h != [k.one()] {
                raise(ErrorKind::NotInvertible, "zero divisor");
            }
            vec![]
        }
    };
    Some(anp(v, m))
}

/// The operators where one of the two is an `ANP`, and none is over QQ.
fn other_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let ground = |f: &Anp, g: &Obj| {
        catch_any(&[ErrorKind::CoercionFailed], || {
            polyobj::convert(f.dom(), g)
        })
        .ok()
    };
    let name = match op {
        Kind::Add => "add",
        Kind::Sub => "sub",
        Kind::Mult => "mul",
        Kind::Div => "quo",
        Kind::Mod => "rem",
        Kind::Pow => "pow",
        _ => return None,
    };
    let Some(f) = parts(a) else {
        let g = parts(b)?;
        let c = ground(&g, a)?;
        let v = match op {
            Kind::Add => g.rep.add_ground(&c),
            Kind::Sub => g.rep.neg().add_ground(&c),
            Kind::Mult => g.rep.mul_ground(&c),
            _ => return None,
        };
        return Some(g.per(v).obj());
    };
    if matches!(op, Kind::Pow | Kind::Mod) || as_anp(b).is_some() {
        return anp_method(&f, name, std::slice::from_ref(b));
    }
    let c = ground(&f, b)?;
    let v = match op {
        Kind::Add => f.rep.add_ground(&c),
        Kind::Sub => f.rep.sub_ground(&c),
        Kind::Mult => f.rep.mul_ground(&c),
        _ => f.rep.quo_ground(&c),
    };
    Some(f.per(v).obj())
}

fn dict(d: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(d.into())))
}

fn dmp(p: DMP) -> Obj {
    Obj::Dmp(Rc::new(p))
}

/// `dom.convert(a)`, or an element that is in `dom` already.
fn coefficient(k: &Dom, o: &Obj, convert: bool) -> El {
    match own_domain(o) {
        Some((k0, a)) if k0 == *k => a,
        _ if convert => polyobj::convert(k, o),
        // (a modulus keeps its integers, see `rationals`)
        Some((k0, a)) if k0.is_zz() && k.is_qq() => a,
        _ => not_ported("a coefficient that is not of the domain of its ANP"),
    }
}

/// A coefficient of a modulus over `k`; integers stay what they are.
fn of_modulus(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(n) if k.is_qq() => El::Int(n.clone()),
        o => coefficient(k, o, false),
    }
}

/// The `rep` or `mod` that `ANP.__new__` takes.
fn dense(k: &Dom, o: &Obj, convert: bool) -> DMP {
    match o {
        Obj::Dmp(p) => (**p).clone(),
        Obj::Dict(d) => {
            let mut t = rsympy_poly::densebasic::Terms::new();
            for (m, c) in d.borrow().iter() {
                let m = match m {
                    Obj::Tuple(_) => super::polyobj::monom(m),
                    m => vec![super::routes_poly::small(m)],
                };
                t.insert(m, coefficient(k, c, false));
            }
            DMP::from_dict(&t, 0, k)
        }
        Obj::List(l) => {
            let v = l
                .borrow()
                .iter()
                .map(|c| match convert {
                    true => coefficient(k, c, true),
                    false => of_modulus(k, c),
                })
                .collect();
            DMP::new(rsympy_poly::densebasic::dup_strip(v), k, 0)
        }
        o if convert => {
            let v = vec![coefficient(k, o, true)];
            DMP::new(rsympy_poly::densebasic::dup_strip(v), k, 0)
        }
        _ => not_ported("a modulus of this type"),
    }
}

fn anp_new(rep: &Obj, modulus: &Obj, k: &Obj) -> Obj {
    let Obj::Domain(k) = k else {
        not_ported("an ANP over what is no domain of the core")
    };
    let rep = dense(k, rep, true);
    let modulus = dense(k, modulus, false);
    if rep.dom != *k || modulus.dom != *k {
        raise(ErrorKind::RuntimeError, "Inconsistent domain");
    }
    Anp { rep, modulus }.obj()
}

fn coefficients(p: &DMP) -> Vec<Obj> {
    p.rep.iter().map(|c| elem(&p.dom, c.clone())).collect()
}

fn anp_method(a: &Anp, name: &str, pos: &[Obj]) -> Option<Obj> {
    let unified = |g: &Obj, op: fn(&DMP, &DMP) -> DMP| {
        let (f, g) = a.unify(g);
        f.per(op(&f.rep, &g.rep)).obj()
    };
    let ground =
        |c: &Obj, op: fn(&DMP, &El) -> DMP| a.per(op(&a.rep, &coefficient(a.dom(), c, true))).obj();
    Some(match (name, pos) {
        ("to_list", []) => Obj::list(coefficients(&a.rep)),
        ("mod_to_list", []) => Obj::list(coefficients(&a.modulus)),
        ("to_tuple", []) => Obj::tuple(coefficients(&a.rep)),
        ("to_DMP", []) => dmp(a.rep.clone()),
        ("mod_to_DMP", []) => dmp(a.modulus.clone()),
        ("to_dict" | "to_sympy_dict" | "LC" | "TC", []) => {
            dispatch::method(&dmp(a.rep.clone()), name, vec![], vec![])
        }
        ("to_sympy_list", []) => {
            let v = a.rep.rep.iter();
            Obj::list(
                v.map(|c| Obj::Expr(domains::to_sympy(a.dom(), c)))
                    .collect(),
            )
        }
        ("convert", [Obj::Domain(k)]) => a.convert(k).obj(),
        ("neg", []) => a.per(a.rep.neg()).obj(),
        ("unify", [g]) => {
            let same = parts(g).is_some_and(|g| g.dom() == a.dom());
            let (f, g) = a.unify(g);
            let list = |p: &DMP| Obj::list(coefficients(p));
            let k = Obj::Domain(f.dom().clone());
            let per = if same {
                Obj::Method(Rc::new((a.clone().obj(), "per".to_string())))
            } else {
                Native::returned(Native::UNIFY, vec![k.clone(), list(&f.modulus)])
            };
            Obj::tuple(vec![k, per, list(&f.rep), list(&g.rep), list(&f.modulus)])
        }
        ("add", [g]) => unified(g, DMP::add),
        ("sub", [g]) => unified(g, DMP::sub),
        ("mul", [g]) => {
            let (f, g) = a.unify(g);
            f.per(f.rep.mul(&g.rep).rem(&f.divisor())).obj()
        }
        ("exquo" | "quo", [g]) => a.exquo(g).obj(),
        ("div", [g]) => Obj::tuple(vec![a.exquo(g).obj(), a.zero().obj()]),
        ("rem", [g]) => a.rem(g).obj(),
        ("pow", [n]) => match n {
            Obj::Int(n) => match n.as_i64() {
                Some(n) => a.pow(n).obj(),
                None => not_ported("a power this large"),
            },
            n => type_error(format!("``int`` expected, got {}", eval::type_name(n))),
        },
        ("add_ground", [c]) => ground(c, DMP::add_ground),
        ("sub_ground", [c]) => ground(c, DMP::sub_ground),
        ("mul_ground", [c]) => ground(c, DMP::mul_ground),
        ("quo_ground", [c]) => ground(c, DMP::quo_ground),
        ("unify_ANP", [g]) => {
            let (f, g) = a.unify(g);
            Obj::tuple(vec![
                dmp(f.rep.clone()),
                dmp(g.rep),
                dmp(f.modulus.clone()),
                Obj::Domain(f.dom().clone()),
            ])
        }
        ("per", [rep]) => {
            let rep = parts(rep).map(|a| a.rep);
            a.per(rep.unwrap_or_else(|| not_ported("ANP.per of this object")))
                .obj()
        }
        ("zero" | "one", [_, _]) | ("new" | "from_list", [_, _, _]) => {
            let args = Args {
                name: ANP.to_string(),
                pos: pos.to_vec(),
                kw: vec![],
            };
            call(&format!("{ANP}.{name}"), args).ok()?
        }
        _ => return None,
    })
}

fn anp_attribute(a: &Anp, name: &str) -> Option<Obj> {
    Some(match name {
        "dom" => Obj::Domain(a.dom().clone()),
        "rep" => Obj::list(coefficients(&a.rep)),
        "mod" => Obj::list(coefficients(&a.modulus)),
        "_rep" => dmp(a.rep.clone()),
        "_mod" => dmp(a.modulus.clone()),
        "is_zero" => Obj::Bool(a.rep.is_zero()),
        "is_one" => Obj::Bool(a.rep.is_one()),
        "is_ground" => Obj::Bool(a.rep.is_ground()),
        _ => return None,
    })
}

/// `a.name(*args)` for an element of an algebraic field, which in SymPy is
/// an `ANP`; the result of the arithmetic is one too, and is an element of
/// the field here.
pub(super) fn field_method(o: &Obj, name: &str, pos: &[Obj]) -> Option<Obj> {
    let a = parts(o)?;
    let made = anp_method(&a, name, pos)?;
    let Obj::Elem(e) = o else { return Some(made) };
    match in_field(&e.0, &made) {
        Some(c) if e.0.is_alg() => Some(elem(&e.0, c)),
        _ => Some(made),
    }
}

/// `a.name` for an element of an algebraic field.
pub(super) fn field_attribute(o: &Obj, name: &str) -> Option<Obj> {
    anp_attribute(&parts(o)?, name)
}

/// `repr(a)`.
pub(super) fn repr(a: &Anp) -> String {
    let list = |p: &DMP| domains::nested_repr(&p.dom, &p.rep);
    let k = domains::name(a.dom());
    format!("ANP({}, {}, {k})", list(&a.rep), list(&a.modulus))
}

/// The class `ANP` and its class methods.
pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(ANP) else {
        return Err(args);
    };
    let need = |o: Option<Obj>| o.expect("required");
    Ok(match name {
        "" => {
            let [rep, modulus, k] = args.bind(["rep", "mod", "dom"], 3);
            anp_new(&need(rep), &need(modulus), &need(k))
        }
        ".zero" | ".one" => {
            let [modulus, k] = args.bind(["mod", "dom"], 2);
            let c = int(i64::from(name == ".one"));
            anp_new(&c, &need(modulus), &need(k))
        }
        ".new" | ".from_list" => {
            let [rep, modulus, k] = args.bind(["rep", "mod", "dom"], 3);
            let mut rep = need(rep);
            if name == ".from_list" {
                rep = Obj::list(items(&rep).unwrap_or_else(|| not_ported("this list")));
            }
            anp_new(&rep, &need(modulus), &need(k))
        }
        _ => return Err(args),
    })
}

pub(super) fn neg(f: &Anp) -> Obj {
    f.per(f.rep.neg()).obj()
}

impl PyObject for Anp {
    fn class(&self) -> &'static str {
        ANP
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::testing::anp_text(&self.rep, &self.modulus)
    }

    fn eq(&self, other: &Obj) -> bool {
        if let Obj::Elem(e) = other
            && let (Dom::Poly(r), El::Poly(p)) = (&e.0, &e.1)
        {
            // `PolyElement.__eq__`: its constant term, if it has no other
            if self.rep.is_zero() || p.is_zero() {
                return self.rep.is_zero() && p.is_zero();
            }
            let c = Obj::Elem(Rc::new((r.domain.clone(), p.constant())));
            return p.is_ground() && self.eq(&c);
        }
        match (parts(other), own_domain(other)) {
            (Some(g), _) => {
                same_modulus(&self.modulus, &g.modulus) && {
                    let (f, g) = self.unify(other);
                    f.rep.py_eq(&g.rep)
                }
            }
            (None, Some((d, _))) if d.is_frac() => {
                not_ported("comparing an ANP with a fraction");
            }
            _ => false,
        }
    }

    fn truthy(&self) -> bool {
        !self.rep.is_zero()
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        anp_attribute(self, name)
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        if !args.kw.is_empty() {
            not_ported(format!("ANP.{name} with keywords"));
        }
        anp_method(self, name, &args.pos).unwrap_or_else(|| not_ported(format!("ANP.{name}")))
    }
}
