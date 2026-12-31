//! The objects of `sympy.polys` that are no expressions: domains, their
//! elements, rings, and what Python's operators do with them. (`Poly` is a
//! SymPy object with operators of its own; they are here too.)

use std::cmp::Ordering;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_mpf::{FZERO, Mpf};
use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El, FracElem, Monom, PolyElem, PolyRing, Sign, fields};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers;
use crate::ops;
use crate::polys::domains::{self, convert_expr, ex, ex_el, to_sympy, wrap};
use crate::polys::poly::{self, Poly};
use crate::testing;

use super::ast::Kind;
use super::eval::{self, Num, index, num, type_error};
use super::pyobj::Obj;
use super::pyrun::library::{StandardNumber, standard_number};

/// The objects [`binop`] and the other operators here are for.
pub(super) fn is_ours(o: &Obj) -> bool {
    match o {
        Obj::Elem(_)
        | Obj::Dmp(_)
        | Obj::Domain(_)
        | Obj::Ring(_)
        | Obj::Field(_)
        | Obj::Order(_)
        | Obj::Options(_) => true,
        Obj::Expr(e) => is_poly(e),
        _ => false,
    }
}

pub(super) fn is_poly(e: &Expr) -> bool {
    Poly::of(e).is_some()
}

pub(super) fn type_name(o: &Obj) -> &'static str {
    let path = match o {
        Obj::Domain(k) => testing::domain_type(k),
        Obj::Elem(e) => match &e.0 {
            Dom::EX(_) => "Expression",
            Dom::FF(_) => "ModularInteger",
            k => testing::element_type(k),
        },
        Obj::Ring(_) => "PolyRing",
        Obj::Field(_) => "FracField",
        Obj::Dmp(_) => "DMP_Python",
        Obj::Order(_) => "MonomialOrder",
        Obj::Options(_) => "Options",
        _ => unreachable!("an object of sympy.polys"),
    };
    path.rsplit('.').next().expect("a name")
}

/// The element `a` of `k` as a Python object.
pub(crate) fn elem(k: &Dom, a: El) -> Obj {
    match a {
        El::Int(n) => Obj::Int(n),
        // (a matrix over ZZ may hold one)
        a @ El::Rat(_) => Obj::Elem(Rc::new((Dom::QQ, a))),
        El::Ex(_) if k.is_exraw() => Obj::Expr(ex(&a)),
        a => Obj::Elem(Rc::new((k.clone(), a))),
    }
}

pub(crate) fn poly_elem(p: PolyElem) -> Obj {
    Obj::Elem(Rc::new((Dom::Poly(p.ring.clone()), El::Poly(Box::new(p)))))
}

/// The element of a field `f` with another `numer` or `denom`, as it is after
/// a change of that element of the ring: nothing is cancelled.
pub(super) fn with_part(f: &Obj, part: &str, new: &Obj) -> Option<Obj> {
    let (Obj::Elem(f), Obj::Elem(new)) = (f, new) else {
        return None;
    };
    let (El::Frac(f), El::Poly(new)) = (&f.1, &new.1) else {
        return None;
    };
    let mut f = (**f).clone();
    match part {
        "numer" => f.numer = (**new).clone(),
        "denom" => f.denom = (**new).clone(),
        _ => return None,
    }
    Some(frac_elem(f))
}

pub(super) fn frac_elem(f: FracElem) -> Obj {
    Obj::Elem(Rc::new((Dom::Frac(f.ring.clone()), El::Frac(Box::new(f)))))
}

/// A Python number or a domain element with the domain it belongs to.
pub(super) fn own_domain(o: &Obj) -> Option<(Dom, El)> {
    Some(match o {
        Obj::Int(n) => (Dom::ZZ, El::Int(n.clone())),
        Obj::Bool(b) => (Dom::ZZ, El::int(i64::from(*b))),
        Obj::Float(x) => (Dom::RR(53), El::real(mpf_of_f64(*x))),
        Obj::Complex(x, y) => {
            let z = (mpf_of_f64(*x), mpf_of_f64(*y));
            (Dom::CC(53), El::Cplx(Box::new(z)))
        }
        Obj::Elem(e) => (**e).clone(),
        _ => return None,
    })
}

fn mpf_of_f64(x: f64) -> Mpf {
    let e = numbers::float_from_f64(x);
    match e.as_float() {
        Some((m, _)) => m.clone(),
        None => not_ported("an infinite float in a domain"),
    }
}

/// `sympify(o, strict=True)` for a domain element; `None` where it raises
/// `SympifyError`.
pub(super) fn sympified(o: &Obj) -> Option<Expr> {
    let Obj::Elem(e) = o else { return None };
    match &e.0 {
        Dom::QQ | Dom::RR(_) => Some(to_sympy(&e.0, &e.1)),
        // int(a)
        Dom::FF(_) => match &e.1 {
            El::Ff(v) => Some(Expr::integer(v.clone())),
            _ => None,
        },
        Dom::CC(_) => {
            let El::Cplx(z) = &e.1 else { return None };
            if z.1 == FZERO {
                return Some(to_sympy(&Dom::RR(precision(&e.0)), &El::real(z.0.clone())));
            }
            Some(to_sympy(&e.0, &e.1))
        }
        _ => None,
    }
}

fn precision(k: &Dom) -> i64 {
    match k {
        Dom::RR(p) | Dom::CC(p) => *p,
        _ => 53,
    }
}

pub(super) fn coercion_failed(k: &Dom, o: &Obj) -> ! {
    raise(
        ErrorKind::CoercionFailed,
        format!(
            "Cannot convert {o:?} of type {} to {}",
            eval::type_name(o),
            domains::name(k)
        ),
    )
}

/// `K.convert(o)`.
pub(crate) fn convert(k: &Dom, o: &Obj) -> El {
    if k.is_ext() {
        return super::routes_agca::ext_convert(k, o);
    }
    if matches!(o, Obj::Float(x) if !x.is_finite()) {
        // _not_a_coeff
        coercion_failed(k, o);
    }
    if let Obj::Expr(e) = o {
        if let Some(p) = Poly::of(e)
            && k.is_numerical()
            && p.rep.is_ground()
        {
            return convert_expr(k, &p.lc());
        }
        return convert_expr(k, e);
    }
    if let Obj::Float(x) = o
        && !x.is_finite()
        && (matches!(k, Dom::ZZ | Dom::QQ | Dom::RR(_) | Dom::CC(_)) || k.is_ex() && !k.is_exraw())
    {
        coercion_failed(k, o);
    }
    if let Some((k0, a)) = own_domain(o) {
        if k0 == *k {
            return a;
        }
        // (a PythonMPQ is no DomainElement: sympify(element) is converted)
        if k0.is_qq() && !k.is_exraw() {
            return convert_expr(k, &to_sympy(&k0, &a));
        }
        if let Dom::RR(p) | Dom::CC(p) = k0
            && p != 53
        {
            // parent = RealField(); parent(element)
            not_ported("converting a number of another precision");
        }
        // (an ANP does not know its field: only its number is converted)
        if let (Dom::Alg(_), El::Alg(v)) = (&k0, &a)
            && k.is_numerical()
            && !matches!(k, Dom::Alg(_))
        {
            return match v.as_slice() {
                [] => k.zero(),
                [c] => convert_expr(k, &to_sympy(&Dom::QQ, c)),
                _ => coercion_failed(k, o),
            };
        }
        if k0.is_ex() && !k.is_exraw() {
            return domains::from_sympy(k, &ex(&a));
        }
        return k.convert_from(&a, &k0);
    }
    match o {
        Obj::Dmp(p) if k.is_numerical() && p.is_ground() => k.convert_from(&p.lc(), &p.dom),
        Obj::Str(_)
        | Obj::None
        | Obj::List(_)
        | Obj::Tuple(_)
        | Obj::Dict(_)
        | Obj::Dmp(_)
        | Obj::Ring(_)
        | Obj::Field(_) => coercion_failed(k, o),
        o if let Some(e) = super::anp::in_field(k, o) => e,
        o if super::routes_agca::is_ours(o) => coercion_failed(k, o),
        // (sympify(element) is converted)
        o if standard_number(o).is_some() => match eval::convert(o) {
            Some(e) => convert_expr(k, &e),
            None => coercion_failed(k, o),
        },
        o => not_ported(format!("converting a {} to a domain", eval::type_name(o))),
    }
}

/// [`convert`], where `CoercionFailed` means `NotImplemented`.
fn try_convert(k: &Dom, o: &Obj) -> Option<El> {
    catch_any(&[ErrorKind::CoercionFailed], || convert(k, o)).ok()
}

// ---------------------------------------------------------------------------
// calls: K(...), R(...)

fn int_of(o: &Obj) -> Int {
    match o {
        Obj::Int(n) => n.clone(),
        Obj::Bool(b) => Int::from(i64::from(*b)),
        Obj::Float(x) => Int::from_f64_trunc(*x)
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "cannot convert float to integer")),
        Obj::Elem(e) => match &e.1 {
            El::Rat(q) => q.numer().div_rem_trunc(q.denom()).expect("not zero").0,
            El::Ff(v) => v.clone(),
            _ => not_ported("int() of this element"),
        },
        Obj::Expr(e) => {
            let n = eval::new_integer(&Obj::Expr(e.clone()));
            n.as_int().expect("an Integer").clone()
        }
        Obj::Str(t) => super::calls::int_of_str(t),
        o => type_error(format!(
            "int() argument must be a string or a real number, not '{}'",
            eval::type_name(o)
        )),
    }
}

/// The number that a `PythonMPQ` is.
pub(super) fn rational(o: &Obj) -> Option<Rational> {
    match o {
        Obj::Elem(e) if e.0.is_qq() => match &e.1 {
            El::Rat(q) => Some(q.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `PythonMPQ(p, q)`.
pub(super) fn mpq(args: &[Obj]) -> Obj {
    let bad = || -> ! { type_error("PythonMPQ() requires numeric or string argument") };
    let q = match args {
        [p, q] if !matches!(q, Obj::None) => {
            let (Obj::Int(_) | Obj::Bool(_), Obj::Int(_) | Obj::Bool(_)) = (p, q) else {
                bad()
            };
            Rational::new(int_of(p), int_of(q))
                .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "Zero divisor"))
        }
        [p] | [p, _] => match p {
            Obj::Int(_) | Obj::Bool(_) => Rational::from_int(int_of(p)),
            Obj::Elem(e) if e.0.is_qq() => return p.clone(),
            Obj::Float(_) | Obj::Str(_) => {
                let r = eval::call_global("Rational", vec![p.clone()], vec![]);
                match r.as_expr().and_then(Expr::as_rational) {
                    Some(q) => q,
                    None => bad(),
                }
            }
            Obj::Elem(_) | Obj::Expr(_) | Obj::None | Obj::List(_) | Obj::Tuple(_) => bad(),
            Obj::Inst(i) if i.is("fractions.Fraction") || i.is("decimal.Decimal") => {
                match eval::convert(p).as_ref().and_then(Expr::as_rational) {
                    Some(q) => q,
                    None => not_ported("PythonMPQ of this object"),
                }
            }
            p if let Some(StandardNumber::Fraction(e) | StandardNumber::Decimal(Some(e), _)) =
                standard_number(p) =>
            {
                e.as_rational().expect("a Rational")
            }
            _ => not_ported("PythonMPQ of this object"),
        },
        _ => bad(),
    };
    elem(&Dom::QQ, El::Rat(q))
}

/// `K(*args)`.
pub(super) fn call_domain(k: &Dom, args: &[Obj]) -> Obj {
    let one = || match args {
        [a] => a,
        _ => type_error("expected one argument"),
    };
    let r = match k {
        Dom::ZZ => match args {
            [] => El::int(0),
            _ => El::Int(int_of(one())),
        },
        Dom::QQ => return mpq(args),
        Dom::FF(_) => {
            let a = one();
            match own_domain(a) {
                Some((k0, a)) if k0 == *k => a,
                _ => k.from_int(convert(&Dom::ZZ, a).as_int()),
            }
        }
        Dom::ZZI | Dom::QQI => {
            let (x, y) = match args {
                [x] => (convert(&k.dom(), x), k.dom().zero()),
                [x, y] => (convert(&k.dom(), x), convert(&k.dom(), y)),
                _ => type_error("expected one or two arguments"),
            };
            match (x, y) {
                (El::Int(x), El::Int(y)) => El::GaussZ(Box::new((x, y))),
                (El::Rat(x), El::Rat(y)) => El::GaussQ(Box::new((x, y))),
                _ => unreachable!("elements of ZZ or QQ"),
            }
        }
        Dom::RR(_) => real(k, one()),
        Dom::CC(p) => {
            let r = Dom::RR(*p);
            let part = |o: &Obj| match real(&r, o) {
                El::Real(x) => *x,
                _ => unreachable!("a real number"),
            };
            match args {
                [Obj::Complex(x, y)] => {
                    El::Cplx(Box::new((part(&Obj::Float(*x)), part(&Obj::Float(*y)))))
                }
                [Obj::Elem(e)] if e.0.is_cc() => k.convert_from(&e.1, &e.0),
                [Obj::Expr(e)] if e.is_a(Tag::Expr) && !e.is_Number() => {
                    // mpc(real): real._mpc_ or its two parts
                    let (x, y) = e.as_real_imag();
                    El::Cplx(Box::new((part(&Obj::Expr(x)), part(&Obj::Expr(y)))))
                }
                [x] => El::Cplx(Box::new((part(x), FZERO))),
                [x, y] => El::Cplx(Box::new((part(x), part(y)))),
                _ => type_error("expected one or two arguments"),
            }
        }
        Dom::Alg(_) => match one() {
            Obj::List(l) => {
                let v = l.borrow().iter().map(|c| convert(&Dom::QQ, c)).collect();
                k.convert_from(&El::Alg(rsympy_poly::densebasic::dup_strip(v)), k)
            }
            a => k.convert_from(&convert(&Dom::QQ, a), &Dom::QQ),
        },
        Dom::Poly(r) => return ring_new(r, one()),
        Dom::Frac(r) => return field_new(r, one()),
        Dom::Ext(_) => super::routes_agca::ext_convert(k, one()),
        Dom::EX(_) => match one() {
            Obj::Elem(e) if e.0.is_ex() => e.1.clone(),
            a => match eval::sympify(a) {
                Obj::Expr(e) => ex_el(&e),
                _ => not_ported("an element of EX that is no expression"),
            },
        },
        Dom::EXRAW(_) => return eval::sympify(one()),
    };
    elem(k, r)
}

/// `context.mpf(o)`.
fn real(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) => {
            let (k0, a) = own_domain(o).expect("a number");
            k.convert_from(&a, &k0)
        }
        Obj::Elem(e) if matches!(e.0, Dom::RR(_)) => k.convert_from(&e.1, &e.0),
        Obj::Expr(e) if e.as_float().is_some() || e.is_Rational() => convert_expr(k, e),
        Obj::Expr(e) => type_error(format!("cannot create mpf from {e}")),
        Obj::Str(t) => {
            let Dom::RR(p) = k else { unreachable!("RR") };
            match rsympy_mpf::from_str(t, *p, rsympy_mpf::Rnd::Nearest) {
                Ok(x) => El::real(x),
                Err(_) => raise(ErrorKind::ValueError, "could not convert string to float"),
            }
        }
        _ => not_ported(format!("an element of RR from a {}", eval::type_name(o))),
    }
}

/// `R(o)`: `PolyRing.ring_new`.
pub(super) fn ring_new(r: &Arc<PolyRing>, o: &Obj) -> Obj {
    let terms = |v: &[(Obj, Obj)]| {
        let mut p = r.zero();
        for (m, c) in v {
            let c = convert(&r.domain, c);
            if c.truthy() {
                p.d.insert(monom(m), c);
            }
        }
        poly_elem(p)
    };
    match o {
        Obj::Elem(e) => {
            if let El::Poly(p) = &e.1 {
                if p.ring == *r {
                    return o.clone();
                }
                if r.domain != e.0 {
                    raise(ErrorKind::NotImplementedError, "conversion");
                }
            }
            poly_elem(r.ground_new(convert(&r.domain, o)))
        }
        Obj::Str(_) => raise(ErrorKind::NotImplementedError, "parsing"),
        Obj::Dict(d) => terms(&d.borrow()),
        Obj::List(l) => {
            let l = l.borrow();
            let pairs: Option<Vec<(Obj, Obj)>> = l
                .iter()
                .map(|o| match o {
                    Obj::Tuple(t) if t.len() == 2 => Some((t[0].clone(), t[1].clone())),
                    _ => None,
                })
                .collect();
            match pairs {
                Some(v) => terms(&v),
                None => poly_elem(r.from_dense(&dense_list(&r.domain, &l))),
            }
        }
        Obj::Expr(e) if e.is_a(Tag::Expr) => poly_elem(domains::ring_from_expr(r, e)),
        o => poly_elem(r.ground_new(convert(&r.domain, o))),
    }
}

/// `R.from_list(o)`.
pub(super) fn from_list(r: &Arc<PolyRing>, o: &Obj) -> PolyElem {
    match o {
        Obj::List(l) => r.from_dense(&dense_list(&r.domain, &l.borrow())),
        _ => not_ported("a dense polynomial that is no list"),
    }
}

/// A dense polynomial given as nested lists, with coefficients of `k`.
fn dense_list(k: &Dom, v: &[Obj]) -> Vec<El> {
    v.iter()
        .map(|o| match o {
            Obj::List(l) => El::List(dense_list(k, &l.borrow())),
            o => convert(k, o),
        })
        .collect()
}

/// A tuple of exponents.
pub(super) fn monom(o: &Obj) -> Monom {
    let one = |o: &Obj| {
        index(o)
            .and_then(|i| i.as_i64())
            .unwrap_or_else(|| not_ported("an exponent that is no small integer"))
    };
    match o {
        Obj::Tuple(t) => t.iter().map(one).collect(),
        Obj::List(l) => l.borrow().iter().map(one).collect(),
        o => std::iter::once(one(o)).collect(),
    }
}

/// `F(o)`: `FracField.field_new`.
pub(super) fn field_new(r: &Arc<PolyRing>, o: &Obj) -> Obj {
    let k = &r.domain;
    match o {
        Obj::Elem(e) => match &e.1 {
            El::Frac(f) => {
                if f.ring == *r {
                    return o.clone();
                }
                let own = match k {
                    Dom::Frac(d) | Dom::Poly(d) => *d == f.ring,
                    _ => false,
                };
                if !own {
                    raise(ErrorKind::NotImplementedError, "conversion");
                }
                frac_ground(r, o)
            }
            El::Poly(p) => {
                let (denom, numer) = p.clear_denoms();
                let numer = match k {
                    Dom::Poly(d) | Dom::Frac(d) if *d == numer.ring => {
                        r.ground_new(convert(k, &poly_elem(numer)))
                    }
                    _ => numer.set_ring(r),
                };
                let from = if p.ring.domain.is_field() && p.ring.domain.has_assoc_ring() {
                    p.ring.domain.get_ring()
                } else {
                    p.ring.domain.clone()
                };
                let denom = r.ground_new(k.convert_from(&denom, &from));
                frac_elem(FracElem::new_raw(r, numer, denom))
            }
            _ => frac_ground(r, o),
        },
        Obj::Tuple(t) if t.len() == 2 => {
            let part = |o: &Obj| match ring_new(r, o) {
                Obj::Elem(e) => e.1.as_poly().clone(),
                _ => unreachable!("an element of the ring"),
            };
            frac_elem(FracElem::new(&part(&t[0]), &part(&t[1])))
        }
        Obj::Str(_) => raise(ErrorKind::NotImplementedError, "parsing"),
        Obj::Expr(e) if e.is_a(Tag::Expr) => frac_elem(domains::field_from_expr(r, e)),
        o => frac_ground(r, o),
    }
}

/// `F.ground_new(o)`.
pub(super) fn frac_ground(r: &Arc<PolyRing>, o: &Obj) -> Obj {
    let k = &r.domain;
    let (k0, a) = match try_convert(k, o) {
        Some(a) => (k.clone(), a),
        None if !k.is_field() && k.has_assoc_field() => {
            let f = k.get_field();
            let a = convert(&f, o);
            (f, a)
        }
        None => coercion_failed(k, o),
    };
    match fields::ground_new(r, &a, &k0) {
        El::Frac(f) => frac_elem(*f),
        a => panic!("no fraction: {a:?}"),
    }
}

// ---------------------------------------------------------------------------
// operators

/// `type(a).__op__(b)`, or `type(b).__rop__(a)` with `reflected`; `None` is
/// `NotImplemented`.
fn method(op: Kind, own: &Obj, other: &Obj, reflected: bool) -> Option<Obj> {
    match own {
        Obj::Expr(e) => match Poly::of(e) {
            Some(p) => poly_method(op, p, other, reflected),
            None => {
                // Expr.__add__(self, sympify(other, strict=True))
                let o = sympified(other)?;
                match op {
                    Kind::FloorDiv if reflected => {
                        return Some(Obj::Expr(ops::reflected::floordiv(&o, e)));
                    }
                    Kind::Mod if reflected => return Some(Obj::Expr(ops::reflected::rem(&o, e))),
                    _ => {}
                }
                let (a, b) = if reflected { (&o, e) } else { (e, &o) };
                Some(eval::binop(
                    op,
                    &Obj::Expr(a.clone()),
                    &Obj::Expr(b.clone()),
                ))
            }
        },
        Obj::Elem(x) => {
            let (k, a) = &**x;
            match k {
                Dom::QQ => mpq_method(op, a, other, reflected),
                Dom::FF(_) => ff_method(op, k, a, other, reflected),
                Dom::ZZI | Dom::QQI => gaussian_method(op, k, a, other, reflected),
                Dom::RR(_) | Dom::CC(_) => mpf_method(op, k, a, other, reflected),
                Dom::Poly(_) => ring_method(op, a.as_poly(), other, reflected),
                Dom::Frac(_) => field_method(op, k, a, other, reflected),
                Dom::EX(_) => ex_method(op, k, a, other, reflected),
                Dom::Alg(_) => alg_method(op, k, a, other, reflected),
                Dom::Ext(_) => super::routes_agca::ext_method(op, k, a, other, reflected),
                Dom::ZZ | Dom::EXRAW(_) => unreachable!("no element object"),
            }
        }
        Obj::Dmp(p) => super::routes_agca::dmp_method(op, p, other, reflected),
        Obj::Domain(k) if op == Kind::Div && !reflected => {
            not_ported(format!("{} / an ideal", domains::name(k)))
        }
        _ => None,
    }
}

/// Whether `b` belongs to the ring (field) that is the domain of `a`'s ring
/// (field).
fn holds_ground(a: &Obj, b: &Obj) -> bool {
    let (Obj::Elem(a), Obj::Elem(b)) = (a, b) else {
        return false;
    };
    match (&a.0, &b.0) {
        (Dom::Poly(r), Dom::Poly(g)) => matches!(&r.domain, Dom::Poly(d) if d == g),
        (Dom::Frac(r), Dom::Frac(g)) => matches!(&r.domain, Dom::Frac(d) if d == g),
        _ => false,
    }
}

/// `a op b` with an object of `sympy.polys` among the two.
pub(crate) fn binop(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let Obj::Method(_) | Obj::Lambda(_) | Obj::Dict(_) = b {
        not_ported("operators on this object");
    }
    let same_type = eval::type_name(a) == eval::type_name(b);
    // Expr's methods let the other go first (call_highest_priority)
    let poly_first = matches!((a, b), (Obj::Expr(x), Obj::Expr(y)) if !is_poly(x) && is_poly(y));
    if poly_first && let Some(r) = method(op, b, a, true) {
        return r;
    }
    if let Some(r) = method(op, a, b, false) {
        return r;
    }
    // `return p2.__radd__(p1)`: p1's ring or field is the domain of p2's
    if same_type && holds_ground(b, a) {
        return method(op, b, a, true).unwrap_or_else(|| eval::unsupported(op, a, b));
    }
    // (the two classes of a ring's elements are one)
    if !same_type && let Some(r) = method(op, b, a, true) {
        return r;
    }
    eval::unsupported(op, a, b)
}

fn swap<'a, T>(a: &'a T, b: &'a T, reflected: bool) -> (&'a T, &'a T) {
    if reflected { (b, a) } else { (a, b) }
}

/// `n` in `a**n`.
fn exponent(o: &Obj) -> Option<i64> {
    let n = index(o)?;
    Some(
        n.as_i64()
            .unwrap_or_else(|| not_ported("an exponent past 64 bits")),
    )
}

fn basic_op(op: Kind, k: &Dom, a: &El, b: &El) -> El {
    match op {
        Kind::Add => k.add(a, b),
        Kind::Sub => k.sub(a, b),
        Kind::Mult => k.mul(a, b),
        Kind::Div => k.truediv(a, b),
        Kind::FloorDiv => k.floordiv(a, b),
        Kind::Mod => k.pymod(a, b),
        _ => unreachable!("an arithmetic operator"),
    }
}

fn arithmetic(op: Kind) -> bool {
    matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::FloorDiv | Kind::Mod
    )
}

/// `exp < 0` of a symbol; other exponents are `what`.
fn no_truth(exp: &Obj, what: &str) -> ! {
    match exp {
        Obj::Expr(e) if e.is_Symbol() => type_error("cannot determine truth value of Relational"),
        // (int ** PythonMPQ, and `[] < 0`)
        Obj::Elem(e) if e.0.is_qq() => type_error("unsupported operand type(s) for ** or pow()"),
        Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) | Obj::Dict(_) | Obj::None => {
            type_error("'<' not supported between instances")
        }
        _ => not_ported(what),
    }
}

fn mpq_method(op: Kind, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    let k = &Dom::QQ;
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        return match exponent(other) {
            Some(n) => Some(elem(k, k.pow(a, n))),
            None => no_truth(other, "a PythonMPQ with this exponent"),
        };
    }
    if !matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div) {
        return None;
    }
    let b = match own_domain(other)? {
        (Dom::ZZ, b) => k.convert_from(&b, &Dom::ZZ),
        (Dom::QQ, b) => b,
        _ => return None,
    };
    let (x, y) = swap(a, &b, reflected);
    Some(elem(k, basic_op(op, k, x, y)))
}

fn ff_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        return match exponent(other) {
            Some(n) => Some(elem(k, k.pow(a, n))),
            None => no_truth(other, "a ModularInteger with this exponent"),
        };
    }
    if !matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::Mod
    ) {
        return None;
    }
    if reflected && op == Kind::Div && !a.truthy() {
        k.div(&k.one(), a); // self.invert().__mul__(other)
    }
    let val = match other {
        // (GF(5) and GF(5, symmetric=False) are equal, with other classes)
        Obj::Elem(e)
            if e.0 == *k
                && matches!((&e.0, k), (Dom::FF(f), Dom::FF(g)) if f.symmetric == g.symmetric) =>
        {
            e.1.clone()
        }
        _ => El::Ff(try_convert(&Dom::ZZ, other)?.as_int().clone()),
    };
    let (x, y) = swap(a, &val, reflected);
    if op == Kind::Mod {
        let (El::Ff(x), El::Ff(y)) = (x, y) else {
            unreachable!("elements of GF(p)")
        };
        if y.is_zero() {
            raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
        }
        return Some(elem(k, k.from_int(&x.div_mod(y).expect("not zero").1)));
    }
    let of = |v: &El| match v {
        El::Ff(n) => k.from_int(n),
        _ => unreachable!("elements of GF(p)"),
    };
    Some(elem(k, basic_op(op, k, &of(x), &of(y))))
}

fn gaussian_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        let n = match (exponent(other), num(other)) {
            (Some(n), _) => n,
            // the loop halves with //, and any remainder is true
            (None, Some(Num::F(x))) if x.is_finite() && x.abs() < 1e6 => {
                let n = 2 * (x.abs() / 2.0).floor() as i64 + 1;
                if x < 0.0 { -n } else { n }
            }
            _ => no_truth(other, "a Gaussian number with this exponent"),
        };
        if n < 0 && matches!(k, Dom::ZZI) {
            let q = Dom::QQI;
            return Some(elem(&q, q.pow(&q.convert_from(a, k), n)));
        }
        return Some(elem(k, k.pow(a, n)));
    }
    if !arithmetic(op) {
        return None;
    }
    if op == Kind::Div && matches!(k, Dom::ZZI) && !reflected {
        // GaussianInteger.__truediv__: QQ_I.convert(self)/other
        return Some(binop(
            op,
            &elem(&Dom::QQI, Dom::QQI.convert_from(a, k)),
            other,
        ));
    }
    let own = if op == Kind::Div { Dom::QQI } else { k.clone() };
    let a = &own.convert_from(a, k);
    let first = match k {
        Dom::ZZI => op != Kind::Div,
        _ => op == Kind::Div,
    };
    if first
        && !reflected
        && matches!(op, Kind::Div | Kind::FloorDiv | Kind::Mod)
        && !other.truthy()
    {
        raise(ErrorKind::ZeroDivisionError, "division by zero");
    }
    let b = match other {
        Obj::Elem(e) if e.0 == own => e.1.clone(),
        o => try_convert(&own, o)?,
    };
    let (x, y) = swap(a, &b, reflected);
    Some(elem(&own, basic_op(op, &own, x, y)))
}

fn mpf_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    if op == Kind::Pow {
        return match (reflected, exponent(other)) {
            (false, Some(n)) => Some(elem(k, k.pow(a, n))),
            _ => not_ported("powers of mpmath numbers"),
        };
    }
    let (k0, b) = match other {
        Obj::Elem(_) | Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..) => {
            own_domain(other)?
        }
        Obj::Expr(e) if e.is_Integer() => (Dom::ZZ, El::Int(e.p().clone())),
        Obj::Expr(e) if e.is_Rational() => {
            let q = Rational::new(e.p(), e.q()).expect("q != 0");
            (k.clone(), k.convert_from(&El::Rat(q), &Dom::QQ))
        }
        Obj::Expr(e) if e.is_cls(C::ImaginaryUnit) || e.as_float().is_some() => {
            not_ported("a number of SymPy and an mpmath number")
        }
        _ => return None,
    };
    if !matches!(k0, Dom::ZZ | Dom::RR(_) | Dom::CC(_)) {
        return None;
    }
    if op == Kind::FloorDiv || op == Kind::Mod && k.is_cc() {
        return None;
    }
    if op == Kind::Mod && k0.is_cc() {
        raise(ErrorKind::NotImplementedError, "complex modulo");
    }
    let same = |p: i64| match k0 {
        Dom::RR(q) | Dom::CC(q) => p == q,
        _ => true,
    };
    if !same(precision(k)) {
        not_ported("mpmath numbers of two precisions");
    }
    let target = if k0.is_cc() {
        Dom::CC(precision(k))
    } else {
        k.clone()
    };
    if let El::Int(n) = &b
        && n.bit_length() > precision(k) as u64
    {
        not_ported("an mpmath number and a large integer");
    }
    let (a, b) = (target.convert_from(a, k), target.convert_from(&b, &k0));
    let (x, y) = swap(&a, &b, reflected);
    Some(elem(&target, basic_op(op, &target, x, y)))
}

/// `ring.is_element(p2)`, an element of the ground domain, or neither.
enum Operand {
    Poly(PolyElem),
    Ground(El),
}

fn ring_operand(p1: &PolyElem, other: &Obj) -> Option<Operand> {
    let ring = &p1.ring;
    if let Obj::Elem(e) = other
        && let El::Poly(p2) = &e.1
    {
        if p2.ring == *ring {
            return Some(Operand::Poly((**p2).clone()));
        }
        if !matches!(&ring.domain, Dom::Poly(r) if *r == p2.ring) {
            // (its own method takes p1 where p1's ring is its domain)
            return None;
        }
    }
    try_convert(&ring.domain, other).map(Operand::Ground)
}

fn ring_method(op: Kind, p1: &PolyElem, other: &Obj, reflected: bool) -> Option<Obj> {
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        let n = match other {
            Obj::Int(_) | Obj::Bool(_) => exponent(other)?,
            o => type_error(format!("exponent must be an integer, got {o:?}")),
        };
        if n < 0 {
            raise(
                ErrorKind::ValueError,
                format!("exponent must be a non-negative integer, got {n}"),
            );
        }
        return Some(poly_elem(p1.pow(n)));
    }
    if !arithmetic(op) {
        return None;
    }
    if !reflected && matches!(op, Kind::Div | Kind::FloorDiv | Kind::Mod) && !other.truthy() {
        raise(ErrorKind::ZeroDivisionError, "polynomial division");
    }
    if op == Kind::Mult && (!other.truthy() || p1.is_zero() && !reflected) {
        return Some(poly_elem(p1.ring.zero()));
    }
    if !other.truthy() && (op == Kind::Add || op == Kind::Sub && !reflected) {
        return Some(poly_elem(p1.clone()));
    }
    let r = match ring_operand(p1, other)? {
        Operand::Poly(p2) => {
            let (x, y) = swap(p1, &p2, reflected);
            match op {
                Kind::Add => x.add(y),
                Kind::Sub => x.sub(y),
                Kind::Mult => x.mul(y),
                Kind::Div => x.exquo(y),
                Kind::FloorDiv => x.quo(y),
                _ => x.rem(std::slice::from_ref(y)),
            }
        }
        Operand::Ground(c) => {
            let k = &p1.ring.domain;
            match (op, reflected) {
                (Kind::Add, _) => p1.add_ground(&c),
                (Kind::Sub, false) => p1.add_ground(&k.neg(&c)),
                (Kind::Sub, true) => p1.neg().add_ground(&c),
                (Kind::Mult, _) => p1.mul_ground(&c),
                (Kind::Div | Kind::FloorDiv, false) => p1.quo_ground(&c),
                (Kind::Mod, false) => {
                    // p1.rem_ground(p2), which is trunc_ground
                    let mut p = p1.ring.zero();
                    for (m, v) in p1.d.iter() {
                        let mut v = k.pymod(v, &c);
                        if let (El::Int(a), El::Int(n)) = (&v, &c)
                            && *a > n.floor_div(&Int::from(2)).expect("not zero")
                        {
                            v = El::Int(a - n);
                        }
                        if v.truthy() {
                            p.d.insert(m.clone(), v);
                        }
                    }
                    p
                }
                (_, true) => {
                    let g = p1.ring.ground_new(c);
                    match op {
                        Kind::Div => g.exquo(p1),
                        Kind::FloorDiv => g.quo(p1),
                        _ => g.rem(std::slice::from_ref(p1)),
                    }
                }
                _ => unreachable!("an arithmetic operator"),
            }
        }
    };
    Some(poly_elem(r))
}

fn field_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    let El::Frac(f) = a else {
        unreachable!("a fraction")
    };
    let r = &f.ring;
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        return match exponent(other) {
            Some(n) => Some(frac_elem(f.pow(n))),
            None => match num(other) {
                Some(_) => type_error("exponent must be an integer"),
                None => no_truth(other, "a FracElement with this exponent"),
            },
        };
    }
    if !matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div) {
        return None;
    }
    if reflected && op == Kind::Div && f.is_zero() {
        raise(ErrorKind::ZeroDivisionError, "");
    }
    if !reflected && op == Kind::Mult && f.is_zero() {
        return Some(elem(k, k.zero()));
    }
    if !reflected && !other.truthy() {
        return Some(match op {
            Kind::Mult => elem(k, k.zero()),
            Kind::Div => raise(ErrorKind::ZeroDivisionError, ""),
            _ => elem(k, a.clone()),
        });
    }
    if !reflected && f.is_zero() && matches!(op, Kind::Add | Kind::Sub) {
        // `return g` as it is
        return Some(if op == Kind::Add {
            other.clone()
        } else {
            unary(Kind::USub, other)
        });
    }
    let g: FracElem = match other {
        Obj::Elem(e) => match &e.1 {
            El::Frac(g) if g.ring == *r => (**g).clone(),
            El::Poly(p) if p.ring == *r => fields::from_poly(r, p),
            El::Frac(g) if !matches!(&r.domain, Dom::Frac(d) if *d == g.ring) => return None,
            // g.__radd__(f)
            El::Poly(p) if !reflected && !matches!(&r.domain, Dom::Poly(d) if *d == p.ring) => {
                return None;
            }
            _ => extract_ground(r, other)?,
        },
        _ => extract_ground(r, other)?,
    };
    let (x, y) = swap(&**f, &g, reflected);
    Some(frac_elem(match op {
        Kind::Add => x.add(y),
        Kind::Sub => x.sub(y),
        Kind::Mult => x.mul(y),
        _ => x.div(y),
    }))
}

/// `f._extract_ground(element)`, as a fraction.
fn extract_ground(r: &Arc<PolyRing>, other: &Obj) -> Option<FracElem> {
    match catch_any(&[ErrorKind::CoercionFailed], || frac_ground(r, other)).ok()? {
        Obj::Elem(e) => match &e.1 {
            El::Frac(f) => Some((**f).clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `f._to_ex(g)`.
fn to_ex(o: &Obj) -> Option<El> {
    match o {
        Obj::Elem(e) if e.0.is_ex() => Some(e.1.clone()),
        o => catch_any(&[ErrorKind::SympifyError], || match eval::sympify(o) {
            Obj::Expr(e) => ex_el(&e),
            _ => not_ported("an element of EX that is no expression"),
        })
        .ok(),
    }
}

fn ex_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    if !matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::Pow
    ) {
        return None;
    }
    if reflected && op == Kind::Pow {
        return None;
    }
    let b = if reflected {
        // f.__class__(g): what sympify raises is not caught
        match other {
            Obj::Elem(e) if e.0.is_ex() => e.1.clone(),
            o => match eval::sympify(o) {
                Obj::Expr(e) => ex_el(&e),
                _ => not_ported("an element of EX that is no expression"),
            },
        }
    } else {
        to_ex(other)?
    };
    if op == Kind::Pow {
        return match exponent(&Obj::Expr(ex(&b))) {
            Some(n) => Some(elem(k, k.pow(a, n))),
            None => {
                let p = ops::pow(&ex(a), &ex(&b));
                Some(elem(k, ex_el(&domains::ex_simplify(&p))))
            }
        };
    }
    let (x, y) = swap(a, &b, reflected);
    if reflected {
        // no shortcut for zero there: the sum is simplified
        let e = match op {
            Kind::Add => ops::add(&ex(x), &ex(y)),
            Kind::Sub => ops::sub(&ex(x), &ex(y)),
            Kind::Mult => ops::mul(&ex(x), &ex(y)),
            _ => ops::div(&ex(x), &ex(y)),
        };
        return Some(elem(k, ex_el(&domains::ex_simplify(&e))));
    }
    Some(elem(k, basic_op(op, k, x, y)))
}

fn alg_method(op: Kind, k: &Dom, a: &El, other: &Obj, reflected: bool) -> Option<Obj> {
    if op == Kind::Pow {
        return match (reflected, exponent(other)) {
            (false, Some(n)) => Some(elem(k, k.pow(a, n))),
            _ => None,
        };
    }
    let b = match other {
        Obj::Elem(e) if e.0 == *k => e.1.clone(),
        Obj::Elem(e) if e.0.is_alg() => not_ported("elements of two algebraic fields"),
        // g = f.dom.convert(g)
        o => k.convert_from(&try_convert(&Dom::QQ, o)?, &Dom::QQ),
    };
    if !arithmetic(op) {
        return None;
    }
    let (x, y) = swap(a, &b, reflected);
    Some(elem(k, basic_op(op, k, x, y)))
}

/// `Poly.__op__`.
fn poly_method(op: Kind, f: &Poly, other: &Obj, reflected: bool) -> Option<Obj> {
    let g = match other {
        Obj::Expr(e) => e.clone(),
        o if num(o).is_some() => eval::sympify_strict(o),
        o => match sympified(o) {
            Some(e) => e,
            // @_sympifyit there, and _sympify in @_polifyit
            None if matches!(op, Kind::Div | Kind::Pow) => return None,
            None => raise(
                ErrorKind::SympifyError,
                format!("SympifyError: {}", eval::type_name(o)),
            ),
        },
    };
    if g.is_a(Tag::Expr) || is_poly(&g) {
    } else {
        return None;
    }
    let r = match op {
        Kind::Pow => {
            if reflected {
                return None;
            }
            if !g.is_Integer() {
                return None;
            }
            poly::power(f, &g.p())?.into_expr()
        }
        Kind::Div => {
            let g = Poly::of(&g).map_or(g.clone(), Poly::as_expr);
            let f = f.as_expr();
            let (x, y) = swap(&f, &g, reflected);
            ops::div(x, y)
        }
        Kind::Add => poly::binary('+', f, &g, reflected),
        Kind::Sub => poly::binary('-', f, &g, reflected),
        Kind::Mult => poly::binary('*', f, &g, reflected),
        Kind::FloorDiv => poly::binary('/', f, &g, reflected),
        Kind::Mod => poly::binary('%', f, &g, reflected),
        _ => return None,
    };
    Some(Obj::Expr(r))
}

/// `divmod(a, b)` with an object of `sympy.polys` among the two.
pub(super) fn divmod(a: &Obj, b: &Obj) -> Obj {
    let has = |o: &Obj| match o {
        Obj::Expr(e) => is_poly(e),
        Obj::Elem(e) => match &e.0 {
            Dom::Poly(_) | Dom::ZZI | Dom::QQI => true,
            Dom::Alg(_) => not_ported("divmod of ANP"),
            _ => false,
        },
        _ => false,
    };
    if let Obj::Dmp(p) = a {
        let Obj::Dmp(q) = b else {
            raise(ErrorKind::UnificationFailed, "Cannot unify the operands");
        };
        let (q, r) = p.div(q);
        return Obj::tuple(vec![Obj::Dmp(Rc::new(q)), Obj::Dmp(Rc::new(r))]);
    }
    if let Obj::Dmp(_) = b {
        type_error("unsupported operand type(s) for divmod()");
    }
    let refuses = |o: &Obj| matches!(o, Obj::Elem(e) if !has(o) && !e.0.is_frac());
    let plain = |o: &Obj| matches!(o, Obj::Expr(e) if !is_poly(e));
    let ring = |o: &Obj| matches!(o, Obj::Elem(e) if e.0.is_poly());
    if has(a) || has(b) {
        if ring(a) && matches!(b, Obj::Expr(e) if is_poly(e)) {
            // PolyElement.__divmod__ comes first
            if let (Some(q), Some(r)) = (
                method(Kind::FloorDiv, a, b, false),
                method(Kind::Mod, a, b, false),
            ) {
                return Obj::tuple(vec![q, r]);
            }
        }
        if plain(a) && !matches!(b, Obj::Expr(_)) || ring(a) && plain(b) {
            type_error("unsupported operand type(s) for divmod()");
        }
        for (own, other, reflected) in [(a, b, false), (b, a, true)] {
            if let Obj::Expr(e) = own
                && let Some(p) = Poly::of(e)
            {
                let (q, r) = poly::divmod(p, &eval::sympify_strict(other), reflected);
                return Obj::tuple(vec![Obj::Expr(q), Obj::Expr(r)]);
            }
        }
        return Obj::tuple(vec![binop(Kind::FloorDiv, a, b), binop(Kind::Mod, a, b)]);
    }
    if refuses(a) || refuses(b) {
        if plain(a) || plain(b) {
            not_ported("divmod of a domain element and an expression");
        }
        type_error("unsupported operand type(s) for divmod()")
    }
    not_ported("divmod of these objects")
}

/// `-a`, `+a`.
pub(super) fn unary(op: Kind, a: &Obj) -> Obj {
    let bad = || -> ! {
        type_error(format!(
            "bad operand type for unary: '{}'",
            eval::type_name(a)
        ))
    };
    match (op, a) {
        (Kind::USub, Obj::Expr(e)) if let Some(p) = Poly::of(e) => Obj::Expr(p.neg().into_expr()),
        (Kind::USub, Obj::Expr(e)) => Obj::Expr(ops::neg(e)),
        (Kind::USub, Obj::Int(n)) => Obj::Int(-n.clone()),
        (Kind::USub, Obj::Float(x)) => Obj::Float(-x),
        (Kind::USub, Obj::Elem(e)) => elem(&e.0, e.0.neg(&e.1)),
        (Kind::USub, Obj::Dmp(p)) => Obj::Dmp(Rc::new(p.neg())),
        (Kind::UAdd, Obj::Elem(e)) if !e.0.is_ex() => a.clone(),
        _ => bad(),
    }
}

/// `abs(a)`.
pub(super) fn abs(a: &Obj) -> Obj {
    match a {
        Obj::Expr(e) if let Some(p) = Poly::of(e) => Obj::Expr(p.abs().into_expr()),
        Obj::Elem(e) if matches!(e.0, Dom::QQ | Dom::EX(_) | Dom::RR(_)) => {
            elem(&e.0, e.0.abs(&e.1))
        }
        Obj::Elem(e) if let (Dom::CC(p), El::Cplx(z)) = (&e.0, &e.1) => elem(
            &Dom::RR(*p),
            El::real(rsympy_mpf::mpc_abs(z, *p, rsympy_mpf::Rnd::Nearest)),
        ),
        Obj::Dmp(p) => Obj::Dmp(Rc::new(p.abs())),
        _ => type_error(format!(
            "bad operand type for abs(): '{}'",
            eval::type_name(a)
        )),
    }
}

/// `a == b`.
pub(crate) fn py_eq(a: &Obj, b: &Obj) -> bool {
    // (an ANP cannot be sympified: ANP.__eq__ decides, unless the other is
    // a ring's or field's element, whose __eq__ takes the ANP as a ground)
    let ring_elem =
        |o: &Obj| matches!(o, Obj::Elem(e) if matches!(e.0, Dom::Poly(_) | Dom::Frac(_)));
    for (x, y) in [(a, b), (b, a)] {
        if let Obj::Elem(e) = x
            && matches!(e.0, Dom::Alg(_))
            && !ring_elem(y)
        {
            return eq_method(x, y) == Some(true);
        }
    }
    if let (Obj::Expr(e), Obj::Elem(x)) = (a, b)
        && e.is_cls(C::ImaginaryUnit)
        && x.0.is_cc()
    {
        return eq_method(b, a) == Some(true);
    }
    // a PolyElement on the left asks for its own way; the rest is symmetric
    if let Some(r) = eq_method(a, b) {
        return r;
    }
    eq_method(b, a).unwrap_or(false)
}

fn eq_method(own: &Obj, other: &Obj) -> Option<bool> {
    match own {
        Obj::Expr(e) => {
            let g = match other {
                Obj::Expr(g) => g.clone(),
                o if num(o).is_some() => eval::sympify_strict(o),
                Obj::Elem(_) => sympified(other)?,
                Obj::None | Obj::Str(_) | Obj::List(_) => return None,
                _ => return None,
            };
            match (Poly::of(e), Poly::of(&g)) {
                (Some(p), Some(q)) if p.pure != q.pure && !p.pure => Some(q.py_eq(e)),
                (Some(p), _) => Some(p.py_eq(&g)),
                // Expr.__eq__: a Poly is no Expr
                (None, Some(_)) => Some(false),
                (None, None) => Some(numbers::py_eq(e, &g)),
            }
        }
        Obj::Domain(k) => match other {
            Obj::Domain(k2) => Some(k == k2),
            _ => Some(false),
        },
        Obj::Ring(r) => Some(matches!(other, Obj::Ring(s) if r == s)),
        Obj::Field(r) => Some(matches!(other, Obj::Field(s) if r == s)),
        Obj::Order(r) => Some(matches!(other, Obj::Order(s) if r == s)),
        Obj::Options(x) => match other {
            Obj::Options(y) => Some(x == y),
            Obj::Dict(_) => Some(eval::py_eq(&super::instance::options_dict(x), other)),
            _ => Some(false),
        },
        Obj::Dmp(p) => match other {
            Obj::Dmp(q) => Some(p.py_eq(q)),
            _ => Some(false),
        },
        Obj::Elem(x) => {
            let (k, a) = &**x;
            match k {
                Dom::QQ => match own_domain(other)? {
                    (Dom::ZZ, b) => Some(k.convert_from(&b, &Dom::ZZ) == *a),
                    (Dom::QQ, b) => Some(b == *a),
                    _ => None,
                },
                Dom::FF(_) => match other {
                    Obj::Elem(e) if e.0 == *k => Some(e.1 == *a),
                    o => Some(k.from_int(try_convert(&Dom::ZZ, o)?.as_int()) == *a),
                },
                Dom::ZZI | Dom::QQI => match other {
                    Obj::Elem(e) if e.0 == *k => Some(e.1 == *a),
                    _ => None,
                },
                Dom::RR(_) | Dom::CC(_) => {
                    if let Obj::Expr(e) = other
                        && e.is_cls(C::ImaginaryUnit)
                    {
                        if k.is_cc() {
                            // I has _mpc_, and mpc.__eq__ asks for its real
                            raise(
                                ErrorKind::AttributeError,
                                "'ImaginaryUnit' object has no attribute 'real'",
                            );
                        }
                        return Some(false);
                    }
                    if let Obj::Expr(e) = other
                        && e.as_float().is_some()
                    {
                        not_ported("a number of SymPy == an mpmath number");
                    }
                    let (k0, b) = own_domain(other)?;
                    if !matches!(k0, Dom::ZZ | Dom::RR(_) | Dom::CC(_)) {
                        return None;
                    }
                    let p = precision(k).max(precision(&k0)).max(match &b {
                        El::Int(n) => n.bit_length() as i64,
                        _ => 0,
                    });
                    let c = Dom::CC(p);
                    Some(c.convert_from(a, k) == c.convert_from(&b, &k0))
                }
                Dom::Poly(_) => {
                    let p1 = a.as_poly();
                    if !other.truthy() {
                        return Some(p1.is_zero());
                    }
                    if let Obj::Elem(e) = other
                        && let El::Poly(p2) = &e.1
                        && p2.ring == p1.ring
                    {
                        return Some(p1.eq(p2));
                    }
                    if p1.d.len() > 1 {
                        return Some(false);
                    }
                    let zero = p1.ring.zero_monom();
                    Some(match p1.d.get(&zero) {
                        Some(c) => eval::py_eq(&elem(&p1.ring.domain, c.clone()), other),
                        None => false,
                    })
                }
                Dom::Frac(_) => {
                    let El::Frac(f) = a else {
                        unreachable!("a fraction")
                    };
                    if let Obj::Elem(e) = other
                        && e.0 == *k
                    {
                        return Some(*a == e.1);
                    }
                    Some(py_eq(&poly_elem(f.numer.clone()), other) && f.denom.is_one())
                }
                Dom::EX(_) => match other {
                    Obj::None => Some(false),
                    o => match to_ex(o) {
                        Some(b) => Some(ex(a) == ex(&b)),
                        None => raise(ErrorKind::SympifyError, "an element of EX == this"),
                    },
                },
                Dom::Ext(_) => match other {
                    Obj::Elem(e) if e.0 == *k => Some(e.1 == *a),
                    Obj::Elem(e) if e.0.is_ext() => Some(false),
                    _ => None,
                },
                // ANP.__eq__: only an ANP with the same minimal polynomial
                // (no number, nor an element of another field, is equal)
                Dom::Alg(f) => match other {
                    Obj::Elem(e) => match &e.0 {
                        Dom::Alg(g) => Some(f.modulus == g.modulus && e.1 == *a),
                        _ => Some(false),
                    },
                    _ => Some(false),
                },
                Dom::ZZ | Dom::EXRAW(_) => unreachable!("no element object"),
            }
        }
        _ => None,
    }
}

/// `a.__cmp__(b)` for the orderings; `None` where neither has one.
pub(super) fn order(a: &Obj, b: &Obj) -> Option<Ordering> {
    if let Some(c) = super::routes_agca::order(a, b) {
        return Some(c);
    }
    let ((Obj::Elem(x), _) | (_, Obj::Elem(x))) = (a, b) else {
        return None;
    };
    let k = &x.0;
    match k {
        Dom::QQ => {
            let side = |o: &Obj| match own_domain(o)? {
                (k0 @ (Dom::ZZ | Dom::QQ), v) => Some(k.convert_from(&v, &k0)),
                _ => None,
            };
            Some(k.cmp(&side(a)?, &side(b)?))
        }
        // _compare_deprecated
        Dom::FF(_) => {
            let side = |o: &Obj| match o {
                Obj::Elem(e) if e.0 == *k => Some(e.1.clone()),
                o => Some(k.from_int(try_convert(&Dom::ZZ, o)?.as_int())),
            };
            let (x, y) = (side(a)?, side(b)?);
            crate::ctx::warn_deprecated();
            match (&x, &y) {
                // the residues in 0..p, whether or not GF(p) is symmetric
                (El::Ff(x), El::Ff(y)) => Some(x.cmp(y)),
                _ => None,
            }
        }
        Dom::RR(p) => {
            let side = |o: &Obj| match own_domain(o)? {
                (k0 @ (Dom::ZZ | Dom::RR(_)), v) => {
                    let _ = p;
                    Some(k.convert_from(&v, &k0))
                }
                _ => None,
            };
            Some(k.cmp(&side(a)?, &side(b)?))
        }
        _ => match (a, b) {
            (Obj::Elem(x), Obj::Elem(y))
                if x.0 == y.0 && !matches!(k, Dom::CC(_) | Dom::Alg(_)) =>
            {
                Some(k.cmp(&x.1, &y.1))
            }
            _ => None,
        },
    }
}

/// `list(o)`.
pub(super) fn iterate(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Elem(e) => match &e.1 {
            El::Poly(p) => p.d.iter().map(|(m, _)| monom_obj(m)).collect(),
            _ => type_error(format!("'{}' object is not iterable", eval::type_name(o))),
        },
        o => type_error(format!("'{}' object is not iterable", eval::type_name(o))),
    }
}

pub(super) fn monom_obj(m: &[i64]) -> Obj {
    Obj::tuple(m.iter().map(|e| Obj::Int(Int::from(*e))).collect())
}

/// `item in container`.
pub(super) fn contains(container: &Obj, item: &Obj) -> bool {
    match container {
        Obj::Domain(k) => try_convert(k, item).is_some(),
        Obj::Elem(e) => match &e.1 {
            El::Poly(p) => p.d.contains_key(&monom(item)),
            _ => type_error("this element is not iterable"),
        },
        // Options is a dict of what was given and what follows from it
        Obj::Options(o) => {
            let Obj::Str(name) = item else { return false };
            match &**name {
                "expand" => o.expand.is_some(),
                "wrt" => o.wrt.is_some(),
                "sort" => o.sort.is_some(),
                "order" => o.order.is_some(),
                "field" => o.field.is_some(),
                "greedy" => o.greedy.is_some(),
                "composite" => o.composite.is_some(),
                "domain" => o.domain.is_some(),
                "auto" => o.auto.is_some(),
                "polys" => o.polys.is_some(),
                _ => not_ported("this key of Options"),
            }
        }
        o => type_error(format!(
            "argument of type '{}' is not iterable",
            eval::type_name(o)
        )),
    }
}

/// `f(*values)` of an element.
pub(super) fn call_elem(o: &Obj, args: &[Obj]) -> Obj {
    let Obj::Elem(e) = o else {
        type_error(format!("'{}' object is not callable", eval::type_name(o)))
    };
    let (n, frac) = match &e.1 {
        El::Poly(p) => (p.ring.ngens(), false),
        El::Frac(f) => (f.ring.ngens(), true),
        _ => type_error(format!("'{}' object is not callable", eval::type_name(o))),
    };
    if args.is_empty() || args.len() > n {
        raise(
            ErrorKind::ValueError,
            format!(
                "expected at least 1 and at most {n} values, got {}",
                args.len()
            ),
        );
    }
    let at: Vec<(usize, Obj)> = args.iter().cloned().enumerate().collect();
    if frac {
        not_ported("calling a FracElement");
    }
    evaluate(e.1.as_poly(), &at)
}

/// `f.evaluate([(x, a), ...])`, with the generators by their index.
pub(super) fn evaluate(p: &PolyElem, at: &[(usize, Obj)]) -> Obj {
    use rsympy_poly::rings::Value;
    let mut p = p.clone();
    let mut left: Vec<usize> = (0..p.ring.ngens()).collect();
    for (n, (i, a)) in at.iter().enumerate() {
        let i = left
            .iter()
            .position(|j| j == i)
            .unwrap_or_else(|| not_ported("evaluating a generator twice"));
        left.remove(i);
        let a = convert(&p.ring.domain, a);
        match p.evaluate(i, &a) {
            Value::Poly(q) => p = q,
            Value::Ground(c) => {
                if n + 1 < at.len() {
                    not_ported("evaluating past the last generator");
                }
                return elem(&p.ring.domain, c);
            }
        }
    }
    poly_elem(p)
}

/// The index of a generator: `ring.index(gen)`.
pub(super) fn ring_index(r: &Arc<PolyRing>, g: Option<&Obj>) -> usize {
    let n = r.ngens() as i64;
    let bad = |m: String| -> ! { raise(ErrorKind::ValueError, m) };
    let i = match g {
        None | Some(Obj::None) => {
            if n == 0 {
                not_ported("the generator of a ring without generators");
            }
            0
        }
        Some(Obj::Int(i)) => match i.as_i64() {
            Some(i) if 0 <= i && i < n => i,
            Some(i) if -n <= i && i < 0 => -i - 1,
            _ => bad(format!("invalid generator index: {i}")),
        },
        Some(Obj::Elem(e)) if matches!(&e.1, El::Poly(p) if p.ring == *r) => {
            let p = e.1.as_poly();
            match r.gens().iter().position(|g| g == p) {
                Some(i) => i as i64,
                None => bad("invalid generator".into()),
            }
        }
        Some(Obj::Str(t)) => {
            // self.symbols.index(gen): a Symbol equals its name's symbol
            let _ = t;
            bad("invalid generator".into())
        }
        Some(_) => bad("expected a polynomial generator, an integer, a string or None".into()),
    };
    i as usize
}

/// `sign` tests of the ground domain.
pub(super) fn sign(k: &Dom, which: Sign, a: &El) -> Obj {
    Obj::Bool(k.sign(which, a))
}

/// A generator as the ring holds it.
pub(super) fn symbol(e: &Expr) -> rsympy_poly::Obj {
    wrap(e)
}
