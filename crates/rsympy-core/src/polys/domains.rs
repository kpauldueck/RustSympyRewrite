//! What the domains of `rsympy-poly` need from expressions: the domain EX,
//! `to_sympy`, `from_sympy`, and names.
//!
//! `rsympy-poly` knows expressions only as opaque objects ([`Obj`]); here
//! they are [`Sym`], and [`OPS`] is the arithmetic of EX and EXRAW.

use std::any::Any;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::domain::{AlgField, ExBin, ExOps, Sign};
use rsympy_poly::{Dom, El, ExtField, FracElem, Obj, Order, Outer, PolyElem, PolyRing, fields};

use crate::compare;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::memo;
use crate::numbers::{self, s};
use crate::ops;
use crate::py::PyDict;

use super::agca::extensions;
use super::algebraicnumber::{self, Coeffs, Source};
use super::dmp::DMP;
use super::numberfields;
use super::poly::Poly;
use super::polyutils::{expr_from_dict, not_a_coeff};

/// An expression as a generator or as an element of EX.
#[derive(Clone, Debug)]
pub struct Sym(pub Expr);

impl fmt::Display for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl Outer for Sym {
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn same(&self, other: &dyn Outer) -> bool {
        other
            .as_any()
            .downcast_ref::<Sym>()
            .is_some_and(|o| o.0 == self.0)
    }
    fn hash_value(&self) -> u64 {
        let mut h = DefaultHasher::new();
        self.0.hash(&mut h);
        h.finish()
    }
    fn is_nonzero(&self) -> bool {
        self.0.is_zero() != Some(true)
    }
    fn ops(&self) -> Option<&'static dyn ExOps> {
        Some(&CoreOps)
    }
}

/// The expression as an object of `rsympy-poly`.
pub fn wrap(e: &Expr) -> Obj {
    Obj::new(Sym(e.clone()))
}

pub fn wrap_all(v: &[Expr]) -> Vec<Obj> {
    v.iter().map(wrap).collect()
}

/// The inverse of [`wrap`].
pub fn unwrap(o: &Obj) -> Expr {
    match o.0.as_any().downcast_ref::<Sym>() {
        Some(s) => s.0.clone(),
        None => not_ported(format!("the generator {o}")),
    }
}

pub fn unwrap_all(v: &[Obj]) -> Vec<Expr> {
    v.iter().map(unwrap).collect()
}

/// The element's expression, for EX and EXRAW.
pub fn ex(a: &El) -> Expr {
    match a {
        El::Ex(o) => unwrap(o),
        a => panic!("no element of EX: {a:?}"),
    }
}

/// `EX(e)`.
pub fn ex_el(e: &Expr) -> El {
    El::Ex(wrap(e))
}

/// `bool(e)` of an element of `k`: one of EX is false when it is known to be
/// zero, one of EXRAW is a plain expression.
pub fn truthy(k: &Dom, e: &El) -> bool {
    match e {
        El::Ex(_) if k.is_exraw() => ex(e).truthy(),
        e => e.truthy(),
    }
}

/// The arithmetic of EX and EXRAW.
pub struct CoreOps;

/// The one [`CoreOps`].
pub static OPS: CoreOps = CoreOps;

/// `sympy.polys.domains.EX`.
pub fn ex_domain() -> Dom {
    Dom::EX(&OPS)
}

/// `sympy.polys.domains.EXRAW`.
pub fn exraw_domain() -> Dom {
    Dom::EXRAW(&OPS)
}

/// `Expression.simplify(ex)`: `ex.cancel().expand(**eflags)`.
pub fn ex_simplify(e: &Expr) -> Expr {
    let simplify = |e: &Expr| {
        super::polytools::cancel(e).expand(
            false,
            &Hints::flags(&[
                ("mul", true),
                ("power_exp", false),
                ("power_base", false),
                ("basic", false),
                ("multinomial", false),
                ("log", false),
            ]),
        )
    };
    if e.is_Number() && e.as_float().is_none() {
        return e.clone();
    }
    memo::of_one(memo::Call::ExSimplify, e, simplify)
}

impl ExOps for CoreOps {
    fn algebraic_field(&self, ext: &[Obj]) -> Dom {
        algebraic_field(&unwrap_all(ext))
    }

    fn integer(&self, n: &Int) -> Obj {
        wrap(&Expr::integer(n.clone()))
    }

    fn binary(&self, raw: bool, op: ExBin, a: &Obj, b: &Obj) -> Obj {
        let (a, b) = (unwrap(a), unwrap(b));
        if raw {
            return wrap(&match op {
                ExBin::Add => ops::add(&a, &b),
                ExBin::Sub => ops::sub(&a, &b),
                ExBin::Mul => ops::mul(&a, &b),
                ExBin::Div => ops::div(&a, &b),
                ExBin::Gcd | ExBin::Lcm => not_ported("gcd and lcm in EXRAW"),
            });
        }
        let zero = s::zero();
        wrap(&match op {
            ExBin::Add if b == zero => a,
            ExBin::Add if a == zero => b,
            ExBin::Add => ex_simplify(&ops::add(&a, &b)),
            ExBin::Sub if b == zero => a,
            ExBin::Sub if a == zero => ops::neg(&b),
            ExBin::Sub => ex_simplify(&ops::sub(&a, &b)),
            ExBin::Mul if a == zero || b == zero => zero,
            ExBin::Mul if a.is_Number() && b.is_Number() => ops::mul(&a, &b),
            ExBin::Mul => ex_simplify(&ops::mul(&a, &b)),
            ExBin::Div => ex_simplify(&ops::div(&a, &b)),
            ExBin::Gcd => super::polytools::gcd_expr(&a, &b),
            ExBin::Lcm => super::polytools::lcm_expr(&a, &b),
        })
    }

    fn sum(&self, items: &[Obj]) -> Obj {
        wrap(&crate::add::add(unwrap_all(items)))
    }

    fn neg(&self, _raw: bool, a: &Obj) -> Obj {
        wrap(&ops::neg(&unwrap(a)))
    }

    fn abs(&self, _raw: bool, a: &Obj) -> Obj {
        wrap(&ops::abs(&unwrap(a)))
    }

    fn pow(&self, raw: bool, a: &Obj, n: i64) -> Obj {
        let p = unwrap(a).powi(n);
        wrap(&if raw { p } else { ex_simplify(&p) })
    }

    fn sign(&self, raw: bool, which: Sign, a: &Obj) -> bool {
        let a = unwrap(a);
        if raw {
            // Domain.is_positive(a): a > 0, a Boolean as a condition
            let zero = s::zero();
            return match which {
                Sign::Positive => ops::gt(&a, &zero),
                Sign::Negative => ops::lt(&a, &zero),
                Sign::NonPositive => ops::le(&a, &zero),
                Sign::NonNegative => ops::ge(&a, &zero),
            }
            .truthy();
        }
        let lead = || a.as_coeff_mul().0;
        match which {
            Sign::Negative => a.could_extract_minus_sign(),
            Sign::Positive => lead().is_positive() == Some(true),
            Sign::NonPositive => lead().is_nonpositive() == Some(true),
            Sign::NonNegative => lead().is_nonnegative() == Some(true),
        }
    }

    fn below_zero(&self, k: &Dom, a: &El) -> Option<bool> {
        let supported = match k {
            Dom::Alg(field) => unwrap(&field.ext).is_comparable(),
            Dom::Poly(r) | Dom::Frac(r) => match unwrap_all(&r.symbols).as_slice() {
                // zero equivalence is assured for one transcendental number
                [x] => {
                    (r.domain.is_zz() || r.domain.is_qq())
                        && x.is_transcendental() == Some(true)
                        && x.is_comparable()
                }
                _ => false,
            },
            _ => false,
        };
        if !supported {
            return None;
        }
        let a = to_sympy(k, a);
        Some(a != s::zero() && ops::lt(&a, &s::zero()).truthy())
    }

    fn modulus_cmp(&self, a: &ExtField, b: &ExtField) -> Ordering {
        let [x, y] = [a, b].map(|k| extensions::modulus(k).into_expr());
        match compare::ordered(vec![x.clone(), y])[0] == x {
            true => Ordering::Less,
            false => Ordering::Greater,
        }
    }

    fn numer_denom(&self, a: &Obj) -> (Obj, Obj) {
        let (n, d) = unwrap(a).as_numer_denom();
        (wrap(&n), wrap(&d))
    }

    fn cmp(&self, raw: bool, a: &Obj, b: &Obj) -> Ordering {
        let (a, b) = (unwrap(a), unwrap(b));
        if raw {
            if ops::lt(&a, &b).truthy() {
                return Ordering::Less;
            }
            return if a == b {
                Ordering::Equal
            } else {
                Ordering::Greater
            };
        }
        let (x, y) = (compare::sort_key(&a, None), compare::sort_key(&b, None));
        if compare::key_lt(&x, &y) {
            Ordering::Less
        } else if compare::key_eq(&x, &y) {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }

    fn to_sympy(&self, k: &Dom, a: &El) -> Obj {
        wrap(&to_sympy(k, a))
    }

    fn from_sympy(&self, k: &Dom, a: &Obj) -> El {
        convert_expr(k, &unwrap(a))
    }
}

/// `str(K)`.
pub fn name(k: &Dom) -> String {
    let symbols = |r: &PolyRing| {
        let names: Vec<String> = unwrap_all(&r.symbols)
            .iter()
            .map(ToString::to_string)
            .collect();
        names.join(",")
    };
    match k {
        Dom::Poly(r) => format!("{}[{}]", name(&r.domain), symbols(r)),
        Dom::Frac(r) => format!("{}({})", name(&r.domain), symbols(r)),
        // (str(ext) is that of ext.as_expr(), which expands)
        Dom::Alg(a) => {
            format!("QQ<{}>", generator(a))
        }
        Dom::Ext(x) => extensions::name(x),
        k => k.name(),
    }
}

/// `repr` of the element `n` of `f`.
pub fn modular_repr(f: &rsympy_poly::domain::FiniteField, n: &rsympy_num::Int) -> String {
    let symmetric = if f.symmetric { "Symmetric" } else { "" };
    format!("{symmetric}ModularIntegerMod{}({n})", f.modulus)
}

/// `str(c)`, or `repr(c)`, for an element `c` of `k`.
pub fn elem_text(k: &Dom, c: &El, repr: bool) -> String {
    let rational = |q: &Rational| match repr {
        true => format!("MPQ({},{})", q.numer(), q.denom()),
        false => q.to_string(),
    };
    // `repr(mpf)`, with the digits of the element's context
    let real = |x: &rsympy_mpf::Mpf, prec: i64| {
        let digits = rsympy_mpf::repr_dps(prec);
        let digits = rsympy_mpf::to_str(x, digits, true, None, None, false);
        format!("'{digits}'")
    };
    let gauss = |name: &str, x: &dyn fmt::Display, y: &dyn fmt::Display| match repr {
        true => format!("{name}({x}, {y})"),
        false => crate::printing::str_of(&to_sympy(k, c)),
    };
    match (c, k) {
        (El::Int(n), _) => n.to_string(),
        (El::Rat(q), _) => rational(q),
        (El::Ff(n), Dom::FF(f)) if repr => modular_repr(f, n),
        (El::Ff(n), Dom::FF(f)) => format!("{n} mod {}", f.modulus),
        (El::GaussZ(z), _) => gauss("ZZ_I", &z.0, &z.1),
        (El::GaussQ(z), _) => gauss("QQ_I", &z.0, &z.1),
        (El::Real(x), Dom::RR(prec)) if repr => format!("mpf({})", real(x, *prec)),
        (El::Real(x), Dom::RR(prec)) => {
            let digits = rsympy_mpf::prec_to_dps(*prec);
            rsympy_mpf::to_str(x, digits, true, None, None, false)
        }
        (El::Cplx(z), Dom::CC(prec)) if repr => {
            let (re, im) = (real(&z.0, *prec), real(&z.1, *prec));
            format!("mpc(real={re}, imag={im})")
        }
        (El::Cplx(z), Dom::CC(prec)) => {
            let digits = rsympy_mpf::prec_to_dps(*prec);
            let text = rsympy_mpf::mpc_to_str(z, digits, true, None, None, false);
            format!("({text})")
        }
        (El::Alg(v), Dom::Alg(a)) => anp_text(v, &a.modulus, &Dom::QQ),
        (El::List(v), _) => nested_repr(k, v),
        _ => crate::printing::elem_str(k, c),
    }
}

/// `repr` of a nested list of elements of `k`.
pub fn nested_repr(k: &Dom, v: &[El]) -> String {
    let items: Vec<String> = v.iter().map(|c| elem_text(k, c, true)).collect();
    format!("[{}]", items.join(", "))
}

/// `str` and `repr` of `ANP(rep, mod, dom)`.
pub fn anp_text(rep: &[El], modulus: &[El], dom: &Dom) -> String {
    let (rep, modulus) = (nested_repr(dom, rep), nested_repr(dom, modulus));
    format!("ANP({rep}, {modulus}, {})", name(dom))
}

/// `K.poly_ring(*gens)`.
pub fn poly_ring(k: &Dom, gens: &[Expr]) -> Dom {
    k.poly_ring(wrap_all(gens), Order::Lex)
}

/// `K.frac_field(*gens)`.
pub fn frac_field(k: &Dom, gens: &[Expr]) -> Dom {
    k.frac_field(wrap_all(gens), Order::Lex)
}

/// `K.symbols`.
pub fn symbols(k: &Dom) -> Vec<Expr> {
    match k {
        Dom::Alg(a) => vec![generator(a)],
        k => unwrap_all(k.symbols()),
    }
}

// ---------------------------------------------------------------------------
// to_sympy

fn rational(q: &Rational) -> Expr {
    Expr::from_rational(q)
}

fn float(x: &rsympy_mpf::Mpf, prec: i64) -> Expr {
    let dps = rsympy_mpf::prec_to_dps(prec);
    numbers::float_new(x.clone(), rsympy_mpf::dps_to_prec(dps), false)
}

/// `K.to_sympy(a)`.
pub fn to_sympy(k: &Dom, a: &El) -> Expr {
    let complex = |x: Expr, y: Expr| ops::add(&x, &ops::mul(&s::imaginary_unit(), &y));
    match (k, a) {
        (_, El::Int(n)) => Expr::integer(n.clone()),
        (_, El::Rat(q)) => rational(q),
        (_, El::Ff(_)) => Expr::integer(k.ff_to_int(a)),
        (_, El::GaussZ(z)) => complex(Expr::integer(z.0.clone()), Expr::integer(z.1.clone())),
        (_, El::GaussQ(z)) => complex(rational(&z.0), rational(&z.1)),
        (Dom::RR(p), El::Real(x)) => float(x, *p),
        (Dom::CC(p), El::Cplx(z)) => complex(float(&z.0, *p), float(&z.1, *p)),
        (Dom::Alg(f), El::Alg(v)) => alg_to_sympy(f, v),
        (_, El::Poly(p)) => poly_as_expr(p, None),
        (_, El::Frac(f)) => frac_as_expr(f, None),
        (_, El::Ex(e)) => unwrap(e),
        (Dom::Ext(x), El::Ext(v)) => extensions::to_sympy(x, v),
        _ => panic!("no element of {k:?}: {a:?}"),
    }
}

/// `PolyElement.as_expr(*symbols)`.
pub fn poly_as_expr(p: &PolyElem, symbols: Option<&[Expr]>) -> Expr {
    if symbols.is_none() && p.ring.symbols.len() > 8 {
        // hundreds of generators, of which few are in use
        let used: Vec<usize> = (0..p.ring.symbols.len())
            .filter(|i| p.d.iter().any(|(m, _)| m[*i] != 0))
            .collect();
        let symbols: Vec<_> = used.iter().map(|i| p.ring.symbols[*i].clone()).collect();
        let terms = p.d.iter().map(|(m, c)| {
            let m = used.iter().map(|i| m[*i]).collect();
            (m, to_sympy(&p.ring.domain, c))
        });
        return expr_from_dict(terms, &unwrap_all(&symbols));
    }
    let own;
    let symbols = match symbols {
        Some(v) => v,
        None => {
            own = unwrap_all(&p.ring.symbols);
            &own
        }
    };
    let terms =
        p.d.iter()
            .map(|(m, c)| (m.clone(), to_sympy(&p.ring.domain, c)));
    expr_from_dict(terms, symbols)
}

/// `FracElement.as_expr(*symbols)`.
pub fn frac_as_expr(f: &FracElem, symbols: Option<&[Expr]>) -> Expr {
    ops::div(
        &poly_as_expr(&f.numer, symbols),
        &poly_as_expr(&f.denom, symbols),
    )
}

/// The converter of `_make_converter(K)`.
fn alg_to_sympy(k: &AlgField, v: &[El]) -> Expr {
    let powers = alg_powers(k);
    let terms: Vec<Vec<(Expr, Rational)>> = powers.iter().map(power_terms).collect();
    let mut algebraics: Vec<Expr> = Vec::new();
    for (t, _) in terms.iter().flatten() {
        if !algebraics.contains(t) {
            algebraics.push(t.clone());
        }
    }
    let parts = algebraics
        .iter()
        .map(|a| {
            let mut sum = Rational::ZERO;
            for (c, t) in v.iter().rev().zip(&terms) {
                let El::Rat(c) = c else { panic!("{c:?}") };
                for (b, q) in t {
                    if b == a {
                        sum = &sum + &(q * c);
                    }
                }
            }
            crate::mul::mul(vec![rational(&sum), a.clone()])
        })
        .collect();
    crate::add::add(parts)
}

/// `S.One, ext, ext**2, ...`, expanded, for each power below the degree.
fn alg_powers(k: &AlgField) -> Vec<Expr> {
    let powers = k.powers.get_or_init(|| {
        let hints = Hints::default();
        // K.ext.as_expr()
        let gen_ = unwrap(&k.ext).expand(true, &hints);
        let degree = k.modulus.len() - 1;
        if gen_.is_Add() {
            return wrap_all(&numberfields::powers_of_sum(&gen_, degree));
        }
        let powers = (0..degree.max(1)).map(|n| ops::pow(&gen_, &Expr::integer(n as i64)));
        let powers: Vec<Expr> = powers.map(|p| p.expand(true, &hints)).collect();
        wrap_all(&powers)
    });
    unwrap_all(powers)
}

/// The terms of an expanded power: `{algebraic: rational}`.
fn power_terms(p: &Expr) -> Vec<(Expr, Rational)> {
    add_args(p)
        .iter()
        .map(|t| {
            let (c, a) = t.as_coeff_Mul(false);
            let El::Rat(q) = from_sympy(&Dom::QQ, &c) else {
                unreachable!("an element of QQ")
            };
            (a, q)
        })
        .collect()
}

/// `Add.make_args(e)`.
pub fn add_args(e: &Expr) -> Vec<Expr> {
    if e.is_Add() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    }
}

/// `Mul.make_args(e)`.
pub fn mul_args(e: &Expr) -> Vec<Expr> {
    if e.is_Mul() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    }
}

// ---------------------------------------------------------------------------
// from_sympy

pub fn coercion_failed(k: &Dom, e: &Expr) -> ! {
    raise(
        ErrorKind::CoercionFailed,
        format!(
            "Cannot convert {e} of type {} to {}",
            e.class_name(),
            name(k)
        ),
    )
}

/// `K.convert(e)` of a SymPy object.
pub fn convert_expr(k: &Dom, e: &Expr) -> El {
    if k.is_exraw() {
        // `K.of_type(e)`, whatever it is
        return ex_el(e);
    }
    if not_a_coeff(e) {
        coercion_failed(k, e);
    }
    match catch_any(&[ErrorKind::TypeError, ErrorKind::ValueError], || {
        from_sympy(k, e)
    }) {
        Ok(v) => v,
        Err(_) => coercion_failed(k, e),
    }
}

/// `e in K`.
pub fn contains_expr(k: &Dom, e: &Expr) -> bool {
    catch_any(&[ErrorKind::CoercionFailed], || convert_expr(k, e)).is_ok()
}

/// `K.from_sympy(e)`.
pub fn from_sympy(k: &Dom, e: &Expr) -> El {
    let int = || -> Int {
        if e.is_Integer() {
            e.p()
        } else if numbers::int_valued(e) {
            numbers::number_int(e).expect("an integer value")
        } else {
            coercion_failed(k, e)
        }
    };
    match k {
        Dom::ZZ => El::Int(int()),
        Dom::QQ => {
            if e.is_Rational() {
                El::Rat(e.as_rational().expect("a Rational"))
            } else if let Some((m, _)) = e.as_float() {
                let (p, q) = Dom::RR(53).rr_to_rational(m);
                El::Rat(Rational::new(p, q).expect("a nonzero denominator"))
            } else {
                coercion_failed(k, e)
            }
        }
        Dom::FF(_) => k.from_int(&int()),
        Dom::ZZI | Dom::QQI => {
            let ground = k.dom();
            let (r, b) = e.as_coeff_Add(false);
            let x = from_sympy(&ground, &r);
            if !b.truthy() {
                return gaussian(x, ground.zero());
            }
            let (r, b) = b.as_coeff_Mul(false);
            let y = from_sympy(&ground, &r);
            if b.is_cls(C::ImaginaryUnit) {
                gaussian(x, y)
            } else {
                coercion_failed(k, e)
            }
        }
        Dom::RR(prec) => {
            let n = evalf(e, rsympy_mpf::prec_to_dps(*prec));
            if !n.is_Number() {
                coercion_failed(k, e);
            }
            El::real(number_mpf(&n, *prec))
        }
        Dom::CC(prec) => {
            let n = evalf(e, rsympy_mpf::prec_to_dps(*prec));
            let (re, im) = n.as_real_imag();
            if !re.is_Number() || !im.is_Number() {
                coercion_failed(k, e);
            }
            El::Cplx(Box::new((number_mpf(&re, *prec), number_mpf(&im, *prec))))
        }
        Dom::Alg(f) => alg_from_sympy(k, f, e),
        Dom::Poly(r) => El::Poly(Box::new(ring_from_expr(r, e))),
        Dom::Frac(r) => El::Frac(Box::new(field_from_expr(r, e))),
        Dom::Ext(x) => extensions::from_sympy(x, e),
        Dom::EX(_) => ex_el(e),
        Dom::EXRAW(_) => {
            if !e.is_a(Tag::Expr) {
                coercion_failed(k, e);
            }
            ex_el(e)
        }
    }
}

fn gaussian(x: El, y: El) -> El {
    match (x, y) {
        (El::Int(x), El::Int(y)) => El::GaussZ(Box::new((x, y))),
        (El::Rat(x), El::Rat(y)) => El::GaussQ(Box::new((x, y))),
        _ => unreachable!("elements of the same ground domain"),
    }
}

/// `mpf(number)` in a context of precision `prec`.
fn number_mpf(n: &Expr, prec: i64) -> rsympy_mpf::Mpf {
    let m = match n.as_float() {
        Some((m, _)) => m.clone(),
        None if !n.is_Rational() => {
            crate::error::raise(ErrorKind::TypeError, format!("cannot create mpf from {n}"))
        }
        None => numbers::as_mpf_val(n, prec),
    };
    rsympy_mpf::mpf_pos(&m, prec, rsympy_mpf::Rnd::Nearest)
}

fn alg_from_sympy(k: &Dom, f: &AlgField, e: &Expr) -> El {
    if let Ok(v) = catch_any(&[ErrorKind::CoercionFailed], || from_sympy(&Dom::QQ, e)) {
        return alg_el(vec![v]);
    }
    // The terms of `e` as rational multiples of the powers of `ext`: what
    // to_number_field finds, where each power is a single term.
    if let Some(v) = in_powers(f, e) {
        return alg_el(v);
    }
    numberfields::or_coercion_failed(k, e, || {
        alg_el(numberfields::field_isomorphism(
            e,
            k,
            &f.modulus,
            &unwrap(&f.ext),
        ))
    })
}

fn in_powers(f: &AlgField, e: &Expr) -> Option<Vec<El>> {
    if !e.is_number() || f.modulus.len() < 3 {
        return None;
    }
    let mut powers: Vec<(Expr, Rational)> = vec![];
    for p in alg_powers(f) {
        let mut v = power_terms(&p);
        if v.len() != 1 {
            return None;
        }
        powers.append(&mut v);
    }
    let e = e.expand(true, &Hints::default());
    let mut rep = vec![Rational::ZERO; powers.len()];
    for t in add_args(&e) {
        let (c, a) = t.as_coeff_Mul(true);
        let i = powers.iter().position(|(p, _)| *p == a)?;
        let c = c.as_rational()?.clone();
        rep[i] = &rep[i] + &c.div(&powers[i].1).expect("nonzero");
    }
    Some(rep.into_iter().rev().map(El::Rat).collect())
}

fn alg_el(v: Vec<El>) -> El {
    El::Alg(rsympy_poly::densebasic::dup_strip(v))
}

/// `PolyRing.from_expr(expr)`.
pub fn ring_from_expr(r: &Arc<PolyRing>, e: &Expr) -> PolyElem {
    ring_from_expr_with(r, e, &generators(r))
}

/// `PolyRing.from_expr(expr)`, with the [`generators`] of the ring.
pub(crate) fn ring_from_expr_with(
    r: &Arc<PolyRing>,
    e: &Expr,
    mapping: &PyDict<Expr, usize>,
) -> PolyElem {
    match catch_any(&[ErrorKind::CoercionFailed], || ring_rebuild(r, e, mapping)) {
        Ok(p) => p,
        Err(_) => raise(
            ErrorKind::ValueError,
            format!("expected an expression convertible to a polynomial, got {e}"),
        ),
    }
}

/// The generators of the ring, with their numbers.
pub(crate) fn generators(r: &PolyRing) -> PyDict<Expr, usize> {
    let mut mapping = PyDict::new();
    for (i, g) in unwrap_all(&r.symbols).into_iter().enumerate() {
        mapping.insert(g, i);
    }
    mapping
}

fn ring_rebuild(r: &Arc<PolyRing>, e: &Expr, mapping: &PyDict<Expr, usize>) -> PolyElem {
    let each = |op: fn(&PolyElem, &PolyElem) -> PolyElem| {
        let mut args = e.args().iter().map(|a| ring_rebuild(r, a, mapping));
        let first = args.next().expect("args");
        args.fold(first, |a, b| op(&a, &b))
    };
    if let Some(g) = mapping.get(e) {
        return r.gen_at(*g);
    }
    if e.is_Add() {
        return each(PolyElem::add);
    }
    if e.is_Mul() {
        return each(PolyElem::mul);
    }
    let (b, x) = e.as_base_exp();
    if x.is_Integer() && x.p() > Int::ONE {
        return ring_rebuild(r, &b, mapping).pow(exponent(&x));
    }
    r.ground_new(convert_expr(&r.domain, e))
}

fn exponent(x: &Expr) -> i64 {
    x.p()
        .as_i64()
        .unwrap_or_else(|| not_ported("an exponent past 64 bits"))
}

/// `FracField.from_expr(expr)`.
pub fn field_from_expr(r: &Arc<PolyRing>, e: &Expr) -> FracElem {
    let one = r.one();
    let mut mapping = PyDict::new();
    for (g, p) in unwrap_all(&r.symbols).into_iter().zip(r.gens()) {
        mapping.insert(g, FracElem::new_raw(r, p, one.clone()));
    }
    let powers: Vec<(Expr, Expr, Expr)> = mapping
        .keys()
        .filter(|g| g.is_Pow() || g.is_a(Tag::ExpBase))
        .map(|g| {
            let (b, x) = g.as_base_exp();
            (g.clone(), b, x)
        })
        .collect();
    match catch_any(&[ErrorKind::CoercionFailed], || {
        field_rebuild(r, e, &mapping, &powers)
    }) {
        Ok(p) => p,
        Err(_) => raise(
            ErrorKind::ValueError,
            format!("expected an expression convertible to a rational function, got {e}"),
        ),
    }
}

fn field_rebuild(
    r: &Arc<PolyRing>,
    e: &Expr,
    mapping: &PyDict<Expr, FracElem>,
    powers: &[(Expr, Expr, Expr)],
) -> FracElem {
    let each = |op: fn(&FracElem, &FracElem) -> FracElem| {
        let mut args = e
            .args()
            .iter()
            .map(|a| field_rebuild(r, a, mapping, powers));
        let first = args.next().expect("args");
        args.fold(first, |a, b| op(&a, &b))
    };
    if let Some(g) = mapping.get(e) {
        return g.clone();
    }
    if e.is_Add() {
        return each(FracElem::add);
    }
    if e.is_Mul() {
        return each(FracElem::mul);
    }
    if e.is_Pow() || e.is_a(Tag::ExpBase) || e.is_cls(C::Exp1) {
        let (b, x) = e.as_base_exp();
        for (g, bg, eg) in powers {
            if *bg == b && ops::rem(&x, eg) == s::zero() {
                let n = numbers::number_int(&ops::div(&x, eg))
                    .and_then(|n| n.as_i64())
                    .unwrap_or_else(|| not_ported("an exponent past 64 bits"));
                return mapping.get(g).expect("a generator").pow(n);
            }
        }
        if x.is_Integer() && x != s::one() {
            let n = exponent(&x);
            if n < 0
                && matches!(r.domain, Dom::Poly(_))
                && catch_any(&[ErrorKind::ValueError, ErrorKind::CoercionFailed], || {
                    convert_expr(&r.domain, &b)
                })
                .is_ok()
            {
                // the base is an element of the domain, a PolyElement
                raise(
                    ErrorKind::ValueError,
                    format!("exponent must be a non-negative integer, got {n}"),
                );
            }
            return field_rebuild(r, &b, mapping, powers).pow(n);
        }
    } else if e.is_a(Tag::Expr)
        && let Some(g) = mapping.get(&ops::div(&s::one(), e))
    {
        return g.pow(-1);
    }
    let k = &r.domain;
    let (c, k0) = match catch_any(&[ErrorKind::CoercionFailed], || convert_expr(k, e)) {
        Ok(c) => (c, k.clone()),
        Err(_) if !k.is_field() && k.has_assoc_field() => {
            let f = k.get_field();
            (convert_expr(&f, e), f)
        }
        Err(_) => coercion_failed(k, e),
    };
    match fields::ground_new(r, &c, &k0) {
        El::Frac(f) => *f,
        c => panic!("no fraction: {c:?}"),
    }
}

// ---------------------------------------------------------------------------
// algebraic fields

/// `K.ext`, an `AlgebraicNumber`.
pub fn generator(k: &AlgField) -> Expr {
    let given = k.given.as_ref().map(unwrap);
    let given = given.as_ref().and_then(Poly::of);
    let minpoly = given.cloned().unwrap_or_else(|| Poly {
        pure: true,
        ..Poly::new(modulus(k), vec![crate::symbol::dummy(Some("x"), &[])])
    });
    let alias = k.alias.as_ref().map(unwrap);
    let of = Source::Pair(&minpoly, &unwrap(&k.ext));
    algebraicnumber::new(of, Coeffs::None, alias.as_ref(), None)
}

/// `K.mod`.
pub fn modulus(k: &AlgField) -> DMP {
    DMP::new(k.modulus.clone(), &Dom::QQ, 0)
}

/// `QQ.algebraic_field(*ext)`.
pub fn algebraic_field(ext: &[Expr]) -> Dom {
    algebraic_field_as(ext, None)
}

/// `QQ.algebraic_field(*ext, alias=alias)`.
pub fn algebraic_field_as(ext: &[Expr], alias: Option<Expr>) -> Dom {
    let own = || match ext {
        [e] => algebraicnumber::number(e)?.alias().cloned(),
        _ => None,
    };
    let alias = alias.or_else(own);
    let (g, root) = numberfields::to_number_field(ext, None);
    let mut g = g.rep;
    if !g.dom.is_qq() {
        if !g.dom.is_zz() {
            not_ported("an algebraic field by an element that is no algebraic number");
        }
        g = g.convert(&Dom::QQ);
    }
    field_with(ext, &root, g.rep, alias, None)
}

/// `QQ.algebraic_field((minpoly, root), alias=alias)`.
pub fn algebraic_field_of_poly(minpoly: &Poly, root: &Expr, alias: Option<Expr>) -> Dom {
    let g = minpoly.rep.convert(&Dom::QQ);
    let ext = std::slice::from_ref(root);
    field_with(ext, root, g.rep, alias, Some(minpoly.expr()))
}

/// `QQ.algebraic_field((minpoly, root))`.
pub fn algebraic_field_of(modulus: Vec<El>, root: &Expr) -> Dom {
    field_with(std::slice::from_ref(root), root, modulus, None, None)
}

fn field_with(
    ext: &[Expr],
    root: &Expr,
    modulus: Vec<El>,
    alias: Option<Expr>,
    given: Option<Expr>,
) -> Dom {
    Dom::Alg(Arc::new(AlgField {
        ops: &OPS,
        orig_ext: wrap_all(ext),
        ext: wrap(root),
        alias: alias.as_ref().map(wrap),
        modulus,
        given: given.as_ref().map(wrap),
        powers: Default::default(),
    }))
}
