//! The functions of `sympy.polys.polytools`: `gcd`, `factor`, `cancel` and
//! the others, for expressions.
//!
//! Each takes its options worked out ([`Options`]); the routes of
//! `parsing::routes_polys` read them from Python's arguments. What SymPy
//! returns as a `Poly` or an expression, depending on `polys`, is a
//! [`Poly`] here, and the caller asks for `as_expr`.

use std::cmp::Ordering;

use rsympy_num::Int;
use rsympy_poly::domain::cmp_nested;
use rsympy_poly::{Dom, El, PolyElem, PolyRing};
use std::sync::Arc;

use crate::error::{ErrorKind, catch_any, not_ported, raise, reraise};
use crate::evalf::pure_complex;
use crate::expr::Expr;
use crate::exprtools::{factor_nc, factor_terms};
use crate::generated::{ClassId as C, Tag};
use crate::memo;
use crate::mul::keep_coeff;
use crate::numbers::{self, s};
use crate::ops;
use crate::py::PyDict;

use super::constructor::construct_domain;
use super::domains::{self, convert_expr, mul_args, poly_as_expr, to_sympy, wrap_all};
use super::options::Options;
use super::poly::{Poly, PolyFactors, PolyOr};
use super::polyutils::{Rep, dict_from_expr, expand, parallel_dict_from_expr, polynomial_error};
use super::rationaltools::together;

/// `PolificationFailed`: there are no generators; it carries the
/// expressions.
pub struct Polification(pub Vec<Expr>);

impl Polification {
    /// `raise ComputationFailed(func, nargs, exc)`.
    pub fn computation_failed(&self, func: &str) -> ! {
        let shown: Vec<String> = self.0.iter().map(ToString::to_string).collect();
        raise(
            ErrorKind::ComputationFailed,
            format!("{func}({}) failed without generators", shown.join(", ")),
        )
    }

    /// Raises `PolificationFailed` itself.
    pub fn raise(&self) -> ! {
        raise(
            ErrorKind::PolificationFailed,
            "Cannot construct polynomials without generators",
        )
    }
}

pub type Polified<T> = Result<T, Polification>;

/// `_poly_from_expr(expr, opt)`.
pub fn poly_from_expr(e: &Expr, opt: &Options) -> Polified<(Poly, Options)> {
    let mut opt = opt.clone();
    if let Some(p) = Poly::of(e) {
        let p = Poly::from_poly(p, &opt);
        opt.gens = p.gens.clone();
        opt.domain = Some(p.dom().clone());
        opt.polys.get_or_insert(true);
        return Ok((p, opt));
    }
    let e = if opt.expand() { expand(e) } else { e.clone() };
    let (rep, mut opt) = dict_from_expr(&e, &opt);
    if opt.gens.is_empty() {
        return Err(Polification(vec![e]));
    }
    let p = from_rep(&rep, &mut opt);
    opt.polys.get_or_insert(false);
    Ok((p, opt))
}

/// The polynomial of a rep; `opt.domain` is set to its domain.
fn from_rep(rep: &Rep, opt: &mut Options) -> Poly {
    let coeffs: Vec<Expr> = rep.iter().map(|(_, c)| c.clone()).collect();
    let v = coefficients(&coeffs, opt);
    let terms = rep.keys().cloned().zip(v).collect();
    Poly::from_terms(terms, opt.dom(), &opt.gens)
}

/// `opt.domain, coeffs = construct_domain(coeffs, opt=opt)`, or the
/// coefficients in the domain that was asked for.
fn coefficients(coeffs: &[Expr], opt: &mut Options) -> Vec<El> {
    if let Some(d) = &opt.domain {
        return coeffs.iter().map(|c| domains::from_sympy(d, c)).collect();
    }
    let (d, v) = construct_domain(coeffs, opt);
    opt.domain = Some(d);
    v
}

/// `_parallel_poly_from_expr(exprs, opt)`.
pub fn parallel_poly_from_expr(exprs: &[Expr], opt: &Options) -> Polified<(Vec<Poly>, Options)> {
    let mut opt = opt.clone();
    if let [f, g] = exprs
        && let (Some(f), Some(g)) = (Poly::of(f), Poly::of(g))
    {
        let (f, g) = Poly::from_poly(f, &opt).unify(&Poly::from_poly(g, &opt));
        opt.gens = f.gens.clone();
        opt.domain = Some(f.dom().clone());
        opt.polys.get_or_insert(true);
        return Ok((vec![f, g], opt));
    }
    let any_poly = exprs.iter().any(|e| Poly::of(e).is_some());
    let exprs: Vec<Expr> = exprs
        .iter()
        .map(|e| match Poly::of(e) {
            Some(p) => p.as_expr(),
            None if opt.expand() => expand(e),
            None => e.clone(),
        })
        .collect();
    let (reps, mut opt) = parallel_dict_from_expr(&exprs, &opt);
    if opt.gens.is_empty() {
        return Err(Polification(exprs));
    }
    if opt.gens.iter().any(|g| g.is_cls(C::Piecewise)) {
        polynomial_error("Piecewise generators do not make sense");
    }
    let all: Vec<Expr> = reps
        .iter()
        .flat_map(|r| r.iter().map(|(_, c)| c.clone()))
        .collect();
    let mut coeffs = coefficients(&all, &mut opt).into_iter();
    let polys = reps
        .iter()
        .map(|r| {
            let terms = r.keys().cloned().zip(coeffs.by_ref()).collect();
            Poly::from_terms(terms, opt.dom(), &opt.gens)
        })
        .collect();
    opt.polys.get_or_insert(any_poly);
    Ok((polys, opt))
}

/// [`parallel_poly_from_expr`] of two.
pub fn pair_from_expr(f: &Expr, g: &Expr, opt: &Options) -> Polified<(Poly, Poly, Options)> {
    let (v, opt) = parallel_poly_from_expr(&[f.clone(), g.clone()], opt)?;
    let mut v = v.into_iter();
    let mut next = || v.next().expect("two");
    Ok((next(), next(), opt))
}

/// `degree(f, gen)`; `g` is `None` for the default generator 0, and may be
/// a number.
pub fn degree(f: &Expr, g: &Expr) -> Expr {
    let by_number = g.is_Number();
    let from = |e: &Expr, opt: Options| match poly_from_expr(e, &opt) {
        Ok((p, _)) => p,
        Err(e) => e.raise(),
    };
    let is_num = match Poly::of(f) {
        Some(p) => p.as_expr().is_Number(),
        None => f.is_Number(),
    };
    if is_num {
        let zero = match Poly::of(f) {
            Some(p) => p.rep.is_zero(),
            None => !f.truthy(),
        };
        return if zero {
            s::negative_infinity()
        } else {
            s::zero()
        };
    }
    let mut p = match Poly::of(f) {
        Some(p) => p.clone(),
        None if by_number => from(f, Options::default()),
        None => from(f, Options::with_gens(std::slice::from_ref(g))),
    };
    let level = if by_number {
        if Poly::of(f).is_none() && f.free_symbols().len() > 1 {
            raise(
                ErrorKind::TypeError,
                format!("A symbolic generator of interest is required for {f}"),
            );
        }
        let i = numbers::number_int(g).and_then(|i| i.as_i64());
        p.level(i.unwrap_or_else(|| not_ported("degree with this generator")))
    } else {
        if Poly::of(f).is_some() && !p.gens.contains(g) {
            p = from(&p.as_expr(), Options::default());
        }
        if !p.gens.contains(g) {
            return s::zero();
        }
        p.level_of(g)
    };
    p.degree(level)
        .map_or_else(s::negative_infinity, Expr::integer)
}

/// `total_degree(f, *gens)`.
pub fn total_degree(f: &Expr, gens: &[Expr]) -> i64 {
    let mut gens = gens.to_vec();
    let e = match Poly::of(f) {
        Some(p) => {
            if gens.is_empty() {
                gens = p.gens.clone();
            }
            p.as_expr()
        }
        None => f.clone(),
    };
    if e.is_Number() {
        return 0;
    }
    Poly::with_gens(&e, &gens).rep.total_degree()
}

/// `gen**exp * ...` of a monomial.
pub fn monomial_expr(m: &[i64], gens: &[Expr]) -> Expr {
    crate::mul::mul(
        gens.iter()
            .zip(m)
            .map(|(g, e)| crate::power::pow(g, &Expr::integer(*e)))
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// gcd and lcm

/// `domain.to_sympy(op(*construct_domain(exprs)))` for two numbers.
pub fn in_domain<T>(func: &str, exprs: &Polification, op: impl FnOnce(&Dom, &El, &El) -> T) -> T {
    let (d, v) = construct_domain(&exprs.0, &Options::default());
    match catch_any(&[ErrorKind::NotImplementedError], || op(&d, &v[0], &v[1])) {
        Ok(r) => r,
        Err(_) => exprs.computation_failed(func),
    }
}

fn irrational_algebraic(e: &Expr) -> bool {
    Poly::of(e).is_none() && e.is_algebraic() == Some(true) && e.is_irrational() == Some(true)
}

/// `(a/b).ratsimp()` if it is rational, for algebraic irrational numbers.
fn rational_ratio(a: &Expr, b: &Expr) -> Option<Expr> {
    let q = ratsimp(&ops::div(a, b));
    (q.is_rational() == Some(true)).then_some(q)
}

/// `gcd(f, g, *gens, **args)`: a polynomial, or an expression where it is
/// known to be one.
pub fn gcd(f: &Expr, g: &Expr, opt: &Options) -> (PolyOr, Options) {
    gcd_or_lcm(f, g, opt, "gcd")
}

/// `lcm(f, g, *gens, **args)`.
pub fn lcm(f: &Expr, g: &Expr, opt: &Options) -> (PolyOr, Options) {
    gcd_or_lcm(f, g, opt, "lcm")
}

fn gcd_or_lcm(f: &Expr, g: &Expr, opt: &Options, func: &str) -> (PolyOr, Options) {
    let is_gcd = func == "gcd";
    match pair_from_expr(f, g, opt) {
        Ok((p, q, opt)) => {
            if irrational_algebraic(f)
                && irrational_algebraic(g)
                && let Some(r) = rational_ratio(f, g)
            {
                let (n, d) = r.as_numer_denom();
                let r = if is_gcd {
                    ops::abs(&ops::div(f, &n))
                } else {
                    ops::mul(f, &d)
                };
                return (PolyOr::Expr(r), opt);
            }
            let r = if is_gcd { p.gcd(&q) } else { p.lcm(&q) };
            (PolyOr::Poly(r), opt)
        }
        Err(e) => {
            let r = in_domain(func, &e, |d, a, b| {
                to_sympy(d, &if is_gcd { d.gcd(a, b) } else { d.lcm(a, b) })
            });
            (PolyOr::Expr(r), opt.clone())
        }
    }
}

/// `gcd(a, b)`.
pub fn gcd_expr(a: &Expr, b: &Expr) -> Expr {
    gcd(a, b, &Options::default()).0.as_expr()
}

/// `lcm(a, b)`.
pub fn lcm_expr(a: &Expr, b: &Expr) -> Expr {
    lcm(a, b, &Options::default()).0.as_expr()
}

/// `gcd_list(seq, *gens, **args)` and `lcm_list`; `bare` if there are
/// neither gens nor args.
pub fn gcd_or_lcm_list(seq: &[Expr], opt: &Options, bare: bool, is_gcd: bool) -> (PolyOr, Options) {
    // try_non_polynomial_gcd(seq)
    let numbers = |seq: &[Expr]| -> Option<Expr> {
        if !bare {
            return None;
        }
        let (d, v) = construct_domain(seq, &Options::default());
        let Some((first, rest)) = v.split_first() else {
            // (gcd_list returns domain.zero itself: the int 0)
            return Some(if is_gcd { s::zero() } else { s::one() });
        };
        if !d.is_numerical() {
            return None;
        }
        let mut r = first.clone();
        for n in rest {
            r = if is_gcd { d.gcd(&r, n) } else { d.lcm(&r, n) };
            if is_gcd && d.is_one(&r) {
                break;
            }
        }
        Some(to_sympy(&d, &r))
    };
    let opt = opt.clone();
    // (a Poly in seq is no coefficient)
    let any_poly = seq.iter().any(|e| Poly::of(e).is_some());
    if !any_poly && let Some(r) = numbers(seq) {
        return (PolyOr::Expr(r), opt);
    }
    let (polys, opt) = match parallel_poly_from_expr(seq, &opt) {
        Ok(v) => v,
        Err(e) => match numbers(&e.0) {
            Some(r) => return (PolyOr::Expr(r), opt),
            None => e.computation_failed(if is_gcd { "gcd_list" } else { "lcm_list" }),
        },
    };
    if seq.len() > 1 && seq.iter().all(irrational_algebraic) {
        let (a, rest) = seq.split_last().expect("two");
        let v: Option<Vec<Expr>> = rest.iter().map(|e| rational_ratio(a, e)).collect();
        if let Some(v) = v {
            let l = v.iter().fold(s::one(), |l, q| {
                let (n, d) = q.as_numer_denom();
                lcm_expr(&l, if is_gcd { &n } else { &d })
            });
            let r = if is_gcd {
                ops::abs(&ops::div(a, &l))
            } else {
                ops::mul(a, &l)
            };
            return (PolyOr::Expr(r), opt);
        }
    }
    let mut polys = polys.into_iter();
    let mut r = polys.next().expect("a polynomial");
    for p in polys {
        r = if is_gcd { r.gcd(&p) } else { r.lcm(&p) };
        if is_gcd && r.rep.is_one() {
            break;
        }
    }
    (PolyOr::Poly(r), opt)
}

/// `terms_gcd(f, *gens, **args)`.
pub fn terms_gcd(f: &Expr, opt: &Options, deep: bool, clear: bool) -> Expr {
    if f.is_cls(C::Equality) {
        return f.func(
            f.args()
                .iter()
                .map(|a| terms_gcd(a, opt, deep, clear))
                .collect(),
        );
    }
    if f.is_a(Tag::Relational) {
        raise(
            ErrorKind::TypeError,
            format!("Inequalities cannot be used with terms_gcd. Found: {f}"),
        );
    }
    if !f.is_a(Tag::Expr) || f.is_Atom() {
        return f.clone();
    }
    if deep {
        let new = f.func(
            f.args()
                .iter()
                .map(|a| terms_gcd(a, opt, true, clear))
                .collect(),
        );
        let opt = Options {
            expand: Some(false),
            ..opt.clone()
        };
        return terms_gcd(&new, &opt, false, clear);
    }
    let (p, opt) = match poly_from_expr(f, opt) {
        Ok(v) => v,
        Err(e) => return e.0[0].clone(),
    };
    let (j, mut p) = p.terms_gcd();
    // (every domain is a Ring)
    let field = opt.dom().is_field();
    let mut denom = s::one();
    if field {
        (denom, p) = p.clear_denoms(true);
    }
    let (mut coeff, p) = p.primitive();
    if field {
        coeff = ops::div(&coeff, &denom);
    }
    let term = monomial_expr(&j, &p.gens);
    if numbers::equal_valued(&coeff, &s::one()) {
        coeff = s::one();
        if term == s::one() {
            return f.clone();
        }
    }
    let p = p.as_expr();
    if clear {
        return keep_coeff(&coeff, &ops::mul(&term, &p), true, false);
    }
    // base the clearing on the form of the original expression, not
    // the (perhaps) Mul that we have now
    let (coeff, p) = keep_coeff(&coeff, &p, false, false).as_coeff_Mul(false);
    keep_coeff(&coeff, &ops::mul(&term, &p), false, false)
}

// ---------------------------------------------------------------------------
// factoring

/// `sqf` or `factor`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Method {
    Sqf,
    Factor,
}

/// The exponent of a factor: any expression, or a Python int.
#[derive(Clone, PartialEq, Eq)]
pub struct Exp {
    pub value: Expr,
    /// the exponent is an int, no Integer (`f` with multiplicity `k`, no
    /// power of `f` that the expression has)
    pub is_int: bool,
}

/// Factors with their exponents.
type Symbolic = Vec<(PolyOr, Exp)>;

/// `a*b` where either may be a Poly.
fn product(a: PolyOr, b: PolyOr) -> PolyOr {
    match (&a, &b) {
        (PolyOr::Poly(p), PolyOr::Poly(q)) => PolyOr::Poly(p.mul(q)),
        (PolyOr::Expr(x), PolyOr::Expr(y)) => PolyOr::Expr(ops::mul(x, y)),
        (PolyOr::Poly(p), PolyOr::Expr(e)) | (PolyOr::Expr(e), PolyOr::Poly(p)) => {
            let reflected = matches!(a, PolyOr::Expr(_));
            let r = super::poly::binary('*', p, e, reflected);
            match Poly::of(&r) {
                Some(p) => PolyOr::Poly(p.clone()),
                None => PolyOr::Expr(r),
            }
        }
    }
}

/// `_factors_product(factors)`.
fn factors_product(factors: &Symbolic) -> Expr {
    crate::mul::mul(
        factors
            .iter()
            .map(|(f, k)| crate::power::pow(&f.as_expr(), &k.value))
            .collect(),
    )
}

/// `hasattr(e, '_eval_factor')`.
fn has_eval_factor(e: &Expr) -> bool {
    e.is_integral() || e.is_cls(C::Sum)
}

/// `_symbolic_factor_list(expr, opt, method)`.
fn symbolic_factor_list(e: &Expr, opt: &Options, method: Method) -> (Expr, Symbolic) {
    let mut coeff = s::one();
    let mut factors: Symbolic = Vec::new();
    let one = s::one();
    let symbolic = |value: Expr| Exp {
        value,
        is_int: false,
    };
    let args = if Poly::of(e).is_some() {
        vec![e.clone()]
    } else {
        mul_args(e)
    };
    let args = args.into_iter().map(|arg| match has_eval_factor(&arg) {
        true => crate::concrete::eval_factor(&arg),
        false => arg,
    });
    for arg in args {
        let is_expr = arg.is_a(Tag::Expr);
        if arg.is_Number() || is_expr && pure_complex(&arg, false).is_some() {
            coeff = ops::mul(&coeff, &arg);
            continue;
        }
        let (base, exp) = if arg.is_Pow() && !arg.arg(0).is_cls(C::Exp1) {
            let (base, exp) = (arg.arg(0).clone(), arg.arg(1).clone());
            if base.is_Number() && exp.is_Number() {
                coeff = ops::mul(&coeff, &arg);
                continue;
            }
            if base.is_Number() {
                factors.push((PolyOr::Expr(base), symbolic(exp)));
                continue;
            }
            (base, exp)
        } else {
            (arg.clone(), one.clone())
        };
        let poly = match poly_from_expr(&base, opt) {
            Ok((p, _)) => p,
            Err(e) => {
                factors.push((PolyOr::Expr(e.0[0].clone()), symbolic(exp)));
                continue;
            }
        };
        let (c, own) = match method {
            Method::Sqf => poly.sqf_list(false),
            Method::Factor => poly.factor_list(),
        };
        let mut own: Symbolic = own
            .into_iter()
            .map(|(f, k)| {
                (
                    PolyOr::Poly(f),
                    Exp {
                        value: Expr::integer(k),
                        is_int: true,
                    },
                )
            })
            .collect();
        if c != one {
            if exp.is_Integer() {
                coeff = ops::mul(&coeff, &ops::pow(&c, &exp));
            } else if c.is_positive() == Some(true) {
                factors.push((PolyOr::Expr(c), symbolic(exp.clone())));
            } else {
                own.push((PolyOr::Expr(c), symbolic(one.clone())));
            }
        }
        if exp == one {
            factors.extend(own);
        } else if exp.is_integer() == Some(true) {
            factors.extend(
                own.into_iter()
                    .map(|(f, k)| (f, symbolic(ops::mul(&k.value, &exp)))),
            );
        } else {
            let mut other = Vec::new();
            for (f, k) in own {
                if f.as_expr().is_positive() == Some(true) {
                    factors.push((f, symbolic(ops::mul(&k.value, &exp))));
                } else {
                    other.push((f, k));
                }
            }
            factors.push((PolyOr::Expr(factors_product(&other)), symbolic(exp)));
        }
    }
    if method == Method::Sqf {
        let mut by_exp: Symbolic = Vec::new();
        for (f, k) in factors {
            match by_exp.iter_mut().find(|(_, i)| i.value == k.value) {
                Some(slot) => slot.0 = product(slot.0.clone(), f),
                None => by_exp.push((f, k)),
            }
        }
        factors = by_exp;
    }
    // collect duplicates
    let mut rv: Symbolic = Vec::new();
    for (f, k) in factors {
        match rv.iter_mut().find(|(g, _)| *g == f) {
            Some((_, n)) => {
                n.value = ops::add(&n.value, &k.value);
                n.is_int &= k.is_int;
            }
            None => rv.push((f, k)),
        }
    }
    (coeff, rv)
}

/// `_symbolic_factor(expr, opt, method)`.
fn symbolic_factor(e: &Expr, opt: &Options, method: Method) -> Expr {
    if e.is_a(Tag::Expr) {
        if has_eval_factor(e) {
            return crate::concrete::eval_factor(e);
        }
        let e = together(e, false, opt.fraction.unwrap_or(true));
        let (c, v) = symbolic_factor_list(&e, opt, method);
        keep_coeff(&c, &factors_product(&v), true, false)
    } else if e.args().is_empty() {
        e.clone()
    } else {
        e.func(
            e.args()
                .iter()
                .map(|a| symbolic_factor(a, opt, method))
                .collect(),
        )
    }
}

/// `_sorted_factors(factors, method)`.
fn sorted_factors(v: &mut [(Poly, Exp)], method: Method) {
    let less = |a: &(Poly, Exp), b: &(Poly, Exp)| -> bool {
        let exp = |x: &(Poly, Exp), y: &(Poly, Exp)| {
            if x.1.value == y.1.value {
                Ordering::Equal
            } else if ops::lt(&x.1.value, &y.1.value).truthy() {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        };
        let (p, q) = (&a.0, &b.0);
        let len = p.rep.rep.len().cmp(&q.rep.rep.len());
        let gens = p.gens.len().cmp(&q.gens.len());
        let first = match method {
            Method::Sqf => exp(a, b).then(len).then(gens),
            Method::Factor => len.then(gens).then_with(|| exp(a, b)),
        };
        first
            .then_with(|| domains::name(p.dom()).cmp(&domains::name(q.dom())))
            .then_with(|| cmp_nested(p.dom(), &p.rep.rep, &q.rep.rep))
            .is_lt()
    };
    crate::compare::py_sort_by(v, |a, b| less(a, b));
}

/// What `factor_list` and `sqf_list` give; the last part only with `frac`.
pub struct FactorLists {
    pub coeff: Expr,
    pub numer: Vec<(Poly, Exp)>,
    pub denom: Vec<(Poly, Exp)>,
    pub opt: Options,
}

/// `_generic_factor_list(expr, gens, args, method)`.
pub fn generic_factor_list(e: &Expr, opt: &Options, method: Method) -> FactorLists {
    let (numer, denom) = if Poly::of(e).is_some() {
        (e.clone(), s::one())
    } else if e.is_a(Tag::Expr) {
        together(e, false, true).as_numer_denom()
    } else {
        polynomial_error(format!("a polynomial expected, got {e}"))
    };
    let (cp, fp) = symbolic_factor_list(&numer, opt, method);
    let (cq, fq) = symbolic_factor_list(&denom, opt, method);
    if !fq.is_empty() && opt.frac != Some(true) {
        polynomial_error(format!("a polynomial expected, got {e}"));
    }
    let expanding = Options {
        expand: Some(true),
        ..opt.clone()
    };
    let polys = |v: Symbolic| -> Vec<(Poly, Exp)> {
        let mut v: Vec<(Poly, Exp)> = v
            .into_iter()
            .map(|(f, k)| match f {
                PolyOr::Poly(p) => (p, k),
                PolyOr::Expr(e) => match poly_from_expr(&e, &expanding) {
                    Ok((p, _)) => (p, k),
                    Err(e) => e.raise(),
                },
            })
            .collect();
        sorted_factors(&mut v, method);
        v
    };
    FactorLists {
        numer: polys(fp),
        denom: polys(fq),
        coeff: ops::div(&cp, &cq),
        opt: Options {
            // (_poly_from_expr says so in the options it is given)
            polys: opt.polys.or(Poly::of(e).map(|_| true)),
            ..opt.clone()
        },
    }
}

/// `_generic_factor(expr, gens, args, method)`.
pub fn generic_factor(e: &Expr, opt: &Options, method: Method) -> Expr {
    symbolic_factor(e, opt, method)
}

/// `factor(f, *gens, **args)`.
pub fn factor_with(f: &Expr, opt: &Options) -> Expr {
    match catch_any(&[ErrorKind::PolynomialError], || {
        generic_factor(f, opt, Method::Factor)
    }) {
        Ok(r) => r,
        Err(_) if f.is_commutative() != Some(true) => factor_nc(f),
        Err(e) => reraise(e),
    }
}

/// `factor(f)`.
pub fn factor(f: &Expr) -> Expr {
    // (Simplification tries the same rules on the same expression many times,
    // and each asks for its factors. Wang's algorithm may take numbers from
    // the generator that all of SymPy shares. They change the way to the
    // factors only, but if the program has seeded it, the next numbers must
    // be the ones that it gets in SymPy.)
    let place = || crate::ctx::with_nt(|nt| nt.rng.position());
    let first = place();
    memo::of_one_if(
        memo::Call::Factor,
        f,
        |f| factor_with(f, &Options::default()),
        || place() == first || !crate::ctx::with_nt(|nt| nt.seeded),
    )
}

/// `factor(f, *gens, deep=True, **args)`.
pub fn factor_deep(f: &Expr, opt: &Options) -> Expr {
    let factored = |e: &Expr| e.is_Mul() || e.is_Pow();
    let f = crate::traversal::bottom_up(
        f,
        &|e| {
            let r = factor_with(e, opt);
            if factored(&r) { r } else { e.clone() }
        },
        false,
    );
    let mut partials = PyDict::new();
    let types = [
        crate::basic::Pattern::Class(C::Mul),
        crate::basic::Pattern::Class(C::Add),
    ];
    for p in crate::basic::atoms(&f, &types) {
        let r = factor_with(&p, opt);
        if factored(&r) && r != p {
            partials.insert(p, r);
        }
    }
    f.xreplace(&partials)
}

// ---------------------------------------------------------------------------
// cancel

/// `sring(exprs, *symbols, **options)`.
pub fn sring(exprs: &[Expr], opt: &Options) -> (Arc<PolyRing>, Vec<PolyElem>, Options) {
    let (reps, mut opt) = parallel_dict_from_expr(exprs, opt);
    let all: Vec<Expr> = reps
        .iter()
        .flat_map(|r| r.iter().map(|(_, c)| c.clone()))
        .collect();
    let coeffs: Vec<El> = match &opt.domain {
        Some(d) => all.iter().map(|c| convert_expr(d, c)).collect(),
        None => {
            let (d, v) = construct_domain(&all, &opt);
            opt.domain = Some(d);
            v
        }
    };
    let ring = PolyRing::new(wrap_all(&opt.gens), opt.dom().clone(), opt.order());
    let mut coeffs = coeffs.into_iter();
    let polys = reps
        .iter()
        .map(|r| ring.from_terms(r.keys().cloned().zip(coeffs.by_ref())))
        .collect();
    (ring, polys, opt)
}

pub fn has_piecewise(e: &Expr) -> bool {
    crate::basic::has(e, &[crate::basic::Pattern::Class(C::Piecewise)])
}

/// `F.cancel(G)` in the ring of both; `None` if there are no generators.
fn cancel_in_ring(p: &Expr, q: &Expr, opt: &Options) -> Option<(Expr, Expr, Vec<Expr>)> {
    let (ring, v, opt) = sring(&[p.clone(), q.clone()], opt);
    if ring.symbols.is_empty() {
        return None;
    }
    let (p, q) = v[0].cancel(&v[1]);
    Some((
        poly_as_expr(&p, Some(&opt.gens)),
        poly_as_expr(&q, Some(&opt.gens)),
        opt.gens,
    ))
}

/// `cancel(f)`.
pub fn cancel(f: &Expr) -> Expr {
    memo::of_one(memo::Call::Cancel, f, |f| {
        super::ratfunc::cancel(f).unwrap_or_else(|| cancel_with(f, &Options::default(), true))
    })
}

/// `cancel(f, *gens, _signsimp=signsimp, **args)`, for an `f` that is no
/// Tuple.
pub fn cancel_with(f: &Expr, opt: &Options, signsimp: bool) -> Expr {
    let f = if signsimp {
        crate::simplify::signsimp(f, None)
    } else {
        f.clone()
    };
    if f.is_Number() || f.is_a(Tag::Relational) || !f.is_a(Tag::Expr) {
        return f;
    }
    let f = factor_terms(&f, true, false, false, true);
    let (p, q) = f.as_numer_denom();
    let tried = catch_any(&[ErrorKind::PolynomialError], || {
        if has_piecewise(&f) {
            polynomial_error("");
        }
        cancel_in_ring(&p, &q, opt)
    });
    match tried {
        Ok(None) => expand(&f),
        Ok(Some((p, q, _))) => ops::mul(&s::one(), &ops::div(&p, &q)),
        Err(e) => {
            if f.is_commutative() == Some(true) && !has_piecewise(&f) {
                reraise(e);
            }
            // Handling of noncommutative and/or piecewise expressions
            if f.is_Add() || f.is_Mul() {
                let (c, nc): (Vec<Expr>, Vec<Expr>) = f
                    .args()
                    .iter()
                    .cloned()
                    .partition(|x| x.is_commutative() == Some(true) && !has_piecewise(x));
                let mut args = vec![cancel(&f.func(c))];
                args.extend(nc.iter().map(cancel));
                return f.func(args);
            }
            cancel_parts(&f)
        }
    }
}

/// `f` with each part of it that `cancel` can handle cancelled.
pub fn cancel_parts(f: &Expr) -> Expr {
    let mut reps = PyDict::new();
    let mut pot = crate::traversal::preorder_traversal(f, crate::traversal::Keys::None);
    pot.next();
    while let Some(e) = pot.next() {
        if e.is_a(Tag::BooleanAtom) || !e.is_a(Tag::Expr) {
            continue;
        }
        if let Ok(c) = catch_any(&[ErrorKind::NotImplementedError], || cancel(&e)) {
            reps.insert(e, c);
            crate::traversal::PreorderTraversal::skip(&mut pot); // this was handled successfully
        }
    }
    f.xreplace(&reps)
}

/// `cancel((p, q), *gens, **args)`: `(1, P, Q)`, the generators found,
/// and whether there are any.
pub fn cancel_pair(p: &Expr, q: &Expr, opt: &Options) -> ((Expr, Expr, Expr, Vec<Expr>), bool) {
    let e = |x: &Expr| Poly::of(x).map_or_else(|| x.clone(), Poly::as_expr);
    let (p, q) = (e(p), e(q));
    if has_piecewise(&p) || has_piecewise(&q) {
        not_ported("cancel of a Tuple with a Piecewise");
    }
    match cancel_in_ring(&p, &q, opt) {
        None => ((s::one(), p, q, vec![]), false),
        Some((p, q, gens)) => ((s::one(), p, q, gens), true),
    }
}

// ---------------------------------------------------------------------------
// reduced

/// `reduced(f, G, *gens, **args)`.
pub fn reduced(f: &Expr, g: &[Expr], opt: &Options) -> Polified<(Vec<Poly>, Poly, Options)> {
    let mut all = vec![f.clone()];
    all.extend(g.iter().cloned());
    let (polys, opt) = parallel_poly_from_expr(&all, opt)?;
    let domain = opt.dom().clone();
    let up = opt.auto() && !domain.is_field();
    let dom = if up { domain.get_field() } else { domain };
    let ring = PolyRing::new(wrap_all(&opt.gens), dom.clone(), opt.order());
    let polys: Vec<PolyElem> = polys
        .iter()
        .map(|p| ring.from_dict(&p.rep.to_dict(false), p.dom()))
        .collect();
    let (q, r) = polys[0].div_list(&polys[1..]);
    let back = |p: &PolyElem| Poly::from_terms(p.d.clone(), &dom, &opt.gens);
    let (mut q, mut r): (Vec<Poly>, Poly) = (q.iter().map(back).collect(), back(&r));
    if up
        && let Ok((a, b)) = catch_any(&[ErrorKind::CoercionFailed], || {
            (q.iter().map(Poly::to_ring).collect(), r.to_ring())
        })
    {
        (q, r) = (a, b);
    }
    Ok((q, r, opt))
}

/// `ratsimp(expr)` (`sympy.simplify.ratsimp`).
pub fn ratsimp(e: &Expr) -> Expr {
    let (f, g) = cancel(e).as_numer_denom();
    let opt = Options {
        field: Some(true),
        expand: Some(false),
        ..Options::default()
    };
    match reduced(&f, std::slice::from_ref(&g), &opt.done()) {
        Err(_) => ops::div(&f, &g),
        Ok((q, r, _)) => {
            let q = crate::add::add(q.iter().map(Poly::as_expr).collect());
            ops::add(&q, &cancel(&ops::div(&r.as_expr(), &g)))
        }
    }
}

/// `poly(expr, *gens, **args)`.
pub fn poly(e: &Expr, opt: &Options) -> Poly {
    let mut terms = Vec::new();
    let mut poly_terms: Vec<Poly> = Vec::new();
    for term in domains::add_args(e) {
        let mut factors = Vec::new();
        let mut poly_factors: Vec<Poly> = Vec::new();
        for f in mul_args(&term) {
            if f.is_Add() {
                poly_factors.push(poly(&f, opt));
            } else if f.is_Pow()
                && f.arg(0).is_Add()
                && f.arg(1).is_Integer()
                && !f.arg(1).p().is_negative()
            {
                let n = f.arg(1).p().as_i64();
                let n = n.unwrap_or_else(|| not_ported("such a large power of a Poly"));
                poly_factors.push(poly(f.arg(0), opt).pow(n));
            } else {
                factors.push(f);
            }
        }
        let Some(mut p) = poly_factors.into_iter().reduce(|p, f| p.mul(&f)) else {
            terms.push(term);
            continue;
        };
        if !factors.is_empty() {
            let f = crate::mul::mul(factors);
            p = if f.is_Number() {
                as_poly(super::poly::binary('*', &p, &f, false))
            } else {
                p.mul(&Poly::from_expr(&f, opt))
            };
        }
        poly_terms.push(p);
    }
    let result = match poly_terms.into_iter().reduce(|p, t| p.add(&t)) {
        None => Poly::from_expr(e, opt),
        Some(p) if terms.is_empty() => p,
        Some(p) => {
            let t = crate::add::add(terms);
            if t.is_Number() {
                as_poly(super::poly::binary('+', &p, &t, false))
            } else {
                p.add(&Poly::from_expr(&t, opt))
            }
        }
    };
    if opt.gens.is_empty() {
        result.reorder_sorted(opt)
    } else {
        result.reorder(&opt.gens)
    }
}

fn as_poly(e: Expr) -> Poly {
    Poly::of(&e).expect("a Poly").clone()
}

/// The exponents of [`PolyFactors`] as expressions.
pub fn with_exponents(v: PolyFactors) -> Vec<(Poly, Expr)> {
    v.into_iter()
        .map(|(p, k)| (p, Expr::integer(Int::from(k))))
        .collect()
}
