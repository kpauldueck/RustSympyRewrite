//! Calls of `sympy.polys`: the functions of `polytools`, `constructor`,
//! `polyutils` and their neighbours here; classes with methods in
//! `routes_poly` (Poly, DMP) and `routes_domains` (domains, rings).

use rsympy_num::InOrder;
use rsympy_num::Int;
use rsympy_poly::{Dom, El, Order};

use crate::error::{ErrorKind, catch_any, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::polys::constructor::construct_domain;
use crate::polys::domains::{self, to_sympy};
use crate::polys::numberfields as nf;
use crate::polys::options::{self, Keywords, Options};
use crate::polys::partfrac::Apart;
use crate::polys::poly::{Poly, PolyOr};
use crate::polys::polyroots::{self, RootsOptions};
use crate::polys::polytools::{self as pt, Method, Polified};
use crate::polys::polyutils;
use crate::polys::rationaltools::together;
use crate::polys::solvers;
use crate::polys::specialpolys as sp;

use super::eval::{Args, sympify_expr, type_error, type_name};
use super::namespace::NsKind;
use super::polyobj::{convert, elem, monom, monom_obj};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::{self as rd, items};
use super::routes_poly::{self as rp, either, int, node, small};
use super::routes_polyoptions::updated;

/// The class of an entry that has class methods here.
fn poly_class(o: &Obj) -> Option<bool> {
    match o {
        Obj::Entry(e) if e.kind == NsKind::Type => match e.target {
            "sympy.polys.polytools.Poly" => Some(false),
            "sympy.polys.polytools.PurePoly" => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// A class whose methods are called on it.
pub(super) fn is_class(o: &Obj) -> bool {
    poly_class(o).is_some()
}

/// `obj.name`.
pub(super) fn getattr(o: &Obj, name: &str) -> Obj {
    let found = match o {
        Obj::Expr(e) => {
            let found = rp::getattr(e, name);
            if found.is_none() {
                super::calls::check_attribute(e, name);
            }
            found
        }
        Obj::Dmp(p) => rp::dmp_getattr(p, name),
        o => rd::getattr(o, name),
    };
    if let Some(v) = found {
        return v;
    }
    let method = Obj::Method(std::rc::Rc::new((o.clone(), name.to_string())));
    if matches!(o, Obj::Expr(_)) || name.starts_with("__") {
        return method;
    }
    let class = super::polyobj::type_name(o);
    let known = super::generated_attributes::POLYS_ATTRIBUTES
        .iter()
        .find(|(c, ..)| *c == class);
    match known {
        Some((_, methods, _)) if methods.binary_search(&name).is_ok() => method,
        Some((_, _, others)) if others.binary_search(&name).is_err() => raise(
            ErrorKind::AttributeError,
            format!("'{class}' object has no attribute '{name}'"),
        ),
        Some(_) => not_ported(format!("the attribute {class}.{name}")),
        None => method,
    }
}

/// `obj[index]`.
pub(super) fn subscript(o: &Obj, i: &Obj) -> Obj {
    rd::subscript(o, i)
}

/// `obj(*args)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Obj {
    match o {
        Obj::Expr(e) => {
            args.no_more_keywords();
            let eval = Args {
                name: "eval".into(),
                pos: vec![Obj::tuple(args.pos)],
                kw: vec![],
            };
            rp::method(e, "eval", eval)
        }
        o => rd::call_object(o, args),
    }
}

/// `obj.name(*args)`.
pub(super) fn call_method(o: &Obj, name: &str, args: Args) -> Obj {
    if let Some(pure) = poly_class(o) {
        return rp::class_method(pure, name, args);
    }
    match o {
        Obj::Expr(e) => rp::method(e, name, args),
        Obj::Dmp(p) => rp::dmp_method(p, name, args),
        o => rd::call_method(o, name, args),
    }
}

/// One or two polynomials (`N` of them), the generators and the options.
struct Call {
    f: Vec<Expr>,
    opt: Options,
    name: &'static str,
}

impl Call {
    fn new(name: &'static str, n: usize, args: Args, flags: &[&str]) -> Call {
        if args.pos.len() < n {
            type_error(format!("{name}() missing a required positional argument"));
        }
        options::allowed_flags(&args.kw, flags);
        let opt = Options::build(&args.pos[n..], &args.kw);
        Call {
            f: args.pos[..n].iter().map(sympify_expr).collect(),
            opt,
            name,
        }
    }

    fn done<T>(&self, r: Polified<T>) -> T {
        match r {
            Ok(v) => v,
            Err(e) => e.computation_failed(self.name),
        }
    }

    fn one(&self) -> (Poly, Options) {
        self.done(pt::poly_from_expr(&self.f[0], &self.opt))
    }

    fn two(&self) -> (Poly, Poly, Options) {
        self.done(pt::pair_from_expr(&self.f[0], &self.f[1], &self.opt))
    }
}

/// A result: the polynomial, or its expression without `opt.polys`.
fn out(p: Poly, opt: &Options) -> Obj {
    if opt.polys() {
        node(p)
    } else {
        Obj::Expr(p.as_expr())
    }
}

fn out_or(p: &PolyOr, opt: &Options) -> Obj {
    if opt.polys() {
        either(p)
    } else {
        Obj::Expr(p.as_expr())
    }
}

fn outs(v: Vec<Poly>, opt: &Options) -> Obj {
    Obj::list(v.into_iter().map(|p| out(p, opt)).collect())
}

fn tuple(v: impl IntoIterator<Item = Poly>, opt: &Options) -> Obj {
    Obj::tuple(v.into_iter().map(|p| out(p, opt)).collect())
}

fn take(kw: &mut Keywords, name: &str) -> Option<Obj> {
    let i = kw.iter().position(|(k, _)| k == name)?;
    Some(kw.remove(i).1)
}

fn on_two(name: &str, args: Args) -> Obj {
    let auto = matches!(
        name,
        "div" | "rem" | "quo" | "exquo" | "half_gcdex" | "gcdex" | "invert"
    );
    let flags: &[&str] = if auto { &["auto", "polys"] } else { &["polys"] };
    let name: &'static str = NAMES
        .iter()
        .find(|n| **n == name)
        .expect("a function of two polynomials");
    let mut args = args;
    let prs = take(&mut args.kw, "includePRS");
    if prs.is_some() && name != "resultant" && args.pos.len() >= 2 {
        options::allowed_flags(&vec![("includePRS".into(), Obj::None)], &[]);
    }
    let call = Call::new(name, 2, args, flags);
    let found = pt::pair_from_expr(&call.f[0], &call.f[1], &call.opt);
    if let Err(e) = &found {
        let sym = |d: &Dom, v: Vec<El>| {
            let v = v.iter().map(|a| Obj::Expr(to_sympy(d, a))).collect();
            Obj::tuple(v)
        };
        match name {
            "half_gcdex" => {
                return pt::in_domain(name, e, |d, a, b| {
                    let (s, h) = d.half_gcdex(a, b);
                    sym(d, vec![s, h])
                });
            }
            "gcdex" => {
                return pt::in_domain(name, e, |d, a, b| {
                    let (s, t, h) = d.gcdex(a, b);
                    sym(d, vec![s, t, h])
                });
            }
            "cofactors" => {
                return pt::in_domain(name, e, |d, a, b| {
                    let (h, p, q) = d.cofactors(a, b);
                    sym(d, vec![h, p, q])
                });
            }
            "invert" => {
                return pt::in_domain(name, e, |d, a, b| Obj::Expr(to_sympy(d, &d.invert(a, b))));
            }
            _ => {}
        }
    }
    let (f, g, opt) = call.done(found);
    let auto = opt.auto();
    match name {
        "pdiv" => {
            let (q, r) = f.pdiv(&g);
            tuple([q, r], &opt)
        }
        "prem" => out(f.prem(&g), &opt),
        "pquo" => out(f.pquo(&g), &opt),
        "pexquo" => out(f.pexquo(&g), &opt),
        "div" => {
            let (q, r) = f.div(&g, auto);
            tuple([q, r], &opt)
        }
        "rem" => out(f.rem(&g, auto), &opt),
        "quo" => out(f.quo(&g, auto), &opt),
        "exquo" => out(f.exquo(&g, auto), &opt),
        "half_gcdex" => {
            let (s, h) = f.half_gcdex(&g, auto);
            tuple([s, h], &opt)
        }
        "gcdex" => {
            let (s, t, h) = f.gcdex(&g, auto);
            tuple([s, t, h], &opt)
        }
        "invert" => out(f.invert(&g, auto), &opt),
        "subresultants" => outs(f.subresultants(&g), &opt),
        "resultant" if prs.is_some_and(|o| o.truthy()) => {
            let (r, v) = f.resultant_prs(&g);
            Obj::tuple(vec![out_or(&r, &opt), outs(v, &opt)])
        }
        "resultant" => out_or(&f.resultant(&g), &opt),
        "cofactors" => {
            let (h, a, b) = f.cofactors(&g);
            tuple([h, a, b], &opt)
        }
        "compose" => out(f.compose(&g), &opt),
        _ => unreachable!("listed above"),
    }
}

/// The functions of two polynomials.
const NAMES: [&str; 15] = [
    "pdiv",
    "prem",
    "pquo",
    "pexquo",
    "div",
    "rem",
    "quo",
    "exquo",
    "half_gcdex",
    "gcdex",
    "invert",
    "subresultants",
    "resultant",
    "cofactors",
    "compose",
];

/// `gcd(f, g=None, *gens, **args)` and `lcm`; also the `_list` forms.
fn gcd_or_lcm(name: &str, mut args: Args) -> Obj {
    let is_gcd = name.starts_with("gcd");
    let list = name.ends_with("_list");
    let Some(f) = args.pos.first() else {
        type_error(format!("{name}() missing 1 required positional argument"));
    };
    let seq = match f {
        Obj::Set(_) | Obj::Dict(_) => not_ported("the gcd of a set"),
        Obj::Expr(e) if e.is_a(Tag::Set) => not_ported("the gcd of a set"),
        o => items(o),
    };
    if let Some(seq) = seq {
        args.pos.remove(0);
        if !list && matches!(args.pos.first(), Some(Obj::None)) {
            args.pos.remove(0);
        }
        let seq: Vec<Expr> = seq.iter().map(sympify_expr).collect();
        let bare = args.pos.is_empty() && args.kw.is_empty();
        if !bare {
            options::allowed_flags(&args.kw, &["polys"]);
        }
        let opt = Options::build(&args.pos, &args.kw);
        if seq.is_empty() && !bare {
            let own = if is_gcd { s::zero() } else { s::one() };
            if opt.gens.is_empty() {
                raise(
                    ErrorKind::ComputationFailed,
                    format!("{name}() failed without generators"),
                );
            }
            if opt.polys() {
                return node(Poly::from_basic(&own, &opt));
            }
            return Obj::Expr(own);
        }
        if seq.is_empty() && is_gcd {
            // domain.zero, an int
            return int(0);
        }
        let (r, opt) = pt::gcd_or_lcm_list(&seq, &opt, bare, is_gcd);
        return out_or(&r, &opt);
    }
    if list {
        not_ported(format!("{name} of this object"));
    }
    if matches!(args.pos.get(1), None | Some(Obj::None)) {
        type_error(format!(
            "{name}() takes 2 arguments or a sequence of arguments"
        ));
    }
    let call = Call::new(if is_gcd { "gcd" } else { "lcm" }, 2, args, &["polys"]);
    let (r, opt) = if is_gcd {
        pt::gcd(&call.f[0], &call.f[1], &call.opt)
    } else {
        pt::lcm(&call.f[0], &call.f[1], &call.opt)
    };
    match &r {
        PolyOr::Expr(e) => Obj::Expr(e.clone()),
        p => out_or(p, &opt),
    }
}

fn factors(v: Vec<(Poly, pt::Exp)>, opt: &Options) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(p, k)| Obj::tuple(vec![out(p, opt), exponent(k)]))
            .collect(),
    )
}

/// The exponent of a factor as Python holds it.
pub(super) fn exponent(k: pt::Exp) -> Obj {
    match k.is_int {
        true => Obj::Int(k.value.p().clone()),
        false => Obj::Expr(k.value),
    }
}

fn polytools(name: &str, mut args: Args) -> Result<Obj, Args> {
    let x = Obj::Expr;
    Ok(match name {
        "Poly" | "PurePoly" => rp::new(name == "PurePoly", &args),
        n if NAMES.contains(&n) => on_two(n, args),
        "gcd" | "lcm" | "gcd_list" | "lcm_list" => gcd_or_lcm(name, args),
        "degree" => {
            let [f, g] = args.bind(["f", "gen"], 1);
            let f = f.map(|f| Obj::Expr(super::eval::sympify_strict(&f)));
            let g = g.map_or_else(|| Expr::integer(0), |g| sympify_expr(&g));
            x(pt::degree(&sympify_expr(&f.expect("required")), &g))
        }
        "total_degree" => {
            args.no_more_keywords();
            if let Some(o @ (Obj::Tuple(_) | Obj::List(_) | Obj::Str(_))) = args.pos.first() {
                raise(
                    ErrorKind::AttributeError,
                    format!("{o:?} has no attribute 'is_Poly'"),
                );
            }
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            let Some((f, gens)) = v.split_first() else {
                type_error("total_degree() missing 1 required positional argument: 'f'");
            };
            x(Expr::integer(pt::total_degree(f, gens)))
        }
        "degree_list" => {
            let (f, _) = Call::new("degree_list", 1, args, &["polys"]).one();
            Obj::tuple(
                f.rep
                    .degree_list()
                    .into_iter()
                    .map(|d| {
                        if d < 0 {
                            // Integer(float('-inf'))
                            raise(
                                ErrorKind::OverflowError,
                                "cannot convert float infinity to integer",
                            );
                        }
                        x(Expr::integer(d))
                    })
                    .collect(),
            )
        }
        "LC" | "LM" | "LT" => {
            let name = match name {
                "LC" => "LC",
                "LM" => "LM",
                _ => "LT",
            };
            let (f, opt) = Call::new(name, 1, args, &["polys"]).one();
            let (m, c) = f.terms(Some(&opt.order())).swap_remove(0);
            x(match name {
                "LC" => c,
                "LM" => pt::monomial_expr(&m, &f.gens),
                _ => crate::ops::mul(&c, &pt::monomial_expr(&m, &f.gens)),
            })
        }
        "discriminant" => {
            let (f, opt) = Call::new("discriminant", 1, args, &["polys"]).one();
            out_or(&f.discriminant(), &opt)
        }
        "trunc" => {
            if args.pos.len() < 2 {
                type_error("trunc() missing 1 required positional argument");
            }
            let p = x(sympify_expr(&args.pos.remove(1)));
            let (f, opt) = Call::new("trunc", 1, args, &["auto", "polys"]).one();
            out(f.per(f.rep.trunc(&convert(f.dom(), &p))), &opt)
        }
        "monic" => {
            let (f, opt) = Call::new("monic", 1, args, &["auto", "polys"]).one();
            out(f.monic(opt.auto()), &opt)
        }
        "content" => {
            let (f, _) = Call::new("content", 1, args, &["polys"]).one();
            x(f.content())
        }
        "primitive" => {
            let (f, opt) = Call::new("primitive", 1, args, &["polys"]).one();
            let (c, f) = f.primitive();
            Obj::tuple(vec![x(c), out(f, &opt)])
        }
        "decompose" => {
            let (f, opt) = Call::new("decompose", 1, args, &["polys"]).one();
            outs(f.decompose(), &opt)
        }
        "gff_list" => {
            let (f, opt) = Call::new("gff_list", 1, args, &["polys"]).one();
            Obj::list(
                f.gff_list()
                    .into_iter()
                    .map(|(g, k)| Obj::tuple(vec![out(g, &opt), int(k)]))
                    .collect(),
            )
        }
        "gff" => raise(ErrorKind::NotImplementedError, "symbolic falling factorial"),
        "sqf_norm" => {
            let (f, opt) = Call::new("sqf_norm", 1, args, &["polys"]).one();
            let (s, g, r) = f.sqf_norm();
            let s = s.into_iter().map(|i| x(Expr::integer(i))).collect();
            Obj::tuple(vec![Obj::list(s), out(g, &opt), out(r, &opt)])
        }
        "sqf_part" => {
            let (f, opt) = Call::new("sqf_part", 1, args, &["polys"]).one();
            out(f.sqf_part(), &opt)
        }
        "sqf_list" | "factor_list" => {
            options::allowed_flags(&args.kw, &["frac", "polys"]);
            let Some((f, gens)) = args.pos.split_first() else {
                type_error(format!(
                    "{name}() missing 1 required positional argument: 'f'"
                ));
            };
            let opt = Options::build(gens, &args.kw);
            let method = if name == "sqf_list" {
                Method::Sqf
            } else {
                Method::Factor
            };
            let v = pt::generic_factor_list(&sympify_expr(f), &opt, method);
            let mut r = vec![x(v.coeff), factors(v.numer, &v.opt)];
            if v.opt.frac == Some(true) {
                r.push(factors(v.denom, &v.opt));
            }
            Obj::tuple(r)
        }
        "sqf" | "factor" => {
            let deep = name == "factor" && flag(args.take("deep"), false);
            let fraction = flag(args.take("fraction"), true);
            options::allowed_flags(&args.kw, &[]);
            let Some((f, gens)) = args.pos.split_first() else {
                type_error(format!(
                    "{name}() missing 1 required positional argument: 'f'"
                ));
            };
            let mut opt = Options::build(gens, &args.kw);
            opt.fraction = Some(fraction);
            let f = match super::eval::sympify(f) {
                Obj::List(v) if !deep => {
                    // expr.__class__([_symbolic_factor(arg, opt, method) for arg in expr])
                    let method = if name == "sqf" {
                        Method::Sqf
                    } else {
                        Method::Factor
                    };
                    let v = v.borrow();
                    let each = v.iter().map(|e| match e {
                        Obj::Expr(e) => x(pt::generic_factor(e, &opt, method)),
                        _ => not_ported("factoring this object"),
                    });
                    return Ok(Obj::list(each.collect()));
                }
                Obj::Expr(e) => e,
                _ => not_ported("factoring this object"),
            };
            x(if name == "sqf" {
                pt::generic_factor(&f, &opt, Method::Sqf)
            } else if deep {
                pt::factor_deep(&f, &opt)
            } else {
                pt::factor_with(&f, &opt)
            })
        }
        "terms_gcd" => {
            let given = args.take("deep");
            let deep = flag(given.clone(), false);
            if let (false, Some(v)) = (deep, given) {
                // (SymPy pops `deep` only when it is true: poly_from_expr
                // then refuses it as an option)
                args.kw.push(("deep".into(), v));
            }
            let clear = flag(args.take("clear"), true);
            let Some((f, gens)) = args.pos.split_first() else {
                type_error("terms_gcd() missing 1 required positional argument: 'f'");
            };
            let f = sympify_expr(f);
            let opt = || {
                options::allowed_flags(&args.kw, &["polys"]);
                Options::build(gens, &args.kw)
            };
            if f.is_a(Tag::Relational) || (f.is_a(Tag::Expr) && !f.is_Atom()) {
                x(pt::terms_gcd(&f, &opt(), deep, clear))
            } else {
                x(f)
            }
        }
        "cancel" => {
            let signsimp = flag(args.take("_signsimp"), true);
            options::allowed_flags(&args.kw, &["polys"]);
            let Some((f, gens)) = args.pos.split_first() else {
                type_error("cancel() missing 1 required positional argument: 'f'");
            };
            let f = sympify_expr(f);
            if !f.is_cls(C::Tuple) {
                let f = if signsimp {
                    crate::simplify::signsimp(&f, None)
                } else {
                    f
                };
                if f.is_Number() || f.is_a(Tag::Relational) || !f.is_a(Tag::Expr) {
                    return Ok(x(f)); // the options are not looked at
                }
                // (nor for a Piecewise)
                let opt = if pt::has_piecewise(&f) {
                    Options::default()
                } else {
                    Options::build(gens, &args.kw)
                };
                return Ok(x(pt::cancel_with(&f, &opt, false)));
            }
            cancel_pair(&f, gens, &args.kw, signsimp)
        }
        "reduced" => {
            options::allowed_flags(&args.kw, &["polys", "auto"]);
            if args.pos.len() < 2 {
                type_error("reduced() missing 1 required positional argument");
            }
            let f = sympify_expr(&args.pos[0]);
            let g: Vec<Expr> = items(&args.pos[1])
                .unwrap_or_else(|| not_ported("reduced by this object"))
                .iter()
                .map(sympify_expr)
                .collect();
            let opt = Options::build(&args.pos[2..], &args.kw);
            match pt::reduced(&f, &g, &opt) {
                Ok((q, r, opt)) => Obj::tuple(vec![outs(q, &opt), out(r, &opt)]),
                Err(e) => e.computation_failed("reduced"),
            }
        }
        "poly_from_expr" | "parallel_poly_from_expr" => {
            let Some((f, gens)) = args.pos.split_first() else {
                type_error(format!("{name}() missing 1 required positional argument"));
            };
            let opt = Options::build(gens, &args.kw);
            if name == "poly_from_expr" {
                match pt::poly_from_expr(&sympify_expr(f), &opt) {
                    Ok((p, opt)) => Obj::tuple(vec![node(p), updated(gens, &args.kw, &opt)]),
                    Err(e) => e.raise(),
                }
            } else {
                let v: Vec<Expr> = items(f)
                    .unwrap_or_else(|| not_ported("expressions of this type"))
                    .iter()
                    .map(sympify_expr)
                    .collect();
                match pt::parallel_poly_from_expr(&v, &opt) {
                    Ok((v, opt)) => {
                        let v = v.into_iter().map(node).collect();
                        Obj::tuple(vec![Obj::list(v), updated(gens, &args.kw, &opt)])
                    }
                    Err(e) => e.raise(),
                }
            }
        }
        "poly" => {
            options::allowed_flags(&args.kw, &[]);
            let Some((f, gens)) = args.pos.split_first() else {
                type_error("poly() missing 1 required positional argument: 'expr'");
            };
            let mut kw = args.kw.clone();
            if !kw.iter().any(|(k, _)| k == "expand") {
                kw.push(("expand".into(), Obj::Bool(false)));
            }
            let f = sympify_expr(f);
            if let Some(p) = Poly::of(&f) {
                return Ok(node(Poly::from_poly(p, &Options::build(gens, &args.kw))));
            }
            let opt = Options::build(gens, &kw);
            if !f.is_a(Tag::Expr) && !f.is_cls(C::Equality) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'expand'", f.class_name()),
                );
            }
            node(pt::poly(&f, &opt))
        }
        "nroots" => {
            let [f, n, steps, cleanup] = args.bind(["f", "n", "maxsteps", "cleanup"], 1);
            let f = sympify_expr(&f.expect("required"));
            let p = match Poly::of(&f) {
                Some(p) => p.clone(),
                None => {
                    // (greedy=False)
                    let kw = vec![("greedy".to_string(), Obj::Bool(false))];
                    let made = || Poly::from_basic(&f, &Options::build(&[], &kw));
                    let Some(p) = catch_kind(ErrorKind::GeneratorsNeeded, made) else {
                        polyutils::polynomial_error(format!(
                            "Cannot compute numerical roots of {f}, not a polynomial"
                        ));
                    };
                    if !p.gens[0].is_Symbol() {
                        polyutils::polynomial_error("generator must be a Symbol");
                    }
                    p
                }
            };
            super::routes_poly::numerical_roots(&p, [n, steps, cleanup])
        }
        "ground_roots" | "nth_power_roots_poly" => {
            let n = (name == "nth_power_roots_poly").then(|| {
                if args.pos.len() < 2 {
                    type_error("nth_power_roots_poly() missing 1 required positional argument");
                }
                args.pos.remove(1)
            });
            let short = if n.is_some() {
                "nth_power_roots_poly"
            } else {
                "ground_roots"
            };
            let call = Call::new(short, 1, args, &[]);
            let (f, opt) = call.one();
            if Poly::of(&call.f[0]).is_none() && !f.gens[0].is_Symbol() {
                polyutils::polynomial_error("generator must be a Symbol");
            }
            match n {
                None => rp::ground_roots(&f),
                Some(n) => out(rp::nth_power_roots_poly(&f, &n), &opt),
            }
        }
        _ => return Err(args),
    })
}

/// `cancel((p, q), *gens, **args)`.
fn cancel_pair(f: &Expr, gens: &[Obj], kw: &Keywords, signsimp: bool) -> Obj {
    let f = if signsimp {
        crate::simplify::signsimp(f, None)
    } else {
        f.clone()
    };
    let [p, q] = f.args() else {
        raise(ErrorKind::ValueError, format!("unexpected argument: {f}"))
    };
    let opt = Options::build(gens, kw);
    let mut polys = opt.polys;
    let mut own: Keywords = vec![];
    if let (Some(a), Some(_)) = (Poly::of(p), Poly::of(q)) {
        let gens = a.gens.iter().cloned().map(Obj::Expr).collect();
        own.push(("gens".into(), Obj::tuple(gens)));
        own.push(("domain".into(), Obj::Domain(a.dom().clone())));
        polys = Some(polys.unwrap_or(true));
    }
    if !f
        .args()
        .iter()
        .all(|a| a.is_a(Tag::Expr) || Poly::of(a).is_some())
    {
        raise(ErrorKind::AttributeError, "no attribute 'as_expr'");
    }
    let ((c, p, q, symbols), found) = if f.is_commutative() == Some(true) {
        pt::cancel_pair(p, q, &opt)
    } else {
        match catch_any(&[ErrorKind::PolynomialError], || {
            pt::cancel_pair(p, q, &opt)
        }) {
            Ok(r) => r,
            Err(_) => return Obj::Expr(pt::cancel_parts(&f)),
        }
    };
    let x = Obj::Expr;
    if !found {
        // `return S.One, p, q`
        return Obj::tuple(vec![x(c), x(p), x(q)]);
    }
    if polys != Some(true) {
        return Obj::tuple(vec![int(1), x(p), x(q)]);
    }
    if own.is_empty() {
        let gens = symbols.into_iter().map(Obj::Expr).collect();
        own.push(("gens".into(), Obj::tuple(gens)));
    }
    own.push(("polys".into(), Obj::Bool(true)));
    let poly = |e: Expr| {
        let mut pos = vec![x(e)];
        pos.extend(gens.iter().cloned());
        rp::new(
            false,
            &Args {
                name: "Poly".into(),
                pos,
                kw: own.clone(),
            },
        )
    };
    Obj::tuple(vec![int(1), poly(p), poly(q)])
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(v.into())))
}

fn rep_obj(r: &polyutils::Rep) -> Obj {
    let v = r
        .iter()
        .map(|(m, c)| (monom_obj(m), Obj::Expr(c.clone())))
        .collect();
    dict(v)
}

fn gens_obj(v: &[Expr]) -> Obj {
    Obj::tuple(v.iter().cloned().map(Obj::Expr).collect())
}

/// The other functions around `polytools`.
fn others(target: &str, mut args: Args) -> Result<Obj, Args> {
    let list = |o: &Obj| -> Vec<Expr> {
        items(o)
            .unwrap_or_else(|| not_ported(format!("a {} here", type_name(o))))
            .iter()
            .map(sympify_expr)
            .collect()
    };
    Ok(match target {
        "constructor.construct_domain" => {
            let Some(obj) = args.pos.first().cloned() else {
                type_error("construct_domain() missing 1 required positional argument: 'obj'");
            };
            if args.pos.len() > 1 {
                type_error("construct_domain() takes 1 positional argument");
            }
            let opt = Options::build(&[], &args.kw);
            let obj = match &obj {
                Obj::Set(_) | Obj::FrozenSet(_) => Obj::list(super::dispatch::iterate(&obj)),
                _ => obj,
            };
            match &obj {
                Obj::Dict(d) => {
                    let d = d.borrow();
                    let v: Vec<Expr> = d.iter().map(|(_, c)| sympify_expr(c)).collect();
                    let (k, v) = construct_domain(&v, &opt);
                    let v = d
                        .iter()
                        .zip(v)
                        .map(|((m, _), c)| (m.clone(), elem(&k, c)))
                        .collect();
                    let v = dict(v);
                    Obj::tuple(vec![Obj::Domain(k), v])
                }
                o => match items(o) {
                    Some(_) => {
                        let (k, v) = construct_domain(&list(o), &opt);
                        let v = v.into_iter().map(|c| elem(&k, c)).collect();
                        Obj::tuple(vec![Obj::Domain(k), Obj::list(v)])
                    }
                    None => {
                        let (k, mut v) = construct_domain(&[sympify_expr(o)], &opt);
                        let c = elem(&k, v.remove(0));
                        Obj::tuple(vec![Obj::Domain(k), c])
                    }
                },
            }
        }
        t if t.starts_with("specialpolys.")
            || t.starts_with("orthopolys.")
            || t.starts_with("appellseqs.") =>
        {
            return special(t.split_once('.').expect("a dot").1, args);
        }
        "partfrac.apart" => {
            let full = flag(args.take("full"), false);
            let by_name = args.take("x");
            options::allowed_flags(&args.kw, &[]);
            let mut pos = args.pos.into_iter();
            let f = pos.next().unwrap_or_else(|| {
                type_error("apart() missing 1 required positional argument: 'f'")
            });
            let matrix = super::matobj::matrix(&f);
            let f = sympify_expr(&f);
            let x = pos.next().or(by_name).filter(|x| !matches!(x, Obj::None));
            let full = pos.next().map_or(full, |o| o.truthy());
            let a = Apart {
                x,
                full,
                options: args.kw,
            };
            // @xthreaded
            if let Some(m) = matrix {
                return Ok(super::matobj::wrap(m.applyfunc(&mut |e| a.apart(e))));
            }
            Obj::Expr(a.apart(&f))
        }
        "numberfields.minpoly.minimal_polynomial" | "numberfields.minpoly.minpoly" => {
            let [ex, x, compose, p, domain] =
                args.bind(["ex", "x", "compose", "polys", "domain"], 1);
            let ex = sympify_expr(&ex.expect("required"));
            let x = given(x).map(|x| sympify_expr(&x));
            let pure = x.is_none();
            let x = x.unwrap_or_else(|| crate::symbol::dummy(Some("x"), &[]));
            let k = given(domain).map(|d| options::domain(&d));
            let compose = flag(compose, true);
            if flag(p, false) {
                let p = nf::minimal_poly(&ex, &x, compose, k.as_ref());
                node(Poly { pure, ..p })
            } else {
                Obj::Expr(nf::minimal_polynomial(&ex, &x, compose, k.as_ref()))
            }
        }
        "numberfields.minpoly._choose_factor" if args.pos.len() == 3 && args.kw.is_empty() => {
            let factors = super::routes_domains::items(&args.pos[0]);
            let factors = factors.unwrap_or_else(|| type_error("a list expected"));
            let factors: Vec<Poly> = (factors.iter())
                .map(|f| match f {
                    Obj::Expr(f) if Poly::of(f).is_some() => Poly::of(f).expect("a Poly").clone(),
                    _ => not_ported("_choose_factor of other factors"),
                })
                .collect();
            let (x, v) = (sympify_expr(&args.pos[1]), sympify_expr(&args.pos[2]));
            node(nf::choose_factor(&factors, &x, &v, &Dom::QQ))
        }
        "numberfields.minpoly._separate_sq" => {
            let [p] = args.bind(["p"], 1);
            let p = sympify_expr(&p.expect("required"));
            Obj::Expr(nf::separate_sq(&p).unwrap_or(p))
        }
        "numberfields.minpoly._minpoly_op_algebraic_element"
            if args.pos.len() == 5 && args.kw.is_empty() =>
        {
            let op = match &args.pos[0] {
                Obj::Entry(e) if e.target == "sympy.core.add.Add" => nf::Op::Add,
                Obj::Entry(e) if e.target == "sympy.core.mul.Mul" => nf::Op::Mul,
                _ => raise(ErrorKind::NotImplementedError, "option not available"),
            };
            let [a, b, x] = [1, 2, 3].map(|i| sympify_expr(&args.pos[i]));
            let Obj::Domain(dom) = &args.pos[4] else {
                type_error("a Domain expected")
            };
            Obj::Expr(nf::minpoly_op(op, &a, &b, &x, dom, None, None))
        }
        "numberfields.subfield.primitive_element" => {
            let ex = flag(args.take("ex"), false);
            let p = flag(args.take("polys"), false);
            let [exts, x] = args.bind(["extension", "x"], 1);
            let exts = list(&exts.expect("required"));
            let x = given(x).map(|x| sympify_expr(&x));
            let pure = x.is_none();
            let x = x.unwrap_or_else(|| crate::symbol::dummy(Some("x"), &[]));
            let (g, coeffs, h) = if ex {
                let (g, c, h) = nf::primitive_element_ex(&exts, &x);
                (g, c, Some(h))
            } else {
                let (g, c) = nf::primitive_element(&exts, &x);
                (g, c, None)
            };
            let g = if p {
                // with ex the polynomial is not made anew by `cls`
                node(Poly {
                    pure: pure && !ex,
                    ..g
                })
            } else {
                Obj::Expr(g.as_expr())
            };
            let coeffs = Obj::list(coeffs.into_iter().map(int).collect());
            let mut v = vec![g, coeffs];
            if let Some(h) = h {
                let one =
                    |r: Vec<El>| Obj::list(r.into_iter().map(|c| elem(&Dom::QQ, c)).collect());
                v.push(Obj::list(h.into_iter().map(one).collect()));
            }
            Obj::tuple(v)
        }
        "polyroots.roots" => {
            let multiple = flag(args.take("multiple"), false);
            let mut on = |name: &str, default: bool| flag(args.take(name), default);
            let mut o = RootsOptions {
                auto: on("auto", true),
                cubics: on("cubics", true),
                trig: on("trig", false),
                quartics: on("quartics", true),
                quintics: on("quintics", false),
                strict: on("strict", false),
                multiple,
                ..RootsOptions::default()
            };
            o.filter = filter(args.take("filter"));
            let predicate = given(args.take("predicate"));
            let holds = |r: &Expr| {
                let f = predicate.as_ref().expect("given");
                super::eval::call(f, vec![Obj::Expr(r.clone())], vec![]).truthy()
            };
            if predicate.is_some() {
                o.predicate = Some(&holds);
            }
            let [f, gens @ ..] = args.pos.as_slice() else {
                type_error("roots() missing 1 required positional argument: 'f'");
            };
            let v = if let Obj::List(_) = f {
                if !gens.is_empty() {
                    raise(ErrorKind::ValueError, "redundant generators given");
                }
                polyroots::roots_list(&list(f), &o)
            } else {
                o.flags = args.kw;
                // Poly(f, *gens, **flags)
                let f = match super::routes_poly::iterable(f) {
                    None => sympify_expr(f),
                    Some(items) => {
                        // (a generator gives its items once)
                        let f = match f {
                            Obj::Iter(_) => Obj::list(items),
                            f => f.clone(),
                        };
                        let mut pos = vec![f];
                        pos.extend(gens.iter().cloned());
                        let made = || {
                            super::routes_poly::new(
                                false,
                                &Args {
                                    name: "Poly".into(),
                                    pos,
                                    kw: o.flags.clone(),
                                },
                            )
                        };
                        match catch_kind(ErrorKind::GeneratorsNeeded, made) {
                            Some(p) => sympify_expr(&p),
                            None if multiple => return Ok(Obj::list(vec![])),
                            None => return Ok(dict(vec![])),
                        }
                    }
                };
                polyroots::roots(&f, gens, &o)
            };
            if multiple {
                Obj::list(polyroots::multiple(&v).into_iter().map(Obj::Expr).collect())
            } else {
                let v = v.iter();
                dict(v.map(|(r, k)| (Obj::Expr(r.clone()), int(*k))).collect())
            }
        }
        "polyroots.roots_linear"
        | "polyroots.roots_quadratic"
        | "polyroots.roots_cubic"
        | "polyroots.roots_quartic"
        | "polyroots.roots_binomial" => {
            let t = target.rsplit_once('.').expect("a dot").1;
            let (f, trig) = if t == "roots_cubic" {
                let [f, trig] = args.bind(["f", "trig"], 1);
                (f, flag(trig, false))
            } else {
                let [f] = args.bind(["f"], 1);
                (f, false)
            };
            let f = sympify_expr(&f.expect("required"));
            let Some(f) = Poly::of(&f) else {
                not_ported(format!("{t} of an expression"));
            };
            let v = match t {
                "roots_linear" => polyroots::roots_linear(f),
                "roots_quadratic" => polyroots::roots_quadratic(f),
                "roots_cubic" => polyroots::roots_cubic(f, trig),
                "roots_quartic" => polyroots::roots_quartic(f),
                _ => polyroots::roots_binomial(f),
            };
            Obj::list(v.into_iter().map(Obj::Expr).collect())
        }
        "polyroots.root_factors" => {
            let filter = filter(args.take("filter"));
            let [f, gens @ ..] = args.pos.as_slice() else {
                type_error("root_factors() missing 1 required positional argument: 'f'");
            };
            let f = sympify_expr(f);
            let p = Poly::from_basic(&f, &Options::build(gens, &args.kw));
            let v = polyroots::root_factors(&p, filter);
            let as_poly = Poly::of(&f).is_some();
            let one = |p: Poly| {
                if as_poly {
                    node(p)
                } else {
                    Obj::Expr(p.as_expr())
                }
            };
            Obj::list(v.into_iter().map(one).collect())
        }
        "solvers._solve_lin_sys" | "solvers._solve_lin_sys_component" => {
            let [coeffs, rhs, ring] =
                (args.bind(["eqs_coeffs", "eqs_rhs", "ring"], 3)).map(|v| v.expect("required"));
            let Obj::Ring(ring) = ring else {
                not_ported("_solve_lin_sys in this object");
            };
            let given = ring;
            let ring = match given.domain.is_field() {
                true => given.clone(),
                false => given.with_domain(given.domain.get_field()),
            };
            let k = &given.domain;
            let to_field = |p: &rsympy_poly::PolyElem| match k.is_field() {
                true => p.clone(),
                false => p.set_ring(&ring),
            };
            let ground = |c: &Obj| match super::polyobj::own_domain(c) {
                Some((d, c)) if d == *k => c,
                // (zero and one of the ring)
                Some((_, El::Poly(c))) if c.is_ground() => {
                    c.d.values().next().cloned().unwrap_or_else(|| k.zero())
                }
                _ => not_ported("a coefficient of another domain"),
            };
            let mut eqs = vec![];
            for (eq, rhs) in super::dispatch::iterate(&coeffs)
                .iter()
                .zip(super::dispatch::iterate(&rhs))
            {
                let Obj::Dict(eq) = eq else {
                    not_ported("an equation of this type");
                };
                let mut sum = given.ground_new(ground(&rhs));
                for (g, c) in eq.borrow().iter() {
                    let g = match g {
                        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
                        _ => not_ported("a generator of this type"),
                    };
                    sum = sum.add(&g.mul_ground(&ground(c)));
                }
                eqs.push(to_field(&sum));
            }
            let Some(mut found) = solvers::solve_lin_sys(&eqs, &ring) else {
                return Ok(Obj::None);
            };
            if target == "solvers._solve_lin_sys_component" {
                // (the rows of all generators, from the last where some are free)
                found.in_order_by_key(|x| x.0);
                if found.len() < ring.ngens() {
                    found.reverse();
                }
            }
            if !k.is_field() && found.len() < ring.ngens() {
                not_ported("the solutions with free generators over a ring that is no field");
            }
            solution(&given, &ring.domain, found, true)
        }
        "solvers.solve_lin_sys" => {
            let [eqs, ring, raw] = args.bind(["eqs", "ring", "_raw"], 2);
            let ring = match ring.expect("required") {
                Obj::Ring(r) | Obj::Domain(Dom::Poly(r)) => r,
                _ => not_ported("solve_lin_sys in this object"),
            };
            let eqs = items(&eqs.expect("required"));
            let eqs: Vec<_> = eqs
                .unwrap_or_else(|| not_ported("solve_lin_sys of this object"))
                .iter()
                .map(|e| match e {
                    Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
                    _ => not_ported("an equation of this type"),
                })
                .collect();
            let raw = flag(raw, true);
            let Some(found) = solvers::solve_lin_sys(&eqs, &ring) else {
                return Ok(Obj::None);
            };
            solution(&ring, &ring.domain, found, raw)
        }
        "rationaltools.together" => {
            let [e, deep, fraction] = args.bind(["expr", "deep", "fraction"], 1);
            let e = sympify_expr(&e.expect("required"));
            Obj::Expr(together(&e, flag(deep, false), flag(fraction, true)))
        }
        "polyutils.dict_from_expr" => {
            let Some(e) = args.pos.first() else {
                return Err(args);
            };
            let e = sympify_expr(e);
            let opt = Options::build(&args.pos[1..], &args.kw);
            let (r, opt) = polyutils::dict_from_expr(&e, &opt);
            Obj::tuple(vec![rep_obj(&r), gens_obj(&opt.gens)])
        }
        "polyutils.parallel_dict_from_expr" => {
            let Some(e) = args.pos.first() else {
                return Err(args);
            };
            let e = list(e);
            let opt = Options::build(&args.pos[1..], &args.kw);
            let (r, opt) = polyutils::parallel_dict_from_expr(&e, &opt);
            Obj::tuple(vec![
                Obj::list(r.iter().map(rep_obj).collect()),
                gens_obj(&opt.gens),
            ])
        }
        "polyutils._sort_gens" => {
            let Some(g) = args.pos.first() else {
                return Err(args);
            };
            let g = match g {
                Obj::Set(v) => v.iter().map(sympify_expr).collect(),
                g => list(g),
            };
            let opt = Options::build(&[], &args.kw);
            gens_obj(&polyutils::sort_gens(&g, &opt))
        }
        "polyutils._unify_gens" => {
            let [f, g] = args.bind(["f_gens", "g_gens"], 2);
            gens_obj(&polyutils::unify_gens(
                &list(&f.expect("required")),
                &list(&g.expect("required")),
            ))
        }
        "rings.vring" => {
            let [symbols, k, order] = args.bind(["symbols", "domain", "order"], 2);
            let args = [symbols, k, order].into_iter().flatten().collect();
            let ring = super::eval::call(
                &super::dispatch::object("sympy.polys.rings.PolyRing", false),
                args,
                vec![],
            );
            // pollute([sym.name for sym in _ring.symbols], _ring.gens)
            super::pyrun::inject_gens(&ring);
            ring
        }
        "solvers.sympy_eqs_to_ring" => {
            let [eqs, symbols] = args.bind(["eqs", "symbols"], 2);
            let (eqs, symbols) = (list(&eqs.expect("required")), symbols.expect("required"));
            let ring = |kw: &[(&str, Obj)]| {
                let kw: Vec<_> = kw.iter().map(|(k, v)| (k.to_string(), v.clone())).collect();
                pt::sring(&eqs, &Options::build(std::slice::from_ref(&symbols), &kw))
            };
            let yes = Obj::Bool(true);
            let made = crate::error::catch_any(&[ErrorKind::NotInvertible], || {
                ring(&[("field", yes.clone()), ("extension", yes.clone())])
            });
            // (https://github.com/sympy/sympy/issues/18874)
            let (r, polys, _) = made.unwrap_or_else(|_| {
                ring(&[("domain", Obj::Domain(crate::polys::domains::ex_domain()))])
            });
            let polys = polys.into_iter().map(super::polyobj::poly_elem).collect();
            Obj::tuple(vec![Obj::list(polys), Obj::Domain(Dom::Poly(r))])
        }
        "rings.sring" => {
            let Some(e) = args.pos.first() else {
                return Err(args);
            };
            let (v, single) = match items(e) {
                Some(_) => (list(e), false),
                None => (vec![sympify_expr(e)], true),
            };
            let opt = Options::build(&args.pos[1..], &args.kw);
            let (r, polys, _) = pt::sring(&v, &opt);
            let mut polys: Vec<Obj> = polys.into_iter().map(super::polyobj::poly_elem).collect();
            let polys = if single {
                polys.remove(0)
            } else {
                Obj::list(polys)
            };
            Obj::tuple(vec![Obj::Ring(r), polys])
        }
        "fields.sfield" => {
            let Some(e) = args.pos.first() else {
                return Err(args);
            };
            let (v, single) = match items(e) {
                Some(_) => (list(e), false),
                None => (vec![sympify_expr(e)], true),
            };
            let opt = Options::build(&args.pos[1..], &args.kw);
            let parts: Vec<Expr> = v
                .iter()
                .flat_map(|e| {
                    let (p, q) = e.as_numer_denom();
                    [p, q]
                })
                .collect();
            let (r, polys, _) = pt::sring(&parts, &opt);
            let mut v: Vec<Obj> = polys
                .chunks(2)
                .map(|c| super::polyobj::frac_elem(rsympy_poly::FracElem::new(&c[0], &c[1])))
                .collect();
            let v = if single { v.remove(0) } else { Obj::list(v) };
            Obj::tuple(vec![Obj::Field(r), v])
        }
        "polyclasses.DMP" | "polyclasses.DMP_Python" => rp::dmp_new(args),
        "orderings.monomial_key" => {
            let [order, gens] = args.bind(["order", "gens"], 0);
            if given(gens.clone()).is_some() {
                return Err(Args::new(
                    vec![order.unwrap_or(Obj::None), gens.expect("given")],
                    vec![],
                ));
            }
            Obj::Order(given(order).map_or(Order::Lex, |o| options::monomial_key(&o)))
        }
        t if t.starts_with("monomials.monomial_") => return monomials(&t[19..], args),
        _ => return Err(args),
    })
}

/// `monomials.monomial_*`.
fn monomials(name: &str, args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() {
        return Err(args);
    }
    let pos = &args.pos;
    if pos.iter().any(|o| matches!(o, Obj::Expr(_))) {
        return Err(args);
    }
    let zip = |h: &dyn Fn(i64, i64) -> i64| -> Vec<i64> {
        let (a, b) = (monom(&pos[0]), monom(&pos[1]));
        a.iter().zip(&b).map(|(a, b)| h(*a, *b)).collect()
    };
    Ok(match (name, pos.len()) {
        ("mul", 2) => monom_obj(&zip(&|a, b| a + b)),
        ("ldiv", 2) => monom_obj(&zip(&|a, b| a - b)),
        ("gcd", 2) => monom_obj(&zip(&i64::min)),
        ("lcm", 2) => monom_obj(&zip(&i64::max)),
        ("div", 2) => {
            let c = zip(&|a, b| a - b);
            if c.iter().all(|c| *c >= 0) {
                monom_obj(&c)
            } else {
                Obj::None
            }
        }
        ("deg", 1) => Obj::Int(Int::from(monom(&pos[0]).iter().sum::<i64>())),
        ("divides", 2) => Obj::Bool(zip(&|a, b| i64::from(a <= b)).iter().all(|b| *b == 1)),
        ("pow", 2) => {
            let n = small(&pos[1]);
            monom_obj(&monom(&pos[0]).iter().map(|a| a * n).collect::<Vec<_>>())
        }
        ("max" | "min", n) if n > 0 => {
            let v: Vec<Vec<i64>> = pos.iter().map(monom).collect();
            let pick = |i: usize| {
                let column = v.iter().map(|m| m[i]);
                if name == "max" {
                    column.max()
                } else {
                    column.min()
                }
            };
            let m: Vec<i64> = (0..v[0].len()).filter_map(pick).collect();
            monom_obj(&m)
        }
        ("count", 2) => {
            // binomial(V + N, V)
            let (v, n) = (small(&pos[0]), small(&pos[1]));
            let mut c = Int::from(1);
            for i in 1..=v {
                c = (c * Int::from(n + i))
                    .div_rem_trunc(&Int::from(i))
                    .expect("not zero")
                    .0;
            }
            Obj::Expr(Expr::integer(c))
        }
        _ => return Err(args),
    })
}

/// The dict that `solve_lin_sys(.., _raw=raw)` gives.
fn solution(
    ring: &std::sync::Arc<rsympy_poly::PolyRing>,
    ground: &Dom,
    found: Vec<(usize, solvers::Value)>,
    raw: bool,
) -> Obj {
    let k = Dom::Poly(ring.clone());
    let gens = ring.gens();
    let pairs = found.into_iter().map(|(i, v)| {
        let g = El::Poly(Box::new(gens[i].clone()));
        let v = match v {
            solvers::Value::Ground(c) => (ground.clone(), c),
            solvers::Value::Poly(p) => (k.clone(), El::Poly(Box::new(p))),
        };
        if raw {
            (elem(&k, g), elem(&v.0, v.1))
        } else {
            (Obj::Expr(to_sympy(&k, &g)), Obj::Expr(to_sympy(&v.0, &v.1)))
        }
    });
    dict(pairs.collect())
}

/// A function or class of `sympy.polys` (and `PythonMPQ`).
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.polys.polytools.") {
        return polytools(name, args);
    }
    if !target.starts_with("sympy.polys.") && target != "sympy.external.pythonmpq.PythonMPQ" {
        return Err(args);
    }
    let args = match rd::call_function(target, args) {
        Err(args) => args,
        done => return done,
    };
    let args = match super::poly_dense::call_function(target, args) {
        Err(args) => args,
        done => return done,
    };
    match target.strip_prefix("sympy.polys.") {
        Some(rest) => others(rest, args),
        None => Err(args),
    }
}

/// The functions of `specialpolys`, `orthopolys` and `appellseqs`.
fn special(name: &str, mut args: Args) -> Result<Obj, Args> {
    let polys = |p: Option<Obj>| flag(p, false);
    let out = |p: Poly, polys: bool| Obj::Expr(if polys { p.expr() } else { p.as_expr() });
    // (the generator is not sympified)
    let gen_of = |x: Option<Obj>| match x {
        None | Some(Obj::None) => None,
        Some(Obj::Expr(e)) => Some(e),
        // (its powers are those of the Integer)
        Some(Obj::Int(n)) => Some(Expr::integer(n)),
        Some(_) => not_ported("a generator of this type"),
    };
    if let Some((family, count)) = sp::Family::from_name(name) {
        let mut v = match family {
            sp::Family::Jacobi => args.bind(["n", "a", "b", "x", "polys"], 3).to_vec(),
            sp::Family::Gegenbauer => args.bind(["n", "a", "x", "polys"], 2).to_vec(),
            sp::Family::Laguerre => args.bind(["n", "x", "alpha", "polys"], 1).to_vec(),
            _ => args.bind(["n", "x", "polys"], 1).to_vec(),
        };
        let p = polys(v.pop().expect("polys"));
        let n = small(v[0].as_ref().expect("required"));
        let (x, params) = match family {
            sp::Family::Laguerre => {
                let alpha = v[2].as_ref().map_or_else(|| Expr::integer(0), sympify_expr);
                (v[1].clone(), vec![alpha])
            }
            _ => {
                let params = v[1..=count].iter();
                let params = params.map(|a| sympify_expr(a.as_ref().expect("required")));
                (v[1 + count].clone(), params.collect())
            }
        };
        return Ok(out(
            sp::named_poly(n, family, gen_of(x).as_ref(), &params),
            p,
        ));
    }
    Ok(match name {
        "spherical_bessel_fn" => {
            let [n, x, p] = args.bind(["n", "x", "polys"], 1);
            let n = small(&n.expect("required"));
            out(sp::spherical_bessel_fn(n, gen_of(x).as_ref()), polys(p))
        }
        "cyclotomic_poly" => {
            let [n, x, p] = args.bind(["n", "x", "polys"], 1);
            let n = sympify_expr(&n.expect("required"));
            let Some(n) = n.as_int() else {
                not_ported("cyclotomic_poly of what is no integer");
            };
            out(sp::cyclotomic_poly(n, gen_of(x).as_ref()), polys(p))
        }
        "symmetric_poly" => {
            let p = polys(args.take("polys"));
            args.no_more_keywords();
            let [n, gens @ ..] = args.pos.as_slice() else {
                type_error("symmetric_poly() missing 1 required positional argument: 'n'");
            };
            let gens = match gens {
                [o] if items(o).is_some() => items(o).expect("a sequence"),
                v => v.to_vec(),
            };
            let gens: Vec<Expr> = gens.iter().map(sympify_expr).collect();
            let n = small(n);
            let e = sp::symmetric_poly(usize::try_from(n).unwrap_or(usize::MAX), &gens);
            if p {
                node(Poly::with_gens(&e, &gens))
            } else {
                Obj::Expr(e)
            }
        }
        "random_poly" => {
            let [x, n, inf, sup, domain, p] =
                args.bind(["x", "n", "inf", "sup", "domain", "polys"], 4);
            let of = |o: Option<Obj>| small(&o.expect("required"));
            let k = domain.map_or(Dom::ZZ, |d| options::domain(&d));
            let rep = rsympy_poly::densebasic::dup_random(of(n), of(inf), of(sup), &k);
            let x = sympify_expr(&x.expect("required"));
            let opt = Options {
                domain: Some(k.clone()),
                ..Options::with_gens(&[x])
            };
            out(Poly::from_list(rep, &k, &opt), polys(p))
        }
        "interpolating_poly" => {
            let [n, x, xs, ys] = args.bind(["n", "x", "X", "Y"], 2);
            let n = usize::try_from(small(&n.expect("required")))
                .unwrap_or_else(|_| not_ported("interpolating_poly of a negative degree"));
            let x = sympify_expr(&x.expect("required"));
            let free = x.free_symbols();
            let mut ok = !free.is_empty();
            let mut seq = |o: Option<Obj>, default: &str| -> Vec<Expr> {
                let name = match o {
                    None => default.to_string(),
                    Some(Obj::Str(s)) => s.to_string(),
                    Some(o) => {
                        let v: Vec<Expr> = items(&o)
                            .unwrap_or_else(|| not_ported("interpolating_poly of this object"))
                            .iter()
                            .map(sympify_expr)
                            .collect();
                        if v.iter()
                            .any(|e| e.free_symbols().iter().any(|s| free.contains(s)))
                        {
                            ok = false;
                        }
                        return v;
                    }
                };
                (0..n)
                    .map(|i| crate::symbol::symbol(&format!("{name}{i}")))
                    .collect()
            };
            let (xs, ys) = (seq(xs, "x"), seq(ys, "y"));
            if !ok {
                raise(
                    ErrorKind::ValueError,
                    "Expecting symbol for x that does not appear in X or Y.",
                );
            }
            Obj::Expr(sp::interpolating_poly(n, &x, &xs, &ys))
        }
        _ => return Err(args),
    })
}

/// The option `filter` of `roots`.
fn filter(o: Option<Obj>) -> Option<String> {
    match given(o)? {
        Obj::Str(s) => Some(s.to_string()),
        _ => not_ported("this filter of roots"),
    }
}

/// The methods of `Expr` that call a function of `sympy.polys`.
pub(super) fn expr_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let target = match name {
        "cancel" | "factor" => format!("sympy.polys.polytools.{name}"),
        "together" => "sympy.polys.rationaltools.together".to_string(),
        "apart" => {
            if args.pos.len() > 1 {
                type_error("apart() takes from 1 to 2 positional arguments");
            }
            if super::matobj::is_matrix_expr(e) && !e.is_a(crate::generated::Tag::Symbol) {
                // (factor_terms and as_numer_denom of a matrix expression)
                not_ported("apart of a matrix expression");
            }
            "sympy.polys.partfrac.apart".to_string()
        }
        "as_poly" => "sympy.polys.polytools.Poly".to_string(),
        _ => {
            args.bind::<0>([], 0);
            return Obj::Expr(pt::ratsimp(e));
        }
    };
    args.pos.insert(0, Obj::Expr(e.clone()));
    let call = || {
        let args = Args {
            name: args.name.clone(),
            pos: args.pos.clone(),
            kw: args.kw.clone(),
        };
        call_function(&target, args).unwrap_or_else(|_| not_ported(format!("calling {target}")))
    };
    if name == "as_poly" {
        // (GeneratorsNeeded is a BasePolynomialError of its own)
        let kinds = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
        return catch_any(&kinds, call).unwrap_or(Obj::None);
    }
    call()
}

/// `isinstance(o, class)` for the objects of `sympy.polys`; `None` for a
/// class nobody here knows.
pub(super) fn isinstance(o: &Obj, class: &str) -> Option<bool> {
    let name = class.strip_prefix("sympy.polys.")?;
    let last = name.rsplit('.').next().expect("a name");
    let numerical = |k: &Dom| !k.is_composite();
    Some(match (o, last) {
        (Obj::Domain(_), "Domain") => true,
        (Obj::Domain(k), "PolynomialRing") => k.is_poly(),
        (Obj::Domain(k), "FractionField") => k.is_frac(),
        (Obj::Domain(k), "AlgebraicField") => k.is_alg(),
        (Obj::Domain(k), "FiniteField") => k.is_ff(),
        (Obj::Domain(k), "IntegerRing") => k.is_zz(),
        (Obj::Domain(k), "RationalField") => k.is_qq(),
        (Obj::Domain(k), "RealField") => k.is_rr(),
        (Obj::Domain(k), "ComplexField") => k.is_cc(),
        (Obj::Domain(k), "ExpressionDomain") => k.is_ex(),
        (Obj::Domain(k), "CompositeDomain") => !numerical(k),
        (Obj::Elem(e), "PolyElement") => e.0.is_poly(),
        (Obj::Elem(e), "FracElement") => e.0.is_frac(),
        (Obj::Elem(e), "ANP") => e.0.is_alg(),
        (Obj::Elem(e), "ModularInteger") => e.0.is_ff(),
        (Obj::Elem(e), "DomainElement") => !matches!(e.0, Dom::QQ | Dom::RR(_) | Dom::CC(_)),
        (Obj::Ring(_), "PolyRing" | "IPolys") => true,
        (_, "IPolys") => false,
        (Obj::Field(_), "FracField") => true,
        (Obj::Dmp(_), "DMP" | "DMP_Python") => true,
        (Obj::Expr(e), "Poly") => Poly::of(e).is_some(),
        (Obj::Expr(e), "PurePoly") => Poly::of(e).is_some_and(|p| p.pure),
        (Obj::Domain(_) | Obj::Elem(_) | Obj::Ring(_) | Obj::Field(_) | Obj::Dmp(_), _) => {
            return None;
        }
        _ => false,
    })
}

/// `Obj::from_entry` for the domains and orders of the namespace.
pub(super) fn entry(name: &str, target: &str) -> Option<Obj> {
    let k = match target {
        "object:IntegerRing" => Dom::ZZ,
        "object:RationalField" => Dom::QQ,
        "object:GaussianIntegerRing" => Dom::ZZI,
        "object:GaussianRationalField" => Dom::QQI,
        "object:RealField" => Dom::RR(53),
        "object:ComplexField" => Dom::CC(53),
        "object:ExpressionDomain" => domains::ex_domain(),
        "object:ExpressionRawDomain" => domains::exraw_domain(),
        "object:LexOrder"
        | "object:GradedLexOrder"
        | "object:ReversedGradedLexOrder"
        | "object:InverseOrder" => return Some(Obj::Order(Order::from_name(name))),
        _ => return None,
    };
    Some(Obj::Domain(k))
}
