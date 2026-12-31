//! `Poly` and `PurePoly`: the constructors, the attributes and the
//! methods, and the same for `DMP`.

use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;
use rsympy_poly::densebasic::{NINF, Terms, dup_strip};
use rsympy_poly::{Dom, El, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::polys::DMP;
use crate::polys::constructor::construct_domain;
use crate::polys::dmp::Value;
use crate::polys::domains::to_sympy;
use crate::polys::options::{self, Options};
use crate::polys::poly::{self, Poly, PolyFactors, PolyOr};
use crate::polys::polyutils::polynomial_error;

use super::calls;
use super::eval::{Args, index, py_eq, sympify_expr, type_error, type_name};
use super::polyobj::{convert, elem, monom, monom_obj};
use super::pyobj::Obj;
use super::pyrun::Native;
use super::routes::{flag, given};
use super::routes_domains::items;

pub(super) fn node(p: Poly) -> Obj {
    Obj::Expr(p.into_expr())
}

pub(super) fn either(p: &PolyOr) -> Obj {
    Obj::Expr(p.node())
}

pub(super) fn int(n: i64) -> Obj {
    if n == NINF {
        Obj::Float(f64::NEG_INFINITY)
    } else {
        Obj::Int(Int::from(n))
    }
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(v.into())))
}

fn polys(v: Vec<Poly>) -> Obj {
    Obj::list(v.into_iter().map(node).collect())
}

fn factors(v: PolyFactors) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(p, k)| Obj::tuple(vec![node(p), int(k)]))
            .collect(),
    )
}

/// `iterable(rep, exclude=str)`: its items.
pub(super) fn iterable(o: &Obj) -> Option<Vec<Obj>> {
    let iterates = match o {
        Obj::Set(_) | Obj::FrozenSet(_) | Obj::Iter(_) | Obj::PyRange(..) | Obj::Dict(_) => true,
        o if super::matobj::is_matrix(o) => true,
        Obj::Expr(e) => {
            matches!(e.class_name(), "FiniteSet" | "EmptySet" | "Dict")
                || crate::tensor::array::is_array(e)
        }
        _ => false,
    };
    match iterates {
        true => Some(super::dispatch::iterate(o)),
        false => items(o),
    }
}

/// `construct_domain` or `domain.convert` for the coefficients.
fn coefficients(coeffs: &[Obj], opt: &Options) -> (Dom, Vec<El>) {
    match &opt.domain {
        Some(d) => (d.clone(), coeffs.iter().map(|c| convert(d, c)).collect()),
        None => construct_domain(&coeffs.iter().map(sympify_expr).collect::<Vec<_>>(), opt),
    }
}

/// `cls._from_dict(rep, opt)`.
fn from_dict(d: &[(Obj, Obj)], opt: &Options) -> Poly {
    if opt.gens.is_empty() {
        raise(
            ErrorKind::GeneratorsNeeded,
            "Cannot initialize from 'dict' without generators",
        );
    }
    let coeffs: Vec<Obj> = d.iter().map(|(_, c)| c.clone()).collect();
    let (dom, v) = coefficients(&coeffs, opt);
    let terms: Terms = d.iter().map(|(m, _)| monom(m)).zip(v).collect();
    if terms.keys().any(|m| m.len() != opt.gens.len()) {
        not_ported("a Poly from a dict with exponents of another length");
    }
    Poly::from_terms(terms, &dom, &opt.gens)
}

/// `cls._from_list(rep, opt)`.
fn from_list(v: &[Obj], opt: &Options) -> Poly {
    poly::list_gens(opt);
    let (dom, v) = coefficients(v, opt);
    Poly::from_terms(Terms::new(), &dom, &opt.gens).per(DMP::new(dup_strip(v), &dom, 0))
}

/// `cls(rep, *gens, **args)`.
pub(super) fn new(pure: bool, args: &Args) -> Obj {
    let Some((rep, gens)) = args.pos.split_first() else {
        type_error("Poly.__new__() missing 1 required positional argument: 'rep'");
    };
    let opt = Options::build(gens, &args.kw);
    if opt.order.is_some() {
        raise(
            ErrorKind::NotImplementedError,
            "'order' keyword is not implemented yet",
        );
    }
    node(Poly {
        pure,
        ..construct(rep, &opt, pure)
    })
}

fn of_poly(p: &Poly, opt: &Options, pure: bool) -> Poly {
    Poly::from_poly(&Poly { pure, ..p.clone() }, opt)
}

fn construct(rep: &Obj, opt: &Options, pure: bool) -> Poly {
    let domain_element = match rep {
        Obj::Dmp(_) => true,
        Obj::Py(p) => p.class() == super::anp::ANP,
        Obj::Elem(e) => !matches!(e.0, Dom::QQ | Dom::RR(_) | Dom::CC(_)),
        _ => false,
    };
    if domain_element {
        // cls._from_domain_element
        let Some(d) = &opt.domain else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'convert'",
            )
        };
        if opt.gens.len() != 1 {
            not_ported("a Poly of a domain element in several generators");
        }
        let c = convert(d, rep);
        return Poly::new(DMP::new(dup_strip(vec![c]), d, 0), opt.gens.clone());
    }
    if let Obj::Dict(d) = rep {
        return from_dict(&d.borrow(), opt);
    }
    if let Some(v) = iterable(rep) {
        return from_list(&v, opt);
    }
    let e = match rep {
        Obj::Str(_) => calls::call_sympify(Args {
            name: "sympify".into(),
            pos: vec![rep.clone()],
            kw: vec![("evaluate".into(), Obj::Bool(false))],
        }),
        o => Obj::Expr(sympify_expr(o)),
    };
    let e = sympify_expr(&e);
    match Poly::of(&e) {
        Some(p) => of_poly(p, opt, pure),
        None => Poly::from_expr(&e, opt),
    }
}

const CLASS_METHODS: &[&str] = &["from_dict", "from_list", "from_poly", "from_expr", "new"];

/// `Poly.from_dict(...)` and the other class methods.
pub(super) fn class_method(pure: bool, name: &str, args: Args) -> Obj {
    let Some((rep, gens)) = args.pos.split_first() else {
        type_error(format!(
            "Poly.{name}() missing 1 required positional argument"
        ));
    };
    if name == "new" {
        args.no_more_keywords();
        let Obj::Dmp(d) = rep else {
            polynomial_error(format!("invalid polynomial representation: {rep:?}"))
        };
        // (Poly.new keeps a str generator as a str, a generator of its own)
        if gens.iter().any(|g| matches!(g, Obj::Str(_))) {
            not_ported("Poly.new with a str for a generator");
        }
        let gens: Vec<Expr> = gens.iter().map(sympify_expr).collect();
        return node(Poly {
            pure,
            ..Poly::new((**d).clone(), gens)
        });
    }
    if !CLASS_METHODS.contains(&name) {
        // an instance method given its object
        let mut args = args;
        let first = args.pos.remove(0);
        return match &first {
            Obj::Expr(e) if Poly::of(e).is_some() => method(e, name, args),
            _ => not_ported(format!("Poly.{name} of this object")),
        };
    }
    let opt = Options::build(gens, &args.kw);
    let p = match (name, rep) {
        ("from_dict", Obj::Dict(d)) => {
            let items = d.borrow().clone();
            let p = from_dict(&items, &opt);
            if let Some(k) = &opt.domain {
                // (it converts the coefficients in the dict itself)
                for (_, c) in d.borrow_mut().iter_mut() {
                    *c = elem(k, convert(k, c));
                }
            }
            p
        }
        ("from_list", o) => from_list(
            &items(o).unwrap_or_else(|| not_ported("Poly.from_list of this object")),
            &opt,
        ),
        ("from_poly", Obj::Expr(e)) if Poly::of(e).is_some() => {
            of_poly(Poly::of(e).expect("a Poly"), &opt, pure)
        }
        ("from_expr", Obj::Expr(e)) => Poly::from_expr(e, &opt),
        _ => not_ported(format!("Poly.{name} of a {}", type_name(rep))),
    };
    node(Poly { pure, ..p })
}

/// `f._gen_to_level(gen)`.
fn level(p: &Poly, g: &Obj) -> usize {
    match g {
        Obj::Int(i) => p.level(i.as_i64().unwrap_or(i64::MAX)),
        Obj::Bool(b) => p.level(i64::from(*b)),
        g => p.level_of(&sympify_expr(g)),
    }
}

fn eval_at(p: &Poly, j: usize, a: &Obj, auto: bool) -> PolyOr {
    p.eval_with(j, &|d| convert(d, a), &|| sympify_expr(a), auto)
}

/// `f.eval(x, a, auto)`.
fn eval(p: &Poly, x: &Obj, a: Option<&Obj>, auto: bool) -> Obj {
    let several = |pairs: Vec<(Expr, Obj)>| {
        let mut f = PolyOr::Poly(p.clone());
        for (g, a) in pairs {
            f = match &f {
                PolyOr::Poly(p) => eval_at(p, p.level_of(&g), &a, true),
                PolyOr::Expr(_) => raise(
                    ErrorKind::AttributeError,
                    "the value has no attribute 'eval'",
                ),
            };
        }
        either(&f)
    };
    match (a, x) {
        (Some(a), x) => either(&eval_at(p, level(p, x), a, auto)),
        (None, Obj::Dict(d)) => several(
            d.borrow()
                .iter()
                .map(|(g, a)| (sympify_expr(g), a.clone()))
                .collect(),
        ),
        (None, Obj::Tuple(_) | Obj::List(_)) => {
            let v = items(x).expect("items");
            if v.len() > p.gens.len() {
                raise(ErrorKind::ValueError, "too many values provided");
            }
            several(p.gens.iter().cloned().zip(v).collect())
        }
        (None, a) => either(&eval_at(p, 0, a, auto)),
    }
}

/// `[(gen, m), ...]` of `diff` and `integrate`.
fn specs(p: &Poly, v: &[Obj]) -> Vec<(usize, i64)> {
    if v.is_empty() {
        return vec![(0, 1)];
    }
    v.iter()
        .map(|s| match s {
            Obj::Tuple(t) if t.len() == 2 => (level(p, &t[0]), small(&t[1])),
            Obj::Tuple(_) => raise(ErrorKind::ValueError, "values to unpack"),
            s => (level(p, s), 1),
        })
        .collect()
}

/// `int(o)` where it is small.
pub(super) fn small(o: &Obj) -> i64 {
    match o {
        Obj::Expr(e) if e.is_Integer() => e.p().as_i64(),
        o => index(o).and_then(|i| i.as_i64()),
    }
    .unwrap_or_else(|| not_ported("this number"))
}

/// [`small`] of what has to be an `int`.
pub(super) fn integer(o: &Obj) -> i64 {
    match o {
        Obj::Int(_) | Obj::Bool(_) => small(o),
        o => type_error(format!("``int`` expected, got {}", type_name(o))),
    }
}

fn exprs(v: &[Obj]) -> Vec<Expr> {
    v.iter().map(sympify_expr).collect()
}

/// `f.name` that is no method.
pub(super) fn getattr(e: &Expr, name: &str) -> Option<Obj> {
    let p = Poly::of(e).expect("a Poly");
    let b = |b| Some(Obj::Bool(b));
    match name {
        "rep" => Some(Obj::Dmp(Rc::new(p.rep.clone()))),
        "gens" => Some(Obj::tuple(p.gens.iter().cloned().map(Obj::Expr).collect())),
        "gen" => Some(Obj::Expr(p.gens[0].clone())),
        "expr" => Some(Obj::Expr(p.as_expr())),
        "args" => Some(Obj::tuple(
            e.args().iter().cloned().map(Obj::Expr).collect(),
        )),
        "domain" => Some(Obj::Domain(p.dom().clone())),
        "zero" => Some(node(p.per(DMP::zero(p.rep.lev, p.dom())))),
        "one" => Some(node(p.per(DMP::one(p.rep.lev, p.dom())))),
        "free_symbols" => {
            let v = if p.pure {
                p.free_symbols_in_domain()
            } else {
                p.free_symbols()
            };
            Some(Obj::set(v.into_iter().map(Obj::Expr).collect()))
        }
        "free_symbols_in_domain" => Some(Obj::set(
            p.free_symbols_in_domain()
                .into_iter()
                .map(Obj::Expr)
                .collect(),
        )),
        "func" => super::namespace::default_global(if p.pure { "PurePoly" } else { "Poly" })
            .map(Obj::Entry),
        "is_Poly" | "is_commutative" => b(true),
        "is_number" => b(false),
        "unit" => raise(
            ErrorKind::AttributeError,
            "'DMP_Python' object has no attribute 'unit'",
        ),
        "is_zero" => b(p.rep.is_zero()),
        "is_one" => b(p.rep.is_one()),
        "is_sqf" => b(p.rep.is_sqf()),
        "is_monic" => b(p.rep.is_monic()),
        "is_primitive" => b(p.rep.is_primitive()),
        "is_ground" => b(p.rep.is_ground()),
        "is_linear" => b(p.rep.is_of_degree(1)),
        "is_quadratic" => b(p.rep.is_of_degree(2)),
        "is_monomial" => b(p.rep.is_monomial()),
        "is_homogeneous" => b(p.rep.is_homogeneous()),
        "is_irreducible" => b(p.rep.is_irreducible()),
        "is_univariate" => b(p.gens.len() == 1),
        "is_multivariate" => b(p.gens.len() != 1),
        "is_cyclotomic" => b(p.rep.is_cyclotomic()),
        _ => None,
    }
}

/// `f.name(*args)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let p = Poly::of(e).expect("a Poly");
    let sym = |a: &El| Obj::Expr(to_sympy(p.dom(), a));
    let x = |e| Obj::Expr(e);
    let pair = |a, b| Obj::tuple(vec![a, b]);
    if CLASS_METHODS.contains(&name) {
        return class_method(p.pure, name, args);
    }
    // methods with keyword arguments
    match name {
        "degree" => {
            let [g] = args.bind(["gen"], 0);
            let j = g.map_or(0, |g| level(p, &g));
            return match p.degree(j) {
                Some(d) => int(d),
                None => x(crate::numbers::s::negative_infinity()),
            };
        }
        "coeffs" | "monoms" | "terms" | "LC" | "EC" | "LM" | "EM" | "LT" | "ET" => {
            let [order] = args.bind(["order"], 0);
            let order = given(order);
            let (order, v) = match &order {
                Some(o @ (Obj::Lambda(_) | Obj::Run(_))) => {
                    let mut v = p.terms(None);
                    let monoms = v.iter().map(|(m, _)| monom_obj(m)).collect();
                    let sorted = super::dispatch::call(
                        &super::dispatch::object("builtins.sorted", false),
                        vec![Obj::list(monoms)],
                        vec![
                            ("key".into(), o.clone()),
                            ("reverse".into(), Obj::Bool(true)),
                        ],
                    );
                    let sorted: Vec<_> = super::dispatch::iterate(&sorted)
                        .iter()
                        .map(monom)
                        .collect();
                    v.in_order_by_key(|(m, _)| sorted.iter().position(|s| s == m));
                    // (so that `LC` below is the first one)
                    (Some(Order::Lex), v)
                }
                o => {
                    let o = o.as_ref().map(options::monomial_key);
                    let v = p.terms(o.as_ref());
                    (o, v)
                }
            };
            let o = order.as_ref();
            let coeff = |t: Option<&(Vec<i64>, Expr)>| x(t.expect("a term").1.clone());
            return match name {
                "coeffs" => Obj::list(v.into_iter().map(|(_, c)| x(c)).collect()),
                "monoms" => Obj::list(v.iter().map(|(m, _)| monom_obj(m)).collect()),
                "terms" => Obj::list(
                    v.into_iter()
                        .map(|(m, c)| pair(monom_obj(&m), x(c)))
                        .collect(),
                ),
                "LC" if o.is_none() => x(p.lc()),
                "LC" => coeff(v.first()),
                "EC" => coeff(v.last()),
                _ => {
                    // LM, EM, LT and ET
                    let (m, c) = if name.starts_with('L') {
                        v.first()
                    } else {
                        v.last()
                    }
                    .expect("a term");
                    let gens = Obj::tuple(p.gens.iter().cloned().map(Obj::Expr).collect());
                    let m = super::routes_monomials::new(m, gens);
                    if name.ends_with('T') {
                        pair(m, x(c.clone()))
                    } else {
                        m
                    }
                }
            };
        }
        "termwise" => {
            if args.pos.is_empty() {
                type_error("Poly.termwise() missing 1 required positional argument: 'func'");
            }
            let func = args.pos.remove(0);
            let mut terms: Vec<(Obj, Obj)> = vec![];
            for (m, c) in p.terms(None) {
                let m = monom_obj(&m);
                let result = super::eval::call(&func, vec![m.clone(), x(c)], vec![]);
                let (m, c) = match &result {
                    Obj::Tuple(v) if v.len() == 2 => (v[0].clone(), v[1].clone()),
                    Obj::Tuple(_) => raise(ErrorKind::ValueError, "values to unpack"),
                    _ => (m, result),
                };
                if !c.truthy() {
                    continue;
                }
                if terms.iter().any(|(k, _)| super::eval::py_eq(k, &m)) {
                    // (`"%s monomial was generated twice" % monom`)
                    if matches!(&m, Obj::Tuple(v) if v.len() != 1) {
                        type_error("not all arguments converted during string formatting");
                    }
                    raise(ErrorKind::PolynomialError, "monomial was generated twice");
                }
                terms.push((m, c));
            }
            if args.pos.is_empty() {
                args.pos = p.gens.iter().cloned().map(Obj::Expr).collect();
            }
            args.pos.insert(0, Obj::dict(terms));
            return class_method(p.pure, "from_dict", args);
        }
        "div" | "rem" | "quo" | "exquo" | "half_gcdex" | "gcdex" | "invert" => {
            let [g, auto] = args.bind(["g", "auto"], 1);
            let auto = flag(auto, true);
            let g = sympify_expr(&g.expect("required"));
            let g = other(p, &g);
            return match name {
                "div" => {
                    let (q, r) = p.div(&g, auto);
                    pair(node(q), node(r))
                }
                "rem" => node(p.rem(&g, auto)),
                "quo" => node(p.quo(&g, auto)),
                "exquo" => node(p.exquo(&g, auto)),
                "half_gcdex" => {
                    let (s, h) = p.half_gcdex(&g, auto);
                    pair(node(s), node(h))
                }
                "gcdex" => {
                    let (s, t, h) = p.gcdex(&g, auto);
                    Obj::tuple(vec![node(s), node(t), node(h)])
                }
                _ => node(p.invert(&g, auto)),
            };
        }
        "resultant" => {
            let [g, prs] = args.bind(["g", "includePRS"], 1);
            let g = other(p, &sympify_expr(&g.expect("required")));
            return if flag(prs, false) {
                let (r, v) = p.resultant_prs(&g);
                pair(either(&r), polys(v))
            } else {
                either(&p.resultant(&g))
            };
        }
        "eval" => {
            let [y, a, auto] = args.bind(["x", "a", "auto"], 1);
            return eval(
                p,
                &y.expect("required"),
                given(a).as_ref(),
                flag(auto, true),
            );
        }
        "integrate" => {
            let auto = flag(args.take("auto"), true);
            args.no_more_keywords();
            return node(p.integrate(&specs(p, &args.pos), auto));
        }
        "diff" => {
            if !flag(args.take("evaluate"), true) {
                let derivative = super::dispatch::object("sympy.core.function.Derivative", true);
                args.pos.insert(0, Obj::Expr(p.expr()));
                args.kw.push(("evaluate".into(), Obj::Bool(false)));
                return super::eval::call(&derivative, args.pos, args.kw);
            }
            args.no_more_keywords();
            return node(p.diff(&specs(p, &args.pos)));
        }
        "monic" => {
            let [auto] = args.bind(["auto"], 0);
            return node(p.monic(flag(auto, true)));
        }
        "sqf_list" => {
            let [all] = args.bind(["all"], 0);
            let (c, v) = p.sqf_list(flag(all, false));
            return pair(x(c), factors(v));
        }
        "sqf_list_include" => {
            let [all] = args.bind(["all"], 0);
            return factors(p.sqf_list_include(flag(all, false)));
        }
        "cancel" => {
            let [g, include] = args.bind(["g", "include"], 1);
            let g = other(p, &sympify_expr(&g.expect("required")));
            return if flag(include, false) {
                let (a, b) = p.cancel_include(&g);
                pair(node(a), node(b))
            } else {
                let (c, a, b) = p.cancel(&g);
                Obj::tuple(vec![x(c), node(a), node(b)])
            };
        }
        "clear_denoms" => {
            let [convert] = args.bind(["convert"], 0);
            let (c, f) = p.clear_denoms(flag(convert, false));
            return pair(x(c), node(f));
        }
        "per" => {
            let [rep, gens, remove] = args.bind(["rep", "gens", "remove"], 1);
            let Some(Obj::Dmp(rep)) = rep else {
                not_ported("Poly.per of this object");
            };
            let mut gens = match given(gens) {
                Some(g) => super::dispatch::iterate(&g)
                    .iter()
                    .map(sympify_expr)
                    .collect(),
                None => p.gens.clone(),
            };
            if let Some(i) = given(remove) {
                let i = usize::try_from(small(&i)).ok().filter(|i| *i < gens.len());
                gens.remove(i.unwrap_or_else(|| not_ported("Poly.per without this generator")));
                if gens.is_empty() {
                    not_ported("Poly.per without generators");
                }
            }
            if rep.lev + 1 != gens.len() {
                polynomial_error("invalid arguments");
            }
            let mut q = Poly::new((*rep).clone(), gens);
            q.pure = p.pure;
            return node(q);
        }
        "retract" => {
            let [field] = args.bind(["field"], 0);
            let field = given(field).map(|f| f.truthy());
            return node(p.retract(field));
        }
        "inject" => {
            let [front] = args.bind(["front"], 0);
            return node(p.inject(flag(front, false)));
        }
        "as_dict" => {
            let [native, zero] = args.bind(["native", "zero"], 0);
            let zero = flag(zero, false);
            let v = p.rep.to_dict(zero);
            let native = flag(native, false);
            return dict(
                v.iter()
                    .map(|(m, c)| {
                        let c = if native {
                            elem(p.dom(), c.clone())
                        } else {
                            sym(c)
                        };
                        (monom_obj(m), c)
                    })
                    .collect(),
            );
        }
        "as_list" => {
            let [native] = args.bind(["native"], 0);
            let native = flag(native, false);
            fn walk(c: &El, h: &dyn Fn(&El) -> Obj) -> Obj {
                match c {
                    El::List(v) => Obj::list(v.iter().map(|c| walk(c, h)).collect()),
                    c => h(c),
                }
            }
            let rep = El::List(p.rep.rep.clone());
            return if native {
                walk(&rep, &|c| elem(p.dom(), c.clone()))
            } else {
                walk(&rep, &sym)
            };
        }
        "reorder" => {
            let gens = exprs(&args.pos);
            let opt = Options::build(&[], &args.kw);
            return node(if gens.is_empty() {
                p.reorder_sorted(&opt)
            } else {
                p.reorder(&gens)
            });
        }
        "replace" => {
            if args.pos.len() == 2 && args.kw.is_empty() {
                // (a str is not in f.gens: SymPy returns f)
                if matches!(args.pos[0], Obj::Str(_)) {
                    return Obj::Expr(e.clone());
                }
                let v = exprs(&args.pos);
                return node(p.replace(&v[0], &v[1]));
            }
            let [y] = args.bind(["x"], 1);
            if p.gens.len() != 1 {
                polynomial_error("syntax supported only in univariate case");
            }
            return node(p.replace(&p.gens[0], &sympify_expr(&y.expect("required"))));
        }
        "slice" => {
            let [y, m, n] = args.bind(["x", "m", "n"], 2);
            let (y, m) = (y.expect("required"), m.expect("required"));
            let (j, m, n) = match given(n) {
                None => (0, y, m),
                Some(n) => (level(p, &y), m, n),
            };
            return node(p.per(p.rep.slice(small(&m), small(&n), j as i64)));
        }
        "eq" | "ne" => {
            let [g, strict] = args.bind(["g", "strict"], 1);
            let g = g.expect("required");
            let same = if flag(strict, false) {
                match Poly::of(&sympify_expr(&g)) {
                    Some(q) => {
                        (q.pure || !p.pure) && (p.pure || p.gens == q.gens) && p.rep == q.rep
                    }
                    None => false,
                }
            } else {
                py_eq(&x(e.clone()), &g)
            };
            return Obj::Bool(same == (name == "eq"));
        }
        "as_poly" => {
            let opt = |e: &Expr| {
                let mut pos = vec![x(e.clone())];
                pos.extend(args.pos.iter().cloned());
                new(
                    false,
                    &Args {
                        name: "Poly".into(),
                        pos,
                        kw: args.kw.clone(),
                    },
                )
            };
            return catch_any(&[ErrorKind::PolynomialError], || opt(e)).unwrap_or(Obj::None);
        }
        "nroots" => {
            let v = args.bind(["n", "maxsteps", "cleanup"], 0);
            return numerical_roots(p, v);
        }
        "all_roots" | "real_roots" | "root" | "intervals" | "refine_root" | "count_roots"
        | "dispersion" | "dispersionset" => not_ported(format!("Poly.{name}")),
        "sturm" | "same_root" | "which_real_roots" | "which_all_roots" => {
            not_ported(format!("Poly.{name}"))
        }
        "match" => {
            return super::dispatch::method(&x(p.as_expr()), name, args.pos, args.kw);
        }
        "has" | "subs" => return super::calls::call_method(&Obj::Expr(e.clone()), name, args),
        "atoms" | "xreplace" | "has_free" | "has_xfree" => {
            return super::routes::call_method(e, name, args);
        }
        _ => args.no_more_keywords(),
    }
    let pos = &args.pos;
    let one = || match &pos[..] {
        [a] => a,
        _ => type_error(format!("Poly.{name}() takes one argument")),
    };
    let none = || {
        if !pos.is_empty() {
            type_error(format!("Poly.{name}() takes no arguments"));
        }
    };
    let g = || other(p, &sympify_expr(one()));
    let c = || convert(p.dom(), one());
    match name {
        "get_domain" => Obj::Domain(p.dom().clone()),
        "set_domain" => node(p.set_domain(&options::domain(one()))),
        "get_modulus" => {
            if !p.dom().is_ff() {
                polynomial_error("not a polynomial over a Galois field");
            }
            x(Expr::integer(p.dom().characteristic()))
        }
        "set_modulus" => {
            let m = options::modulus(one());
            node(p.set_domain(&options::finite_field(m, true)))
        }
        "unify" => {
            let g = sympify_expr(one());
            let u = p.unify_expr(&g);
            pair(
                node(u.per(u.f.clone().into_owned())),
                node(u.per(u.g.clone().into_owned())),
            )
        }
        "_unify" => {
            let g = sympify_expr(one());
            let u = p.unify_expr(&g);
            if p.pure || Poly::of(&g).is_none() {
                not_ported("Poly._unify of a PurePoly or with another object");
            }
            let gens = u.per(u.f.clone().into_owned()).gens;
            let cls = super::dispatch::object("sympy.polys.polytools.Poly", true);
            let per = vec![
                cls,
                Obj::Domain(u.dom.clone()),
                Obj::tuple(gens.into_iter().map(Obj::Expr).collect()),
                Obj::None,
            ];
            Obj::tuple(vec![
                Obj::Domain(u.dom.clone()),
                Native::returned(Native::POLY_PER, per),
                dmp_obj(u.f.into_owned()),
                dmp_obj(u.g.into_owned()),
            ])
        }
        "exclude" => node(p.exclude()),
        "ltrim" => node(p.ltrim(level(p, one()))),
        "has_only_gens" => Obj::Bool(p.has_only_gens(&exprs(pos))),
        "to_ring" => node(p.to_ring()),
        "to_field" => node(p.to_field()),
        "to_exact" => node(p.to_exact()),
        "all_coeffs" => Obj::list(p.all_coeffs().into_iter().map(x).collect()),
        "all_terms" => Obj::list(
            p.all_terms()
                .into_iter()
                .map(|(m, c)| pair(monom_obj(&m), x(c)))
                .collect(),
        ),
        "all_monoms" => Obj::list(p.all_terms().iter().map(|(m, _)| monom_obj(m)).collect()),
        "length" => int(p.rep.to_dict(false).len() as i64),
        "as_expr" => match &pos[..] {
            [] => x(p.as_expr()),
            [Obj::Dict(d)] => {
                let mut gens = p.gens.clone();
                for (g, v) in d.borrow().iter() {
                    let g = sympify_expr(g);
                    match gens.iter().position(|h| *h == g) {
                        Some(i) => gens[i] = sympify_expr(v),
                        None => raise(
                            ErrorKind::GeneratorsError,
                            format!("the polynomial doesn't have {g} as generator"),
                        ),
                    }
                }
                x(p.as_expr_in(&gens))
            }
            v => x(p.as_expr_in(&exprs(v))),
        },
        "lift" => node(p.per(p.rep.lift())),
        "deflate" => {
            let (j, f) = p.rep.deflate();
            pair(monom_obj(&j), node(p.per(f)))
        }
        "eject" => node(p.eject(&exprs(pos))),
        "terms_gcd" => {
            let (j, f) = p.terms_gcd();
            pair(monom_obj(&j), node(f))
        }
        "add_ground" => node(p.per(p.rep.add_ground(&c()))),
        "sub_ground" => node(p.per(p.rep.sub_ground(&c()))),
        "mul_ground" => node(p.per(p.rep.mul_ground(&c()))),
        "quo_ground" => node(p.per(p.rep.quo_ground(&c()))),
        "exquo_ground" => node(p.per(p.rep.exquo_ground(&c()))),
        "abs" => node(p.abs()),
        "neg" => node(p.neg()),
        "sqr" => node(p.per(p.rep.sqr())),
        "pow" => node(p.pow(small(one()))),
        "add" | "sub" | "mul" => {
            let g = sympify_expr(one());
            let Some(g) = Poly::of(&g) else {
                let c = convert(p.dom(), &x(g));
                return node(p.per(match name {
                    "add" => p.rep.add_ground(&c),
                    "sub" => p.rep.sub_ground(&c),
                    _ => p.rep.mul_ground(&c),
                }));
            };
            node(match name {
                "add" => p.add(g),
                "sub" => p.sub(g),
                _ => p.mul(g),
            })
        }
        "pdiv" => {
            let (q, r) = p.pdiv(&g());
            pair(node(q), node(r))
        }
        "prem" => node(p.prem(&g())),
        "pquo" => node(p.pquo(&g())),
        "pexquo" => node(p.pexquo(&g())),
        "_gen_to_level" => int(level(p, one()) as i64),
        "degree_list" => monom_obj_ninf(&p.rep.degree_list()),
        "total_degree" => int(p.rep.total_degree()),
        "homogenize" => {
            let s = match one() {
                Obj::Expr(s) if s.is_a(Tag::Symbol) => s.clone(),
                o => type_error(format!("``Symbol`` expected, got {}", type_name(o))),
            };
            let mut gens = p.gens.clone();
            let i = gens.iter().position(|g| *g == s).unwrap_or_else(|| {
                gens.push(s);
                gens.len() - 1
            });
            node(Poly {
                pure: p.pure,
                ..Poly::new(p.rep.homogenize(i), gens)
            })
        }
        "homogeneous_order" if p.rep.is_zero() => x(crate::numbers::s::negative_infinity()),
        "homogeneous_order" => p.rep.homogeneous_order().map_or(Obj::None, int),
        "TC" => {
            none();
            x(p.tc())
        }
        "coeff_monomial" => x(p.nth(&monomial(p, one()))),
        "nth" => {
            let n: Vec<i64> = pos.iter().map(small).collect();
            if n.len() != p.gens.len() {
                raise(
                    ErrorKind::ValueError,
                    "exponent of each generator must be specified",
                );
            }
            x(p.nth(&n))
        }
        "coeff" => raise(
            ErrorKind::NotImplementedError,
            "Either convert to Expr with `as_expr` method to use Expr's coeff method or else \
             use the `coeff_monomial` method of Polys.",
        ),
        "max_norm" => sym(&p.rep.max_norm()),
        "l1_norm" => sym(&p.rep.l1_norm()),
        "rat_clear_denoms" => {
            let (a, b) = p.rat_clear_denoms(&g());
            pair(node(a), node(b))
        }
        "revert" => node(p.per(p.rep.revert(small(one())))),
        "subresultants" => polys(p.subresultants(&g())),
        "discriminant" => either(&p.discriminant()),
        "cofactors" => {
            let (h, a, b) = p.cofactors(&g());
            Obj::tuple(vec![node(h), node(a), node(b)])
        }
        "gcd" => node(p.gcd(&g())),
        "lcm" => node(p.lcm(&g())),
        "trunc" => node(p.per(p.rep.trunc(&c()))),
        "content" => x(p.content()),
        "primitive" => {
            let (c, f) = p.primitive();
            pair(x(c), node(f))
        }
        "compose" => node(p.compose(&g())),
        "decompose" => polys(p.decompose()),
        "shift" => node(p.per(p.rep.shift(&c()))),
        "shift_list" => {
            let v = items(one()).unwrap_or_else(|| not_ported("shift_list of this object"));
            let v: Vec<El> = v.iter().map(|a| convert(p.dom(), a)).collect();
            node(p.per(p.rep.shift_list(&v)))
        }
        "transform" => match &pos[..] {
            [Obj::Expr(a), Obj::Expr(b)] => {
                let Some(a) = Poly::of(a) else {
                    not_ported("transform with an expression")
                };
                // Q may be an expression: p.unify(q)
                let u = a.unify_expr(b);
                node(p.transform(
                    &u.per(u.f.clone().into_owned()),
                    &u.per(u.g.clone().into_owned()),
                ))
            }
            [Obj::Expr(a), b] if Poly::of(a).is_some() => {
                let b = sympify_expr(b);
                let u = Poly::of(a).expect("a Poly").unify_expr(&b);
                node(p.transform(
                    &u.per(u.f.clone().into_owned()),
                    &u.per(u.g.clone().into_owned()),
                ))
            }
            _ => type_error("Poly.transform() takes two arguments"),
        },
        "gff_list" => factors(p.gff_list()),
        "norm" => node(p.per(p.rep.norm())),
        "sqf_norm" => {
            let (s, a, b) = p.sqf_norm();
            Obj::tuple(vec![
                Obj::list(s.into_iter().map(int).collect()),
                node(a),
                node(b),
            ])
        }
        "sqf_part" => node(p.sqf_part()),
        "factor_list" => {
            let (c, v) = p.factor_list();
            pair(x(c), factors(v))
        }
        "factor_list_include" => factors(p.factor_list_include()),
        "ground_roots" => ground_roots(p),
        "nth_power_roots_poly" => node(nth_power_roots_poly(p, one())),
        "make_monic_over_integers_by_scaling_roots" => {
            none();
            let (t, c) = p.make_monic_over_integers_by_scaling_roots();
            // (a polynomial that is monic already comes with `ZZ.one`)
            let same = p.rep.is_monic() && p.dom().is_zz();
            pair(node(t), if same { int(1) } else { x(c) })
        }
        "copy" => x(e.clone()),
        name if super::routes_core::has_method(e, name) => {
            let v = super::routes_core::method(e, name, args);
            v.unwrap_or_else(|_| not_ported(format!("the method Poly.{name}")))
        }
        _ => not_ported(format!("the method Poly.{name}")),
    }
}

fn monom_obj_ninf(v: &[i64]) -> Obj {
    Obj::tuple(v.iter().map(|i| int(*i)).collect())
}

/// The other operand of a method that starts with `f._unify(g)`.
fn other(p: &Poly, g: &Expr) -> Poly {
    match Poly::of(g) {
        Some(g) => g.clone(),
        None => {
            let u = p.unify_expr(g);
            u.per(u.g.clone().into_owned())
        }
    }
}

/// `Monomial(monom, f.gens).exponents`.
fn monomial(p: &Poly, m: &Obj) -> Vec<i64> {
    match m {
        Obj::Tuple(_) | Obj::List(_) => monom(m),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e
            .args()
            .iter()
            .map(|i| small(&Obj::Expr(i.clone())))
            .collect(),
        m => {
            let e = sympify_expr(m);
            let opt = Options::with_gens(&p.gens).done();
            let (rep, _) = crate::polys::polyutils::dict_from_expr(&e, &opt);
            let mut t = rep.iter();
            match (t.next(), t.next()) {
                (Some((m, c)), None) if c.is_Integer() && c.p() == Int::from(1) => m.clone(),
                _ => raise(
                    ErrorKind::ValueError,
                    format!("Expected a monomial got {e}"),
                ),
            }
        }
    }
}

/// `f.ground_roots()`.
pub(super) fn ground_roots(p: &Poly) -> Obj {
    let roots = p.ground_roots();
    dict(
        roots
            .iter()
            .map(|(r, k)| (Obj::Expr(r.clone()), int(*k)))
            .collect(),
    )
}

/// `f.nth_power_roots_poly(n)`.
pub(super) fn nth_power_roots_poly(p: &Poly, n: &Obj) -> Poly {
    if p.gens.len() != 1 {
        raise(
            ErrorKind::MultivariatePolynomialError,
            "must be a univariate polynomial",
        );
    }
    let n = sympify_expr(n);
    if !n.is_Integer() || !n.p().is_positive() {
        raise(
            ErrorKind::ValueError,
            format!("'n' must an integer and n >= 1, got {n}"),
        );
    }
    let y = &p.gens[0];
    let t = crate::symbol::dummy(Some("t"), &[]);
    let g = crate::ops::sub(&crate::ops::pow(y, &n), &t);
    let g = Poly::with_gens(&g, &[y.clone(), t.clone()]);
    match p.resultant(&g) {
        PolyOr::Poly(r) => r.replace(&t, y),
        PolyOr::Expr(_) => not_ported("a resultant that is no Poly"),
    }
}

/// `f.name` of a `DMP`, `None` for a method.
pub(super) fn dmp_getattr(p: &DMP, name: &str) -> Option<Obj> {
    Some(match name {
        "dom" => Obj::Domain(p.dom.clone()),
        "lev" => int(p.lev as i64),
        "_rep" => dmp_list(p),
        "rep" => {
            crate::ctx::warn_deprecated();
            dmp_list(p)
        }
        "is_zero" => Obj::Bool(p.is_zero()),
        "is_one" => Obj::Bool(p.is_one()),
        "is_ground" => Obj::Bool(p.is_ground()),
        "is_sqf" => Obj::Bool(p.is_sqf()),
        "is_monic" => Obj::Bool(p.is_monic()),
        "is_primitive" => Obj::Bool(p.is_primitive()),
        "is_linear" => Obj::Bool(p.is_of_degree(1)),
        "is_quadratic" => Obj::Bool(p.is_of_degree(2)),
        "is_monomial" => Obj::Bool(p.is_monomial()),
        "is_homogeneous" => Obj::Bool(p.is_homogeneous()),
        "is_irreducible" => Obj::Bool(p.is_irreducible()),
        "is_cyclotomic" => Obj::Bool(p.is_cyclotomic()),
        _ => return None,
    })
}

pub(super) fn dmp_list(p: &DMP) -> Obj {
    fn walk(k: &Dom, c: &El) -> Obj {
        match c {
            El::List(v) => Obj::list(v.iter().map(|c| walk(k, c)).collect()),
            c => elem(k, c.clone()),
        }
    }
    walk(&p.dom, &El::List(p.rep.clone()))
}

pub(super) fn dmp_obj(p: DMP) -> Obj {
    Obj::Dmp(Rc::new(p))
}

/// `DMP(rep, dom, lev)`.
pub(super) fn dmp_new(mut args: Args) -> Obj {
    let [rep, dom, lev] = args.bind(["rep", "dom", "lev"], 2);
    let k = match dom {
        Some(Obj::Domain(k)) => k,
        Some(Obj::Inst(_)) => not_ported("a DMP over an old polynomial ring"),
        _ => type_error("a domain expected"),
    };
    let rep = rep.expect("required");
    if let (Obj::List(_), Some(lev)) = (&rep, &lev) {
        let lev = super::routes_agca::level(lev);
        let rep = super::routes_agca::nested_list(&k, &rep, lev);
        return dmp_obj(DMP::new(rep, &k, lev));
    }
    if lev.is_some() {
        let class = type_name(&rep);
        raise(
            ErrorKind::CoercionFailed,
            format!("expected list, got <class '{class}'>"),
        );
    }
    let El::List(rep) = super::routes_agca::nested(&k, &rep) else {
        // rep = dmp_ground(...)
        not_ported("a DMP of an element")
    };
    let (rep, lev) = rsympy_poly::densebasic::dmp_validate(rep);
    dmp_obj(DMP::new(rep, &k, lev))
}

/// `f.name(*args)` of a `DMP`.
pub(super) fn dmp_method(p: &DMP, name: &str, mut args: Args) -> Obj {
    let k = &p.dom;
    let e = |c| elem(k, c);
    let pair = |a, b| Obj::tuple(vec![a, b]);
    let value = |v| match v {
        Value::Poly(p) => dmp_obj(p),
        Value::Ground(c) => e(c),
    };
    let list = |v: Vec<DMP>| Obj::list(v.into_iter().map(dmp_obj).collect());
    let factors = |v: Vec<(DMP, i64)>| {
        Obj::list(
            v.into_iter()
                .map(|(f, k)| pair(dmp_obj(f), int(k)))
                .collect(),
        )
    };
    match name {
        "to_dict" | "to_sympy_dict" => {
            let [zero] = args.bind(["zero"], 0);
            let d = p.to_dict(flag(zero, false));
            let native = name == "to_dict";
            return dict(
                d.iter()
                    .map(|(m, c)| {
                        let c = if native {
                            e(c.clone())
                        } else {
                            Obj::Expr(to_sympy(k, c))
                        };
                        (monom_obj(m), c)
                    })
                    .collect(),
            );
        }
        "cancel" => {
            let [g, include] = args.bind(["g", "include"], 1);
            let Some(Obj::Dmp(g)) = g else {
                not_ported("DMP.cancel with this object")
            };
            if flag(include, true) {
                let (a, b) = p.cancel_include(&g);
                return pair(dmp_obj(a), dmp_obj(b));
            }
            let (a, b, f, g) = p.cancel(&g);
            let r = if k.is_field() && k.has_assoc_ring() {
                k.get_ring()
            } else {
                k.clone()
            };
            return Obj::tuple(vec![elem(&r, a), elem(&r, b), dmp_obj(f), dmp_obj(g)]);
        }
        "sqf_list" | "sqf_list_include" => {
            let [all] = args.bind(["all"], 0);
            let all = flag(all, false);
            if name == "sqf_list_include" {
                return factors(p.sqf_list_include(all));
            }
            let (c, v) = p.sqf_list(all);
            return pair(e(c), factors(v));
        }
        "integrate" | "diff" => {
            let [m, j] = args.bind(["m", "j"], 0);
            let (m, j) = (m.map_or(1, |m| integer(&m)), j.map_or(0, |j| integer(&j)));
            return dmp_obj(if name == "diff" {
                p.diff(m, j as usize)
            } else {
                p.integrate(m, j as usize)
            });
        }
        "eval" => {
            let [a, j] = args.bind(["a", "j"], 1);
            let j = j.map_or(0, |j| integer(&j));
            return value(p.eval(&convert(k, &a.expect("required")), j as usize));
        }
        "inject" => {
            let [front] = args.bind(["front"], 0);
            return dmp_obj(p.inject(flag(front, false)));
        }
        "eject" => {
            let [dom, front] = args.bind(["dom", "front"], 1);
            let Some(Obj::Domain(dom)) = dom else {
                not_ported("DMP.eject with this domain");
            };
            return dmp_obj(p.eject(&dom, flag(front, false)));
        }
        "degree" => {
            let [j] = args.bind(["j"], 0);
            return int(p.degree(j.map_or(0, |j| integer(&j))));
        }
        _ => args.no_more_keywords(),
    }
    let pos = &args.pos;
    let one = || match &pos[..] {
        [a] => a,
        _ => type_error(format!("DMP.{name}() takes one argument")),
    };
    let g = || match one() {
        Obj::Dmp(g) => (**g).clone(),
        o => not_ported(format!("DMP.{name} with a {}", type_name(o))),
    };
    let c = || convert(k, one());
    match name {
        "to_list" => dmp_list(p),
        "to_ring" => dmp_obj(p.to_ring()),
        "to_field" => dmp_obj(p.to_field()),
        "to_exact" => dmp_obj(p.to_exact()),
        "convert" => match one() {
            Obj::Domain(d) => dmp_obj(p.convert(d)),
            _ => not_ported("DMP.convert to this object"),
        },
        "mul_ground" => dmp_obj(p.mul_ground(&c())),
        "quo_ground" => dmp_obj(p.quo_ground(&c())),
        "exquo_ground" => dmp_obj(p.exquo_ground(&c())),
        "add_ground" => dmp_obj(p.add_ground(&c())),
        "sub_ground" => dmp_obj(p.sub_ground(&c())),
        "abs" => dmp_obj(p.abs()),
        "neg" => dmp_obj(p.neg()),
        // (without flint)
        "to_best" => dmp_obj(p.clone()),
        "ground_new" => dmp_obj(p.ground_new(c())),
        "add" => dmp_obj(p.add(&g())),
        "sub" => dmp_obj(p.sub(&g())),
        "mul" => dmp_obj(p.mul(&g())),
        "sqr" => dmp_obj(p.sqr()),
        "pow" => dmp_obj(p.pow(integer(one()))),
        "pdiv" => {
            let (a, b) = p.pdiv(&g());
            pair(dmp_obj(a), dmp_obj(b))
        }
        "pquo" => dmp_obj(p.pquo(&g())),
        "prem" => dmp_obj(p.prem(&g())),
        "pexquo" => dmp_obj(p.pexquo(&g())),
        "div" => {
            let (a, b) = p.div(&g());
            pair(dmp_obj(a), dmp_obj(b))
        }
        "quo" => dmp_obj(p.quo(&g())),
        "rem" => dmp_obj(p.rem(&g())),
        "exquo" => dmp_obj(p.exquo(&g())),
        "degree_list" => monom_obj_ninf(&p.degree_list()),
        "total_degree" => int(p.total_degree()),
        "LC" => e(p.lc()),
        "TC" => e(p.tc()),
        "nth" => e(p.nth(&pos.iter().map(integer).collect::<Vec<_>>())),
        "max_norm" => e(p.max_norm()),
        "l1_norm" => e(p.l1_norm()),
        "l2_norm_squared" => e(p.l2_norm_squared()),
        "half_gcdex" => {
            let (a, b) = p.half_gcdex(&g());
            pair(dmp_obj(a), dmp_obj(b))
        }
        "gcdex" => {
            let (a, b, h) = p.gcdex(&g());
            Obj::tuple(vec![dmp_obj(a), dmp_obj(b), dmp_obj(h)])
        }
        "invert" => dmp_obj(p.invert(&g())),
        "revert" => dmp_obj(p.revert(small(one()))),
        "subresultants" => list(p.subresultants(&g())),
        "resultant" => value(p.resultant(&g())),
        "discriminant" => value(p.discriminant()),
        "cofactors" => {
            let (h, a, b) = p.cofactors(&g());
            Obj::tuple(vec![dmp_obj(h), dmp_obj(a), dmp_obj(b)])
        }
        "gcd" => dmp_obj(p.gcd(&g())),
        "lcm" => dmp_obj(p.lcm(&g())),
        "monic" => dmp_obj(p.monic()),
        "content" => e(p.content()),
        "primitive" => {
            let (c, f) = p.primitive();
            pair(e(c), dmp_obj(f))
        }
        "trunc" => dmp_obj(p.trunc(&c())),
        "compose" => dmp_obj(p.compose(&g())),
        "decompose" => list(p.decompose()),
        "sqf_part" => dmp_obj(p.sqf_part()),
        "factor_list" => {
            let (c, v) = p.factor_list();
            pair(e(c), factors(v))
        }
        "factor_list_include" => factors(p.factor_list_include()),
        "exclude" => {
            let (j, f) = p.exclude();
            let j = j.into_iter().map(|i| int(i as i64)).collect();
            pair(Obj::list(j), dmp_obj(f))
        }
        "permute" => {
            let order = args.pos.first().and_then(items);
            let order = order.unwrap_or_else(|| not_ported("a permutation of this type"));
            let order = super::poly_dense::places(&order, p.lev + 1);
            dmp_obj(p.permute(&order))
        }
        "deflate" => {
            let (j, f) = p.deflate();
            pair(monom_obj(&j), dmp_obj(f))
        }
        "terms_gcd" => {
            let (j, f) = p.terms_gcd();
            pair(monom_obj(&j), dmp_obj(f))
        }
        "lift" => dmp_obj(p.lift()),
        "sturm" => list(p.sturm()),
        // (without flint: DUP_Flint._validate_args)
        "to_DUP_Flint" => raise(ErrorKind::AssertionError, ""),
        _ => not_ported(format!("the method DMP.{name}")),
    }
}

/// `p.nroots(n=15, maxsteps=50, cleanup=True)`.
pub(super) fn numerical_roots(p: &Poly, [n, steps, cleanup]: [Option<Obj>; 3]) -> Obj {
    if let Some(Obj::Expr(n)) = &n
        && !n.free_symbols().is_empty()
    {
        // Its first use as a number is after these checks.
        if !p.is_univariate() || p.degree(0).is_none_or(|d| d <= 0) {
            return numerical_roots(p, [None, steps, cleanup]);
        }
        type_error("Cannot convert symbols to int");
    }
    let int = |o: Option<Obj>, default: i64| match o {
        None => default,
        Some(o) => match sympify_expr(&o).as_rational() {
            Some(q) if q.is_integer() => q.numer().as_i64().expect("a small number"),
            _ => type_error("nroots() needs integers"),
        },
    };
    let (n, steps) = (int(n, 15), int(steps, 50));
    let cleanup = cleanup.is_none_or(|c| c.truthy());
    let v = p.nroots(n, steps, cleanup);
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}
