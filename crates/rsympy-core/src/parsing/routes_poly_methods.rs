//! Methods and functions of `sympy.polys` that its own code does not call by
//! name: those of `DMP`, `PolyElement`, `PolyRing` and the fields that only
//! someone at the prompt asks for, the dense special polynomials, and the
//! inner functions of the root isolation.

use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::densebasic::{NINF, dmp_to_dict};
use rsympy_poly::{
    Dom, El, FracElem, PolyElem, PolyRing, factortools, orthopolys as ortho, rootisolation as iso,
};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::polys::{DMP, domains, options};

use super::areas::Area;
use super::eval::{self, Args, index, type_error, type_name};
use super::polyobj::{convert, elem, frac_elem, monom_obj, own_domain, poly_elem, ring_index};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::items;
use super::routes_poly::{dmp_list, dmp_obj, int, small};
use super::routes_roots::{dense, mpq_pair, ratio, tuple2};
use super::{anp, poly_dense, routes_isolation};

pub(super) const AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    let Some((module, name)) = name.split_once('.') else {
        return Err(args);
    };
    match module {
        "orthopolys" | "appellseqs" if name.starts_with("dup_") => family(name, args),
        "rootisolation" => isolation(name, args),
        "specialpolys" if args.pos.is_empty() && args.kw.is_empty() => match name {
            "f_polys" => Ok(test_polys(&F_POLYS)),
            "w_polys" => Ok(test_polys(&W_POLYS)),
            _ => Err(args),
        },
        "factortools" if name == "dup_zz_zassenhaus" => {
            let [Obj::List(_), Obj::Domain(Dom::ZZ)] = &args.pos[..] else {
                return Err(args);
            };
            let El::List(f) = poly_dense::nested(&Dom::ZZ, &args.pos[0]) else {
                unreachable!("a list")
            };
            let v = factortools::dup_zz_zassenhaus(&f);
            Ok(Obj::list(v.iter().map(|f| dense(&Dom::ZZ, f)).collect()))
        }
        "fields" if name == "vfield" => {
            // (the names that it puts into the caller's namespace are not
            // seen by an expression)
            let class = super::dispatch::object("sympy.polys.fields.FracField", true);
            Ok(super::dispatch::call(&class, args.pos, args.kw))
        }
        _ => Err(args),
    }
}

fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Dmp(p) => dmp_method(o, p, name, args),
        Obj::Ring(r) => ring_method(r, name, args),
        Obj::Field(r) => field_method(r, name, args),
        Obj::Elem(e) => match &e.1 {
            El::Alg(_) if name != "parent" && args.kw.is_empty() => {
                match anp::field_method(o, name, &args.pos) {
                    Some(v) => Ok(v),
                    None => Err(args),
                }
            }
            El::Poly(p) => poly_method(p, name, args),
            El::Frac(f) => frac_method(f, name, args),
            _ => Err(args),
        },
        Obj::Entry(e) if e.target == anp::ANP => anp::call(&format!("{}.{name}", anp::ANP), args),
        _ => Err(args),
    }
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match o {
        Obj::Elem(e) if matches!(e.1, El::Alg(_)) => anp::field_attribute(o, name),
        Obj::Entry(e)
            if e.target == anp::ANP && ["new", "zero", "one", "from_list"].contains(&name) =>
        {
            Some(Obj::Method(std::rc::Rc::new((o.clone(), name.to_string()))))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// the dense special polynomials

/// `dup_<family>(n, *params, K)`.
fn family(name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(Obj::Domain(k)) = args.pos.last().cloned() else {
        return Err(args);
    };
    if !args.kw.is_empty() {
        return Err(args);
    }
    let name = &name["dup_".len()..];
    let params = match name {
        "jacobi" => 2,
        "gegenbauer" | "laguerre" => 1,
        _ => 0,
    };
    if args.pos.len() != params + 2 {
        type_error(format!(
            "dup_{name}() takes {} positional arguments",
            params + 2
        ));
    }
    args.pos.pop();
    let k = &k;
    let n = small(&args.pos[0]);
    // the coefficients that are quotients: true division makes floats of the
    // elements of ZZ, and `ZZ(p, q)` is a TypeError
    let field = || {
        if !k.is_field() {
            not_ported(format!("dup_{name} over a ring"));
        }
    };
    let over = |k0: Dom| {
        if *k != k0 {
            not_ported(format!("dup_{name} over another domain"));
        }
    };
    let v: Vec<El> = args.pos[1..]
        .iter()
        .map(|a| match own_domain(a) {
            Some((k0, _)) if k0 == *k || k0.is_zz() => convert(k, a),
            _ => not_ported(format!("dup_{name} with this parameter")),
        })
        .collect();
    let f = match name {
        "jacobi" => {
            field();
            ortho::dup_jacobi(n, &v[0], &v[1], k)
        }
        "gegenbauer" => {
            field();
            ortho::dup_gegenbauer(n, &v[0], k)
        }
        "laguerre" => {
            field();
            ortho::dup_laguerre(n, &v[0], k)
        }
        "chebyshevt" => ortho::dup_chebyshevt(n, k),
        "chebyshevu" => ortho::dup_chebyshevu(n, k),
        "hermite" => ortho::dup_hermite(n, k),
        "hermite_prob" => ortho::dup_hermite_prob(n, k),
        "legendre" => {
            if n > 1 {
                field();
            }
            ortho::dup_legendre(n, k)
        }
        "spherical_bessel_fn" => ortho::dup_spherical_bessel_fn(n, k),
        "spherical_bessel_fn_minus" => ortho::dup_spherical_bessel_fn_minus(n, k),
        "bernoulli" => {
            if n > 0 {
                over(Dom::QQ);
            }
            ortho::dup_bernoulli(n, k)
        }
        "bernoulli_c" => {
            if n > 1 {
                over(Dom::QQ);
            }
            ortho::dup_bernoulli_c(n, k)
        }
        "genocchi" => {
            if n > 1 {
                over(Dom::ZZ);
            }
            ortho::dup_genocchi(n, k)
        }
        "euler" => {
            if !k.is_zz() && !k.is_qq() {
                not_ported("dup_euler over another domain");
            }
            ortho::dup_euler(n, k)
        }
        "andre" => ortho::dup_andre(n, k),
        _ => return Err(args),
    };
    Ok(dense(k, &f))
}

// ---------------------------------------------------------------------------
// polynomials to test with

/// The polynomials of `f_polys()`: the number of generators, and each
/// term as `coefficient:exponents`.
const F_POLYS: [(usize, &str); 7] = [
    (
        3,
        "\
         1:2.1.2 2:2.1.1 3:2.1.0 2:2.0.0 3:1.0.0 4:0.2.2 5:0.2.1 6:0.2.0 1:0.1.2 \
         2:0.1.1 1:0.1.0 1:0.0.0",
    ),
    (
        3,
        "\
         1:3.1.1 1:2.2.2 1:2.2.0 20:2.1.1 30:2.1.0 1:2.0.2 10:2.0.1 1:1.3.1 30:1.2.1 \
         20:1.2.0 1:1.1.3 10:1.1.2 1:1.1.1 610:1.1.0 20:1.0.2 230:1.0.1 300:1.0.0 \
         1:0.2.2 10:0.2.1 30:0.1.2 320:0.1.1 200:0.1.0 600:0.0.1 6000:0.0.0",
    ),
    (
        3,
        "\
         1:5.3.0 1:5.2.1 1:5.1.2 1:5.0.3 1:3.2.0 1:3.1.1 90:3.1.0 90:3.0.1 1:2.2.1 \
         -11:2.2.0 1:2.0.3 -11:2.0.2 1:0.1.1 -11:0.1.0 90:0.0.1 -990:0.0.0",
    ),
    (
        3,
        "\
         1:5.2.0 1:4.0.4 1:4.0.0 1:3.3.1 1:3.0.1 1:2.4.0 1:2.3.3 1:2.1.5 1:2.1.1 \
         1:1.2.4 1:1.2.0 1:1.1.7 1:1.1.3 1:1.1.2 1:0.2.1 1:0.1.4",
    ),
    (
        3,
        "\
         -1:9.8.1 -1:8.5.3 -1:7.12.2 -5:7.8.0 -1:6.9.4 1:6.7.3 3:6.7.1 -5:6.5.2 \
         -1:6.4.3 1:5.4.5 3:5.4.3 -1:5.1.5 1:4.11.4 3:4.11.2 -1:4.8.4 5:4.7.2 15:4.7.0 \
         -5:4.4.2 1:3.8.6 3:3.8.4 -1:3.5.6 5:3.4.4 15:3.4.2 1:3.3.5 3:3.3.3 -5:3.1.4 \
         1:2.0.7 3:2.0.5 1:1.7.6 3:1.7.4 5:1.3.4 15:1.3.2 1:0.4.8 3:0.4.6 5:0.0.6 \
         15:0.0.4",
    ),
    (
        3,
        "\
         -1:3.0.0 -3:2.1.0 3:2.0.1 -3:1.2.0 6:1.1.1 -3:1.0.2 -1:0.3.0 3:0.2.1 -3:0.1.2 \
         1:0.0.3",
    ),
    (
        4,
        "\
         2115:4.1.0.0 45:3.0.3.2 -45:3.0.0.2 -423:1.4.0.0 -47:1.3.0.0 141:1.1.3.0 \
         94:1.1.1.1 -9:0.3.3.2 9:0.3.0.2 -1:0.2.3.2 1:0.2.0.2 3:0.0.6.2 2:0.0.4.3 \
         -3:0.0.3.2 -2:0.0.1.3",
    ),
];

/// The polynomials of `w_polys()`: the number of generators, and each
/// term as `coefficient:exponents`.
const W_POLYS: [(usize, &str); 2] = [
    (
        3,
        "\
         4:6.4.2 4:6.3.3 -4:6.2.4 -4:6.1.5 1:5.4.3 12:5.3.1 -1:5.2.5 12:5.2.2 -12:5.1.3 \
         -12:5.0.4 8:4.4.0 6:4.3.2 8:4.3.1 -4:4.2.4 4:4.2.3 -8:4.2.2 -4:4.1.5 -2:4.1.4 \
         -8:4.1.3 2:3.4.1 1:3.3.3 -1:3.2.5 -2:3.2.3 9:3.2.1 -12:3.1.3 12:3.1.2 \
         -12:3.0.4 3:3.0.3 6:2.3.0 -6:2.2.2 8:2.2.1 -2:2.1.4 -8:2.1.3 2:2.1.2 2:1.3.1 \
         -2:1.2.3 -3:1.1.1 3:1.0.3 -2:0.2.0 2:0.1.2",
    ),
    (
        2,
        "\
         24:8.3 48:8.2 24:7.5 -72:7.2 25:6.4 2:6.3 4:6.1 8:6.0 1:5.6 1:5.3 -12:5.0 \
         1:4.5 -1:4.4 -2:4.3 292:4.2 -1:3.6 3:3.3 -1:2.5 12:2.3 48:2.0 -12:0.3",
    ),
];

fn test_polys(table: &[(usize, &str)]) -> Obj {
    let polys = table.iter().map(|(n, terms)| {
        let names = &["x", "y", "z", "t"][..*n];
        let symbols: Vec<Expr> = names.iter().map(|s| crate::symbol::symbol(s)).collect();
        let r = PolyRing::new(
            domains::wrap_all(&symbols),
            Dom::ZZ,
            rsympy_poly::Order::Lex,
        );
        let number = |t: &str| t.parse::<i64>().expect("a number");
        let terms = terms.split(' ').map(|t| {
            let (c, m) = t.split_once(':').expect("a term");
            (
                m.split('.').map(number).collect(),
                El::Int(number(c).into()),
            )
        });
        poly_elem(r.from_terms(terms))
    });
    Obj::tuple(polys.collect())
}

// ---------------------------------------------------------------------------
// rootisolation

/// The Mobius transform of four integers.
fn mobius(o: &Obj) -> [Int; 4] {
    let v = items(o).unwrap_or_else(|| not_ported("a transform of this type"));
    let v: Vec<Int> = v
        .iter()
        .map(|c| index(c).unwrap_or_else(|| not_ported("a transform of other numbers")))
        .collect();
    v.try_into()
        .unwrap_or_else(|_| type_error("a transform of four numbers expected"))
}

fn root(k: &Dom, (f, m): &(Vec<El>, [Int; 4])) -> Obj {
    let m = m.iter().map(|c| Obj::Int(c.clone())).collect();
    tuple2(dense(k, f), Obj::tuple(m))
}

fn isolation(name: &str, mut args: Args) -> Result<Obj, Args> {
    let known = [
        "dup_step_refine_real_root",
        "dup_inner_refine_real_root",
        "dup_inner_isolate_real_roots",
        "dup_inner_isolate_positive_roots",
        "dup_inner_isolate_negative_roots",
    ];
    if !known.contains(&name) {
        return Err(args);
    }
    let Some(at) = args.pos.iter().position(|o| matches!(o, Obj::Domain(_))) else {
        return Err(args);
    };
    if !matches!(args.pos.remove(at), Obj::Domain(Dom::ZZ)) || args.pos.is_empty() {
        not_ported(format!("{name} over another domain than ZZ"));
    }
    let f = args.pos.remove(0);
    let El::List(f) = poly_dense::nested(&Dom::ZZ, &f) else {
        type_error("a dense polynomial expected");
    };
    Ok(inner_isolation(name, f, args))
}

fn inner_isolation(name: &str, f: Vec<El>, mut args: Args) -> Obj {
    let quotient = |o: Option<Obj>| given(o).map(|o| ratio(&o));
    match name {
        "dup_step_refine_real_root" => {
            let [m, fast] = args.bind(["M", "fast"], 1);
            let m = mobius(&m.expect("required"));
            root(&Dom::ZZ, &iso::step_refine(f, m, flag(fast, false)))
        }
        "dup_inner_refine_real_root" => {
            let names = ["M", "eps", "steps", "disjoint", "fast", "mobius"];
            let [m, eps, steps, disjoint, fast, as_mobius] = args.bind(names, 1);
            let o = iso::Refine {
                eps: quotient(eps),
                steps: given(steps).map(|n| small(&n)),
                disjoint: quotient(disjoint),
                fast: flag(fast, false),
            };
            let found = iso::dup_inner_refine_real_root(f, mobius(&m.expect("required")), &o);
            match flag(as_mobius, false) {
                true => root(&Dom::ZZ, &found),
                false => mpq_pair(&iso::mobius_to_interval(&found.1)),
            }
        }
        "dup_inner_isolate_real_roots" => {
            let [eps, fast] = args.bind(["eps", "fast"], 0);
            let o = iso::Isolate {
                eps: quotient(eps),
                fast: flag(fast, false),
                ..iso::Isolate::default()
            };
            let v = iso::inner_isolate_real_roots(f, &o);
            Obj::list(v.iter().map(|r| root(&Dom::ZZ, r)).collect())
        }
        _ => {
            let negative = name == "dup_inner_isolate_negative_roots";
            let [eps, inf, sup, fast, as_mobius] = if negative {
                let [inf, sup, eps, fast, m] =
                    args.bind(["inf", "sup", "eps", "fast", "mobius"], 0);
                [eps, inf, sup, fast, m]
            } else {
                args.bind(["eps", "inf", "sup", "fast", "mobius"], 0)
            };
            let o = iso::Isolate {
                eps: quotient(eps),
                inf: quotient(inf),
                sup: quotient(sup),
                fast: flag(fast, false),
                ..iso::Isolate::default()
            };
            let v = iso::inner_isolate(&f, &o, negative);
            let as_mobius = flag(as_mobius, false);
            Obj::list(
                v.iter()
                    .map(|r| match as_mobius {
                        true => root(&Dom::ZZ, r),
                        false => mpq_pair(&iso::interval(&r.1, negative)),
                    })
                    .collect(),
            )
        }
    }
}

// ---------------------------------------------------------------------------
// DMP

fn univariate(p: &DMP) {
    if p.lev != 0 {
        raise(ErrorKind::ValueError, "univariate polynomial expected");
    }
}

fn multivariate_error(p: &DMP, what: &str) {
    if p.lev != 0 {
        raise(ErrorKind::PolynomialError, what.to_string());
    }
}

fn nested_tuple(o: &Obj) -> Obj {
    match o {
        Obj::List(v) => Obj::tuple(v.borrow().iter().map(nested_tuple).collect()),
        o => o.clone(),
    }
}

/// The methods of a `DMP` that [`super::routes_poly::dmp_method`] does not
/// have.
fn dmp_method(o: &Obj, p: &DMP, name: &str, mut args: Args) -> Result<Obj, Args> {
    let k = &p.dom;
    let e = |c: &El| elem(k, c.clone());
    let term = |(m, c): (Vec<i64>, El)| tuple2(monom_obj(&m), elem(k, c));
    let order = |args: &mut Args| {
        let [order] = args.bind(["order"], 0);
        given(order).map(|o| options::monomial_key(&o))
    };
    let isolate = |name: &str, args| routes_isolation::call(name, &p.rep, k, args);
    let dmp = |o: &Obj| match o {
        Obj::Dmp(g) => (**g).clone(),
        o => not_ported(format!("DMP.{name} with a {}", type_name(o))),
    };
    Ok(match name {
        "to_tuple" => {
            args.bind::<0>([], 0);
            nested_tuple(&dmp_list(p))
        }
        "to_sympy_list" => {
            args.bind::<0>([], 0);
            fn walk(k: &Dom, v: &[El]) -> Obj {
                let one = |c: &El| match c {
                    El::List(v) => walk(k, v),
                    c => Obj::Expr(domains::to_sympy(k, c)),
                };
                Obj::list(v.iter().map(one).collect())
            }
            walk(k, &p.rep)
        }
        "terms" => {
            let order = order(&mut args);
            Obj::list(p.terms(order.as_ref()).into_iter().map(term).collect())
        }
        "coeffs" => {
            let order = order(&mut args);
            Obj::list(p.coeffs(order.as_ref()).iter().map(e).collect())
        }
        "monoms" => {
            let order = order(&mut args);
            let v = p.monoms(order.as_ref());
            Obj::list(v.iter().map(|m| monom_obj(m)).collect())
        }
        "all_terms" | "all_coeffs" | "all_monoms" => {
            args.bind::<0>([], 0);
            let v = p.all_terms().into_iter();
            Obj::list(match name {
                "all_terms" => v.map(term).collect(),
                "all_coeffs" => v.map(|(_, c)| e(&c)).collect(),
                _ => v.map(|(m, _)| monom_obj(&m)).collect(),
            })
        }
        "slice" => {
            let [m, n, j] = args.bind(["m", "n", "j"], 2);
            let [m, n] = [m, n].map(|m| small(&m.expect("required")));
            dmp_obj(p.slice(m, n, j.map_or(0, |j| small(&j))))
        }
        "homogenize" => {
            let [s] = args.bind(["s"], 1);
            let s = small(&s.expect("required"));
            match usize::try_from(s) {
                Ok(s) if s <= p.lev + 1 => dmp_obj(p.homogenize(s)),
                _ => not_ported("homogenizing with this index"),
            }
        }
        "homogeneous_order" => {
            args.bind::<0>([], 0);
            match p.homogeneous_order() {
                None => Obj::None,
                Some(NINF) => Obj::Expr(crate::numbers::s::negative_infinity()),
                Some(n) => int(n),
            }
        }
        "clear_denoms" => {
            args.bind::<0>([], 0);
            let (c, f) = p.clear_denoms();
            tuple2(e(&c), dmp_obj(f))
        }
        "norm" => {
            args.bind::<0>([], 0);
            dmp_obj(p.norm())
        }
        "sqf_norm" => {
            args.bind::<0>([], 0);
            let (s, g, r) = p.sqf_norm();
            let s = s.into_iter().map(int).collect();
            Obj::tuple(vec![Obj::list(s), dmp_obj(g), dmp_obj(r)])
        }
        "gff_list" => {
            args.bind::<0>([], 0);
            univariate(p);
            let v = p.gff_list().into_iter();
            Obj::list(v.map(|(f, k)| tuple2(dmp_obj(f), int(k))).collect())
        }
        "shift" => {
            let [a] = args.bind(["a"], 1);
            univariate(p);
            dmp_obj(p.shift(&convert(k, &a.expect("required"))))
        }
        "shift_list" => {
            let [a] = args.bind(["a"], 1);
            let a = super::dispatch::iterate(&a.expect("required"));
            let a: Vec<El> = a.iter().map(|a| convert(k, a)).collect();
            if a.len() != p.lev + 1 {
                not_ported("a shift by another number of values");
            }
            dmp_obj(p.shift_list(&a))
        }
        "transform" => {
            let [f, g] = args.bind(["p", "q"], 2);
            univariate(p);
            let [f, g] = [f, g].map(|f| dmp(&f.expect("required")));
            dmp_obj(p.transform(&f, &g))
        }
        "inject" if k.is_composite() || k.is_alg() => {
            let [front] = args.bind(["front"], 0);
            dmp_obj(p.inject(flag(front, false)))
        }
        "per" => {
            let [rep] = args.bind(["rep"], 1);
            let El::List(rep) = poly_dense::nested(k, &rep.expect("required")) else {
                not_ported("a DMP of an element");
            };
            dmp_obj(DMP::new(rep, k, p.lev))
        }
        "eq" | "ne" => {
            let [g, strict] = args.bind(["g", "strict"], 1);
            let g = g.expect("required");
            let same = match &g {
                Obj::Dmp(g) if flag(strict.clone(), false) => {
                    p.lev == g.lev && *k == g.dom && p.rep == g.rep
                }
                _ if flag(strict, false) => false,
                g => eval::py_eq(o, g),
            };
            Obj::Bool(same == (name == "eq"))
        }
        "unify" | "unify_DMP" => {
            let [g] = args.bind(["g"], 1);
            let Some(Obj::Dmp(g)) = g else {
                raise(ErrorKind::UnificationFailed, "Cannot unify a DMP with this");
            };
            if p.lev != g.lev {
                raise(
                    ErrorKind::UnificationFailed,
                    "Cannot unify polynomials of two levels",
                );
            }
            if name == "unify_DMP" {
                let (f, g) = p.unify(&g);
                return Ok(tuple2(dmp_obj(f), dmp_obj(g)));
            }
            if *k != g.dom {
                not_ported("the function `per` of DMP.unify");
            }
            let per = Obj::Method(std::rc::Rc::new((o.clone(), "per".to_string())));
            let k = Obj::Domain(k.clone());
            Obj::tuple(vec![int(p.lev as i64), k, per, dmp_list(p), dmp_list(&g)])
        }
        "cauchy_upper_bound" | "cauchy_lower_bound" | "mignotte_sep_bound_squared" => {
            args.bind::<0>([], 0);
            univariate(p);
            isolate(&format!("dup_{name}"), args)
        }
        "intervals" => {
            let names = ["all", "eps", "inf", "sup", "fast", "sqf"];
            let [all, eps, inf, sup, fast, sqf] = args.bind(names, 0);
            multivariate_error(p, "Cannot isolate roots of a multivariate polynomial");
            let given = [("eps", eps), ("inf", inf), ("sup", sup), ("fast", fast)];
            let kw = given
                .into_iter()
                .filter_map(|(k, v)| Some((k.to_string(), v?)))
                .collect();
            let which = if flag(all, false) { "all" } else { "real" };
            let sqf = if flag(sqf, false) { "_sqf" } else { "" };
            let name = format!("dup_isolate_{which}_roots{sqf}");
            isolate(&name, Args::new(vec![], kw))
        }
        "refine_root" => {
            multivariate_error(p, "Cannot refine a root of a multivariate polynomial");
            isolate("dup_refine_real_root", args)
        }
        "count_real_roots" | "count_complex_roots" => {
            if p.lev != 0 {
                not_ported(format!("DMP.{name} of a multivariate polynomial"));
            }
            isolate(&format!("dup_{name}"), args)
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// rings and fields

/// `ring.dmp_to_dict` of nested lists, as an element of the ring.
fn from_dense(r: &Arc<PolyRing>, o: &Obj) -> PolyElem {
    if r.ngens() == 0 {
        not_ported("a dense polynomial without generators");
    }
    let El::List(f) = poly_dense::nested(&r.domain, o) else {
        not_ported("a dense polynomial of this type");
    };
    r.from_terms(dmp_to_dict(&f, r.ngens() - 1))
}

/// `R.wrap(element)`.
fn wrapped(r: &Arc<PolyRing>, o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if let El::Poly(p) = &e.1 => {
            if p.ring != *r {
                raise(ErrorKind::NotImplementedError, "domain conversions");
            }
            (**p).clone()
        }
        Obj::Bool(_) => not_ported("a bool as a coefficient"),
        o => r.ground_new(convert(&r.domain, o)),
    }
}

fn ring_method(r: &Arc<PolyRing>, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() && !name.starts_with("dup_inner") {
        return Err(args);
    }
    let pos = &args.pos;
    Ok(match (name, &pos[..]) {
        ("wrap", [f]) => poly_elem(wrapped(r, f)),
        ("to_dense", [f]) if r.ngens() > 0 => dense(&r.domain, &wrapped(r, f).to_dense()),
        ("from_dense" | "from_list", [f @ Obj::List(_)]) => poly_elem(from_dense(r, f)),
        // (the generators of another ring would come in the order of a set)
        ("compose", [Obj::Ring(other)]) if other == r => Obj::Ring(r.clone()),
        ("add_gens", [v]) => {
            let v = super::dispatch::iterate(v);
            let known = domains::unwrap_all(&r.symbols);
            let own = |s: &Obj| matches!(s, Obj::Expr(s) if known.contains(s));
            if r.ngens() == 1 && v.iter().all(own) {
                Obj::Ring(r.clone())
            } else {
                not_ported("a ring with the order of a set of symbols");
            }
        }
        ("dup_zz_diophantine", [f, m, p]) if r.domain.is_zz() && r.ngens() == 1 => {
            let f = items(f).unwrap_or_else(|| not_ported("this argument"));
            let f: Vec<_> = f.iter().map(|f| wrapped(r, f).to_dense()).collect();
            let p = index(p).unwrap_or_else(|| not_ported("this modulus"));
            let m = usize::try_from(small(m)).unwrap_or_else(|_| not_ported("this exponent"));
            let v = factortools::dup_zz_diophantine(&f, m, &p);
            Obj::list(v.iter().map(|f| poly_elem(r.from_dense(f))).collect())
        }
        ("dup_step_refine_real_root" | "dup_inner_refine_real_root", _) => return Err(args),
        (name, [_, ..])
            if name.starts_with("dup_inner_isolate_") && r.domain.is_zz() && r.ngens() == 1 =>
        {
            let f = wrapped(r, &args.pos.remove(0)).to_dense();
            inner_isolation(name, f, args)
        }
        _ => return Err(args),
    })
}

fn poly_method(p: &PolyElem, name: &str, mut args: Args) -> Result<Obj, Args> {
    let r = &p.ring;
    let k = &r.domain;
    let own = |o: &Obj| match o {
        Obj::Elem(e) => match &e.1 {
            El::Poly(q) if q.ring == *r => Some((**q).clone()),
            _ => None,
        },
        _ => None,
    };
    let almost = |a: &El, b: &El, tolerance: &Option<Obj>| {
        let v = [a, b].into_iter().map(|c| elem(k, c.clone()));
        let v = v.chain(tolerance.clone()).collect();
        super::dispatch::method(&Obj::Domain(k.clone()), "almosteq", v, vec![]).truthy()
    };
    Ok(match name {
        "to_dense" if r.ngens() > 0 => {
            args.bind::<0>([], 0);
            dense(k, &p.to_dense())
        }
        // (no element here has a coefficient that is zero)
        "strip_zero" => {
            args.bind::<0>([], 0);
            Obj::None
        }
        "new" => {
            let [init] = args.bind(["init"], 1);
            match own(&init.expect("required")) {
                Some(q) => poly_elem(q),
                None => not_ported("PolyElement.new of this object"),
            }
        }
        "extract_ground" => {
            let [g] = args.bind(["g"], 1);
            let Some(g) = g.as_ref().and_then(own) else {
                not_ported("extract_ground with this object");
            };
            let c = k.gcd(&p.content(), &g.content());
            let (f, g) = (p.quo_ground(&c), g.quo_ground(&c));
            Obj::tuple(vec![elem(k, c), poly_elem(f), poly_elem(g)])
        }
        "almosteq" => {
            let [q, tolerance] = args.bind(["p2", "tolerance"], 1);
            let (q, tolerance) = (q.expect("required"), given(tolerance));
            Obj::Bool(if let Some(q) = own(&q) {
                p.d.len() == q.d.len()
                    && p.d
                        .iter()
                        .all(|(m, a)| q.d.get(m).is_some_and(|b| almost(a, b, &tolerance)))
            } else if p.d.len() > 1 {
                false
            } else {
                match catch_any(&[ErrorKind::CoercionFailed], || convert(k, &q)) {
                    Ok(q) => almost(&p.constant(), &q, &tolerance),
                    Err(_) => false,
                }
            })
        }
        "drop_to_ground" => {
            let [g] = args.bind(["gen"], 1);
            if r.ngens() == 1 {
                raise(
                    ErrorKind::ValueError,
                    "Cannot drop only generator to ground",
                );
            }
            let i = ring_index(r, g.as_ref());
            let ground = r.with_symbols(vec![r.symbols[i].clone()]);
            let ring = r.drop_gen(i).with_domain(Dom::Poly(ground.clone()));
            let mut q = ring.zero();
            for (m, c) in p.d.iter() {
                let mut m = m.clone();
                let n = m.remove(i);
                let c = ground.term_new(vec![n], c.clone());
                let c = match q.d.get(&m) {
                    Some(El::Poly(old)) => old.add(&c),
                    _ => c,
                };
                q.d.insert(m, El::Poly(Box::new(c)));
            }
            poly_elem(q)
        }
        _ => return Err(args),
    })
}

/// `FracElement(numer, denom)`, which checks nothing but a zero denominator.
fn raw(r: &Arc<PolyRing>, numer: &Obj, denom: Option<&Obj>) -> Obj {
    let part = |o: &Obj| match o {
        Obj::Elem(e) => match &e.1 {
            El::Poly(p) if p.ring == *r => (**p).clone(),
            _ => not_ported("a fraction of elements of other rings"),
        },
        _ => not_ported("a fraction of other objects"),
    };
    let denom = denom.map_or_else(|| r.one(), part);
    if denom.is_zero() {
        raise(ErrorKind::ZeroDivisionError, "zero denominator");
    }
    frac_elem(FracElem::new_raw(r, part(numer), denom))
}

fn field_method(r: &Arc<PolyRing>, name: &str, args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() {
        return Err(args);
    }
    let pos = &args.pos;
    Ok(match (name, &pos[..]) {
        ("raw_new", [numer]) => raw(r, numer, None),
        ("raw_new", [numer, denom]) => raw(r, numer, Some(denom)),
        ("new", [_] | [_, _]) => {
            let made = raw(r, &pos[0], pos.get(1));
            let Obj::Elem(e) = &made else {
                return Err(args);
            };
            let El::Frac(f) = &e.1 else { return Err(args) };
            frac_elem(FracElem::new(&f.numer, &f.denom))
        }
        ("ground_new", [Obj::Bool(_)]) => not_ported("a bool as a coefficient"),
        ("ground_new", [a]) => super::polyobj::frac_ground(r, a),
        _ => return Err(args),
    })
}

fn frac_method(f: &FracElem, name: &str, args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() {
        return Err(args);
    }
    let r = &f.ring;
    Ok(match (name, &args.pos[..]) {
        ("raw_new", [numer]) => raw(r, numer, None),
        ("raw_new", [numer, denom]) => raw(r, numer, Some(denom)),
        ("new", [_, _]) => return field_method(r, name, args),
        ("sort_key", []) => {
            let key = |p: &PolyElem| {
                super::dispatch::method(&poly_elem(p.clone()), "sort_key", vec![], vec![])
            };
            tuple2(key(&f.denom), key(&f.numer))
        }
        _ => return Err(args),
    })
}
