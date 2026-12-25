//! The functions of `sympy.polys.rootisolation` by name, called on dense
//! polynomials or as methods of a `PolyRing`.

use rsympy_num::Rational;
use rsympy_poly::rootisolation::{self as iso, Exclude, Isolate, Refine};
use rsympy_poly::{Dom, El};

use super::eval::{Args, py_eq, type_error};
use super::polyobj::elem;
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::items;
use super::routes_poly::{int, small};
use super::routes_roots::{
    complex_objs, dense, dense_of, dict_obj, mpq, mpq_pair, pair_of, ratio, real_obj, tuple2,
};
use crate::error::not_ported;

/// The names in the table of [`call`].
const NAMES: [&str; 15] = [
    "dup_sturm",
    "dup_root_upper_bound",
    "dup_root_lower_bound",
    "dup_cauchy_upper_bound",
    "dup_cauchy_lower_bound",
    "dup_mignotte_sep_bound_squared",
    "dup_refine_real_root",
    "dup_isolate_real_roots_sqf",
    "dup_isolate_real_roots",
    "dup_isolate_real_roots_list",
    "dup_count_real_roots",
    "dup_count_complex_roots",
    "dup_isolate_complex_roots_sqf",
    "dup_isolate_all_roots_sqf",
    "dup_isolate_all_roots",
];

fn quotient(o: Option<Obj>) -> Option<Rational> {
    given(o).map(|o| ratio(&o))
}

fn corners((a, b): &(iso::Pair, iso::Pair)) -> Obj {
    tuple2(mpq_pair(a), mpq_pair(b))
}

/// `R.name(*args)`, or `Err` when `name` is of another module.
pub(super) fn ring_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Ring(r) = o else { return Err(args) };
    if !NAMES.contains(&name) {
        return Err(args);
    }
    let k = &r.domain;
    let poly = |o: &Obj| super::poly_dense::ring_poly(r, o);
    if args.pos.is_empty() {
        type_error(format!("PolyRing.{name}() missing 1 required argument"));
    }
    let f = args.pos.remove(0);
    if name == "dup_isolate_real_roots_list" {
        let v = items(&f).unwrap_or_else(|| type_error("a list expected"));
        return Ok(isolate_list(
            &v.iter().map(poly).collect::<Vec<_>>(),
            k,
            args,
        ));
    }
    if name == "dup_sturm" {
        let v = iso::dup_sturm(&poly(&f), k).into_iter();
        let of = |g: Vec<El>| super::polyobj::poly_elem(r.from_dense(&g));
        return Ok(Obj::list(v.map(of).collect()));
    }
    Ok(call(name, &poly(&f), k, args))
}

/// `sympy.polys.rootisolation.name(*args)`.
pub(super) fn function(name: &str, mut args: Args) -> Result<Obj, Args> {
    if !NAMES.contains(&name) {
        return Err(args);
    }
    let Some(at) = args.pos.iter().position(|o| matches!(o, Obj::Domain(_))) else {
        return Err(args);
    };
    let Obj::Domain(k) = args.pos.remove(at) else {
        unreachable!("a domain")
    };
    if at == 0 {
        type_error("a dense polynomial expected");
    }
    let f = args.pos.remove(0);
    if name == "dup_isolate_real_roots_list" {
        let v = items(&f).unwrap_or_else(|| type_error("a list expected"));
        let v: Vec<_> = v.iter().map(|f| dense_of(&k, f)).collect();
        return Ok(isolate_list(&v, &k, args));
    }
    let f = dense_of(&k, &f);
    if name == "dup_sturm" {
        let v = iso::dup_sturm(&f, &k);
        return Ok(Obj::list(v.iter().map(|g| dense(&k, g)).collect()));
    }
    Ok(call(name, &f, &k, args))
}

fn isolate_list(polys: &[Vec<El>], k: &Dom, mut args: Args) -> Obj {
    let names = ["eps", "inf", "sup", "strict", "basis", "fast"];
    let [eps, inf, sup, strict, basis, fast] = args.bind(names, 0);
    let o = Isolate {
        eps: quotient(eps),
        inf: quotient(inf),
        sup: quotient(sup),
        strict: flag(strict, false),
        basis: flag(basis, false),
        fast: flag(fast, false),
    };
    let item = |(v, indices, f): &iso::Isolated<iso::Indices>| {
        let indices = indices.iter().map(|(i, k)| (int(*i as i64), int(*k)));
        let mut item = vec![mpq_pair(v), dict_obj(indices.collect())];
        item.extend(f.as_ref().map(|f| dense(&Dom::ZZ, f)));
        Obj::tuple(item)
    };
    let found = iso::dup_isolate_real_roots_list(polys, k, &o);
    Obj::list(found.iter().map(item).collect())
}

fn real_sqf(f: &[El], k: &Dom, o: &Isolate, blackbox: bool) -> Obj {
    Obj::list(if blackbox {
        (iso::real_intervals(f, k, o).iter())
            .map(real_obj)
            .collect()
    } else {
        (iso::dup_isolate_real_roots_sqf(f, k, o).0.iter())
            .map(mpq_pair)
            .collect()
    })
}

fn complex_sqf(f: &[El], k: &Dom, o: &Isolate, blackbox: bool) -> Obj {
    let (eps, inf, sup) = (o.eps.as_ref(), o.inf.as_ref(), o.sup.as_ref());
    let find = || iso::dup_isolate_complex_roots_sqf(f, k, eps, inf, sup);
    let v = if blackbox {
        iso::keeping_edges(find)
    } else {
        find()
    };
    Obj::list(if blackbox {
        complex_objs(&v)
    } else {
        v.iter().map(|c| corners(&c.as_tuple())).collect()
    })
}

/// The functions of one polynomial.
pub(super) fn call(name: &str, f: &[El], k: &Dom, mut args: Args) -> Obj {
    let zz = || {
        if !k.is_zz() {
            not_ported(format!("{name} over another domain than ZZ"));
        }
    };
    let bound = |b: Option<Rational>| b.map_or(Obj::None, |b| mpq(&b));
    match name {
        "dup_root_upper_bound" => {
            zz();
            args.bind::<0>([], 0);
            bound(iso::dup_root_upper_bound(f))
        }
        "dup_root_lower_bound" => {
            zz();
            args.bind::<0>([], 0);
            bound(iso::dup_root_lower_bound(f))
        }
        "dup_cauchy_upper_bound" => mpq(&iso::dup_cauchy_upper_bound(f, k)),
        "dup_cauchy_lower_bound" => mpq(&iso::dup_cauchy_lower_bound(f, k)),
        "dup_mignotte_sep_bound_squared" => mpq(&iso::dup_mignotte_sep_bound_squared(f, k)),
        "dup_refine_real_root" => {
            let names = ["s", "t", "eps", "steps", "disjoint", "fast"];
            let [s, t, eps, steps, disjoint, fast] = args.bind(names, 2);
            let o = Refine {
                eps: quotient(eps),
                steps: given(steps).map(|n| small(&n)),
                disjoint: quotient(disjoint),
                fast: flag(fast, false),
            };
            let [s, t] = [s, t].map(|x| x.expect("required"));
            // (the very numbers that it was given)
            if (k.is_qq() || k.is_zz()) && py_eq(&s, &t) {
                return Obj::tuple(vec![s, t]);
            }
            let [s, t] = [s, t].map(|x| ratio(&x));
            mpq_pair(&iso::dup_refine_real_root(f, &s, &t, k, &o))
        }
        "dup_isolate_real_roots_sqf" | "dup_isolate_all_roots_sqf" => {
            let names = ["eps", "inf", "sup", "fast", "blackbox"];
            let [eps, inf, sup, fast, blackbox] = args.bind(names, 0);
            let o = Isolate {
                eps: quotient(eps),
                inf: quotient(inf),
                sup: quotient(sup),
                fast: flag(fast, false),
                ..Isolate::default()
            };
            let blackbox = flag(blackbox, false);
            let real = real_sqf(f, k, &o, blackbox);
            if name == "dup_isolate_real_roots_sqf" {
                return real;
            }
            tuple2(real, complex_sqf(f, k, &o, blackbox))
        }
        "dup_isolate_complex_roots_sqf" => {
            let [eps, inf, sup, blackbox] = args.bind(["eps", "inf", "sup", "blackbox"], 0);
            let o = Isolate {
                eps: quotient(eps),
                inf: quotient(inf),
                sup: quotient(sup),
                ..Isolate::default()
            };
            complex_sqf(f, k, &o, flag(blackbox, false))
        }
        "dup_isolate_real_roots" => {
            let [eps, inf, sup, basis, fast] = args.bind(["eps", "inf", "sup", "basis", "fast"], 0);
            let o = Isolate {
                eps: quotient(eps),
                inf: quotient(inf),
                sup: quotient(sup),
                basis: flag(basis, false),
                fast: flag(fast, false),
                ..Isolate::default()
            };
            let item = |(v, k, f): &iso::Isolated<i64>| {
                let mut item = vec![mpq_pair(v), int(*k)];
                item.extend(f.as_ref().map(|f| dense(&Dom::ZZ, f)));
                Obj::tuple(item)
            };
            let found = iso::dup_isolate_real_roots(f, k, &o);
            Obj::list(found.iter().map(item).collect())
        }
        "dup_isolate_all_roots" => {
            let [eps, inf, sup, fast] = args.bind(["eps", "inf", "sup", "fast"], 0);
            let o = Isolate {
                eps: quotient(eps),
                inf: quotient(inf),
                sup: quotient(sup),
                fast: flag(fast, false),
                ..Isolate::default()
            };
            let (real, complex) = iso::dup_isolate_all_roots(f, k, &o);
            let real = real.iter().map(|(v, k)| tuple2(mpq_pair(v), int(*k)));
            let complex = complex.iter().map(|(v, k)| tuple2(corners(v), int(*k)));
            tuple2(Obj::list(real.collect()), Obj::list(complex.collect()))
        }
        "dup_count_real_roots" => {
            let bounds = args.bind(["inf", "sup"], 0);
            let [inf, sup] = bounds.map(|b| quotient(b).map(El::Rat));
            int(iso::dup_count_real_roots(f, k, inf.as_ref(), sup.as_ref()))
        }
        "dup_count_complex_roots" => {
            let [inf, sup, exclude] = args.bind(["inf", "sup", "exclude"], 0);
            let [inf, sup] = [inf, sup].map(|b| given(b).map(|b| pair_of(&b)));
            let exclude = match given(exclude) {
                None | Some(Obj::Bool(false)) => Exclude::Nothing,
                Some(Obj::Bool(true)) => Exclude::LowerRight,
                Some(o) => {
                    let name = |o: &Obj| match o {
                        Obj::Str(s) => s.to_string(),
                        _ => type_error("the name of an edge or corner expected"),
                    };
                    let v = items(&o).unwrap_or_else(|| vec![o.clone()]);
                    Exclude::These(v.iter().map(name).collect())
                }
            };
            let n = iso::dup_count_complex_roots(f, k, inf.as_ref(), sup.as_ref(), &exclude);
            int(n)
        }
        _ => unreachable!("a name in NAMES"),
    }
}

/// `dict(p)` of a `PolyElement`: its coefficients by monomial.
pub(super) fn terms_dict(o: &Obj) -> Option<Obj> {
    let Obj::Elem(e) = o else { return None };
    let El::Poly(p) = &e.1 else { return None };
    let k = &p.ring.domain;
    let pair = |(m, c): (&Vec<i64>, &El)| {
        let m = m.iter().map(|&i| int(i)).collect();
        (Obj::tuple(m), elem(k, c.clone()))
    };
    Some(dict_obj(p.d.iter().map(pair).collect()))
}
