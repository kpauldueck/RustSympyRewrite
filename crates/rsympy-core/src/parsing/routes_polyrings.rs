//! What works on the elements of polynomial rings beside their own methods:
//! `sympy.polys.specialpolys` (the Swinnerton-Dyer and Fateman polynomials),
//! `heuristicgcd`, and methods of `PolyRing` and `PolyElement` that the
//! dense layer does not have by name.

use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::{
    Dmp, Dom, El, PolyElem, PolyRing, factortools, modulargcd, rings, specialpolys as dense,
};

use super::areas::Area;
use super::eval::{Args, type_error, type_name};
use super::polyobj::{elem, own_domain, poly_elem, ring_index};
use super::pyobj::Obj;
use super::routes::flag;
use super::routes_domains::items;
use super::routes_poly::{int, node, small};
use super::{poly_dense, routes_isolation};
use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::{domains, specialpolys as sp};

pub(super) const AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};

/// The polynomial that `o` is.
fn poly_of(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        o => not_ported(format!("a {} for an element of a ring", type_name(o))),
    }
}

fn polys(v: impl IntoIterator<Item = PolyElem>) -> Obj {
    Obj::tuple(v.into_iter().map(poly_elem).collect())
}

/// The methods of `dict` that change it.
pub(super) const OF_DICT: &[&str] = &["clear", "pop", "popitem", "setdefault", "update"];

/// An element of a ring after `change`, which gets the element as a `dict`,
/// and what `change` gives.
pub(super) fn as_dict<T>(obj: &Obj, change: impl FnOnce(&Obj) -> T) -> Option<(Obj, T)> {
    let Obj::Elem(e) = obj else { return None };
    let El::Poly(p) = &e.1 else { return None };
    let k = &p.ring.domain;
    let monom = |m: &Vec<i64>| Obj::tuple(m.iter().map(|&n| int(n)).collect());
    let terms = p.d.iter().map(|(m, c)| (monom(m), elem(k, c.clone())));
    let dict = super::eval::new_dict(terms.collect());
    let answer = change(&dict);
    let Obj::Dict(dict) = dict else {
        unreachable!("made above")
    };
    let mut p = (**p).clone();
    p.d = Default::default();
    for (m, c) in dict.borrow().to_vec() {
        let Obj::Tuple(m) = &m else {
            not_ported("this key of a PolyElement");
        };
        if m.len() != p.ring.ngens() {
            not_ported("a monomial of another length in a PolyElement");
        }
        let c = match own_domain(&c) {
            Some((k, c)) if k == p.ring.domain => c,
            _ => not_ported("a PolyElement with a coefficient of another domain"),
        };
        p.d.insert(m.iter().map(small).collect(), c);
    }
    Some((poly_elem(p), answer))
}

/// `p` after `p[monom] = coeff`, or `del p[monom]`, for an element of a ring.
pub(super) fn with_item(obj: &Obj, index: &Obj, value: Option<&Obj>) -> Option<Obj> {
    let (new, ()) = as_dict(obj, |dict| match value {
        Some(v) => _ = super::dispatch::set_subscript(dict, index, v),
        None => super::pyrun::methods::delete_item(dict, index),
    })?;
    Some(new)
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let Some(rest) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    if let Some(name) = rest.strip_prefix("specialpolys.") {
        return special(name, args);
    }
    if rest == "heuristicgcd.heugcd" {
        let (f, g) = same_ring(args, "heugcd");
        let (h, a, b) = rings::heugcd(&f, &g);
        return Ok(polys([h, a, b]));
    }
    if let Some(name) = rest.strip_prefix("modulargcd.") {
        return modular(name, args);
    }
    Err(args)
}

fn modular(name: &str, mut args: Args) -> Result<Obj, Args> {
    let gcd = match name {
        "modgcd_univariate" => modulargcd::modgcd_univariate,
        "modgcd_bivariate" => modulargcd::modgcd_bivariate,
        "modgcd_multivariate" => modulargcd::modgcd_multivariate,
        "func_field_modgcd" => |f: &PolyElem, g: &PolyElem| {
            let z = domains::wrap(&crate::symbol::dummy(Some("z"), &[]));
            modulargcd::func_field_modgcd(f, g, &z)
        },
        "_func_field_modgcd_m" => {
            let [f, g, m] = args.bind(["f", "g", "minpoly"], 3).map(needed);
            let (f, g, m) = (poly_of(&f), poly_of(&g), poly_of(&m));
            if f.ring != g.ring || f.ring.ngens() != 2 || m.ring != f.ring.drop_gen(0) {
                not_ported("_func_field_modgcd_m in other rings");
            }
            return Ok(poly_elem(modulargcd::func_field_modgcd_m(&f, &g, &m)));
        }
        "_LC" | "_deg" => {
            let [f] = args.bind(["f"], 1).map(needed);
            let f = poly_of(&f);
            if name == "_LC" {
                return Ok(poly_elem(modulargcd::lc_last(&f)));
            }
            let n = f.ring.ngens() - 1;
            let heads = f.d.keys().map(|m| m[..n].to_vec());
            let deg = heads.fold(vec![0; n], Ord::max);
            return Ok(Obj::tuple(deg.into_iter().map(int).collect()));
        }
        "_primitive" => {
            let [f, p] = args.bind(["f", "p"], 2).map(needed);
            let (f, p) = (poly_of(&f), small(&p));
            if !f.ring.domain.is_zz() || p < 2 {
                not_ported("_primitive of these");
            }
            let (c, f) = modulargcd::primitive(&f, p);
            return Ok(polys([c, f]));
        }
        "_to_ZZ_poly" | "_to_ANP_poly" => {
            let [f, r] = args.bind(["f", "ring"], 2).map(needed);
            let Obj::Ring(r) = r else {
                not_ported("a ring of this type");
            };
            let f = poly_of(&f);
            return Ok(poly_elem(if name == "_to_ZZ_poly" {
                modulargcd::to_zz_poly(&f, &r)
            } else {
                modulargcd::to_anp_poly(&f, &r)
            }));
        }
        "_chinese_remainder_reconstruction_univariate"
        | "_chinese_remainder_reconstruction_multivariate" => {
            let [f, g, p, q] = args.bind(["hp", "hq", "p", "q"], 4).map(needed);
            let (Obj::Int(p), Obj::Int(q)) = (p, q) else {
                not_ported("moduli of this type");
            };
            let (f, g) = (poly_of(&f), poly_of(&g));
            if f.ring != g.ring || !p.gcd(&q).is_one() {
                not_ported("a Chinese remainder reconstruction of these");
            }
            let of = if name.ends_with("_univariate") {
                modulargcd::chinese_remainder_univariate
            } else {
                modulargcd::chinese_remainder_multivariate
            };
            return Ok(poly_elem(of(&f, &g, &p, &q)));
        }
        _ => return Err(args),
    };
    let [f, g] = args.bind(["f", "g"], 2).map(needed);
    let (h, a, b) = gcd(&poly_of(&f), &poly_of(&g));
    Ok(polys([h, a, b]))
}

fn needed(o: Option<Obj>) -> Obj {
    o.expect("required")
}

/// The arguments of a gcd in `ZZ[X]`: `assert f.ring == g.ring and
/// f.ring.domain.is_ZZ`.
fn same_ring(mut args: Args, name: &str) -> (PolyElem, PolyElem) {
    args.no_more_keywords();
    if args.pos.len() != 2 {
        type_error(format!("{name}() takes 2 positional arguments"));
    }
    let g = poly_of(&args.pos.pop().expect("two"));
    let f = poly_of(&args.pos.pop().expect("two"));
    if f.ring != g.ring || !f.ring.domain.is_zz() {
        raise(ErrorKind::AssertionError, "");
    }
    (f, g)
}

fn special(name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "swinnerton_dyer_poly" {
        let [n, x, p] = args.bind(["n", "x", "polys"], 1);
        let n = small(&n.expect("required"));
        let x = match x {
            None | Some(Obj::None) => None,
            Some(Obj::Expr(e)) => Some(e),
            Some(_) => not_ported("a generator of this type"),
        };
        let x = x.unwrap_or_else(|| crate::symbol::dummy(Some("x"), &[]));
        return Ok(if flag(p, false) {
            node(sp::swinnerton_dyer_as_poly(n, &x))
        } else {
            Obj::Expr(sp::swinnerton_dyer_poly(n, &x))
        });
    }
    if let Some(name) = name.strip_prefix("dmp_fateman_poly_F_") {
        let [n, k] = args.bind(["n", "K"], 2);
        let Some(Obj::Domain(k)) = k else {
            return Err(args);
        };
        let n = small(&n.expect("required"));
        let (f, g, h) = dense_fateman(name, n, &k);
        let of = |f: Dmp| super::poly_dense::plain(&k, El::List(f));
        return Ok(Obj::tuple(vec![of(f), of(g), of(h)]));
    }
    if let Some(name) = name.strip_prefix("fateman_poly_F_") {
        let [n] = args.bind(["n"], 1);
        let n = small(&n.expect("required"));
        let n = usize::try_from(n).unwrap_or_else(|_| not_ported("Fateman polynomials of n < 0"));
        let (f, g, h) = match name {
            "1" => sp::fateman_poly_f_1(n),
            "2" => sp::fateman_poly_f_2(n),
            _ => sp::fateman_poly_f_3(n),
        };
        return Ok(Obj::tuple(vec![node(f), node(g), node(h)]));
    }
    Err(args)
}

fn dense_fateman(name: &str, n: i64, k: &Dom) -> (Dmp, Dmp, Dmp) {
    let n = usize::try_from(n).unwrap_or_else(|_| not_ported("Fateman polynomials of n < 0"));
    match name {
        "1" => dense::dmp_fateman_poly_f_1(n, k),
        "2" => dense::dmp_fateman_poly_f_2(n, k),
        _ => dense::dmp_fateman_poly_f_3(n, k),
    }
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Ring(r) => ring_method(r, name, args),
        Obj::Elem(e) => match &e.1 {
            El::Poly(p) if matches!(name, "imul_num" | "_iadd_monom" | "_iadd_poly_monom") => {
                Ok(in_place(obj, p, name, args))
            }
            El::Poly(_) if name == "get" => {
                let of = |dict: &Obj| super::dispatch::method(dict, name, args.pos, args.kw);
                Ok(as_dict(obj, of).expect("an element of a ring").1)
            }
            El::Poly(p) => elem_method(p, name, args),
            _ => Err(args),
        },
        _ => Err(args),
    }
}

fn ring_method(r: &Arc<PolyRing>, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = name.strip_prefix("fateman_poly_F_") {
        let (f, g, h) = dense_fateman(name, r.ngens() as i64 - 1, &r.domain);
        return Ok(polys([f, g, h].map(|f| r.from_dense(&f))));
    }
    let ours = matches!(name, "dmp_zz_wang" | "dmp_zz_wang_hensel_lifting");
    if !ours || r.ngens() < 2 || !r.domain.is_zz() {
        return Err(args);
    }
    let of = |v: Vec<Dmp>| Obj::list(v.iter().map(|f| poly_elem(r.from_dense(f))).collect());
    let u = r.ngens() - 1;
    let list = |o: &Obj| items(o).unwrap_or_else(|| not_ported("this argument"));
    let ints = |o: &Obj| -> Vec<Int> {
        let one = |o: &Obj| match o {
            Obj::Int(n) => n.clone(),
            _ => not_ported("a list of other things than integers"),
        };
        list(o).iter().map(one).collect()
    };
    if name == "dmp_zz_wang" {
        let [f, m, seed] = args.bind(["f", "mod", "seed"], 1);
        let f = poly_dense::ring_poly(r, &f.expect("required"));
        let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
        let m = given(m).map(|m| small(&m));
        let seed = given(seed).map(|s| ints(&s));
        return Ok(of(factortools::dmp_zz_wang_seeded(
            &f,
            u,
            m,
            seed.as_deref(),
        )));
    }
    let [f, h, lc, a, p] = args
        .bind(["f", "H", "LC", "A", "p"], 5)
        .map(|o| o.expect("required"));
    let part = |symbols: &[rsympy_poly::Obj], v: &Obj| -> Vec<Dmp> {
        let r = r.with_symbols(symbols.to_vec());
        list(v)
            .iter()
            .map(|f| poly_dense::ring_poly(&r, f))
            .collect()
    };
    let f = poly_dense::ring_poly(r, &f);
    let h = part(&r.symbols[..1], &h);
    let lc = part(&r.symbols[1..], &lc);
    let a: Vec<El> = ints(&a).into_iter().map(El::Int).collect();
    let Obj::Int(p) = p else {
        not_ported("a prime of this type");
    };
    let v = factortools::dmp_zz_wang_hensel_lifting(&f, &h, &lc, &a, &p, u);
    Ok(of(v))
}

/// The methods that change the element, which SymPy does unless it is a
/// generator of its ring. The elements here do not change, so this is for one
/// that only the evaluator holds (as the object and in the method).
fn in_place(obj: &Obj, p: &PolyElem, name: &str, mut args: Args) -> Obj {
    let Obj::Elem(e) = obj else {
        unreachable!("an element")
    };
    let ring = &p.ring;
    let k = &ring.domain;
    let is_gen = ring.gens().contains(p);
    if !is_gen && std::rc::Rc::strong_count(e) > 2 {
        not_ported(format!("PolyElement.{name} of an element that has a name"));
    }
    let coeff = |c: &Obj| match own_domain(c) {
        Some((d, c)) if d == *k => c,
        _ => not_ported("a coefficient of another domain"),
    };
    let term = |mc: &Obj| {
        let mc = items(mc).unwrap_or_else(|| type_error("cannot unpack this object"));
        let [m, c] = mc.as_slice() else {
            raise(ErrorKind::ValueError, "expected two values to unpack")
        };
        let m: Vec<i64> = match items(m) {
            Some(m) if m.len() == ring.ngens() => m.iter().map(small).collect(),
            _ => not_ported("a monomial of this type"),
        };
        (m, coeff(c))
    };
    let mut p = p.clone();
    let put = |p: &mut PolyElem, m: Vec<i64>, c: El| {
        if c.truthy() {
            p.d.insert(m, c);
        } else if p.d.remove(&m).is_none() {
            raise(ErrorKind::KeyError, "this monomial");
        }
    };
    match name {
        "_iadd_monom" => {
            let [mc] = args.bind(["mc"], 1).map(needed);
            let (m, c) = term(&mc);
            match p.d.get(&m).cloned() {
                None => _ = p.d.insert(m, c),
                Some(old) => put(&mut p, m, k.add(&old, &c)),
            }
        }
        "_iadd_poly_monom" => {
            let [q, mc] = args.bind(["p2", "mc"], 2).map(needed);
            let (q, (m, c)) = (poly_of(&q), term(&mc));
            if q.ring != *ring {
                not_ported("an element of another ring");
            }
            for (n, d) in q.d.iter() {
                let n: Vec<i64> = n.iter().zip(&m).map(|(a, b)| a + b).collect();
                let old = p.d.get(&n).cloned().unwrap_or_else(|| k.zero());
                put(&mut p, n, k.add(&old, &k.mul(d, &c)));
            }
        }
        _ => {
            let [c] = args.bind(["c"], 1).map(needed);
            if is_gen {
                return super::eval::binop(super::ast::Kind::Mult, obj, &c);
            }
            if !c.truthy() {
                return Obj::None;
            }
            let c = coeff(&c);
            for (_, old) in p.d.iter_mut() {
                *old = k.mul(old, &c);
            }
        }
    }
    poly_elem(p)
}

fn elem_method(p: &PolyElem, name: &str, mut args: Args) -> Result<Obj, Args> {
    let r = &p.ring;
    let univariate = |what: &str| {
        if r.ngens() != 1 {
            raise(ErrorKind::MultivariatePolynomialError, what.to_string());
        }
    };
    match name {
        "shift" => {
            let [a] = args.bind(["a"], 1);
            univariate("shift: use shift_list instead");
            let a = match a.expect("required") {
                Obj::Int(n) => elem(&r.domain, r.domain.from_int(&n)),
                a => a,
            };
            let args = [poly_elem(p.clone()), a];
            Ok(poly_dense::ring_method(r, "dup_shift", &args, &[]).expect("in the table"))
        }
        // (the coefficients are truncated in turn, which the Python int p
        // as an element of the domain would not do)
        "trunc_ground" | "rem_ground" if r.domain.is_poly() => match args.pos.first() {
            Some(Obj::Int(n)) if args.pos.len() == 1 && !n.is_zero() => {
                args.no_more_keywords();
                Ok(poly_elem(modulargcd::trunc(p, n)))
            }
            _ => Err(args),
        },
        "sturm" => {
            let [] = args.bind([], 0);
            univariate("sturm sequence");
            let args = Args::new(vec![poly_elem(p.clone())], vec![]);
            routes_isolation::ring_method(&Obj::Ring(r.clone()), "dup_sturm", args)
        }
        "subresultants" => {
            let zero = |o: Option<&Obj>| match o {
                Some(Obj::Elem(e)) => matches!(&e.1, El::Poly(q) if q.ring == *r && q.is_zero()),
                _ => false,
            };
            let g_zero = zero(args.pos.first());
            let Some(Obj::Elem(g)) = args.pos.first() else {
                return Err(args);
            };
            if !p.is_zero() && !g_zero {
                return Err(args);
            }
            let El::Poly(g) = &g.1 else {
                return Err(args);
            };
            let g = (**g).clone();
            let [_, x] = args.bind(["g", "x"], 1);
            ring_index(r, x.as_ref());
            // (the greater degree comes first)
            let other = if g_zero { p.clone() } else { g };
            Ok(Obj::list(if other.is_zero() {
                vec![int(0), int(0)]
            } else {
                vec![poly_elem(other), int(1)]
            }))
        }
        _ => Err(args),
    }
}
