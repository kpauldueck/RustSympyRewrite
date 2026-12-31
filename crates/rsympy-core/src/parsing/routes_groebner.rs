//! `sympy.polys.groebnertools`, `fglmtools` and the class `GroebnerBasis`.

use rsympy_num::InOrder;
use std::sync::Arc;

use rsympy_poly::groebnertools::{self as gt, CriticalPair, Half, Lbp, Sig};
use rsympy_poly::{El, Order, PolyElem, PolyRing};

use super::ast::Kind;
use super::eval::{Args, sympify_expr, type_error, type_name};
use super::polyobj::{convert, elem, monom, monom_obj, poly_elem};
use super::pyobj::Obj;
use super::routes::flag;
use super::routes_domains::{self as rd, items};
use super::routes_poly::{int, node, small};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::groebner::{GroebnerBasis, groebner};
use crate::polys::options::{self, Options};

/// The items of a Python tuple of a labeled polynomial.
fn parts<const N: usize>(o: &Obj) -> [Obj; N] {
    let v = items(o).unwrap_or_else(|| type_error("a tuple expected"));
    v.try_into()
        .unwrap_or_else(|_| raise(ErrorKind::ValueError, "not enough values to unpack"))
}

fn poly_of(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        o => not_ported(format!("a {} for an element of a ring", type_name(o))),
    }
}

fn polys_of(o: &Obj) -> Vec<PolyElem> {
    let v = match o {
        Obj::Set(v) => Some(v.to_vec()),
        o => items(o),
    };
    v.unwrap_or_else(|| not_ported("a basis of this type"))
        .iter()
        .map(poly_of)
        .collect()
}

fn ring_of(o: &Obj) -> Arc<PolyRing> {
    match o {
        Obj::Ring(r) => r.clone(),
        o => not_ported(format!("a {} for a ring", type_name(o))),
    }
}

fn sig_of(o: &Obj) -> Sig {
    let [m, i] = parts(o);
    (monom(&m), small(&i))
}

fn sig_obj(s: &Sig) -> Obj {
    Obj::tuple(vec![monom_obj(&s.0), int(s.1)])
}

fn lbp_of(o: &Obj) -> Lbp {
    let [sign, poly, num] = parts(o);
    Lbp {
        sign: sig_of(&sign),
        poly: poly_of(&poly),
        num: small(&num),
    }
}

fn lbp_obj(f: &Lbp) -> Obj {
    Obj::tuple(vec![
        sig_obj(&f.sign),
        poly_elem(f.poly.clone()),
        int(f.num),
    ])
}

fn term_of(o: &Obj, ring: &PolyRing) -> (Vec<i64>, El) {
    let [m, c] = parts(o);
    (monom(&m), convert(&ring.domain, &c))
}

fn pair_of(o: &Obj) -> CriticalPair {
    let [s, um, f, t, vm, g] = parts(o);
    let half = |sign: &Obj, term: &Obj, f: &Obj| {
        let f = lbp_of(f);
        Half {
            sign: sig_of(sign),
            term: term_of(term, &f.poly.ring),
            f: Arc::new(f),
        }
    };
    CriticalPair {
        first: half(&s, &um, &f),
        second: half(&t, &vm, &g),
    }
}

fn pair_obj(cp: &CriticalPair) -> Obj {
    let half = |h: &Half| {
        let k = &h.f.poly.ring.domain;
        let term = vec![monom_obj(&h.term.0), elem(k, h.term.1.clone())];
        [sig_obj(&h.sign), Obj::tuple(term), lbp_obj(&h.f)]
    };
    Obj::tuple([half(&cp.first), half(&cp.second)].concat())
}

/// `sig_key(s, order)`.
fn sig_key(s: &Sig, order: &Order) -> Obj {
    let key = Args::new(vec![monom_obj(&s.0)], vec![]);
    Obj::tuple(vec![
        int(-s.1),
        rd::call_object(&Obj::Order(order.clone()), key),
    ])
}

/// `lbp_key` of a signature and a number.
fn lbp_key(s: &Sig, num: i64, order: &Order) -> Obj {
    Obj::tuple(vec![sig_key(s, order), int(-num)])
}

fn tools(name: &str, args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() && name != "groebner" {
        return Err(args);
    }
    let a = args.pos.as_slice();
    let ps = |v: Vec<PolyElem>| Obj::list(v.into_iter().map(poly_elem).collect());
    Ok(match (name, a) {
        ("groebner", _) => {
            let mut args = args;
            let [f, ring, method] = args.bind(["seq", "ring", "method"], 2);
            let ring = ring_of(&ring.expect("required"));
            let method = match method {
                None | Some(Obj::None) => None,
                Some(Obj::Str(m)) => Some(m),
                Some(_) => not_ported("groebner with this method"),
            };
            let f = polys_of(&f.expect("required"));
            ps(gt::groebner(&f, &ring, method.as_deref()))
        }
        ("spoly", [f, g, _]) => poly_elem(gt::spoly(&poly_of(f), &poly_of(g))),
        ("sig", [_, _]) | ("lbp", [_, _, _]) => Obj::tuple(a.to_vec()),
        ("Sign", [f]) => parts::<3>(f)[0].clone(),
        ("Polyn", [f]) => parts::<3>(f)[1].clone(),
        ("Num", [f]) => parts::<3>(f)[2].clone(),
        ("sig_cmp", [u, v, Obj::Order(o)]) => int(gt::sig_cmp(&sig_of(u), &sig_of(v), o) as i64),
        ("sig_key", [s, Obj::Order(o)]) => sig_key(&sig_of(s), o),
        ("sig_mult", [s, m]) => sig_obj(&gt::sig_mult(&sig_of(s), &monom(m))),
        ("lbp_sub", [f, g]) => lbp_obj(&gt::lbp_sub(&lbp_of(f), &lbp_of(g))),
        ("lbp_mul_term", [f, cx]) => {
            let f = lbp_of(f);
            lbp_obj(&gt::lbp_mul_term(&f, &term_of(cx, &f.poly.ring)))
        }
        ("lbp_key", [f]) => {
            let f = lbp_of(f);
            lbp_key(&f.sign, f.num, &f.poly.ring.order)
        }
        ("critical_pair", [f, g, r]) => {
            let (f, g) = (Arc::new(lbp_of(f)), Arc::new(lbp_of(g)));
            pair_obj(&gt::critical_pair(&f, &g, &ring_of(r)))
        }
        ("cp_key", [c, r]) => {
            let (c, order) = (pair_of(c), &ring_of(r).order);
            let half = |h: &Half| lbp_key(&h.sign, h.f.num, order);
            Obj::tuple(vec![half(&c.first), half(&c.second)])
        }
        ("s_poly", [c]) => lbp_obj(&gt::s_poly(&pair_of(c))),
        ("is_rewritable_or_comparable", [s, n, b]) => {
            let b = items(b).unwrap_or_else(|| not_ported("labeled polynomials of this type"));
            let b: Vec<Lbp> = b.iter().map(lbp_of).collect();
            Obj::Bool(gt::is_rewritable_or_comparable(&sig_of(s), small(n), &b))
        }
        ("f5_reduce", [f, b]) => {
            let b = items(b).unwrap_or_else(|| not_ported("labeled polynomials of this type"));
            let b: Vec<Lbp> = b.iter().map(lbp_of).collect();
            lbp_obj(&gt::f5_reduce(&lbp_of(f), &b))
        }
        ("red_groebner", [g, _]) => ps(gt::red_groebner(polys_of(g))),
        ("is_groebner", [g, _]) => Obj::Bool(gt::is_groebner(&polys_of(g))),
        ("is_minimal" | "is_reduced", [g, r]) => {
            let ring = ring_of(r);
            let Obj::List(list) = g else {
                raise(ErrorKind::AttributeError, "sort");
            };
            // G.in_order(key=lambda g: order(g.LM))
            let mut v = polys_of(g);
            v.in_order_by(|a, b| ring.order.cmp(&a.lm(), &b.lm()));
            *list.borrow_mut() = v.iter().cloned().map(poly_elem).collect();
            Obj::Bool(gt::is_minimal(&v, &ring, name == "is_reduced"))
        }
        ("groebner_lcm", [f, g]) => poly_elem(gt::groebner_lcm(&poly_of(f), &poly_of(g))),
        ("groebner_gcd", [f, g]) => poly_elem(gt::groebner_gcd(&poly_of(f), &poly_of(g))),
        _ => return Err(args),
    })
}

/// `GroebnerBasis(F, *gens, **args)`.
fn new(mut args: Args) -> GroebnerBasis {
    options::allowed_flags(&args.kw, &["polys", "method"]);
    if args.pos.is_empty() {
        type_error("groebner() missing 1 required positional argument: 'F'");
    }
    let f = args.pos.remove(0);
    let opt = Options::build(&args.pos, &args.kw);
    let f = match &f {
        Obj::Set(v) => v.to_vec(),
        f => super::routes_poly::iterable(f).unwrap_or_else(|| match f {
            Obj::Expr(e) => type_error(format!("object of type '{}' has no len()", e.class_name())),
            _ => not_ported("groebner of this object"),
        }),
    };
    let f: Vec<Expr> = f.iter().map(sympify_expr).collect();
    groebner(&f, &opt)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(target) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    if let Some(name) = target.strip_prefix("groebnertools.") {
        return tools(name, args);
    }
    Ok(match target {
        "polytools.groebner" | "polytools.GroebnerBasis" => Obj::Expr(new(args).expr()),
        "polytools.is_zero_dimensional" => Obj::Bool(new(args).is_zero_dimensional()),
        "fglmtools.matrix_fglm" => {
            let [f, ring, to] = args.bind(["F", "ring", "O_to"], 3);
            let ring = ring_of(&ring.expect("required"));
            let to = options::monomial_key(&to.expect("required"));
            let g =
                rsympy_poly::fglmtools::matrix_fglm(&polys_of(&f.expect("required")), &ring, &to);
            Obj::list(g.into_iter().map(poly_elem).collect())
        }
        "fglmtools._representing_matrices" => {
            let [basis, g, ring] = args.bind(["basis", "G", "ring"], 3);
            let ring = ring_of(&ring.expect("required"));
            let basis = items(&basis.expect("required")).unwrap_or_default();
            let basis: Vec<_> = basis.iter().map(monom).collect();
            let g = polys_of(&g.expect("required"));
            let k = &ring.domain;
            let row = |r: Vec<El>| Obj::list(r.into_iter().map(|c| elem(k, c)).collect());
            let matrix = |m: Vec<Vec<El>>| Obj::list(m.into_iter().map(row).collect());
            let v = rsympy_poly::fglmtools::representing_matrices(&basis, &g, &ring);
            Obj::list(v.into_iter().map(matrix).collect())
        }
        _ => return Err(args),
    })
}

fn basis_of(o: &Obj) -> Option<&GroebnerBasis> {
    match o {
        Obj::Expr(e) => GroebnerBasis::of(e),
        _ => None,
    }
}

fn exprs(v: Vec<Expr>) -> Vec<Obj> {
    v.into_iter().map(Obj::Expr).collect()
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(g) = basis_of(o) else {
        return Err(args);
    };
    Ok(match name {
        "fglm" => {
            let [order] = args.bind(["order"], 1);
            let order = options::monomial_key(&order.expect("required"));
            Obj::Expr(g.fglm(&order).expr())
        }
        "reduce" => {
            let [e, auto] = args.bind(["expr", "auto"], 1);
            let (q, r) = g.reduce(&sympify_expr(&e.expect("required")), flag(auto, true));
            let q = q.iter().map(|p| g.out(p)).collect();
            Obj::tuple(vec![Obj::list(q), g.out(&r)])
        }
        "contains" => {
            let [p] = args.bind(["poly"], 1);
            Obj::Bool(g.contains(&sympify_expr(&p.expect("required"))))
        }
        "__len__" => {
            args.bind::<0>([], 0);
            int(g.basis.len() as i64)
        }
        _ => return Err(args),
    })
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let g = basis_of(o)?;
    Some(match name {
        "exprs" => Obj::list(exprs(g.exprs())),
        "polys" => Obj::list(g.basis.iter().cloned().map(node).collect()),
        "gens" => Obj::tuple(exprs(g.opt.gens.clone())),
        "domain" => Obj::Domain(g.opt.dom().clone()),
        "order" => Obj::Order(g.opt.order()),
        "is_zero_dimensional" => Obj::Bool(g.is_zero_dimensional()),
        "args" => Obj::tuple(exprs(g.expr().args().to_vec())),
        "fglm" | "reduce" | "contains" => {
            Obj::Method(std::rc::Rc::new((o.clone(), name.to_string())))
        }
        _ => return None,
    })
}

/// `GroebnerBasis.__eq__`.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let (g, other) = match (basis_of(a), basis_of(b)) {
        (Some(g), Some(h)) => return Some(g == h),
        (Some(g), None) => (g, b),
        (None, Some(g)) => (g, a),
        (None, None) => return None,
    };
    let Some(v) = items(other) else {
        return Some(false);
    };
    let same = |own: Vec<Expr>| {
        let equal = |a: Expr, b: &Obj| super::eval::py_eq(&Obj::Expr(a), b);
        own.len() == v.len() && own.into_iter().zip(&v).all(|(a, b)| equal(a, b))
    };
    let polys = g.basis.iter().map(crate::polys::Poly::expr).collect();
    Some(same(polys) || same(g.exprs()))
}

pub(crate) static AREA: super::areas::Area = super::areas::Area {
    call,
    method,
    attribute,
    binop: |_: Kind, _, _| None,
    eq,
    subscript: |o, i| {
        let g = basis_of(o)?;
        Some(super::eval::subscript(&Obj::list(exprs(g.items())), i))
    },
    contains: |o, x| {
        let v = basis_of(o)?.items();
        Some(v.into_iter().any(|e| super::eval::py_eq(&Obj::Expr(e), x)))
    },
    iterate: |o| Some(exprs(basis_of(o)?.items())),
    len: |o| Some(basis_of(o)?.basis.len()),
    ..super::areas::Area::NONE
};
