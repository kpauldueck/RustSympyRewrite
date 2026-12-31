//! `sympy.polys.rootoftools`, the functions and methods of
//! `sympy.polys.polytools` that find roots, `polyfuncs`, and the intervals
//! of `rootisolation`.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Rational;
use rsympy_poly::rootisolation::{
    self as iso, ComplexInterval, Isolate, Quadrant, RealInterval, Rectangle,
};
use rsympy_poly::{Dom, El};

use super::eval::{Args, call as call_obj, sympify_expr, type_error};
use super::instance::Instance;
use super::polyobj::{convert, elem};
use super::pyobj::Obj;
use super::routes::{exprs, flag, given};
use super::routes_domains::items;
use super::routes_gaps::set;
use super::routes_poly::{int, node, small};
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::polys::options::{self, Extension, Options};
use crate::polys::polyfuncs;
use crate::polys::polyroots::{self, RationalCoeffs};
use crate::polys::polytools::{parallel_poly_from_expr, poly_from_expr};
use crate::polys::polyutils::polynomial_error;
use crate::polys::rootoftools::{self as rot, Interval, RootOf, RootOfOptions, RootSum};
use crate::polys::roots::check_eps;
use crate::polys::{Poly, partfrac};
use crate::symbol::symbol;

const REAL: &str = "sympy.polys.rootisolation.RealInterval";
const PURE_KEYS: &str = "sympy.polys.rootoftools._pure_key_dict";
const COMPLEX: &str = "sympy.polys.rootisolation.ComplexInterval";

/// The classes here whose objects are written with their state.
pub(super) const OURS: [&str; 3] = [REAL, COMPLEX, PURE_KEYS];

pub(super) fn tuple2(a: Obj, b: Obj) -> Obj {
    Obj::tuple(vec![a, b])
}

fn rational(q: &Rational) -> Expr {
    Expr::from_rational(q)
}

// ---------------------------------------------------------------------------
// the intervals

pub(super) fn mpq(q: &Rational) -> Obj {
    elem(&Dom::QQ, El::Rat(q.clone()))
}

pub(super) fn mpq_pair((a, b): &iso::Pair) -> Obj {
    tuple2(mpq(a), mpq(b))
}

pub(super) fn dict_obj(v: Vec<(Obj, Obj)>) -> Obj {
    super::routes::dict(v.into_iter(), |k| k)
}

/// A dense polynomial as the lists SymPy has.
pub(super) fn dense(k: &Dom, f: &[El]) -> Obj {
    let item = |c: &El| match c {
        El::List(v) => dense(k, v),
        c => elem(k, c.clone()),
    };
    Obj::list(f.iter().map(item).collect())
}

pub(super) fn real_obj(r: &RealInterval) -> Obj {
    let mobius = r.mobius.iter().cloned().map(Obj::Int).collect();
    let mut attributes = vec![
        ("mobius", Obj::tuple(mobius)),
        ("neg", Obj::Bool(r.neg)),
        ("f", dense(&Dom::ZZ, &r.f)),
        ("dom", Obj::Domain(Dom::ZZ)),
    ];
    if r.from_ends {
        attributes.swap(0, 1);
    }
    Obj::Inst(Instance::new(REAL, Obj::None, attributes))
}

pub(super) fn complex_obj(c: &ComplexInterval) -> Obj {
    let r = &c.r.with_edges(&c.f1, &c.f2);
    let critical = |v: &Vec<iso::Critical>| {
        let item = |(ends, indices, h): &iso::Critical| {
            let indices = indices.iter().map(|(i, k)| (int(*i as i64), int(*k)));
            let h = h.as_ref().map_or(Obj::None, |h| dense(&Dom::ZZ, h));
            Obj::tuple(vec![mpq_pair(ends), dict_obj(indices.collect()), h])
        };
        Obj::list(v.iter().map(item).collect())
    };
    let names = |v: &Vec<Quadrant>| {
        let name = |q: &Quadrant| Obj::Str(q.name().into());
        Obj::list(v.iter().map(name).collect())
    };
    // evaluating at x = 0 gives the last coefficient itself
    let sides = |f: &Obj, v: &[Vec<El>; 4]| {
        let own = |zero: bool| match f {
            Obj::List(l) if zero => l.borrow().last().cloned(),
            _ => None,
        };
        let (at_b, at_a) = (own(r.b.0.is_zero()), own(r.a.0.is_zero()));
        let side = |i: usize| dense(&Dom::QQ, &v[i]);
        Obj::tuple(vec![
            side(0),
            at_b.unwrap_or_else(|| side(1)),
            side(2),
            at_a.unwrap_or_else(|| side(3)),
        ])
    };
    let (f1, f2) = (dense(&Dom::QQ, &c.f1), dense(&Dom::QQ, &c.f2));
    let attributes = vec![
        ("a", mpq_pair(&r.a)),
        ("b", mpq_pair(&r.b)),
        ("I", Obj::tuple(r.i.iter().map(critical).collect())),
        ("Q", Obj::tuple(r.q.iter().map(names).collect())),
        ("f1", f1.clone()),
        ("F1", sides(&f1, &r.f1)),
        ("f2", f2.clone()),
        ("F2", sides(&f2, &r.f2)),
        ("dom", Obj::Domain(Dom::QQ)),
        ("conj", Obj::Bool(c.conj)),
    ];
    Obj::Inst(Instance::new(COMPLEX, Obj::None, attributes))
}

/// The intervals of a list. One and its conjugate that share their data in
/// SymPy share it here.
pub(super) fn complex_objs(v: &[ComplexInterval]) -> Vec<Obj> {
    let mut found: Vec<Obj> = Vec::with_capacity(v.len());
    for (n, c) in v.iter().enumerate() {
        let twin = v[..n].iter().position(|o| {
            std::sync::Arc::ptr_eq(&o.r, &c.r) && std::sync::Arc::ptr_eq(&o.f1, &c.f1)
        });
        let o = match twin.map(|i| &found[i]) {
            Some(Obj::Inst(i)) => {
                let same = i.attributes();
                let same = same.iter().map(|(k, v)| match k.as_str() {
                    "conj" => ("conj", Obj::Bool(c.conj)),
                    k => (k, v.clone()),
                });
                Obj::Inst(Instance::new(COMPLEX, Obj::None, same.collect()))
            }
            _ => complex_obj(c),
        };
        found.push(o);
    }
    found
}

fn interval_obj(i: &Interval) -> Obj {
    match i {
        Interval::Real(r) => real_obj(r),
        Interval::Complex(c) => complex_obj(c),
    }
}

fn unknown() -> ! {
    not_ported("an interval with other data")
}

fn list(o: &Obj) -> Vec<Obj> {
    items(o).unwrap_or_else(|| unknown())
}

fn fixed<const N: usize>(o: &Obj) -> [Obj; N] {
    list(o).try_into().unwrap_or_else(|_| unknown())
}

fn four<T>(o: &Obj, f: impl Fn(&Obj) -> T) -> [T; 4] {
    fixed::<4>(o).map(|x| f(&x))
}

pub(super) fn ratio(o: &Obj) -> Rational {
    match convert(&Dom::QQ, o) {
        El::Rat(q) => q,
        _ => unknown(),
    }
}

pub(super) fn pair_of(o: &Obj) -> iso::Pair {
    let [a, b] = fixed(o);
    (ratio(&a), ratio(&b))
}

pub(super) fn dense_of(k: &Dom, o: &Obj) -> Vec<El> {
    let item = |c: &Obj| match c {
        Obj::List(_) => El::List(dense_of(k, c)),
        c => convert(k, c),
    };
    list(o).iter().map(item).collect()
}

fn check_domain(o: &Obj, k: &Dom) {
    if !matches!(o, Obj::Domain(d) if d == k) {
        unknown();
    }
}

fn truth(o: &Obj) -> bool {
    match o {
        Obj::Bool(b) => *b,
        _ => unknown(),
    }
}

/// `RealInterval(data, f, dom)`.
fn new_real(data: &Obj, f: &Obj, dom: &Obj) -> RealInterval {
    check_domain(dom, &Dom::ZZ);
    let f = dense_of(&Dom::ZZ, f);
    match &list(data)[..] {
        [s, t] => RealInterval::new(&ratio(s), &ratio(t), &f),
        [a, b, c, d, neg] => RealInterval {
            mobius: [a, b, c, d].map(super::routes::as_int),
            neg: truth(neg),
            f,
            from_ends: false,
        },
        _ => unknown(),
    }
}

/// `ComplexInterval(a, b, I, Q, F1, F2, f1, f2, dom, conj)`.
fn new_complex(v: &[Obj], conj: bool) -> ComplexInterval {
    let [a, b, i, q, s1, s2, f1, f2, dom] = v else {
        unknown()
    };
    check_domain(dom, &Dom::QQ);
    let critical = |o: &Obj| -> Vec<iso::Critical> {
        let item = |o: &Obj| {
            let [ends, indices, h] = fixed(o);
            let Obj::Dict(d) = indices else { unknown() };
            let entry = |(i, k): &(Obj, Obj)| (small(i) as usize, small(k));
            let indices = d.borrow().iter().map(entry).collect();
            let h = given(Some(h)).map(|h| dense_of(&Dom::ZZ, &h));
            (pair_of(&ends), indices, h)
        };
        list(o).iter().map(item).collect()
    };
    let names = |o: &Obj| -> Vec<Quadrant> {
        let name = |o: &Obj| match o {
            Obj::Str(n) => Quadrant::from_name(n).unwrap_or_else(|| unknown()),
            _ => unknown(),
        };
        list(o).iter().map(name).collect()
    };
    let r = Rectangle {
        n: 1,
        a: pair_of(a),
        b: pair_of(b),
        edges: true,
        origin: None,
        i: four(i, critical),
        q: four(q, names),
        f1: four(s1, |f| dense_of(&Dom::QQ, f)),
        f2: four(s2, |f| dense_of(&Dom::QQ, f)),
    };
    ComplexInterval {
        r: Arc::new(r),
        f1: Arc::new(dense_of(&Dom::QQ, f1)),
        f2: Arc::new(dense_of(&Dom::QQ, f2)),
        conj,
    }
}

/// The interval an object is.
fn interval_of(o: &Obj) -> Option<Interval> {
    let Obj::Inst(i) = o else { return None };
    if i.is(REAL) {
        let mobius = i.get("mobius");
        let mut data = list(&mobius);
        data.push(i.get("neg"));
        let r = new_real(&Obj::tuple(data), &i.get("f"), &i.get("dom"));
        return Some(Interval::Real(r));
    }
    i.is(COMPLEX).then(|| {
        let names = ["a", "b", "I", "Q", "F1", "F2", "f1", "f2", "dom"];
        let v = names.map(|n| i.get(n));
        Interval::Complex(new_complex(&v, truth(&i.get("conj"))))
    })
}

/// `str(o)` and `repr(o)` of an interval.
pub(super) fn text(o: &Obj) -> Option<String> {
    Some(match interval_of(o)? {
        Interval::Real(r) => {
            let (a, b) = r.as_tuple();
            format!("({a}, {b})")
        }
        Interval::Complex(c) => {
            let ((ax, ay), (bx, by)) = c.as_tuple();
            format!("({ax}, {bx}) x ({ay}, {by})")
        }
    })
}

fn interval_attribute(o: &Obj, name: &str) -> Option<Obj> {
    let i = interval_of(o)?;
    let Obj::Inst(inst) = o else { return None };
    let get = |names: &[&str]| -> Vec<Obj> { names.iter().map(|n| inst.get(n)).collect() };
    Some(match (&i, name) {
        (_, "func") => inst.class(),
        (_, "refine" | "refine_disjoint" | "refine_size" | "is_disjoint" | "as_tuple")
        | (_, "_inner_refine" | "conjugate" | "refine_step") => {
            Obj::Method(Rc::new((o.clone(), name.to_string())))
        }
        (Interval::Real(_), "args") => {
            let mut data = list(&inst.get("mobius"));
            data.push(inst.get("neg"));
            let mut args = vec![Obj::tuple(data)];
            args.extend(get(&["f", "dom"]));
            Obj::tuple(args)
        }
        (Interval::Complex(_), "args") => Obj::tuple(get(&[
            "a", "b", "I", "Q", "F1", "F2", "f1", "f2", "dom", "conj",
        ])),
        (Interval::Real(r), "a") => mpq(&r.a()),
        (Interval::Real(r), "b") => mpq(&r.b()),
        (Interval::Real(r), "dx") => mpq(&r.dx()),
        (Interval::Real(r), "center") => mpq(&r.center()),
        (_, "max_denom") => {
            let ends = match &i {
                Interval::Real(r) => vec![r.a(), r.b()],
                Interval::Complex(c) => {
                    let ((ax, ay), (bx, by)) = c.as_tuple();
                    vec![ax, bx, ay, by]
                }
            };
            Obj::Int(ends.iter().map(|q| q.denom().clone()).max()?)
        }
        (Interval::Real(_), "is_real") => Obj::Bool(true),
        (Interval::Complex(_), "is_real") => Obj::Bool(false),
        (Interval::Complex(c), "dx") => mpq(&c.dx()),
        (Interval::Complex(c), "dy") => mpq(&c.dy()),
        (Interval::Complex(c), "center") => mpq_pair(&c.center()),
        (Interval::Complex(c), "ax" | "ay" | "bx" | "by") => {
            let ((ax, ay), (bx, by)) = c.as_tuple();
            mpq(match name {
                "ax" => &ax,
                "ay" => &ay,
                "bx" => &bx,
                _ => &by,
            })
        }
        _ => return inst.find(name),
    })
}

/// A method of an interval object, whose attributes show its edges.
fn interval_method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    iso::keeping_edges(|| interval_method_of(o, name, args))
}

fn interval_method_of(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(i) = interval_of(o) else {
        return Err(args);
    };
    let two = |a: Obj, b: Obj| Ok(Obj::tuple(vec![a, b]));
    match name {
        "is_disjoint" | "refine_disjoint" => {
            let [other] = args.bind(["other"], 1);
            let other = other.expect("required");
            let j = interval_of(&other).unwrap_or_else(|| unknown());
            match (name, &i, &j) {
                ("is_disjoint", Interval::Real(a), Interval::Real(b)) => {
                    Ok(Obj::Bool(a.is_disjoint(b)))
                }
                ("is_disjoint", Interval::Complex(a), Interval::Complex(b)) => {
                    Ok(Obj::Bool(a.is_disjoint(b)))
                }
                ("is_disjoint", Interval::Real(a), Interval::Complex(b))
                | ("is_disjoint", Interval::Complex(b), Interval::Real(a)) => {
                    Ok(Obj::Bool(a.is_disjoint_complex(b)))
                }
                (_, Interval::Real(a), Interval::Real(b)) => {
                    let (a, b) = a.refine_disjoint(b);
                    two(real_obj(&a), real_obj(&b))
                }
                (_, Interval::Complex(a), Interval::Complex(b)) => {
                    let (a, b) = a.refine_disjoint(b);
                    two(complex_obj(&a), complex_obj(&b))
                }
                (_, Interval::Real(a), Interval::Complex(b))
                | (_, Interval::Complex(b), Interval::Real(a)) => {
                    let (mut a, mut b) = (a.clone(), b.clone());
                    while !a.is_disjoint_complex(&b) {
                        (a, b) = (a.refine(), b.refine());
                    }
                    let (a, b) = (real_obj(&a), complex_obj(&b));
                    match i {
                        Interval::Real(_) => two(a, b),
                        Interval::Complex(_) => two(b, a),
                    }
                }
            }
        }
        "as_tuple" => {
            args.bind::<0>([], 0);
            match &i {
                Interval::Real(r) => Ok(mpq_pair(&r.as_tuple())),
                Interval::Complex(c) => {
                    let (a, b) = c.as_tuple();
                    two(mpq_pair(&a), mpq_pair(&b))
                }
            }
        }
        "refine" | "_inner_refine" => {
            args.bind::<0>([], 0);
            Ok(match &i {
                Interval::Real(r) => real_obj(&r.refine()),
                Interval::Complex(c) => complex_obj(&c.refine()),
            })
        }
        "refine_step" => {
            let [steps] = args.bind(["steps"], 0);
            let steps = given(steps).map_or(1, |n| small(&n));
            Ok((0..steps).fold(o.clone(), |o, _| {
                match interval_of(&o).unwrap_or_else(|| unknown()) {
                    Interval::Real(r) => real_obj(&r.refine()),
                    Interval::Complex(c) => complex_obj(&c.refine()),
                }
            }))
        }
        "refine_size" => match &i {
            Interval::Real(r) => {
                let [dx] = args.bind(["dx"], 1);
                Ok(real_obj(&r.refine_size(&ratio(&dx.expect("required")))))
            }
            Interval::Complex(c) => {
                let [dx, dy] = args.bind(["dx", "dy"], 1);
                let dx = ratio(&dx.expect("required"));
                let dy = given(dy).map_or(dx.clone(), |d| ratio(&d));
                Ok(complex_obj(&c.refine_size(&dx, &dy)))
            }
        },
        "conjugate" => match &i {
            Interval::Complex(c) => Ok(complex_obj(&c.conjugate())),
            Interval::Real(_) => Err(args),
        },
        _ => Err(args),
    }
}

// ---------------------------------------------------------------------------
// roots of a Poly

/// `group(roots, multiple=False)`.
fn group(roots: Vec<Expr>, multiple: bool) -> Obj {
    if multiple {
        return Obj::list(exprs(roots));
    }
    let mut groups: Vec<(Expr, i64)> = vec![];
    for r in roots {
        match groups.last_mut() {
            Some((x, n)) if *x == r => *n += 1,
            _ => groups.push((r, 1)),
        }
    }
    let item = |(r, n): (Expr, i64)| tuple2(Obj::Expr(r), int(n));
    Obj::list(groups.into_iter().map(item).collect())
}

/// `QQ.convert(o)`, or `None` for `None`.
fn bound(o: Option<Obj>) -> Option<Rational> {
    given(o).map(|o| ratio(&o))
}

fn ends((s, t): &iso::Pair) -> Obj {
    tuple2(Obj::Expr(rational(s)), Obj::Expr(rational(t)))
}

/// `Poly.intervals(all, eps, inf, sup, fast, sqf)`.
fn intervals(p: &Poly, all: bool, o: &Isolate, sqf: bool) -> Obj {
    check_eps(o.eps.as_ref());
    if p.rep.lev > 0 {
        polynomial_error("Cannot isolate roots of a multivariate polynomial");
    }
    let (f, k) = (&p.rep.rep, p.dom());
    let counted = |v: Obj, k: i64| tuple2(v, int(k));
    let corners = |((u, v), (s, t)): &(iso::Pair, iso::Pair)| {
        let point = |x: &Rational, y: &Rational| rational(x) + s::imaginary_unit() * rational(y);
        tuple2(Obj::Expr(point(u, v)), Obj::Expr(point(s, t)))
    };
    let real = || -> Vec<Obj> {
        if sqf {
            let v = iso::dup_isolate_real_roots_sqf(f, k, o).0;
            return v.iter().map(ends).collect();
        }
        iso::dup_isolate_real_roots(f, k, o)
            .iter()
            .map(|(v, k, _)| counted(ends(v), *k))
            .collect()
    };
    if !all {
        return Obj::list(real());
    }
    if sqf {
        let (eps, inf, sup) = (o.eps.as_ref(), o.inf.as_ref(), o.sup.as_ref());
        let complex = iso::dup_isolate_complex_roots_sqf(f, k, eps, inf, sup);
        let complex = complex.iter().map(|c| corners(&c.as_tuple())).collect();
        return tuple2(Obj::list(real()), Obj::list(complex));
    }
    let (real, complex) = iso::dup_isolate_all_roots(f, k, o);
    tuple2(
        Obj::list(real.iter().map(|(v, k)| counted(ends(v), *k)).collect()),
        Obj::list(
            (complex.iter())
                .map(|(v, k)| counted(corners(v), *k))
                .collect(),
        ),
    )
}

fn poly_method(p: &Poly, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "sturm" => {
            let [auto] = args.bind(["auto"], 0);
            Obj::list(p.sturm(flag(auto, true)).into_iter().map(node).collect())
        }
        "count_roots" => {
            let bounds = args.bind(["inf", "sup"], 0);
            let [inf, sup] = bounds.map(|b| given(b).map(|b| sympify_expr(&b)));
            Obj::Expr(Expr::integer(p.count_roots(inf.as_ref(), sup.as_ref())))
        }
        "refine_root" => {
            let [s, t, eps, steps, fast, check] =
                args.bind(["s", "t", "eps", "steps", "fast", "check_sqf"], 2);
            let ends_ = (ratio(&s.expect("required")), ratio(&t.expect("required")));
            let steps = given(steps).map(|s| small(&s));
            ends(&p.refine_root(
                &ends_,
                bound(eps),
                steps,
                flag(fast, false),
                flag(check, false),
            ))
        }
        "intervals" => {
            let [all, eps, inf, sup, fast, sqf] =
                args.bind(["all", "eps", "inf", "sup", "fast", "sqf"], 0);
            let o = Isolate {
                eps: bound(eps),
                inf: bound(inf),
                sup: bound(sup),
                fast: flag(fast, false),
                ..Isolate::default()
            };
            intervals(p, flag(all, false), &o, flag(sqf, false))
        }
        "real_roots" | "all_roots" => {
            let [multiple, radicals] = args.bind(["multiple", "radicals"], 0);
            let radicals = flag(radicals, true);
            let roots = if name == "real_roots" {
                p.real_roots(radicals)
            } else {
                p.all_roots(radicals)
            };
            group(roots, flag(multiple, true))
        }
        "which_real_roots" | "which_all_roots" => {
            let [v] = args.bind(["candidates"], 1);
            let v = items(&v.expect("required")).unwrap_or_else(|| type_error("a list expected"));
            let e: Vec<Expr> = v.iter().map(sympify_expr).collect();
            let kept = if name == "which_real_roots" {
                p.which_real_roots(&e)
            } else {
                p.which_all_roots(&e)
            };
            // (the candidates themselves, which may be Python numbers)
            let own = |r: Expr| v[e.iter().position(|x| *x == r).expect("a candidate")].clone();
            Obj::list(kept.into_iter().map(own).collect())
        }
        "nroots" => {
            let [n, steps, cleanup] = args.bind(["n", "maxsteps", "cleanup"], 0);
            let number = |o: Option<Obj>, d: i64| o.map_or(d, |o| small(&o));
            // (`nroots(f, x)` gives x as the digits: `mp.dps = n` fails, after
            // the checks for several generators and a constant)
            let symbolic = matches!(&n, Some(Obj::Expr(d)) if !d.is_number());
            if symbolic && !p.is_univariate() {
                // (raises MultivariatePolynomialError first)
                return Ok(Obj::list(exprs(p.nroots(15, 50, true))));
            }
            if symbolic {
                if p.degree(0).is_none_or(|d| d <= 0) {
                    return Ok(Obj::list(vec![]));
                }
                raise(ErrorKind::TypeError, "Cannot convert symbols to int");
            }
            Obj::list(exprs(p.nroots(
                number(n, 15),
                number(steps, 50),
                flag(cleanup, true),
            )))
        }
        "root" => {
            let [index, radicals] = args.bind(["index", "radicals"], 1);
            let o = RootOfOptions {
                radicals: flag(radicals, true),
                expand: true,
            };
            let index = sympify_expr(&index.expect("required"));
            Obj::Expr(rot::rootof(&p.expr(), None, &index, o))
        }
        "same_root" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let [a, b] = [a, b].map(|x| x.expect("required"));
            let plain = [&a, &b].iter().any(|x| matches!(x, Obj::Int(_)));
            let [a, b] = [a, b].map(|x| sympify_expr(&x));
            let same = crate::polys::numberfields::same_root(p, &a, &b);
            if plain {
                // (what comes before has raised its own errors)
                raise(
                    ErrorKind::AttributeError,
                    "'int' object has no attribute '_prec'",
                );
            }
            Obj::Bool(same)
        }
        _ => return Err(args),
    })
}

/// `sympy.polys.polyroots` and `sympy.polys.polyutils._nsort`.
fn root_formulas(name: &str, mut args: Args) -> Result<Obj, Args> {
    let poly = |args: &mut Args| {
        let [f] = args.bind(["f"], 1);
        let f = sympify_expr(&f.expect("required"));
        Poly::of(&f)
            .cloned()
            .unwrap_or_else(|| not_ported(format!("{name} of an expression")))
    };
    Ok(match name {
        "roots_cyclotomic" => {
            let factor = flag(args.take("factor"), false);
            Obj::list(exprs(polyroots::roots_cyclotomic(&poly(&mut args), factor)))
        }
        "roots_quintic" => Obj::list(exprs(crate::polys::quintic::roots_quintic(&poly(
            &mut args,
        )))),
        "preprocess_roots" => {
            let (c, p) = polyroots::preprocess_roots(&poly(&mut args));
            tuple2(Obj::Expr(c), node(p))
        }
        "_integer_basis" => {
            let p = poly(&mut args);
            if p.gens.len() != 1 || !p.rep.dom.is_zz() || p.rep.is_zero() {
                not_ported("_integer_basis of this Poly");
            }
            polyroots::integer_basis(&p).map_or(Obj::None, Obj::Int)
        }
        "_inv_totient_estimate" => {
            let [m] = args.bind(["m"], 1);
            let m = super::routes_poly::small(&m.expect("required"));
            if m < 1 {
                not_ported("_inv_totient_estimate of these");
            }
            let (a, b) = polyroots::inv_totient_estimate(m);
            tuple2(Obj::Int(a.into()), Obj::Int(b.into()))
        }
        "_roots_quartic_euler" => {
            let v = args.bind(["p", "q", "r", "a"], 4);
            let [p, q, r, a] = v.map(|o| sympify_expr(&o.expect("required")));
            let v = polyroots::roots_quartic_euler(&p, &q, &r, &a);
            v.map_or(Obj::None, |v| Obj::list(exprs(v)))
        }
        "_nsort" => {
            let [roots, separated] = args.bind(["roots", "separated"], 1);
            let v = sympified(&roots.expect("required"));
            let (real, complex) = polyroots::nsort(&v);
            if flag(separated, false) {
                tuple2(Obj::list(exprs(real)), Obj::list(exprs(complex)))
            } else {
                Obj::list(exprs([real, complex].concat()))
            }
        }
        _ => return Err(args),
    })
}

/// `F = Poly(f, ...)` of the functions about roots.
fn root_poly(f: &Obj, opt: Options, what: &str) -> Poly {
    let e = sympify_expr(f);
    let p = catch_any(&[ErrorKind::GeneratorsNeeded], || {
        Poly::from_basic(&e, &opt)
    });
    let Ok(p) = p else {
        polynomial_error(format!("Cannot {what} {e}, not a polynomial"));
    };
    if Poly::of(&e).is_none() && !p.generator().is_Symbol() {
        // root of sin(x) + 1 is -1 but when someone
        // passes an Expr instead of Poly they may not expect
        // that the generator will be sin(x), not x
        polynomial_error("generator must be a Symbol");
    }
    p
}

fn polytools(name: &str, mut args: Args) -> Result<Obj, Args> {
    let what = match name {
        "sturm" => {
            options::allowed_flags(&args.kw, &["auto", "polys"]);
            let f = args.pos.remove(0);
            let opt = Options::build(&args.pos, &args.kw);
            let (f, opt) = poly_from_expr(&sympify_expr(&f), &opt)
                .unwrap_or_else(|e| e.computation_failed("sturm"));
            let out = |p: Poly| match opt.polys() {
                true => node(p),
                false => Obj::Expr(p.as_expr()),
            };
            return Ok(Obj::list(
                f.sturm(opt.auto()).into_iter().map(out).collect(),
            ));
        }
        "intervals" => return Ok(intervals_of(args)),
        "to_rational_coeffs" => {
            let [f] = args.bind(["f"], 1);
            let f = sympify_expr(&f.expect("required"));
            let Some(f) = Poly::of(&f) else {
                not_ported("to_rational_coeffs of an expression")
            };
            let none = || Obj::None;
            return Ok(match polyroots::to_rational_coeffs(f) {
                None => Obj::None,
                Some(RationalCoeffs::Rescaled(lc, r, g)) => {
                    Obj::tuple(vec![Obj::Expr(lc), Obj::Expr(r), none(), node(g)])
                }
                Some(RationalCoeffs::Translated(t, g)) => {
                    Obj::tuple(vec![none(), none(), Obj::Expr(t), node(g)])
                }
            });
        }
        "_torational_factor_list" => {
            let [p, x] = args.bind(["p", "x"], 2);
            let [p, x] = [p, x].map(|e| sympify_expr(&e.expect("required")));
            return Ok(match polyroots::torational_factor_list(&p, &x) {
                None => Obj::None,
                Some((c, v)) => {
                    let factor = |(f, k)| tuple2(Obj::Expr(f), super::routes_polys::exponent(k));
                    tuple2(Obj::Expr(c), Obj::list(v.into_iter().map(factor).collect()))
                }
            });
        }
        "refine_root" => "refine a root of",
        "count_roots" => "count roots of",
        "real_roots" | "all_roots" => "compute real roots of",
        "nroots" => "compute numerical roots of",
        _ => return Err(args),
    };
    let f = if args.pos.is_empty() {
        args.take("f")
            .unwrap_or_else(|| type_error(format!("{name}() missing an argument: 'f'")))
    } else {
        args.pos.remove(0)
    };
    let mut opt = Options {
        greedy: Some(false),
        ..Options::default()
    };
    match name {
        "refine_root" => opt = Options::default(),
        "real_roots" | "all_roots" => {
            // (the last positional argument is `extension`)
            let extension = match args.pos.len() {
                3 => args.pos.pop(),
                _ => args.take("extension"),
            };
            if flag(extension, false) {
                opt = Options {
                    extension: Some(Extension::True),
                    ..Options::default()
                };
                if let Obj::Expr(e) = &f
                    && let Some(p) = Poly::of(e)
                    && !matches!(p.dom(), Dom::Alg(_))
                {
                    let p = Poly::from_basic(&p.as_expr(), &opt.done());
                    return poly_method(&p, name, args);
                }
                opt = opt.done();
            }
        }
        _ => (),
    }
    let p = match &f {
        Obj::Expr(e) if Poly::of(e).is_some() => Poly::of(e).expect("a Poly").clone(),
        f => root_poly(f, opt, what),
    };
    poly_method(&p, name, args)
}

/// `intervals(F, all, eps, inf, sup, strict, fast, sqf)`.
fn intervals_of(mut args: Args) -> Obj {
    let names = ["F", "all", "eps", "inf", "sup", "strict", "fast", "sqf"];
    let [f, all, eps, inf, sup, strict, fast, sqf] = args.bind(names, 1);
    let f = f.expect("required");
    let o = Isolate {
        eps: bound(eps),
        inf: bound(inf),
        sup: bound(sup),
        strict: flag(strict, false),
        fast: flag(fast, false),
        ..Isolate::default()
    };
    let Some(v) = items(&f) else {
        let e = sympify_expr(&f);
        let p = catch_any(&[ErrorKind::GeneratorsNeeded], || {
            Poly::from_basic(&e, &Options::default())
        });
        return match p {
            Ok(p) => intervals(&p, flag(all, false), &o, flag(sqf, false)),
            Err(_) => Obj::list(vec![]),
        };
    };
    let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
    let opt = Options {
        domain: Some(Dom::QQ),
        ..Options::default()
    };
    let (polys, opt) = parallel_poly_from_expr(&v, &opt).unwrap_or_else(|e| e.raise());
    if opt.gens.len() > 1 {
        raise(ErrorKind::MultivariatePolynomialError, "");
    }
    check_eps(o.eps.as_ref());
    let polys: Vec<_> = polys.into_iter().map(|p| p.rep.rep).collect();
    let item = |(v, indices, _): &iso::Isolated<iso::Indices>| {
        let indices = indices.iter().map(|(i, k)| (int(*i as i64), int(*k)));
        tuple2(ends(v), dict_obj(indices.collect()))
    };
    let found = iso::dup_isolate_real_roots_list(&polys, opt.dom(), &o);
    Obj::list(found.iter().map(item).collect())
}

// ---------------------------------------------------------------------------
// rootoftools

/// `rootof(f, x, index, radicals, expand)`.
fn rootof(mut args: Args, radicals: bool) -> Obj {
    let [f, x, index, rad, expand] = args.bind(["f", "x", "index", "radicals", "expand"], 2);
    let o = RootOfOptions {
        radicals: flag(rad, radicals),
        expand: flag(expand, true),
    };
    let f = sympify_expr(&f.expect("required"));
    let x = given(x).map(|x| sympify_expr(&x));
    let (x, index) = match (x, given(index)) {
        (Some(x), None) if x.is_Integer() => (None, x),
        (x, Some(i)) => (x, sympify_expr(&i)),
        (_, None) => raise(
            ErrorKind::ValueError,
            "expected an integer root index, got None",
        ),
    };
    Obj::Expr(rot::rootof(&f, x.as_ref(), &index, o))
}

/// `RootSum(expr, func, x, auto, quadratic)`.
fn root_sum(mut args: Args) -> Obj {
    let [e, func, x, auto, quadratic] = args.bind(["expr", "func", "x", "auto", "quadratic"], 1);
    let e = sympify_expr(&e.expect("required"));
    let x = given(x).map(|x| sympify_expr(&x));
    let wrong = |f: &Obj| -> ! {
        raise(
            ErrorKind::ValueError,
            format!(
                "expected a univariate function, got a {}",
                super::eval::type_name(f)
            ),
        )
    };
    let func = given(func).inspect(|f| {
        let ok = match f {
            Obj::Expr(l) if l.is_cls(C::Lambda) || l.is_cls(C::IdentityFunction) => {
                crate::functions::lambda::nargs(l).contains(1)
            }
            Obj::UndefFunction(_) | Obj::Entry(_) => {
                let class = super::eval::getattr(f, "is_Function");
                let nargs = || {
                    let nargs = sympify_expr(&super::eval::getattr(f, "nargs"));
                    crate::sets::contains(&nargs, &s::one()) == s::true_()
                };
                matches!(class, Obj::Bool(true)) && nargs()
            }
            _ => false,
        };
        if !ok {
            wrong(f);
        }
    });
    let apply = func.map(|f| {
        move |x: &Expr| match &f {
            Obj::Expr(l) => l.clone(),
            f => {
                let v = call_obj(f, vec![Obj::Expr(x.clone())], vec![]);
                crate::functions::lambda::lambda(x, &sympify_expr(&v))
            }
        }
    });
    let func = apply.as_ref().map(|f| f as &dyn Fn(&Expr) -> Expr);
    Obj::Expr(rot::root_sum(
        &e,
        func,
        x.as_ref(),
        flag(auto, true),
        flag(quadratic, false),
    ))
}

fn rootoftools(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "_pure_key_dict" => {
            args.bind::<0>([], 0);
            let own = vec![("_dict", dict_obj(vec![]))];
            Obj::Inst(Instance::new(PURE_KEYS, Obj::None, own))
        }
        "rootof" | "RootOf" => rootof(args, true),
        "ComplexRootOf" => rootof(args, false),
        "RootSum" => root_sum(args),
        "_imag_count_of_factor" => {
            let [f] = args.bind(["f"], 1);
            let e = sympify_expr(&f.expect("required"));
            let Some(p) = Poly::of(&e) else {
                not_ported("_imag_count_of_factor of an expression")
            };
            int(rot::imag_count_of_factor(p))
        }
        _ => return Err(args),
    })
}

fn root_method(r: &RootOf, name: &str, mut args: Args) -> Result<Obj, Args> {
    // Rational(str(d)) unless d is Rational
    let distance = |o: Obj| {
        let text = match &o {
            Obj::Expr(e) if e.is_Rational() => return e.as_rational().expect("a Rational"),
            Obj::Int(n) => return Rational::from_int(n.clone()),
            Obj::Float(x) => super::pyrepr::float_repr(*x),
            o => sympify_expr(o).to_string(),
        };
        let q = super::eval::call_global("Rational", vec![Obj::str(&text)], vec![]);
        sympify_expr(&q).as_rational().expect("a Rational")
    };
    Ok(match name {
        "_get_interval" => {
            args.bind::<0>([], 0);
            interval_obj(&r.interval())
        }
        "_reset" => {
            args.bind::<0>([], 0);
            r.reset();
            Obj::None
        }
        "eval_rational" => {
            let [dx, dy, n] = args.bind(["dx", "dy", "n"], 0);
            let dy = given(dy).or_else(|| given(dx.clone()));
            let size = given(dx).map(|dx| (distance(dx), distance(dy.expect("dx or dy"))));
            Obj::Expr(r.eval_rational(size, n.map_or(15, |n| small(&n))))
        }
        "eval_approx" => {
            let [n, mpmath] = args.bind(["n", "return_mpmath"], 1);
            if flag(mpmath, false) {
                not_ported("eval_approx(return_mpmath=True)");
            }
            Obj::Expr(r.eval_approx(small(&n.expect("required"))))
        }
        "_eval_evalf" => {
            let prec = small(&args.pos[0]);
            Obj::Expr(r.eval_evalf(prec))
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// polyfuncs and partfrac

fn sympified(o: &Obj) -> Vec<Expr> {
    let v = items(o).unwrap_or_else(|| type_error("a list expected"));
    v.iter().map(sympify_expr).collect()
}

/// `zip(*data)` for a sequence of pairs.
fn columns(v: &[Obj]) -> (Vec<Expr>, Vec<Expr>) {
    v.iter()
        .map(|p| match &sympified(p)[..] {
            [x, y] => (x.clone(), y.clone()),
            _ => raise(ErrorKind::ValueError, "too many values to unpack"),
        })
        .unzip()
}

fn functions(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "symmetrize" => {
            options::allowed_flags(&args.kw, &["formal", "symbols"]);
            let formal = flag(args.take("formal"), false);
            let symbols = args.take("symbols").map(|v| sympified(&v));
            let f = args.pos.remove(0);
            let many = items(&f);
            let f: Vec<Expr> = match &many {
                Some(v) => v.iter().map(sympify_expr).collect(),
                None => vec![sympify_expr(&f)],
            };
            let opt = Options::build(&args.pos, &args.kw);
            let (result, polys) = polyfuncs::symmetrize(&f, &opt, formal, symbols.as_deref());
            let pairs = |v: Vec<(Expr, Expr)>| -> Vec<Obj> {
                v.into_iter()
                    .map(|(a, b)| tuple2(Obj::Expr(a), Obj::Expr(b)))
                    .collect()
            };
            let mut result = pairs(result);
            match (many.is_some(), formal) {
                (true, false) => Obj::list(result),
                (true, true) => tuple2(Obj::list(result), Obj::list(pairs(polys))),
                (false, false) => result.remove(0),
                (false, true) => {
                    let mut v = items(&result[0]).expect("a pair");
                    v.push(Obj::list(pairs(polys)));
                    Obj::tuple(v)
                }
            }
        }
        "horner" => {
            options::allowed_flags(&args.kw, &[]);
            let f = args.pos.remove(0);
            Obj::Expr(polyfuncs::horner(&sympify_expr(&f), &args.pos, &args.kw))
        }
        "interpolate" => {
            let [data, x] = args.bind(["data", "x"], 2);
            let x = sympify_expr(&x.expect("required"));
            let data = data.expect("required");
            let (xs, ys) = match &data {
                Obj::Dict(d) => {
                    let pair = |(a, b): &(Obj, Obj)| (sympify_expr(a), sympify_expr(b));
                    d.borrow().iter().map(pair).unzip()
                }
                data => {
                    let v = super::routes_poly::iterable(data)
                        .unwrap_or_else(|| type_error("a list expected"));
                    if matches!(v.first(), Some(Obj::Tuple(_))) {
                        columns(&v)
                    } else {
                        let xs = (1..=v.len()).map(|i| Expr::integer(i as i64)).collect();
                        (xs, v.iter().map(sympify_expr).collect())
                    }
                }
            };
            Obj::Expr(polyfuncs::interpolate(&xs, &ys, &x))
        }
        "rational_interpolate" => {
            let [data, degnum, x] = args.bind(["data", "degnum", "X"], 2);
            let (xs, ys) = columns(&super::dispatch::iterate(&data.expect("required")));
            let x = x.map_or_else(|| symbol("x"), |x| sympify_expr(&x));
            let n = small(&degnum.expect("required")) as usize;
            Obj::Expr(polyfuncs::rational_interpolate(&xs, &ys, n, &x))
        }
        "viete" => {
            options::allowed_flags(&args.kw, &[]);
            let f = sympify_expr(&args.pos.remove(0));
            let roots = match args.pos.first() {
                // if isinstance(roots, Basic): gens, roots = (roots,) + gens, None
                None | Some(Obj::Expr(_)) => None,
                Some(_) => given(Some(args.pos.remove(0))).map(|v| sympified(&v)),
            };
            let (f, _) = poly_from_expr(&f, &Options::build(&args.pos, &args.kw))
                .unwrap_or_else(|e| e.computation_failed("viete"));
            let v = polyfuncs::viete(&f, roots.as_deref());
            let pair = |(a, b)| tuple2(Obj::Expr(a), Obj::Expr(b));
            Obj::list(v.into_iter().map(pair).collect())
        }
        _ => return Err(args),
    })
}

/// `ratsimpmodprime(expr, G, *gens, quick=True, polynomial=False, **args)`.
fn ratsimpmodprime(mut args: Args) -> Obj {
    let quick = flag(args.take("quick"), true);
    let polynomial = flag(args.take("polynomial"), false);
    if args.pos.len() < 2 {
        type_error("ratsimpmodprime() missing a required positional argument");
    }
    let basis = args.pos.remove(1);
    let basis = items(&basis).unwrap_or_else(|| type_error("a list expected"));
    let basis: Vec<Expr> = basis.iter().map(sympify_expr).collect();
    let e = sympify_expr(&args.pos.remove(0));
    let opt = Options::build(&args.pos, &args.kw);
    Obj::Expr(crate::simplify::ratsimp::ratsimpmodprime(
        &e, &basis, &opt, quick, polynomial,
    ))
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if target == "builtins.dict"
        && let [o] = &args.pos[..]
        && args.kw.is_empty()
        && let Some(d) = super::routes_isolation::terms_dict(o)
    {
        return Ok(d);
    }
    if target == "sympy.simplify.ratsimp.ratsimpmodprime" {
        return Ok(ratsimpmodprime(args));
    }
    let Some((module, name)) = target
        .strip_prefix("sympy.polys.")
        .and_then(|t| t.split_once('.'))
    else {
        return Err(args);
    };
    match module {
        "rootoftools" => rootoftools(name, args),
        "polytools" => polytools(name, args),
        "polyroots" => root_formulas(name, args),
        "polyutils" if name == "_nsort" => root_formulas(name, args),
        "polyfuncs" => functions(name, args),
        "partfrac" => partial_fractions(name, args),
        "rootisolation" => {
            let mut args = args;
            match name {
                "RealInterval" => {
                    let [data, f, dom] = args.bind(["data", "f", "dom"], 3);
                    let [data, f, dom] = [data, f, dom].map(|x| x.expect("required"));
                    Ok(real_obj(&new_real(&data, &f, &dom)))
                }
                "ComplexInterval" => {
                    let conj = match args.pos.len() {
                        10 => args.pos.pop(),
                        _ => args.take("conj"),
                    };
                    Ok(complex_obj(&new_complex(&args.pos, flag(conj, false))))
                }
                _ => super::routes_isolation::function(name, args),
            }
        }
        _ => Err(args),
    }
}

/// `apart_list(f, x, dummies, **options)` and `assemble_partfrac_list`.
fn partial_fractions(name: &str, mut args: Args) -> Result<Obj, Args> {
    match name {
        "apart_list" => {
            let mut dummies = args.take("dummies");
            if args.pos.len() == 3 {
                dummies = args.pos.pop();
            }
            let x = args
                .take("x")
                .or_else(|| (args.pos.len() == 2).then(|| args.pos.pop().expect("two arguments")));
            options::allowed_flags(&args.kw, &[]);
            let f = sympify_expr(&args.pos.remove(0));
            if f.is_Atom() {
                return Ok(Obj::Expr(f));
            }
            let mut own;
            let mut made;
            let next: &mut dyn FnMut() -> Expr = match given(dummies) {
                None => {
                    let w = crate::symbol::dummy(Some("w"), &[]);
                    own = move || w.clone();
                    &mut own
                }
                Some(v) => {
                    let Obj::Iter(it) = v else {
                        not_ported("apart_list with these dummies")
                    };
                    made = move || match it.next() {
                        Some(d) => sympify_expr(&d),
                        None => not_ported("apart_list with too few dummies"),
                    };
                    &mut made
                }
            };
            let gens: Vec<Obj> = given(x).into_iter().collect();
            let (common, poly, parts) = partfrac::apart_list(&f, &gens, &args.kw, next);
            let part = |p: partfrac::Part| {
                Obj::tuple(vec![
                    node(p.roots),
                    Obj::Expr(p.numer),
                    Obj::Expr(p.denom),
                    int(p.exponent),
                ])
            };
            Ok(Obj::tuple(vec![
                Obj::Expr(common),
                node(poly),
                Obj::list(parts.into_iter().map(part).collect()),
            ]))
        }
        "apart_undetermined_coeffs" => {
            let [p, q] = args.bind(["P", "Q"], 2);
            let [p, q] = [p, q].map(|e| sympify_expr(&e.expect("required")));
            let (Some(p), Some(q)) = (Poly::of(&p), Poly::of(&q)) else {
                not_ported("apart_undetermined_coeffs of expressions")
            };
            Ok(Obj::Expr(partfrac::undetermined_coeffs(p, q)))
        }
        "assemble_partfrac_list" => {
            let [v] = args.bind(["partial_list"], 1);
            let v = items(&v.expect("required")).unwrap_or_default();
            let [common, poly, parts] = &v[..] else {
                type_error("three parts expected")
            };
            let poly = sympify_expr(poly);
            let poly = Poly::of(&poly).map_or(poly.clone(), Poly::as_expr);
            let parts = items(parts).unwrap_or_default();
            let parts = parts.iter().map(|p| {
                let [r, nf, df, ex] = &items(p).unwrap_or_default()[..] else {
                    type_error("four parts expected")
                };
                let roots = match r {
                    Obj::Expr(e) if Poly::of(e).is_some() => {
                        partfrac::Roots::Of(Poly::of(e).expect("a Poly").clone())
                    }
                    r => partfrac::Roots::List(sympified(r)),
                };
                (roots, sympify_expr(nf), sympify_expr(df), sympify_expr(ex))
            });
            let parts: Vec<_> = parts.collect();
            let common = sympify_expr(common);
            Ok(Obj::Expr(partfrac::assemble(&common, &poly, &parts)))
        }
        _ => Err(args),
    }
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Expr(e) => {
            if let Some(p) = Poly::of(e) {
                return poly_method(p, name, args);
            }
            if let Some(r) = RootOf::of(e) {
                return root_method(r, name, args);
            }
            if let Some(r) = RootSum::of(e)
                && name == "doit"
                && args.pos.is_empty()
            {
                let roots = flag(args.take("roots"), true);
                return Ok(Obj::Expr(r.doit(roots)));
            }
            Err(args)
        }
        Obj::Entry(c) if c.target == "sympy.polys.rootoftools.ComplexRootOf" => match name {
            "clear_cache" => {
                args.bind::<0>([], 0);
                rot::clear_cache();
                Ok(Obj::None)
            }
            "real_roots" | "all_roots" => {
                let [p, radicals] = args.bind(["poly", "radicals"], 1);
                let p = sympify_expr(&p.expect("required"));
                let Some(p) = Poly::of(&p) else {
                    not_ported("CRootOf.real_roots of an expression")
                };
                let which = match name {
                    "real_roots" => rot::Which::Real,
                    _ => rot::Which::All,
                };
                Ok(Obj::list(exprs(rot::get_roots(
                    which,
                    p,
                    flag(radicals, true),
                ))))
            }
            _ => Err(args),
        },
        Obj::Entry(c) if c.target == "sympy.polys.rootoftools.RootSum" && name == "new" => {
            let [p, func, auto] = args.bind(["poly", "func", "auto"], 2);
            let p = sympify_expr(&p.expect("required"));
            let Some(p) = Poly::of(&p) else {
                not_ported("RootSum.new of an expression")
            };
            let func = sympify_expr(&func.expect("required"));
            Ok(Obj::Expr(RootSum::make(p, func, flag(auto, true))))
        }
        Obj::Ring(_) => super::routes_isolation::ring_method(o, name, args)
            .or_else(|args| ipolys(o, name, args)),
        o => interval_method(o, name, args),
    }
}

/// The methods of `IPolys` that only call a function of `galoistools` and the
/// like: SymPy's own source of them.
fn ipolys(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let source = name.starts_with("gf_")
        || name.starts_with("dmp_gf_")
        || name.starts_with("dup_gf_")
        || name.starts_with("dup_inner_")
        || matches!(
            name,
            "to_gf_dense"
                | "from_gf_dense"
                | "dup_zz_zassenhaus"
                | "dup_outer_refine_real_root"
                | "dup_step_refine_real_root"
        );
    if !source {
        return Err(args);
    }
    let class = super::pyrun::library::python_object("sympy.polys.compatibility.IPolys");
    let Some(class) = class else {
        return Err(args);
    };
    let f = super::dispatch::attribute(&class, name);
    let pos = [o.clone()].into_iter().chain(args.pos).collect();
    Ok(super::dispatch::call(&f, pos, args.kw))
}

/// `d[k]` for a `_pure_key_dict`; `None` for its `KeyError`.
fn pure_get(d: &Instance, k: &Obj) -> Option<Obj> {
    let key = pure_key(k)?;
    let Obj::Dict(d) = d.get("_dict") else {
        return None;
    };
    let d = d.borrow();
    d.iter()
        .find(|(k, _)| same_key(k, &key))
        .map(|(_, v)| v.clone())
}

/// Whether the key is this PurePoly, whatever their generators.
fn same_key(k: &Obj, key: &Poly) -> bool {
    match k {
        Obj::Expr(k) => Poly::of(k).is_some_and(|k| k.gens.len() == 1 && k.rep == key.rep),
        _ => false,
    }
}

/// The PurePoly that a `_pure_key_dict` has for `k`; `None` for what is no
/// univariate expression.
fn pure_key(k: &Obj) -> Option<Poly> {
    let Obj::Expr(e) = k else { return None };
    Some(match Poly::of(e) {
        Some(p) if p.pure => p.clone(),
        _ if e.is_a(crate::generated::Tag::Expr) && e.free_symbols().len() == 1 => {
            let opt = Options {
                expand: Some(false),
                ..Options::default()
            };
            let p = Poly::from_basic(e, &opt);
            Poly { pure: true, ..p }
        }
        _ => return None,
    })
}

/// `d[k] = v` for a `_pure_key_dict`; `false` for another object.
pub(super) fn set_subscript(o: &Obj, k: &Obj, v: &Obj) -> bool {
    let Some(d) = pure_keys(o) else { return false };
    let Some(key) = pure_key(k) else {
        raise(ErrorKind::ValueError, "expecting univariate expression")
    };
    let Obj::Dict(old) = d.get("_dict") else {
        return false;
    };
    let mut items: Vec<(Obj, Obj)> = (old.borrow().iter())
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    match items.iter_mut().find(|(k, _)| same_key(k, &key)) {
        Some(item) => item.1 = v.clone(),
        None => items.push((Obj::Expr(key.expr()), v.clone())),
    }
    d.set("_dict", dict_obj(items));
    true
}

fn pure_keys(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(PURE_KEYS) => Some(i),
        _ => None,
    }
}

fn contains(o: &Obj, k: &Obj) -> Option<bool> {
    pure_keys(o).map(|d| pure_get(d, k).is_some())
}

fn subscript(o: &Obj, k: &Obj) -> Option<Obj> {
    pure_keys(o).map(|d| pure_get(d, k).unwrap_or_else(|| raise(ErrorKind::KeyError, "")))
}

/// `==` where a root or a sum over roots stands: `Basic.__eq__`, by their
/// `_hashable_content`.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b)
        && (x.is(REAL) && y.is(REAL) || x.is(COMPLEX) && y.is(COMPLEX))
    {
        // self.args == other.args
        let same = |(k, v): &(String, Obj)| super::eval::py_eq(v, &y.get(k));
        return Some(x.attributes().iter().all(same));
    }
    let ours =
        |o: &Obj| matches!(o, Obj::Expr(e) if RootOf::of(e).is_some() || RootSum::of(e).is_some());
    if !ours(a) && !ours(b) {
        return None;
    }
    match (a, b) {
        (Obj::Expr(a), Obj::Expr(b)) => Some(a == b),
        (_, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::None | Obj::Str(_))
        | (Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::None | Obj::Str(_), _) => Some(false),
        _ => None,
    }
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let bound = || Some(Obj::Method(Rc::new((o.clone(), name.to_string()))));
    let Obj::Expr(e) = o else {
        return interval_attribute(o, name);
    };
    if let Some(r) = RootOf::of(e) {
        return Some(match name {
            "poly" => node(r.poly.clone()),
            "expr" => Obj::Expr(r.poly.as_expr()),
            "index" => int(r.index as i64),
            "args" => Obj::tuple(exprs(e.args().to_vec())),
            "free_symbols" => set(vec![]),
            "is_number" => Obj::Bool(true),
            "eval_rational" | "eval_approx" => return bound(),
            _ => return None,
        });
    }
    let r = RootSum::of(e)?;
    Some(match name {
        "poly" => node(r.poly.clone()),
        "expr" => Obj::Expr(r.poly.as_expr()),
        "fun" => Obj::Expr(r.fun.clone()),
        "auto" => Obj::Bool(r.auto),
        "args" => Obj::tuple(exprs(e.args().to_vec())),
        "free_symbols" => set(r.free_symbols()),
        "is_commutative" => Obj::Bool(true),
        "doit" => return bound(),
        _ => return None,
    })
}

pub(crate) static AREA: super::areas::Area = super::areas::Area {
    call,
    method,
    attribute,
    eq,
    contains,
    subscript,
    ..super::areas::Area::NONE
};
