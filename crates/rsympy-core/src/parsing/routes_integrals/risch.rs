//! Names of the risch area.
//!
//! A `DifferentialExtension` is an [`Instance`] with the attributes of its
//! `__slots__`; [`extension_of`] and [`instance`] go between that and the
//! struct.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::integrals::risch::reduce::Frac;
use crate::integrals::risch::{self, BuildOptions, DifferentialExtension, First, RischOptions};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Numbered, Obj};
use crate::parsing::routes::expr;
use crate::polys::options::Options;
use crate::polys::poly::Poly;

use super::Method;

pub(super) const METHODS: &[Method] = &[];

const MODULE: &str = "sympy.integrals.risch.";
const EXTENSION: &str = "sympy.integrals.risch.DifferentialExtension";
const DECREMENT: &str = "sympy.integrals.risch.DecrementLevel";

// ---------------------------------------------------------------------------
// objects

fn poly(p: Poly) -> Obj {
    Obj::Expr(p.expr())
}

fn frac(f: Frac) -> Obj {
    Obj::tuple(vec![poly(f.0), poly(f.1)])
}

fn int(i: i64) -> Obj {
    Obj::Int(i.into())
}

fn list<T>(v: Vec<T>, f: impl Fn(T) -> Obj) -> Obj {
    Obj::list(v.into_iter().map(f).collect())
}

fn or_none<T>(v: Option<T>, f: impl Fn(T) -> Obj) -> Obj {
    v.map_or(Obj::None, f)
}

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}

fn poly_of(o: &Obj) -> Poly {
    match o {
        Obj::Expr(e) if Poly::of(e).is_some() => Poly::of(e).expect("a Poly").clone(),
        _ => raise(ErrorKind::AttributeError, format!("{o:?} is no Poly")),
    }
}

/// `None` or what `f` reads.
fn maybe<T>(o: &Obj, f: impl Fn(&Obj) -> T) -> Option<T> {
    (!is_none(o)).then(|| f(o))
}

fn items<T>(o: &Obj, f: impl Fn(&Obj) -> T) -> Vec<T> {
    dispatch::iterate(o).iter().map(f).collect()
}

/// The attributes, in the order of `__slots__`.
fn slots(de: &DifferentialExtension) -> Vec<(&'static str, Obj)> {
    let exprs = |v: Vec<Expr>| list(v, expr);
    // (a manual extension has no generator of names)
    let ts = if de.fa.is_none() {
        Obj::None
    } else {
        let class = |name| dispatch::object(&format!("sympy.core.symbol.{name}"), true);
        crate::parsing::utilities::iterables::numbered(Numbered {
            prefix: "t".to_string(),
            // (the generator fills in Symbol when it starts)
            cls: match (de.dummy, de.T.len()) {
                (true, _) => class("Dummy"),
                (false, 1) => Obj::None,
                (false, _) => class("Symbol"),
            },
            next: Rc::new(RefCell::new(Int::from(de.T.len() as i64 - 1))),
            exclude: vec![],
            args: vec![],
            assumptions: vec![],
        })
    };
    vec![
        ("f", or_none(de.f.clone(), expr)),
        ("x", expr(de.x.clone())),
        ("T", exprs(de.T.clone())),
        ("D", list(de.D.clone(), poly)),
        ("fa", or_none(de.fa.clone(), poly)),
        ("fd", or_none(de.fd.clone(), poly)),
        ("Tfuncs", or_none(de.tfuncs.clone(), Obj::list)),
        (
            "backsubs",
            or_none(de.backsubs.clone(), |v| {
                list(v, |(a, b)| Obj::tuple(vec![expr(a), expr(b)]))
            }),
        ),
        (
            "exts",
            or_none(de.exts.clone(), |v| {
                list(v, |e| or_none(e, |s| Obj::str(&s)))
            }),
        ),
        (
            "extargs",
            or_none(de.extargs.clone(), |v| list(v, |e| or_none(e, expr))),
        ),
        ("cases", list(de.cases.clone(), Obj::str)),
        ("case", Obj::str(de.case())),
        ("t", expr(de.t().clone())),
        ("d", poly(de.d().clone())),
        ("newf", or_none(de.newf.clone(), expr)),
        ("level", int(de.level())),
        ("ts", ts),
        ("dummy", Obj::Bool(de.dummy)),
    ]
}

/// `str` or `repr` of an extension.
pub(crate) fn text(i: &Instance, repr: bool) -> Option<String> {
    if !i.is(EXTENSION) {
        return None;
    }
    fn text(o: &Obj) -> String {
        let all = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>().join(", ");
        match o {
            Obj::List(v) => format!("[{}]", all(&v.borrow())),
            Obj::Tuple(v) if v.len() == 1 => format!("({},)", all(v)),
            Obj::Tuple(v) => format!("({})", all(v)),
            Obj::Str(s) => crate::parsing::pyrepr::str_repr(s),
            Obj::None => "None".to_string(),
            Obj::Bool(b) => if *b { "True" } else { "False" }.to_string(),
            Obj::Int(i) => i.to_string(),
            Obj::Expr(e) => e.to_string(),
            _ => not_ported("the text of an attribute of a DifferentialExtension"),
        }
    }
    let get = |name: &str| text(&i.get(name));
    if !repr {
        let [fa, fd, d] = ["fa", "fd", "D"].map(get);
        return Some(format!(
            "DifferentialExtension({{fa={fa}, fd={fd}, D={d}}})"
        ));
    }
    const SLOTS: [&str; 17] = [
        "f", "x", "T", "D", "fa", "fd", "Tfuncs", "backsubs", "exts", "extargs", "cases", "case",
        "t", "d", "newf", "level", "dummy",
    ];
    // (`ts` is a generator, except in a manual extension)
    let mut pairs = SLOTS.map(|n| format!("('{n}', {})", get(n))).to_vec();
    if matches!(i.get("ts"), Obj::None) {
        pairs.insert(16, "('ts', None)".to_string());
    }
    Some(format!(
        "DifferentialExtension(dict([{}]))",
        pairs.join(", ")
    ))
}

/// A built extension as an object.
fn instance(de: &DifferentialExtension) -> Obj {
    Obj::Inst(Instance::new(EXTENSION, Obj::None, slots(de)))
}

/// `DifferentialExtension(extension=extension)`.
fn manual(extension: &Obj) -> Obj {
    let Obj::Dict(given) = extension else {
        not_ported("DifferentialExtension: this extension");
    };
    let names = slots_names();
    let mut attributes: Vec<(&str, Obj)> = names.iter().map(|n| (*n, Obj::None)).collect();
    if !given
        .borrow()
        .iter()
        .any(|(k, _)| matches!(k, Obj::Str(k) if &**k == "D"))
    {
        raise(
            ErrorKind::ValueError,
            "At least the key D must be included with the extension flag to \
             DifferentialExtension.",
        );
    }
    for (k, v) in given.borrow().iter() {
        let slot = match k {
            Obj::Str(k) => attributes.iter_mut().find(|(n, _)| *n == &**k),
            _ => None,
        };
        match slot {
            Some(slot) => slot.1 = v.clone(),
            None => raise(ErrorKind::AttributeError, "no such attribute"),
        }
    }
    let i = Instance::new(EXTENSION, Obj::None, attributes);
    // _auto_attrs
    let de = DifferentialExtension::from_extension(read(&i));
    for (name, v) in slots(&de) {
        let automatic = matches!(name, "cases" | "level" | "t" | "d" | "case");
        if automatic || matches!(name, "T" | "x") && !i.get(name).truthy() {
            i.set(name, v);
        }
    }
    Obj::Inst(i)
}

fn slots_names() -> [&'static str; 18] {
    [
        "f", "x", "T", "D", "fa", "fd", "Tfuncs", "backsubs", "exts", "extargs", "cases", "case",
        "t", "d", "newf", "level", "ts", "dummy",
    ]
}

/// The struct of what the attributes say, with the level still to set.
fn read(i: &Instance) -> DifferentialExtension {
    let get = |name: &str| i.get(name);
    let mut de = DifferentialExtension::blank(items(&get("D"), poly_of));
    if let Some(x) = maybe(&get("x"), sympify_expr) {
        de.x = x;
    }
    if let Some(t) = maybe(&get("T"), |t| items(t, sympify_expr)) {
        de.T = t;
    }
    de.f = maybe(&get("f"), sympify_expr);
    de.newf = maybe(&get("newf"), sympify_expr);
    de.fa = maybe(&get("fa"), poly_of);
    de.fd = maybe(&get("fd"), poly_of);
    de.tfuncs = maybe(&get("Tfuncs"), dispatch::iterate);
    de.backsubs = maybe(&get("backsubs"), |v| {
        items(v, |pair| match dispatch::iterate(pair).as_slice() {
            [a, b] => (sympify_expr(a), sympify_expr(b)),
            _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
        })
    });
    de.exts = maybe(&get("exts"), |v| {
        items(v, |e| {
            maybe(e, |e| match e {
                Obj::Str(s) => s.to_string(),
                _ => not_ported("DifferentialExtension: these exts"),
            })
        })
    });
    de.extargs = maybe(&get("extargs"), |v| items(v, |e| maybe(e, sympify_expr)));
    de.dummy = get("dummy").truthy();
    de
}

/// The instance if `o` is a `DifferentialExtension`.
fn as_extension(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(EXTENSION) => Some(i),
        _ => None,
    }
}

/// The extension that `o` is, at its level.
pub(super) fn extension_of(o: &Obj) -> DifferentialExtension {
    let Some(i) = as_extension(o) else {
        raise(
            ErrorKind::AttributeError,
            "an object that is no DifferentialExtension",
        );
    };
    let de = DifferentialExtension::from_extension(read(i));
    let Obj::Int(level) = i.get("level") else {
        raise(ErrorKind::TypeError, "a level that is no int");
    };
    let level = level.as_i64().unwrap_or(-1);
    while de.level() > level {
        de.decrement_level();
    }
    de
}

/// `self` at the level of `de`.
fn store_level(i: &Instance, de: &DifferentialExtension) {
    i.set("level", int(de.level()));
    i.set("t", expr(de.t().clone()));
    i.set("d", poly(de.d().clone()));
    i.set("case", Obj::str(de.case()));
}

// ---------------------------------------------------------------------------
// methods

/// `DE.name(*args)`, and `with DecrementLevel(DE)`.
pub(super) fn object_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Inst(i) = o
        && i.is(DECREMENT)
        && matches!(name, "__enter__" | "__exit__")
    {
        let which = if name == "__enter__" {
            "decrement_level"
        } else {
            "increment_level"
        };
        return Ok(dispatch::method(&i.get("DE"), which, vec![], vec![]));
    }
    let Some(i) = as_extension(o) else {
        return Err(args);
    };
    Ok(match name {
        "increment_level" | "decrement_level" => {
            args.bind::<0>([], 0);
            let de = extension_of(o);
            if name == "increment_level" {
                de.increment_level();
            } else {
                de.decrement_level();
            }
            store_level(i, &de);
            Obj::None
        }
        "indices" => {
            let [extension] = args.bind(["extension"], 1);
            let Some(Obj::Str(e)) = extension else {
                return Ok(Obj::list(vec![]));
            };
            list(extension_of(o).indices(&e), |i| int(i as i64))
        }
        _ => return Err(args),
    })
}

/// `DE.name` for a property.
pub(super) fn object_attribute(o: &Obj, name: &str) -> Option<Obj> {
    let i = as_extension(o)?;
    (name == "_important_attrs").then(|| {
        let names = [
            "fa", "fd", "D", "T", "Tfuncs", "backsubs", "exts", "extargs",
        ];
        Obj::tuple(names.iter().map(|n| i.get(n)).collect())
    })
}

/// `a == b` for a `DifferentialExtension`.
pub(super) fn object_eq(a: &Obj, b: &Obj) -> Option<bool> {
    let a = as_extension(a)?;
    let Some(b) = as_extension(b) else {
        raise(
            ErrorKind::AttributeError,
            "the other object is no DifferentialExtension",
        );
    };
    Some(slots_names().iter().all(|n| {
        let d1 = a.get(n);
        matches!(d1, Obj::Iter(_)) || py_eq(&d1, &b.get(n))
    }))
}

// ---------------------------------------------------------------------------
// functions

fn first_of(o: Option<Obj>) -> First {
    match o {
        None => First::Log,
        Some(Obj::Str(s)) if &*s == "log" => First::Log,
        Some(Obj::Str(s)) if &*s == "exp" => First::Exp,
        Some(o) => raise(
            ErrorKind::ValueError,
            format!("handle_first must be 'log' or 'exp', not {o:?}."),
        ),
    }
}

fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| o.truthy())
}

/// `f` of `frac_in`: an expression, a Poly or a pair of those.
fn quotient(f: &Obj) -> Expr {
    use crate::integrals::risch::Fraction;
    match f {
        Obj::Tuple(t) => match t.as_slice() {
            [a, b] => crate::ops::div(&sympify_expr(a).quotient(), &sympify_expr(b).quotient()),
            _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
        },
        _ => sympify_expr(f).quotient(),
    }
}

fn split_list(v: Vec<(Poly, i64)>) -> Obj {
    Obj::tuple(
        v.into_iter()
            .map(|(p, i)| Obj::tuple(vec![poly(p), int(i)]))
            .collect(),
    )
}

fn triple((g, i, b): (Expr, Expr, bool)) -> Obj {
    Obj::tuple(vec![expr(g), expr(i), Obj::Bool(b)])
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let e = |o: Option<Obj>| sympify_expr(&o.expect("required"));
    let p = |o: Option<Obj>| poly_of(&o.expect("required"));
    let given = |o: Option<Obj>| o.filter(|o| !is_none(o));
    let ext = |o: Option<Obj>| extension_of(&o.expect("required"));
    let opt = |o: Option<Obj>| given(o).map(|o| sympify_expr(&o));
    Ok(match name {
        "DifferentialExtension" => {
            let [f, x, first, dummy, extension, complex] = args.bind(
                [
                    "f",
                    "x",
                    "handle_first",
                    "dummy",
                    "extension",
                    "rewrite_complex",
                ],
                0,
            );
            if let Some(extension) = extension.filter(Obj::truthy) {
                return Ok(manual(&extension));
            }
            let (Some(f), Some(x)) = (given(f), given(x)) else {
                raise(
                    ErrorKind::ValueError,
                    "Either both f and x or a manual extension must be given.",
                );
            };
            let options = BuildOptions {
                handle_first: first_of(first),
                dummy: flag(dummy, false),
                rewrite_complex: given(complex).map(|c| c.truthy()),
            };
            instance(&DifferentialExtension::new(
                &sympify_expr(&f),
                &sympify_expr(&x),
                options,
            ))
        }
        "DecrementLevel" => {
            let [de] = args.bind(["DE"], 1);
            let de = de.expect("required");
            Obj::Inst(Instance::new(DECREMENT, Obj::None, vec![("DE", de)]))
        }
        "integer_powers" => {
            let [v] = args.bind(["exprs"], 1);
            let v = items(&v.expect("required"), sympify_expr);
            list(risch::integer_powers(&v), |(term, mults)| {
                let mults = list(mults, |(i, j)| Obj::tuple(vec![expr(i), expr(j)]));
                Obj::tuple(vec![expr(term), mults])
            })
        }
        "gcdex_diophantine" => {
            let [a, b, c] = args.bind(["a", "b", "c"], 3);
            frac(risch::gcdex_diophantine(&p(a), &p(b), &p(c)))
        }
        "frac_in" => {
            let cancel = args.take("cancel");
            let kw = std::mem::take(&mut args.kw);
            let (own, options): (Vec<_>, Vec<_>) =
                kw.into_iter().partition(|(k, _)| k == "f" || k == "t");
            args.kw = own;
            let [f, t] = args.bind(["f", "t"], 2);
            let f = quotient(&f.expect("required"));
            let options = Options::build(&[], &options);
            frac(risch::frac_in_with(
                &f,
                &e(t),
                flag(cancel, false),
                &options,
            ))
        }
        "as_poly_1t" => {
            let [f, t, z] = args.bind(["p", "t", "z"], 3);
            let f = quotient(&f.expect("required"));
            poly(risch::as_poly_1t(&f, &e(t), &e(z)))
        }
        "derivation" => {
            let [f, de, coefficient_d, basic] = args.bind(["p", "DE", "coefficientD", "basic"], 2);
            let (f, de, coefficient_d) = (e(f), ext(de), flag(coefficient_d, false));
            if !flag(basic, false) {
                return Ok(poly(risch::derivation_with(&f, &de, coefficient_d)));
            }
            if coefficient_d && de.level() <= -(de.T.len() as i64) {
                return Ok(int(0));
            }
            expr(risch::extension::derivation_basic_with(
                &f,
                &de,
                coefficient_d,
            ))
        }
        "get_case" => {
            let [d, t] = args.bind(["d", "t"], 2);
            Obj::str(risch::get_case(&p(d), &e(t)))
        }
        "splitfactor" => {
            let [f, de, coefficient_d, z] = args.bind(["p", "DE", "coefficientD", "z"], 2);
            let c = flag(coefficient_d, false);
            frac(risch::splitfactor_with(&p(f), &ext(de), c, opt(z).as_ref()))
        }
        "splitfactor_sqf" => {
            let [f, de, coefficient_d, z, basic] =
                args.bind(["p", "DE", "coefficientD", "z", "basic"], 2);
            let (n, s) = risch::splitfactor_sqf(
                &p(f),
                &ext(de),
                flag(coefficient_d, false),
                opt(z).as_ref(),
                flag(basic, false),
            );
            Obj::tuple(vec![split_list(n), split_list(s)])
        }
        "canonical_representation" => {
            let [a, d, de] = args.bind(["a", "d", "DE"], 3);
            let (q, s, n) = risch::canonical_representation(&p(a), &p(d), &ext(de));
            Obj::tuple(vec![poly(q), frac(s), frac(n)])
        }
        "hermite_reduce" => {
            let [a, d, de] = args.bind(["a", "d", "DE"], 3);
            let (g, h, r) = risch::hermite_reduce(&p(a), &p(d), &ext(de));
            Obj::tuple(vec![frac(g), frac(h), frac(r)])
        }
        "polynomial_reduce" => {
            let [f, de] = args.bind(["p", "DE"], 2);
            frac(risch::polynomial_reduce(&p(f), &ext(de)))
        }
        "laurent_series" => {
            let [a, d, f, n, de] = args.bind(["a", "d", "F", "n", "DE"], 5);
            let n = match n {
                Some(Obj::Int(n)) => n.as_i64(),
                _ => None,
            };
            let n = n.unwrap_or_else(|| not_ported("laurent_series: this n"));
            match risch::laurent_series(&p(a), &p(d), &p(f), n, &ext(de)) {
                None => int(0),
                Some((a, d, h)) => Obj::tuple(vec![poly(a), poly(d), list(h, poly)]),
            }
        }
        "recognize_derivative" | "recognize_log_derivative" => {
            let [a, d, de, z] = args.bind(["a", "d", "DE", "z"], 3);
            let f = if name == "recognize_derivative" {
                risch::recognize_derivative
            } else {
                risch::recognize_log_derivative
            };
            Obj::Bool(f(&p(a), &p(d), &ext(de), opt(z).as_ref()))
        }
        "residue_reduce" => {
            let [a, d, de, z, invert] = args.bind(["a", "d", "DE", "z", "invert"], 3);
            let (h, b) =
                risch::residue_reduce(&p(a), &p(d), &ext(de), opt(z).as_ref(), flag(invert, true));
            Obj::tuple(vec![list(h, frac), Obj::Bool(b)])
        }
        "residue_reduce_to_basic" | "residue_reduce_derivation" => {
            let [h, de, z] = args.bind(["H", "DE", "z"], 3);
            let h: Vec<Frac> = items(&h.expect("required"), |f| {
                match dispatch::iterate(f).as_slice() {
                    [a, b] => (poly_of(a), poly_of(b)),
                    _ => not_ported("residue_reduce_to_basic: this H"),
                }
            });
            let (de, z) = (ext(de), e(z));
            if name == "residue_reduce_derivation" {
                return Ok(expr(risch::residue_reduce_derivation(&h, &de, &z)));
            }
            let sum = risch::residue_reduce_to_basic(&h, &de, &z);
            if h.is_empty() { int(0) } else { expr(sum) }
        }
        "integrate_primitive_polynomial" => {
            let [f, de] = args.bind(["p", "DE"], 2);
            let (q, r, b) = risch::integrate_primitive_polynomial(&p(f), &ext(de));
            Obj::tuple(vec![poly(q), poly(r), Obj::Bool(b)])
        }
        "integrate_primitive" => {
            let [a, d, de, z] = args.bind(["a", "d", "DE", "z"], 3);
            let z = opt(z);
            triple(risch::integrate_primitive(
                &p(a),
                &p(d),
                &ext(de),
                z.as_ref(),
            ))
        }
        "integrate_hyperexponential_polynomial" => {
            let [f, de, z] = args.bind(["p", "DE", "z"], 3);
            let (qa, qd, b) = risch::integrate_hyperexponential_polynomial(&p(f), &ext(de), &e(z));
            Obj::tuple(vec![poly(qa), poly(qd), Obj::Bool(b)])
        }
        "integrate_hyperexponential" => {
            let [a, d, de, z, conds] = args.bind(["a", "d", "DE", "z", "conds"], 3);
            let conds = conds_of(conds);
            triple(risch::integrate_hyperexponential(
                &p(a),
                &p(d),
                &ext(de),
                opt(z).as_ref(),
                &conds,
            ))
        }
        "integrate_hypertangent_polynomial" => {
            let [f, de] = args.bind(["p", "DE"], 2);
            frac(risch::integrate_hypertangent_polynomial(&p(f), &ext(de)))
        }
        "integrate_nonlinear_no_specials" => {
            let [a, d, de, z] = args.bind(["a", "d", "DE", "z"], 3);
            let z = opt(z);
            let (g, b) = risch::integrate_nonlinear_no_specials(&p(a), &p(d), &ext(de), z.as_ref());
            Obj::tuple(vec![expr(g), Obj::Bool(b)])
        }
        "risch_integrate" => risch_integrate(args),
        _ => return Err(args),
    })
}

fn conds_of(o: Option<Obj>) -> String {
    match o {
        None => "piecewise".to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        // (anything else is not 'piecewise')
        Some(_) => "none".to_string(),
    }
}

/// `risch_integrate(f, x, extension=None, handle_first='log',
/// separate_integral=False, rewrite_complex=None, conds='piecewise')`.
fn risch_integrate(mut args: Args) -> Obj {
    let [f, x, extension, first, separate, complex, conds] = args.bind(
        [
            "f",
            "x",
            "extension",
            "handle_first",
            "separate_integral",
            "rewrite_complex",
            "conds",
        ],
        2,
    );
    let conds = conds_of(conds);
    let (f, x) = (
        sympify_expr(&f.expect("required")),
        sympify_expr(&x.expect("required")),
    );
    let parts = match extension.filter(Obj::truthy) {
        Some(o) => {
            let de = extension_of(&o);
            let parts = risch::integrate::integrate_in(&de, &conds);
            store_level(as_extension(&o).expect("an extension"), &de);
            parts
        }
        None => risch::risch_integrate_parts(
            &f,
            &x,
            RischOptions {
                build: BuildOptions {
                    handle_first: first_of(first),
                    dummy: true,
                    rewrite_complex: complex.filter(|c| !is_none(c)).map(|c| c.truthy()),
                },
                conds: &conds,
            },
        ),
    };
    if flag(separate, false) {
        let i = parts.1.map_or_else(|| int(0), expr);
        return Obj::tuple(vec![expr(parts.0), i]);
    }
    expr(risch::integrate::joined(parts))
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
