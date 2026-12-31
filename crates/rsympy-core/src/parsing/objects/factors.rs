//! `Factors` and `Term` of `sympy.core.exprtools` as objects.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use super::facts::{default_dict, pairs_of};
use super::{dict, given_int, required, value_error};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors, Term};
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, convert, py_eq, sympify_expr, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::protocol::{dict_get, dict_set};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

pub(super) const FACTORS: &str = "sympy.core.exprtools.Factors";
pub(super) const TERM: &str = "sympy.core.exprtools.Term";

pub(super) fn ours(i: &Instance) -> bool {
    i.is(FACTORS) || i.is(TERM)
}

/// `Factors.__repr__`.
fn factors_text(i: &Instance) -> String {
    let pairs = pairs_of(&i.get("factors")).unwrap_or_default();
    let pairs = pairs.into_iter().map(|(k, v)| Obj::tuple(vec![k, v]));
    let items: Vec<String> = dispatch::iterate(&crate::parsing::routes_core::ordered(&Obj::list(
        pairs.collect(),
    )))
    .iter()
    .map(|kv| match kv {
        Obj::Tuple(kv) => format!(
            "{}: {}",
            super::py_str(&kv[0], false),
            super::py_str(&kv[1], false)
        ),
        _ => unreachable!("made above"),
    })
    .collect();
    format!("Factors({{{}}})", items.join(", "))
}

/// `str(o)` of a `Factors` or a `Term`.
pub(super) fn py_str(i: &Instance) -> Option<String> {
    if i.is(FACTORS) {
        return Some(factors_text(i));
    }
    i.is(TERM).then(|| {
        let parts = ["coeff", "numer", "denom"].map(|n| super::py_str(&i.get(n), false));
        format!("Term({})", parts.join(", "))
    })
}

fn exponent(o: &Obj) -> Exponent {
    match o {
        Obj::Int(i) => Exponent::Int(i.clone()),
        Obj::Float(x) => Exponent::Float(*x),
        Obj::Expr(e) => Exponent::Expr(e.clone()),
        o => not_ported(format!("a {} as an exponent of Factors", type_name(o))),
    }
}

fn from_exponent(x: &Exponent) -> Obj {
    match x {
        Exponent::Int(i) => Obj::Int(i.clone()),
        Exponent::Float(x) => Obj::Float(*x),
        Exponent::Expr(e) => Obj::Expr(e.clone()),
    }
}

/// The dict of a `Factors`; whether it is a `defaultdict`, and whether all
/// keys are SymPy objects.
fn read_dict(d: &Obj) -> (PyDict<Expr, Exponent>, bool, bool) {
    let pairs = pairs_of(d).unwrap_or_else(|| not_ported("Factors of this object"));
    let mut out = PyDict::new();
    let mut plain = true;
    for (k, v) in pairs {
        plain &= matches!(k, Obj::Expr(_));
        let k = convert(&k).unwrap_or_else(|| not_ported("this key in Factors"));
        out.insert(k, exponent(&v));
    }
    (out, matches!(d, Obj::Inst(_)), plain)
}

fn factors(i: &Instance) -> Factors {
    let (factors, defaultdict, plain) = read_dict(&i.get("factors"));
    if !plain {
        not_ported("arithmetic of Factors with Python numbers as keys");
    }
    Factors {
        factors,
        defaultdict,
    }
}

/// `other`, made a `Factors` if it is none.
enum Other {
    Factors(Factors),
    Expr(Expr),
}

fn other(o: &Obj) -> Other {
    match o {
        Obj::Inst(i) if i.is(FACTORS) => Other::Factors(factors(i)),
        Obj::Expr(e) => Other::Expr(e.clone()),
        Obj::Int(_) | Obj::Float(_) => Other::Expr(sympify_expr(o)),
        o => not_ported(format!("Factors with a {}", type_name(o))),
    }
}

fn write_dict(f: &Factors) -> Obj {
    let pairs = (f.factors.iter())
        .map(|(k, v)| (Obj::Expr(k.clone()), from_exponent(v)))
        .collect();
    if f.defaultdict {
        default_dict("int", pairs)
    } else {
        dict(pairs)
    }
}

fn of_dict(d: Obj) -> Obj {
    let keys = pairs_of(&d).unwrap_or_default();
    let gens = Obj::FrozenSet(keys.into_iter().map(|(k, _)| k).collect::<Vec<_>>().into());
    Obj::Inst(Instance::new(
        FACTORS,
        Obj::None,
        vec![("factors", d), ("gens", gens)],
    ))
}

fn write(f: &Factors) -> Obj {
    of_dict(write_dict(f))
}

fn write_pair((a, b): (Factors, Factors)) -> Obj {
    Obj::tuple(vec![write(&a), write(&b)])
}

/// `Factors(d)` for a dict with Python numbers, which stay in it but for the
/// powers of 1, -1 and I.
fn new_keeping(d: &Obj) -> Obj {
    use crate::numbers::{equal_valued, s};
    let Obj::Dict(given) = d else {
        unreachable!("a dict")
    };
    let given = given.borrow().clone();
    let is_i = |k: &Obj| matches!(k, Obj::Expr(e) if *e == s::imaginary_unit());
    let unit = |k: &Obj| is_i(k) || [1, -1].iter().any(|i| py_eq(k, &Obj::Int(Int::from(*i))));
    let number = |v: &Obj| {
        matches!(v, Obj::Int(_) | Obj::Float(_)) || matches!(v, Obj::Expr(e) if e.is_Number())
    };
    let (units, rest): (Vec<_>, Vec<_>) =
        (given.into_iter()).partition(|(k, v)| unit(k) && number(v));
    let mut i1 = Obj::Expr(s::one());
    for (k, v) in &units {
        i1 = dispatch::binary("*", &i1, &dispatch::binary("**", k, v));
    }
    let factors = Rc::new(RefCell::new(rest.into()));
    let i1 = sympify_expr(&i1);
    if i1 != s::one() {
        let set = |k: Expr| dict_set(&factors, &Obj::Expr(k), Obj::Expr(s::one()));
        let parts = if i1.is_cls(C::Mul) {
            i1.args().to_vec()
        } else {
            vec![i1]
        };
        // at worst, -1.0*I*(-1)**e
        for a in parts {
            if a == s::negative_one() || a == s::imaginary_unit() {
                set(a);
            } else if a.is_cls(C::Pow) {
                let base = Obj::Expr(a.arg(0).clone());
                let old = dict_get(&factors, &base).unwrap_or_else(|| Obj::Expr(s::zero()));
                let sum = dispatch::binary("+", &old, &Obj::Expr(a.arg(1).clone()));
                dict_set(&factors, &base, sum);
            } else if equal_valued(&a, &s::one()) {
                set(a);
            } else if equal_valued(&a, &s::negative_one()) {
                set(crate::ops::neg(&a));
                set(s::negative_one());
            } else {
                raise(
                    ErrorKind::ValueError,
                    format!("unexpected factor in i1: {a}"),
                );
            }
        }
    }
    of_dict(Obj::Dict(factors))
}

/// `Factors(factors)`.
fn new_factors(o: Option<Obj>) -> Obj {
    let d = match o {
        None | Some(Obj::None) => return write(&Factors::new()),
        // (factors.factors.copy(): no tidying)
        Some(Obj::Inst(i)) if i.is(FACTORS) => {
            let d = i.get("factors");
            let pairs = pairs_of(&d).unwrap_or_default();
            return of_dict(match d {
                Obj::Inst(_) => default_dict("int", pairs),
                _ => dict(pairs),
            });
        }
        Some(d @ (Obj::Dict(_) | Obj::Inst(_))) => d,
        Some(o @ (Obj::Expr(_) | Obj::Int(_) | Obj::Float(_))) => {
            return write(&Factors::from_expr(&sympify_expr(&o)));
        }
        Some(o) => not_ported(format!("Factors of a {}", type_name(&o))),
    };
    if let Obj::Dict(v) = &d
        && (v.borrow().iter()).any(|(k, _)| matches!(k, Obj::Int(_) | Obj::Float(_)))
    {
        return new_keeping(&d);
    }
    let (read, defaultdict, _) = read_dict(&d);
    // A key that is a Python number stays one, unless it was a power of 1
    // or -1 that the constructor made canonical.
    let given = pairs_of(&d).unwrap_or_default();
    let units: Vec<Expr> = (given.iter())
        .filter(|(k, _)| matches!(k, Obj::Float(x) if x.abs() == 1.0))
        .map(|(k, _)| sympify_expr(k))
        .collect();
    let made = Factors::from_dict_with(&read, defaultdict, &units);
    let keep = |k: &Expr| {
        let old = given.iter().find(|(g, _)| py_eq(g, &Obj::Expr(k.clone())));
        match old {
            Some((g, v)) => {
                let unit = [1i64, -1]
                    .iter()
                    .any(|n| py_eq(g, &Obj::Int(Int::from(*n))));
                if unit && exponent(v).is_number() {
                    Obj::Expr(k.clone())
                } else {
                    g.clone()
                }
            }
            None => Obj::Expr(k.clone()),
        }
    };
    let pairs = (made.factors.iter())
        .map(|(k, v)| (keep(k), from_exponent(v)))
        .collect();
    of_dict(if defaultdict {
        default_dict("int", pairs)
    } else {
        dict(pairs)
    })
}

/// `self.pow(other)` of a `Factors`.
fn pow_factors(f: &Factors, o: &Obj) -> Factors {
    match o {
        Obj::Inst(i) if i.is(FACTORS) => f.pow_factors(&factors(i)),
        Obj::Int(n) if !n.is_negative() => f.pow(n),
        _ => value_error("expected non-negative integer"),
    }
}

/// `self.as_expr()` where factors or exponents are Python numbers.
fn python_as_expr(o: &Obj) -> Expr {
    let Obj::Dict(items) = o else {
        unreachable!("a dict")
    };
    let mut args = Vec::new();
    for (factor, exp) in items.borrow().iter() {
        let arg = if py_eq(exp, &Obj::Int(Int::from(1))) {
            factor.clone()
        } else if let Obj::Expr(e) = exp
            && e.as_int().is_some()
        {
            let base = dispatch::iterate(&dispatch::method(factor, "as_base_exp", vec![], vec![]));
            let e = crate::mul::keep_coeff(e, &sympify_expr(&base[1]), true, false);
            dispatch::binary("**", &base[0], &Obj::Expr(e))
        } else {
            dispatch::binary("**", factor, exp)
        };
        args.push(sympify_expr(&arg));
    }
    crate::mul::mul(args)
}

fn factors_method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    if name == "as_expr" {
        args.bind::<0>([], 0);
        let d = i.get("factors");
        if let Obj::Dict(v) = &d
            && (v.borrow().iter()).any(|(k, _)| !matches!(k, Obj::Expr(_)))
        {
            return Some(Obj::Expr(python_as_expr(&d)));
        }
        return Some(Obj::Expr(factors(i).as_expr()));
    }
    if !matches!(
        name,
        "mul" | "normal" | "div" | "quo" | "rem" | "pow" | "gcd" | "lcm"
    ) {
        return None;
    }
    let [o] = args.bind(["other"], 1);
    let o = required(o);
    let f = factors(i);
    if name == "pow" {
        return Some(write(&pow_factors(&f, &o)));
    }
    Some(match (name, other(&o)) {
        ("mul", Other::Factors(g)) => write(&f.mul(&g)),
        ("mul", Other::Expr(e)) => write(&f.mul_expr(&e)),
        ("normal", Other::Factors(mut g)) => {
            let before = g.factors.len();
            let r = f.normal(&mut g);
            // (a lookup in a defaultdict leaves a 0 behind)
            if let Obj::Inst(j) = &o
                && g.factors.len() != before
            {
                j.set("factors", write_dict(&g));
            }
            write_pair(r)
        }
        ("normal", Other::Expr(e)) => write_pair(f.normal_expr(&e)),
        ("div", Other::Factors(g)) => write_pair(f.div(&g)),
        ("div", Other::Expr(e)) => write_pair(f.div_expr(&e)),
        ("quo", Other::Factors(g)) => write(&f.quo(&g)),
        ("quo", Other::Expr(e)) => write(&f.quo_expr(&e)),
        ("rem", Other::Factors(g)) => write(&f.rem(&g)),
        ("rem", Other::Expr(e)) => write(&f.rem_expr(&e)),
        ("gcd", Other::Factors(g)) => write(&f.gcd(&g)),
        ("gcd", Other::Expr(e)) => write(&f.gcd_expr(&e)),
        ("lcm", Other::Factors(g)) => write(&f.lcm(&g)),
        ("lcm", Other::Expr(e)) => write(&f.lcm_expr(&e)),
        _ => return None,
    })
}

fn part(i: &Instance, name: &str) -> Factors {
    match i.get(name) {
        Obj::Inst(f) if f.is(FACTORS) => factors(&f),
        _ => not_ported("a Term of other than Factors"),
    }
}

fn term(i: &Instance) -> Term {
    let Obj::Expr(coeff) = i.get("coeff") else {
        not_ported("arithmetic of a Term with a Python number");
    };
    Term::from_parts(&coeff, Some(part(i, "numer")), Some(part(i, "denom")))
}

fn write_term(coeff: Obj, numer: Obj, denom: Obj) -> Obj {
    Obj::Inst(Instance::new(
        TERM,
        Obj::None,
        vec![("coeff", coeff), ("numer", numer), ("denom", denom)],
    ))
}

fn of_term(t: &Term) -> Obj {
    write_term(Obj::Expr(t.coeff.clone()), write(&t.numer), write(&t.denom))
}

fn as_term(o: &Obj) -> Term {
    match o {
        Obj::Inst(i) if i.is(TERM) => term(i),
        o => not_ported(format!("a Term with a {}", type_name(o))),
    }
}

fn term_method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "as_expr" => {
            args.bind::<0>([], 0);
            Obj::Expr(term(i).as_expr())
        }
        "inv" => {
            args.bind::<0>([], 0);
            of_term(&term(i).inv())
        }
        "pow" => {
            let [n] = args.bind(["other"], 1);
            of_term(&term(i).pow(&given_int(&required(n))))
        }
        "mul" | "quo" | "gcd" | "lcm" => {
            let [o] = args.bind(["other"], 1);
            let (a, b) = (term(i), as_term(&required(o)));
            of_term(&match name {
                "mul" => a.mul(&b),
                "quo" => a.quo(&b),
                "gcd" => a.gcd(&b),
                _ => a.lcm(&b),
            })
        }
        _ => return None,
    })
}

pub(super) fn call(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "exprtools.Factors" => {
            let [f] = args.bind(["factors"], 0);
            new_factors(f)
        }
        "exprtools.Term" => {
            let [t, numer, denom] = args.bind(["term", "numer", "denom"], 1);
            let t = required(t);
            let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
            match (given(numer), given(denom)) {
                (None, None) => match &t {
                    Obj::Expr(e) => of_term(&Term::new(e)),
                    o => raise(
                        ErrorKind::AttributeError,
                        format!(
                            "'{}' object has no attribute 'is_commutative'",
                            type_name(o)
                        ),
                    ),
                },
                (numer, denom) => {
                    let empty = || write(&Factors::new());
                    let numer = numer.unwrap_or_else(empty);
                    write_term(t, numer, denom.unwrap_or_else(empty))
                }
            }
        }
        _ => return None,
    })
}

pub(super) fn method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    if i.is(FACTORS) {
        factors_method(i, name, args)
    } else {
        term_method(i, name, args)
    }
}

pub(super) fn property(i: &Instance, name: &str) -> Option<Obj> {
    if !i.is(FACTORS) {
        return None;
    }
    let (d, _, _) = read_dict(&i.get("factors"));
    Some(Obj::Bool(match name {
        "is_zero" => d.len() == 1 && d.iter().all(|(k, _)| !k.truthy() && k.is_Integer()),
        "is_one" => d.is_empty(),
        _ => return None,
    }))
}

/// `a op b` if one of them is an object of this module.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let is = |o: &Obj, path: &str| matches!(o, Obj::Inst(i) if i.is(path));
    let unsupported = || -> ! { type_error("unsupported operand type(s)") };
    let Obj::Inst(i) = a else {
        if is(b, FACTORS) || is(b, TERM) {
            not_ported(format!("{op:?} of a {} and Factors", type_name(a)));
        }
        return None;
    };
    let mut args = Args::new(vec![b.clone()], vec![]);
    if i.is(FACTORS) {
        let name = match op {
            Kind::Mult => "mul",
            Kind::Div => "quo",
            Kind::Mod => "rem",
            Kind::Pow => "pow",
            _ => unsupported(),
        };
        return factors_method(i, name, &mut args);
    }
    if i.is(TERM) {
        let name = match op {
            Kind::Mult if is(b, TERM) => "mul",
            Kind::Div if is(b, TERM) => "quo",
            Kind::Pow if matches!(b, Obj::Int(_)) => "pow",
            _ => unsupported(),
        };
        return term_method(i, name, &mut args);
    }
    None
}

/// `divmod(a, b)` of a `Factors`.
pub(in crate::parsing) fn divmod(a: &Obj, b: &Obj) -> Option<Obj> {
    match a {
        Obj::Inst(i) if i.is(FACTORS) => {
            factors_method(i, "div", &mut Args::new(vec![b.clone()], vec![]))
        }
        _ => None,
    }
}

/// `x == y` if one of them is an object of this module.
pub(super) fn eq(x: &Obj, y: &Obj) -> Option<bool> {
    let (Obj::Inst(i), o) = (match (x, y) {
        (Obj::Inst(i), _) if ours(i) => (x, y),
        (_, Obj::Inst(i)) if ours(i) => (y, x),
        _ => return None,
    }) else {
        return None;
    };
    if i.is(FACTORS) {
        let o = match o {
            Obj::Inst(j) if j.is(FACTORS) => Obj::Inst(j.clone()),
            o => new_factors(Some(o.clone())),
        };
        let Obj::Inst(o) = o else { return None };
        return Some(py_eq(&i.get("factors"), &o.get("factors")));
    }
    let Obj::Inst(o) = o else {
        not_ported("a Term == another object");
    };
    if !o.is(TERM) {
        not_ported("a Term == another object");
    }
    Some(
        ["coeff", "numer", "denom"]
            .iter()
            .all(|n| py_eq(&i.get(n), &o.get(n))),
    )
}
