//! `sympy.polys.polyoptions` as objects: `Options`, a `dict` with the
//! options that were given and what follows from them, and the class of each
//! option. (What the algorithms use is [`crate::polys::options`].)

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_poly::Order;

use super::areas::Area;
use super::dispatch;
use super::eval::{self, Args, new_set, py_eq, type_error, type_name};
use super::instance::{self, Instance};
use super::namespace::NsKind;
use super::pyobj::Obj;
use super::routes_domains::items;
use super::routes_sdm::monomial_key;
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::polys::domains;
use crate::polys::options::{self, FLAGS, Keywords, Options, excludes, option_error};

const MODULE: &str = "sympy.polys.polyoptions.";
const OPTIONS: &str = "sympy.polys.polyoptions.Options";

type Pairs = Rc<RefCell<crate::parsing::pydict::PyDict>>;

pub(super) fn known(path: &str) -> bool {
    path == OPTIONS
}

/// The class of every option, in the order of `Options.__options__`.
const CLASSES: [(&str, &str); 25] = [
    ("Expand", "expand"),
    ("Gens", "gens"),
    ("Wrt", "wrt"),
    ("Sort", "sort"),
    ("Order", "order"),
    ("Field", "field"),
    ("Greedy", "greedy"),
    ("Composite", "composite"),
    ("Domain", "domain"),
    ("Split", "split"),
    ("Gaussian", "gaussian"),
    ("Extension", "extension"),
    ("Modulus", "modulus"),
    ("Symmetric", "symmetric"),
    ("Strict", "strict"),
    ("Auto", "auto"),
    ("Frac", "frac"),
    ("Formal", "formal"),
    ("Polys", "polys"),
    ("Include", "include"),
    ("All", "all"),
    ("Gen", "gen"),
    ("Series", "series"),
    ("Symbols", "symbols"),
    ("Method", "method"),
];

/// The options with a `postprocess` of their own, in `Options.__order__`.
const POSTPROCESSED: [&str; 6] = [
    "extension",
    "gaussian",
    "domain",
    "auto",
    "modulus",
    "split",
];

fn is_option(name: &str) -> bool {
    CLASSES.iter().any(|c| c.1 == name)
}

fn is_flag(name: &str) -> bool {
    FLAGS.contains(&name)
}

/// The option whose class this is.
fn class_of(o: &Obj) -> Option<&'static str> {
    match o {
        Obj::Entry(e) if e.kind == NsKind::Type => {
            let name = e.target.strip_prefix(MODULE)?;
            CLASSES.iter().find(|c| c.0 == name).map(|c| c.1)
        }
        _ => None,
    }
}

fn find(d: &Pairs, name: &str) -> Option<Obj> {
    let d = d.borrow();
    d.iter()
        .find(|(k, _)| matches!(k, Obj::Str(k) if &**k == name))
        .map(|(_, v)| v.clone())
}

fn set(d: &Pairs, name: &str, value: Obj) {
    let mut d = d.borrow_mut();
    let slot = d
        .iter_mut()
        .find(|(k, _)| matches!(k, Obj::Str(k) if &**k == name));
    match slot {
        Some(slot) => slot.1 = value,
        None => d.push((Obj::str(name), value)),
    }
}

/// `str(o)`.
fn text(o: &Obj) -> Obj {
    match o {
        Obj::Str(_) => o.clone(),
        Obj::Expr(e) => Obj::str(&e.to_string()),
        o => dispatch::call(
            &dispatch::object("builtins.str", true),
            vec![o.clone()],
            vec![],
        ),
    }
}

/// The items of an object with `__getitem__` (an iterable one).
fn indexable(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(_) | Obj::Tuple(_) => items(o),
        Obj::Expr(e) if e.is_cls(C::Tuple) => items(o),
        Obj::Expr(e) if e.is_Symbol() || e.is_Number() => None,
        Obj::Str(_) | Obj::Dict(_) | Obj::Matrix(_) => Some(eval_items(o)),
        Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Set(_) => None,
        Obj::FrozenSet(_) | Obj::Iter(_) => None,
        o => not_ported(format!("a {} for an option", type_name(o))),
    }
}

/// `list(o)`.
fn eval_items(o: &Obj) -> Vec<Obj> {
    dispatch::iterate(o)
}

/// `cls.default()`.
fn default(name: &str) -> Obj {
    match name {
        "expand" | "strict" | "auto" => Obj::Bool(true),
        "gens" => Obj::tuple(vec![]),
        "sort" => Obj::list(vec![]),
        "order" => Obj::Order(Order::Lex),
        "frac" | "formal" | "include" | "all" | "series" => Obj::Bool(false),
        "gen" => Obj::Int(0.into()),
        "symbols" => dispatch::call(
            &dispatch::object("sympy.utilities.iterables.numbered_symbols", false),
            vec![Obj::str("s")],
            vec![("start".to_string(), Obj::Int(1.into()))],
        ),
        _ => Obj::None,
    }
}

/// `Gens.preprocess(gens)`.
fn gens(given: &Obj) -> Obj {
    if let Obj::Expr(e) = given {
        if e.is_commutative() == Some(false) {
            raise(ErrorKind::GeneratorsError, "non-commutative generators");
        }
        return Obj::tuple(vec![given.clone()]);
    }
    let mut list = given.clone();
    let mut v = match given {
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::None => type_error(format!(
            "object of type '{}' has no len()",
            type_name(given)
        )),
        Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) => eval_items(given),
        o => not_ported(format!("a {} of generators", type_name(o))),
    };
    if let [one] = &v[..]
        && !matches!(one, Obj::Str(_))
        && let Some(inner) = indexable(one)
    {
        list = one.clone();
        v = inner;
    }
    if matches!((&list, &v[..]), (Obj::Tuple(_), [Obj::None])) {
        return Obj::tuple(vec![]);
    }
    let dup = (1..v.len()).any(|i| v[..i].iter().any(|a| py_eq(a, &v[i])));
    if dup {
        raise(ErrorKind::GeneratorsError, "duplicated generators");
    }
    for g in &v {
        match g {
            Obj::Expr(g) if g.is_commutative() == Some(false) => {
                raise(ErrorKind::GeneratorsError, "non-commutative generators")
            }
            Obj::Expr(_) => {}
            Obj::Int(_)
            | Obj::Str(_)
            | Obj::None
            | Obj::Bool(_)
            | Obj::Float(_)
            | Obj::List(_)
            | Obj::Tuple(_) => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'is_commutative'",
                    type_name(g)
                ),
            ),
            g => not_ported(format!("a {} for a generator", type_name(g))),
        }
    }
    Obj::tuple(v)
}

/// `cls.preprocess(value)`.
fn preprocess(name: &str, v: &Obj) -> Obj {
    match name {
        "gens" => gens(v),
        "wrt" => match v {
            Obj::Expr(_) => Obj::list(vec![text(v)]),
            Obj::Str(_) => {
                let v = options::wrt(v);
                Obj::list(v.iter().map(|t| Obj::str(t)).collect())
            }
            v => match indexable(v) {
                Some(v) => Obj::list(v.iter().map(text).collect()),
                None => option_error("invalid argument for 'wrt' option"),
            },
        },
        "sort" => match v {
            Obj::Str(t) => Obj::list(t.split('>').map(|g| Obj::str(g.trim())).collect()),
            v => match indexable(v) {
                Some(v) => Obj::list(v.iter().map(text).collect()),
                None => option_error("invalid argument for 'sort' option"),
            },
        },
        "order" => monomial_key(v.clone(), None),
        "domain" => Obj::Domain(options::domain(v)),
        "extension" => {
            if py_eq(v, &Obj::Int(1.into())) {
                return Obj::Bool(true);
            }
            if py_eq(v, &Obj::Int(0.into())) {
                option_error("'False' is an invalid argument for 'extension'");
            }
            let iterable = match v {
                Obj::Expr(e) => {
                    if !e.is_a(crate::generated::Tag::Expr) && !e.is_cls(C::Tuple) {
                        not_ported("an extension by this object");
                    }
                    e.is_cls(C::Tuple)
                }
                Obj::Str(_)
                | Obj::List(_)
                | Obj::Tuple(_)
                | Obj::Set(_)
                | Obj::FrozenSet(_)
                | Obj::Dict(_) => true,
                Obj::None | Obj::Int(_) | Obj::Float(_) | Obj::Elem(_) => false,
                o => not_ported(format!("an extension by a {}", type_name(o))),
            };
            if !iterable {
                return new_set(vec![v.clone()]);
            }
            match eval_items(v) {
                v if v.is_empty() => Obj::None,
                v => new_set(v),
            }
        }
        "modulus" => {
            if matches!(v, Obj::None | Obj::List(_)) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'is_Integer'", type_name(v)),
                );
            }
            Obj::Int(options::modulus(v))
        }
        "gen" => match v {
            Obj::Expr(_) | Obj::Int(_) | Obj::Bool(_) => v.clone(),
            Obj::Inst(i) if super::instance::is_basic(i) => v.clone(),
            _ => option_error("invalid argument for 'gen' option"),
        },
        "symbols" => match v {
            Obj::Iter(_) => v.clone(),
            Obj::Expr(e) if !e.is_cls(C::Tuple) => {
                if !e.is_a(crate::generated::Tag::Expr) {
                    not_ported("symbols from this object");
                }
                option_error(format!(
                    "expected an iterator or iterable container, got {e}"
                ))
            }
            Obj::None | Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) => {
                option_error("expected an iterator or iterable container")
            }
            v => Obj::iter(eval_items(v).into_iter()),
        },
        "method" => match v {
            Obj::Str(t) => Obj::str(&t.to_lowercase()),
            v => option_error(options::formatted("expected a string, got", v)),
        },
        _ => {
            let is = |b: bool| py_eq(v, &Obj::Bool(b));
            if is(true) || is(false) {
                return Obj::Bool(v.truthy());
            }
            option_error(format!("'{name}' must have a boolean value assigned"))
        }
    }
}

/// `cls.postprocess(options)`.
fn postprocess(name: &str, d: &Pairs) {
    let get = |name: &str| find(d, name);
    match name {
        "extension" => {
            let Some(e) = get("extension") else { return };
            let ext = match &e {
                Obj::Bool(true) => return,
                Obj::Set(v) => v.to_vec(),
                Obj::None | Obj::Bool(_) | Obj::Int(_) => {
                    type_error("algebraic_field() argument after * must be an iterable")
                }
                o => eval_items(o),
            };
            let [Obj::Expr(ext)] = &ext[..] else {
                // (of more than one, the field hangs on the order of the set)
                not_ported("the field of this extension");
            };
            let ext = [ext.clone()];
            set(d, "domain", Obj::Domain(domains::algebraic_field(&ext)));
        }
        "gaussian" => {
            if matches!(get("gaussian"), Some(Obj::Bool(true))) {
                set(d, "domain", Obj::Domain(rsympy_poly::Dom::QQI));
                postprocess("extension", d);
            }
        }
        "domain" => {
            let (gens, domain) = (get("gens"), get("domain"));
            let Some(domain) = domain else { return };
            let Obj::Domain(domain) = domain else {
                not_ported("an option 'domain' that is no domain")
            };
            if let Some(gens) = &gens
                && domain.is_composite()
            {
                let own = domains::symbols(&domain);
                let of = |g: &Obj| matches!(g, Obj::Expr(g) if own.contains(g));
                if eval_items(gens).iter().any(of) {
                    raise(
                        ErrorKind::GeneratorsError,
                        "ground domain and generators interfere together",
                    );
                }
            }
            if !gens.is_some_and(|g| g.truthy()) && domain.is_ex() {
                raise(
                    ErrorKind::GeneratorsError,
                    "you have to provide generators because EX domain was requested",
                );
            }
        }
        "auto" if (get("domain").is_some() || get("field").is_some()) && get("auto").is_none() => {
            set(d, "auto", Obj::Bool(false));
        }
        "modulus" => {
            let Some(m) = get("modulus") else { return };
            let symmetric = get("symmetric").is_none_or(|s| s.truthy());
            let Obj::Int(m) = m else {
                not_ported("an option 'modulus' that is no int")
            };
            let k = options::finite_field(m, symmetric);
            set(d, "domain", Obj::Domain(k));
        }
        "split" if get("split").is_some() => raise(
            ErrorKind::NotImplementedError,
            "'split' option is not implemented yet",
        ),
        _ => {}
    }
}

fn object(d: Pairs) -> Obj {
    Obj::Inst(Instance::new(OPTIONS, Obj::Dict(d), vec![]))
}

/// The dict that an `Options` is.
fn pairs(o: &Obj) -> Option<Pairs> {
    match o {
        Obj::Inst(i) if i.is(OPTIONS) => match i.base() {
            Obj::Dict(d) => Some(d),
            _ => None,
        },
        Obj::Options(x) => Some(Rc::new(RefCell::new(instance::option_items(x).into()))),
        _ => None,
    }
}

/// The same of the crate's own options.
fn all_pairs(o: &Obj) -> Option<Pairs> {
    match o {
        Obj::Options(o) => match super::instance::options_dict(o) {
            Obj::Dict(d) => Some(d),
            _ => None,
        },
        o => pairs(o),
    }
}

fn dict(o: &Obj, what: &str) -> Pairs {
    match o {
        Obj::Dict(d) => d.clone(),
        o => pairs(o).unwrap_or_else(|| not_ported(format!("{what} that are no dict"))),
    }
}

fn name_of(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        _ => option_error("this is not a valid option"),
    }
}

/// `Options(gens, args, flags, strict)`.
fn new(gens: &Obj, args: &Obj, flags: Option<&Obj>, strict: bool) -> Obj {
    let given = dict(args, "options");
    let mut given = given.borrow().clone();
    if gens.truthy() {
        let at = given
            .iter()
            .position(|(k, _)| matches!(k, Obj::Str(k) if &**k == "gens"));
        match at {
            Some(i) if given[i].1.truthy() => {
                option_error("both '*gens' and keyword argument 'gens' supplied")
            }
            Some(i) => given[i].1 = gens.clone(),
            None => given.push((Obj::str("gens"), gens.clone())),
        }
    }
    let at = given
        .iter()
        .position(|(k, _)| matches!(k, Obj::Str(k) if &**k == "defaults"));
    let defaults = at.map(|i| dict(&given.remove(i).1, "defaults").borrow().clone());
    let opt: Pairs = Rc::default();
    let flags = flags.map(eval_items);
    let preprocess_options = |args: &[(Obj, Obj)]| {
        for (k, v) in args {
            let k = name_of(k);
            if !is_option(&k) {
                option_error(format!("'{k}' is not a valid option"));
            }
            let allowed = |f: &Vec<Obj>| f.iter().any(|g| py_eq(g, &Obj::str(&k)));
            if is_flag(&k) && strict && !flags.as_ref().is_some_and(allowed) {
                option_error(format!("'{k}' flag is not allowed in this context"));
            }
            if !matches!(v, Obj::None) {
                set(&opt, &k, preprocess(&k, v));
            }
        }
    };
    preprocess_options(&given);
    let keys = || -> Vec<String> { opt.borrow().iter().map(|(k, _)| name_of(k)).collect() };
    if let Some(mut defaults) = defaults {
        let own = keys();
        defaults.retain(|(k, _)| {
            let k = name_of(k);
            !own.iter()
                .any(|o| *o == k || excludes(o).contains(&k.as_str()))
        });
        preprocess_options(&defaults);
    }
    let has = |k: &str| find(&opt, k).is_some_and(|v| !matches!(v, Obj::None));
    for option in keys() {
        if option == "symmetric" && !has("modulus") {
            option_error("'symmetric' option is only allowed together with 'modulus'");
        }
        if let Some(x) = excludes(&option).iter().find(|x| has(x)) {
            option_error(format!(
                "'{option}' option is not allowed together with '{x}'"
            ));
        }
    }
    for name in POSTPROCESSED {
        postprocess(name, &opt);
    }
    object(opt)
}

/// `build_options(gens, args)`.
fn build(gens: &Obj, args: &Obj) -> Obj {
    let d = dict(args, "options");
    let len = d.borrow().len();
    match find(&d, "opt") {
        Some(opt) if len == 1 && !gens.truthy() => opt,
        _ => new(gens, args, None, false),
    }
}

/// `build_options(gens, args)` after `poly_from_expr` and
/// `parallel_poly_from_expr` have put into it what they found.
pub(super) fn updated(gens: &[Obj], args: &Keywords, opt: &Options) -> Obj {
    let args = args.iter().map(|(k, v)| (Obj::str(k), v.clone())).collect();
    let args = Obj::Dict(Rc::new(RefCell::new(args)));
    let out = build(&Obj::tuple(gens.to_vec()), &args);
    let Some(d) = pairs(&out) else {
        return Obj::Options(Rc::new(opt.clone()));
    };
    let gens = opt.gens.iter().cloned().map(Obj::Expr).collect();
    set(&d, "gens", Obj::tuple(gens));
    if let Some(k) = &opt.domain {
        set(&d, "domain", Obj::Domain(k.clone()));
    }
    if let Some(polys) = opt.polys {
        set(&d, "polys", Obj::Bool(polys));
    }
    out
}

/// The items of an `Options`, as the algorithms take them.
pub(crate) fn options_items(o: &Obj) -> Option<Keywords> {
    let d = pairs(o)?;
    let d = d.borrow();
    Some(d.iter().map(|(k, v)| (name_of(k), v.clone())).collect())
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    Ok(match name {
        "Options" => {
            let [gens, given, flags, strict] = args.bind(["gens", "args", "flags", "strict"], 2);
            new(
                &gens.expect("required"),
                &given.expect("required"),
                super::routes::given(flags).as_ref(),
                super::routes::flag(strict, false),
            )
        }
        "build_options" => {
            let [gens, given] = args.bind(["gens", "args"], 1);
            let gens = gens.expect("required");
            match super::routes::given(given) {
                Some(args) => build(&gens, &args),
                None => build(&Obj::tuple(vec![]), &gens),
            }
        }
        "allowed_flags" => {
            let [given, flags] = args.bind(["args", "flags"], 2);
            let given = dict(&given.expect("required"), "options");
            let flags: Vec<String> = eval_items(&flags.expect("required"))
                .iter()
                .map(name_of)
                .collect();
            let given: Keywords = given
                .borrow()
                .iter()
                .map(|(k, v)| (name_of(k), v.clone()))
                .collect();
            let flags: Vec<&str> = flags.iter().map(String::as_str).collect();
            options::allowed_flags(&given, &flags);
            Obj::None
        }
        "set_defaults" => {
            if args.pos.len() != 1 {
                type_error("set_defaults() takes 1 positional argument");
            }
            let given = dict(&args.pos[0], "options");
            if find(&given, "defaults").is_some() {
                return Ok(args.pos.remove(0));
            }
            let copy: Pairs = Rc::new(RefCell::new(given.borrow().clone()));
            let defaults = args.kw.into_iter().map(|(k, v)| (Obj::str(&k), v));
            let defaults = Obj::Dict(Rc::new(RefCell::new(defaults.collect())));
            set(&copy, "defaults", defaults);
            Obj::Dict(copy)
        }
        _ => return Err(args),
    })
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(option) = class_of(o) {
        return Ok(match name {
            "default" => {
                args.bind::<0>([], 0);
                default(option)
            }
            "preprocess" => {
                let [v] = args.bind(["value"], 1);
                preprocess(option, &v.expect("required"))
            }
            "postprocess" => {
                let [d] = args.bind(["options"], 1);
                postprocess(option, &dict(&d.expect("required"), "options"));
                Obj::None
            }
            _ => return Err(args),
        });
    }
    let Some(d) = all_pairs(o) else {
        return Err(args);
    };
    Ok(match name {
        "clone" => {
            let [updates] = args.bind(["updates"], 0);
            let copy: Pairs = Rc::new(RefCell::new(d.borrow().clone()));
            if let Some(u) = updates {
                for (k, v) in dict(&u, "updates").borrow().iter() {
                    set(&copy, &name_of(k), v.clone());
                }
            }
            object(copy)
        }
        "get" => {
            let [key, default] = args.bind(["key", "default"], 1);
            let key = key.expect("required");
            eval::check_hashable(&key);
            let d = d.borrow();
            let found = d.iter().find(|(k, _)| py_eq(k, &key));
            match found {
                Some((_, v)) => v.clone(),
                None => default.unwrap_or(Obj::None),
            }
        }
        "keys" | "values" | "items" | "copy" => {
            dispatch::method(&Obj::Dict(d), name, args.pos, args.kw)
        }
        _ => return Err(args),
    })
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    if let Some(option) = class_of(o) {
        let names = |v: &[&str]| Obj::list(v.iter().map(|n| Obj::str(n)).collect());
        return Some(match name {
            "option" => Obj::str(option),
            "is_Flag" => Obj::Bool(is_flag(option)),
            "excludes" => names(excludes(option)),
            "requires" if option == "symmetric" => names(&["modulus"]),
            "requires" => names(&[]),
            _ => return None,
        });
    }
    let d = all_pairs(o)?;
    if is_option(name) {
        return Some(find(&d, name).unwrap_or_else(|| default(name)));
    }
    let some = |keep: &dyn Fn(&str) -> bool, value: &dyn Fn(&str) -> Option<Obj>| {
        let all = CLASSES.iter().map(|c| c.1).filter(|n| keep(n));
        let v = all.filter_map(|n| Some((Obj::str(n), value(n)?)));
        Obj::Dict(Rc::new(RefCell::new(v.collect())))
    };
    let value = |n: &str| Some(find(&d, n).unwrap_or_else(|| default(n)));
    Some(match name {
        "args" => {
            let d = d.borrow();
            let keep = |(k, v): &&(Obj, Obj)| {
                let k = name_of(k);
                !matches!(v, Obj::None) && k != "gens" && !is_flag(&k)
            };
            Obj::Dict(Rc::new(RefCell::new(
                d.iter().filter(keep).cloned().collect(),
            )))
        }
        "options" => some(&|n| !is_flag(n), &value),
        "flags" => some(&is_flag, &value),
        _ => return None,
    })
}

pub(super) static AREA: Area = Area {
    call,
    method,
    attribute,
    eq: |a, b| {
        let other = match (pairs(a), pairs(b)) {
            (Some(x), Some(y)) => return Some(py_eq(&Obj::Dict(x), &Obj::Dict(y))),
            (Some(x), None) => (x, b),
            (None, Some(y)) => (y, a),
            (None, None) => return None,
        };
        Some(matches!(other.1, Obj::Dict(_)) && py_eq(&Obj::Dict(other.0), other.1))
    },
    subscript: |o, i| pairs(o).map(|d| eval::subscript(&Obj::Dict(d), i)),
    contains: |o, i| {
        let d = pairs(o)?;
        let found = d.borrow().iter().any(|(k, _)| py_eq(k, i));
        Some(found)
    },
    iterate: |o| pairs(o).map(|d| d.borrow().iter().map(|(k, _)| k.clone()).collect()),
    ..Area::NONE
};
