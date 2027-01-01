//! Attributes, methods and functions the evaluator ([`super::eval`]) knows
//! beyond class calls: `Expr`'s methods and properties, `sympify` with
//! options, `Float` with a precision, `factorint`.

use std::rc::Rc;

use rsympy_ntheory::{FactorOpts, factorint};
use rsympy_num::Int;

use crate::basic::SubsArgs;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{Chop, EvalfOptions, evalf_with, n_with};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{FunctionClass, HintValue, Hints};
use crate::generated::{ClassId as C, NUM_CLASSES, Tag};
use crate::numbers;
use crate::py::PyDict;
use crate::subs_class::SubsItem;
use crate::sympify::{SympifyOptions, sympify_str_with};

use super::eval::{
    Args, convert, index, is_plain, new_integer, sympify, sympify_error, type_error, type_name,
};
use super::generated_attributes::{
    ATTRIBUTES, CLASS_ATTRIBUTES, CLASS_FLAGS, FLAGS, SINGLETON_ATTRIBUTES,
};
use super::pyobj::Obj;
use super::pyrun::library::{StandardNumber, standard_number};
use super::routes;
use super::routes_array;
use super::routes_gaps;
use super::routes_hooks;

// A row for each class: a table that was not made again after a merge shall
// not compile.
const _: () = assert!(CLASS_ATTRIBUTES.len() == NUM_CLASSES && CLASS_FLAGS.len() == NUM_CLASSES);

/// The methods [`call_method`] knows.
const METHODS: [&str; 9] = [
    "as_numer_denom",
    "as_real_imag",
    "conjugate",
    "evalf",
    "expand",
    "has",
    "is_polynomial",
    "n",
    "subs",
];

/// The keyword arguments of `expand`: `deep`, and the other hints.
pub(super) fn expand_hints(kw: Vec<(String, Obj)>) -> (bool, Hints) {
    let mut deep = true;
    let mut hints = Hints::default();
    for (k, v) in &kw {
        match (k.as_str(), v) {
            ("deep", v) => deep = v.truthy(),
            ("modulus", _) => not_ported("expand with a modulus"),
            (_, Obj::Bool(b)) => hints.set(k, HintValue::Bool(*b)),
            (_, Obj::Expr(e)) => hints.set(k, HintValue::Expr(e.clone())),
            _ => not_ported("expand with this hint"),
        }
    }
    (deep, hints)
}

/// Whether [`call_method`] knows the method `name`.
pub(crate) fn has_method(name: &str) -> bool {
    METHODS.contains(&name)
        || routes::METHODS.contains(&name)
        || routes_array::METHODS.contains(&name)
        || routes::AREAS.iter().any(|a| a.0.contains(&name))
        || super::routes_special::METHODS.contains(&name)
}

/// Whether the class has the attribute `name`.
pub(crate) fn class_has(c: C, name: &str) -> bool {
    ATTRIBUTES
        .binary_search(&name)
        .is_ok_and(|i| CLASS_ATTRIBUTES[c as usize][i / 64] >> (i % 64) & 1 == 1)
}

/// Whether the class of `e` has the attribute `name`.
pub(crate) fn class_has_attribute(e: &Expr, name: &str) -> bool {
    class_has(e.cls(), name)
}

/// `cls.is_Transpose` and the like: what is True or False for a whole class.
pub(crate) fn class_flag(c: C, name: &str) -> Option<bool> {
    let i = FLAGS.binary_search(&name).ok()?;
    let (there, yes) = CLASS_FLAGS[c as usize];
    (there >> i & 1 == 1).then_some(yes >> i & 1 == 1)
}

/// The `AttributeError` of `e.name` for a class without that attribute.
pub(crate) fn check_attribute(e: &Expr, name: &str) {
    let has = class_has(e.cls(), name);
    // (a WildFunction sets some of its attributes itself)
    let path = e.info().path;
    let slots_only = path.starts_with("sympy.physics.control.") && name != "is_StateSpace_object"
        || path.starts_with("sympy.physics.biomechanics.curve.")
        || path.starts_with("sympy.physics.optics.medium.")
        || path.starts_with("sympy.physics.quantum.")
            && !matches!(name, "hilbert_space" | "function");
    // (no class of sympy.stats sets attributes in an __init__)
    let known = (e.is_a(Tag::GeometryEntity) || slots_only) && !name.starts_with('_')
        || path.starts_with("sympy.stats.");
    if !has && e.info().area && !known {
        // (what its __init__ sets is not in the table)
        not_ported(format!("the attribute {name} of a {}", e.class_name()));
    }
    if !has && !e.is_cls(C::WildFunction) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        );
    }
}

/// `getattr(e, name)` for a SymPy object.
pub(crate) fn expr_attribute(e: &Expr, name: &str) -> Obj {
    if name == "name" && e.is_a(Tag::AppliedUndef) {
        return Obj::str(e.class_name()); // set on each undefined function
    }
    if name == "nargs"
        && let Some(v) = routes_hooks::attribute(e, name)
    {
        return v; // (Application.__new__ sets it)
    }
    if e.is_a(Tag::AppliedUndef)
        && let Some(u) = e.undef_data()
        && let Some((_, v)) = u.attributes.iter().find(|(k, _)| **k == *name)
    {
        return Obj::Bool(*v);
    }
    // (`obj._name = obj.name = system._name + ...`)
    if name == "name" && e.class_name() == "BaseScalar" {
        return Obj::str(&e.to_string());
    }
    if name == "_imp_"
        && let Some(i) = e.undef_data().and_then(|u| u.imp)
    {
        return i.get();
    }
    if name == "_argset" && matches!(e.cls(), C::Union | C::Intersection) {
        // set by their constructors, not in the class
        return Obj::frozenset(e.args().iter().cloned().map(Obj::Expr).collect());
    }
    if let Some(v) = super::routes_matrices::attribute(e, name) {
        return v;
    }
    if name == "degree" && e.is_cls(C::RecursiveSeq) {
        // (set by its __new__)
        return Obj::Expr(Expr::integer(e.arg(3).args().len() as i64));
    }
    check_attribute(e, name);
    if e.is_cls(C::Interval) {
        // (the args are start, end, left_open, right_open)
        let names = ["start", "end", "left_open", "right_open"];
        if let Some(i) = names.iter().position(|n| *n == name) {
            return Obj::Expr(e.arg(i).clone());
        }
    }
    if e.info().area && matches!(name, "subs" | "doit" | "rewrite" | "xreplace") {
        return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
    }
    if let Some(o) = super::routes_sequences::own_attribute(e, name) {
        return o;
    }
    if e.is_a(Tag::Set)
        && let Some(o) = super::routes_sets::attribute(e, name)
    {
        return o;
    }
    if routes_gaps::has_method(e, name) {
        return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
    }
    if let Some(v) = routes_gaps::attribute(e, name) {
        return v;
    }
    // (what an array has of its own was asked for before)
    let known = is_plain(e)
        || e.is_a(Tag::SeqBase)
        || e.is_a(Tag::Set)
        || e.is_cls(C::Tuple)
        || crate::tensor::is_array(e)
        || matches!(e.cls(), C::ArrayComprehension | C::ArrayComprehensionMap);
    if !known && let Some(v) = class_flag(e.cls(), name) {
        return Obj::Bool(v);
    }
    if !known && !e.is_a(Tag::GeometryEntity) && !(e.is_cls(C::Indexed) && name == "subs") {
        // What Basic gives the classes of an area that have none of their own
        // (areas::attribute has looked).
        if e.info().area {
            match name {
                "args" => return Obj::tuple(e.args().iter().cloned().map(Obj::Expr).collect()),
                "subs" | "has" | "xreplace" | "atoms" => {
                    return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
                }
                _ => {}
            }
        }
        not_ported(format!("the attribute {name} of a {}", e.class_name()));
    }
    if let Some(fact) = name.strip_prefix("is_").and_then(Fact::from_name) {
        return match e.is(fact) {
            Some(b) => Obj::Bool(b),
            None => Obj::None,
        };
    }
    match name {
        "args" => return Obj::tuple(e.args().iter().cloned().map(Obj::Expr).collect()),
        "free_symbols" => {
            return Obj::set(e.free_symbols().into_iter().map(Obj::Expr).collect());
        }
        "kind" => return crate::kind::kind(e).to_obj(),
        "is_symbol" => return Obj::Bool(e.info().is_symbol),
        "is_number" => return Obj::Bool(e.is_a(Tag::Expr) && e.is_number()),
        "has" | "n" | "evalf" | "doit" | "expand" | "subs" => {
            return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
        }
        _ => {}
    }
    if e.is_a(Tag::Expr) {
        if METHODS.contains(&name) {
            return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
        }
        match name {
            "p" if e.is_Rational() => return Obj::Int(e.p()),
            "q" if e.is_Rational() => return Obj::Int(e.q()),
            "name" if e.symbol_data().is_some() => {
                return Obj::str(e.name().expect("a Symbol"));
            }
            "assumptions0" if let Some(d) = e.symbol_data() => {
                let item = |(k, v)| (Obj::str(k), Obj::Bool(v));
                return Obj::dict(d.assumptions0_items().into_iter().map(item).collect());
            }
            _ => {}
        }
    }
    if e.is_a(Tag::Relational) {
        match name {
            "lhs" => return Obj::Expr(e.arg(0).clone()),
            "rhs" => return Obj::Expr(e.arg(1).clone()),
            _ => {}
        }
    }
    if routes::is_method_of(e, name) {
        return Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())));
    }
    routes::attribute(e, name)
        .or_else(|| class_flag(e.cls(), name).map(Obj::Bool))
        .unwrap_or_else(|| not_ported(format!("the attribute {name} of a {}", e.class_name())))
}

/// `getattr(o, name)` for a Python number.
pub(crate) fn number_attribute(o: &Obj, name: &str) -> Obj {
    let int = |i: &Int| match name {
        "real" | "numerator" => Some(Obj::Int(i.clone())),
        "imag" => Some(Obj::Int(Int::from(0))),
        "denominator" => Some(Obj::Int(Int::from(1))),
        _ => None,
    };
    let v = match (o, name) {
        (Obj::Int(i), _) => int(i),
        (Obj::Bool(b), _) => int(&Int::from(i64::from(*b))),
        (Obj::Float(x), "real") | (Obj::Complex(x, _), "real") => Some(Obj::Float(*x)),
        (Obj::Float(_), "imag") => Some(Obj::Float(0.0)),
        (Obj::Complex(_, y), "imag") => Some(Obj::Float(*y)),
        _ => None,
    };
    // (Every other public attribute of int, float and complex.)
    const UNPORTED: [&str; 9] = [
        "as_integer_ratio",
        "bit_count",
        "bit_length",
        "conjugate",
        "from_bytes",
        "fromhex",
        "hex",
        "is_integer",
        "to_bytes",
    ];
    v.unwrap_or_else(|| {
        if super::pyrun::has_number_method(o, name) {
            return Obj::Method(Rc::new((o.clone(), name.to_string())));
        }
        let what = format!("the attribute {name} of a {}", type_name(o));
        if name.starts_with('_') || UNPORTED.contains(&name) {
            not_ported(what);
        }
        raise(ErrorKind::AttributeError, what)
    })
}

/// `S.<name>` for a name the evaluator does not know.
pub(crate) fn missing_singleton(name: &str) -> ! {
    if SINGLETON_ATTRIBUTES.binary_search(&name).is_err() {
        raise(
            ErrorKind::AttributeError,
            format!("Attribute '{name}' was not installed on SymPy registry S"),
        );
    }
    not_ported(format!("S.{name}"))
}

/// The options of `diff`, taken from the keywords.
pub(super) fn derivative_options(args: &mut Args) -> crate::derivative::Options {
    let mut flag = |k: &str| args.take(k).is_none_or(|v| v.truthy());
    let options = crate::derivative::Options {
        evaluate: flag("evaluate"),
        simplify: flag("simplify"),
    };
    if !args.kw.is_empty() {
        not_ported("diff with these options");
    }
    options
}

/// The pair `(old, new)` of `subs`, if one of them is a function class and
/// the other a function class or a SymPy object.
fn class_pair(old: &Obj, new: &Obj) -> Option<(SubsItem, SubsItem)> {
    let class = |o: &Obj| match o {
        Obj::UndefFunction(f) => Some(FunctionClass::Undefined(f.clone())),
        o => super::eval::application_class(o).map(FunctionClass::Defined),
    };
    if class(old).is_none() && class(new).is_none() {
        return None;
    }
    let item = |o: &Obj| match class(o) {
        Some(c) => Some(SubsItem::Class(c)),
        None if matches!(o, Obj::Str(_)) => None,
        None => convert(o).map(SubsItem::Expr),
    };
    Some((item(old)?, item(new)?))
}

/// `obj.name(*args, **kwargs)`.
pub(crate) fn call_method(obj: &Obj, name: &str, mut args: Args) -> Obj {
    args.name = name.to_string();
    match super::areas::method(obj, name, args) {
        Ok(v) => v,
        Err(args) => core_method(obj, name, args),
    }
}

/// `obj.name(*args)` for a method that no area has.
pub(super) fn core_method(obj: &Obj, name: &str, mut args: Args) -> Obj {
    args.name = name.to_string();
    let Some(e) = obj.as_expr() else {
        not_ported(format!("the method {name} of a {}", type_name(obj)));
    };
    if super::routes_sequences::has_own_method(e, name) {
        return super::routes_sequences::call_method(e, name, args);
    }
    args = match super::routes_matrices::method(e, name, args) {
        Ok(v) => return v,
        Err(args) => args,
    };
    if name != "has" && !(name == "subs" && args.kw.is_empty()) && !matches!(name, "evalf" | "n") {
        args = match routes_gaps::method(e, name, args) {
            Ok(v) => return v,
            Err(args) => args,
        };
    }
    let no_arguments = |mut args: Args| {
        args.bind::<0>([], 0);
    };
    let pair = |(a, b): (Expr, Expr)| Obj::tuple(vec![Obj::Expr(a), Obj::Expr(b)]);
    match name {
        "is_polynomial" => {
            args.no_more_keywords();
            match e.is_polynomial(&args.sympify()) {
                Some(b) => Obj::Bool(b),
                None => Obj::None,
            }
        }
        "subs" => {
            // (an OrderedDict, ChainMap, ...: any Mapping is a dict here)
            if let [Obj::Inst(_)] = args.pos.as_slice() {
                if let Some(pairs) = super::objects::facts::pairs_of(&args.pos[0]) {
                    args.pos[0] = Obj::dict(pairs);
                } else if let Some(d @ Obj::Dict(_)) = super::pyrun::python_value(&args.pos[0]) {
                    args.pos[0] = d;
                }
            }
            let simultaneous = args.take("simultaneous").is_some_and(|v| v.truthy());
            if !args.kw.is_empty() || !(1..=2).contains(&args.pos.len()) {
                if args.kw.is_empty() {
                    type_error("Basic.subs() takes from 2 to 3 positional arguments");
                }
                not_ported("subs with a keyword other than simultaneous");
            }
            if let [o, n] = args.pos.as_slice()
                && let Some(pair) = class_pair(o, n)
            {
                return match crate::subs_class::subs(e, vec![pair], false, simultaneous) {
                    SubsItem::Expr(e) => Obj::Expr(e),
                    // the class took the place of the whole expression
                    SubsItem::Class(_) => n.clone(),
                };
            }
            if let Some(v) = super::routes_core::subs_with_class(e, &args.pos, simultaneous) {
                return v;
            }
            let strict = |o: &Obj| {
                if matches!(o, Obj::List(_)) {
                    raise(ErrorKind::SympifyError, "a list");
                }
                if matches!(o, Obj::Inst(i) if i.path() == "sympy.physics.vector.vector.Vector") {
                    raise(ErrorKind::SympifyError, "a Vector");
                }
                convert(o)
                    .or_else(|| super::pyrun::nodes::node(o))
                    .unwrap_or_else(|| not_ported(format!("subs with a {}", type_name(o))))
            };
            let old = |o: &Obj| match o {
                Obj::Str(s) => crate::basic::sympify_old_str(s),
                o => strict(o),
            };
            let new = |o: &Obj| match o {
                Obj::Str(s) => crate::basic::sympify_new_str(s),
                o => strict(o),
            };
            let items = |o: &Obj| match o {
                Obj::Tuple(v) => v.to_vec(),
                Obj::List(v) => v.borrow().clone(),
                o => super::dispatch::iterate(o),
            };
            let pair = |o: &Obj| match items(o).as_slice() {
                [o, n] => (old(o), new(n)),
                _ => raise(ErrorKind::ValueError, "not two values to unpack"),
            };
            let pairs = match args.pos.as_slice() {
                [o, n] => SubsArgs::Pair(old(o), new(n)),
                [Obj::Set(v)] => SubsArgs::Unordered(v.iter().map(pair).collect()),
                [Obj::Dict(d)] => {
                    let pairs = d.borrow();
                    SubsArgs::Unordered(pairs.iter().map(|(o, n)| (old(o), new(n))).collect())
                }
                [Obj::Expr(d)] if d.is_cls(C::Dict) => SubsArgs::Unordered(
                    d.args()
                        .iter()
                        .map(|p| (p.arg(0).clone(), p.arg(1).clone()))
                        .collect(),
                ),
                [Obj::Expr(o)] => {
                    return Obj::Expr(crate::basic::subs_single(e, o, simultaneous));
                }
                [
                    Obj::None
                    | Obj::Str(_)
                    | Obj::Int(_)
                    | Obj::Bool(_)
                    | Obj::Float(_)
                    | Obj::Complex(..),
                ] => raise(
                    ErrorKind::ValueError,
                    "a single argument that is no iterable",
                ),
                [o] => SubsArgs::Sequence(items(o).iter().map(pair).collect()),
                _ => unreachable!("checked above"),
            };
            Obj::Expr(crate::basic::subs(e, pairs, simultaneous))
        }
        "n" | "evalf" => {
            let [n, subs, maxn, chop, strict, quad, _verbose] = args.bind(
                ["n", "subs", "maxn", "chop", "strict", "quad", "verbose"],
                0,
            );
            // (`quad` is for evalf_table[Integral])
            let quadosc = matches!(&quad, Some(Obj::Str(q)) if &**q == "osc");
            let mut text_subs = Vec::new();
            let subs = match subs {
                None | Some(Obj::None) => None,
                Some(Obj::Dict(d)) => Some(
                    d.borrow()
                        .iter()
                        .map(|(k, v)| match k {
                            Obj::Expr(k) => (k.clone(), super::eval::sympify_expr(v)),
                            Obj::Str(_) => {
                                let k = super::eval::sympify_expr(k);
                                text_subs.push(k.clone());
                                (k, super::eval::sympify_expr(v))
                            }
                            _ => not_ported("evalf with this key in subs"),
                        })
                        .collect(),
                ),
                Some(Obj::Expr(e)) if e.is_cls(C::Dict) => not_ported("evalf with subs a Dict"),
                // (nobody looks at it)
                Some(o)
                    if !matches!(o, Obj::List(_) | Obj::Tuple(_))
                        && e.free_symbols().is_empty() =>
                {
                    None
                }
                Some(o) if matches!(o, Obj::List(_) | Obj::Tuple(_)) && o.truthy() => {
                    type_error("subs must be given as a dictionary")
                }
                Some(o) if o.truthy() => not_looked_up(e, &o),
                Some(_) => not_ported("evalf with this subs"),
            };
            let small = |o: Option<Obj>, default: i64| match o {
                None | Some(Obj::None) => default,
                Some(o) => match index(&o).and_then(|i| i.as_i64()) {
                    // (0 and negative numbers stand for a bit or three)
                    Some(v) if v.abs() <= 1 << 20 => v,
                    _ => not_ported("evalf with this many digits"),
                },
            };
            let options = EvalfOptions {
                subs,
                text_subs,
                maxn: small(maxn, 100),
                chop: chop_option(chop),
                quadosc,
                strict: strict.is_some_and(|v| v.truthy()),
            };
            // (dps_to_prec knows no less than one bit, which -1 digits have)
            let n = match n.as_ref().and_then(index) {
                Some(v) if !v.is_positive() => v.as_i64().map_or(-1, |v| v.max(-1)),
                _ => small(n, 15),
            };
            Obj::Expr(if name == "n" {
                n_with(e, n, &options)
            } else {
                evalf_with(e, n, &options)
            })
        }
        "expand" => {
            if !args.pos.is_empty() {
                not_ported("expand with positional arguments");
            }
            let mut deep = true;
            let mut modulus = None;
            let mut hints = Hints::default();
            for (k, v) in &args.kw {
                match (k.as_str(), v) {
                    ("deep", v) => deep = v.truthy(),
                    ("modulus", Obj::None) => {}
                    ("modulus", v) => modulus = Some(super::eval::sympify_expr(v)),
                    (_, Obj::Bool(b)) => hints.set(k, HintValue::Bool(*b)),
                    (_, Obj::Expr(e)) => hints.set(k, HintValue::Expr(e.clone())),
                    _ => not_ported("expand with this hint"),
                }
            }
            Obj::Expr(match modulus {
                None => e.expand(deep, &hints),
                Some(m) => crate::expand::expand_modulus(e, deep, &hints, &m),
            })
        }
        "conjugate" => {
            no_arguments(args);
            Obj::Expr(e.conjugate())
        }
        "as_numer_denom" => {
            no_arguments(args);
            pair(e.as_numer_denom())
        }
        "as_real_imag" => {
            let deep = args.take("deep").is_none_or(|v| v.truthy());
            let hints = routes_gaps::hints(std::mem::take(&mut args.kw), name);
            if !args.pos.is_empty() {
                not_ported("as_real_imag with positional arguments");
            }
            if hints.0.is_empty() {
                pair(e.as_real_imag_deep(deep))
            } else {
                match e.as_real_imag_with(deep, &hints) {
                    Some(p) => pair(p),
                    None => Obj::None,
                }
            }
        }
        "has" => {
            args.no_more_keywords();
            let patterns: Vec<crate::basic::Pattern> = args
                .pos
                .iter()
                // _sympify refuses a string: Basic won't have this in it
                .filter(|o| !matches!(o, Obj::Str(_)) && !routes::is_function_object(o))
                .map(|o| match o {
                    Obj::Expr(p) => crate::basic::Pattern::Expr(p.clone()),
                    o => routes::pattern(o),
                })
                .collect();
            Obj::Bool(crate::basic::has(e, &patterns))
        }
        _ => routes::call_method(e, name, args),
    }
}

/// `sympify(a, locals, convert_xor, strict, rational, evaluate)`.
pub(crate) fn call_sympify(mut args: Args) -> Obj {
    let names = [
        "a",
        "locals",
        "convert_xor",
        "strict",
        "rational",
        "evaluate",
    ];
    let [a, locals, convert_xor, strict, rational, evaluate] = args.bind(names, 1);
    let a = a.expect("required");
    // (what `_sympy_` returns is the answer, as a matrix that can change)
    if let Obj::Inst(_) = &a
        && let Some(v @ Obj::Matrix(_)) = super::pyrun::classes::converted(&a)
    {
        return v;
    }
    let strict = strict.is_some_and(|v| v.truthy());
    if let Some(e) = convert(&a) {
        return if strict { Obj::Expr(e) } else { sympify(&a) };
    }
    if strict {
        sympify_error(&a);
    }
    let a = match &a {
        Obj::Inst(i) if matches!(i.base(), Obj::Str(_)) => i.base(),
        _ => a,
    };
    if !matches!(a, Obj::Str(_) | Obj::List(_)) {
        return sympify(&a);
    }
    let mut bad_locals = false;
    let locals = match locals {
        None | Some(Obj::None) => None,
        Some(Obj::Dict(d)) => {
            let mut names = PyDict::new();
            for (k, v) in d.borrow().iter() {
                let Obj::Str(k) = k else {
                    not_ported("sympify with locals not named by strings");
                };
                names.insert(k.to_string(), v.clone());
            }
            Some(names)
        }
        Some(_) => {
            bad_locals = true;
            None
        }
    };
    let options = SympifyOptions {
        locals,
        convert_xor: convert_xor.is_none_or(|v| v.truthy()),
        rational: rational.is_some_and(|v| v.truthy()),
        evaluate: match evaluate {
            None | Some(Obj::None) => None,
            Some(v) => Some(v.truthy()),
        },
    };
    sympify_with(&a, &options, bad_locals)
}

/// `type(a)([sympify(x) for x in a])` in `sympify`: a `TypeError` in there
/// means that `a` cannot be sympified.
pub(crate) fn sympify_items(a: &Obj, items: &[Obj], sympify: &dyn Fn(&Obj) -> Obj) -> Obj {
    let ticking = items.iter().inspect(|_| rsympy_num::limit::tick());
    let all = || Obj::list(ticking.clone().map(sympify).collect());
    crate::error::catch_kind(ErrorKind::TypeError, all).unwrap_or_else(|| sympify_error(a))
}

/// `sympify(a, **options)` without `strict`. `bad_locals`: they are not a
/// dict, which `parse_expr` rejects.
fn sympify_with(a: &Obj, options: &SympifyOptions, bad_locals: bool) -> Obj {
    match a {
        Obj::Str(_) if bad_locals => type_error("expecting local_dict to be a dict"),
        Obj::Str(text) => sympify_str_with(text, options.clone()),
        Obj::List(l) => sympify_items(a, &l.borrow(), &|x| sympify_with(x, options, bad_locals)),
        a => sympify(a),
    }
}

/// `Float(num, dps=None, precision=None)`.
pub(crate) fn new_float(n: &Obj, dps: Option<Obj>, precision: Option<Obj>) -> Expr {
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let (dps, precision) = (given(dps), given(precision));
    if let Some(StandardNumber::Decimal(_, text)) = standard_number(n) {
        match text.as_str() {
            "Infinity" => return crate::numbers::s::infinity(),
            "-Infinity" => return crate::numbers::s::negative_infinity(),
            _ => {}
        }
        // (only a string's digits are counted)
        let dps = match (dps, &precision) {
            (None, None) => Some(Obj::Int(15.into())),
            (dps, _) => dps,
        };
        return new_float(&Obj::str(&text), dps, precision);
    }
    if super::core::mpnum::is_ours(n) || matches!(n, Obj::Elem(_)) {
        return super::core::mpnum::new_float(n, dps, precision);
    }
    if dps.is_some() && precision.is_some() {
        raise(
            ErrorKind::ValueError,
            "Both decimal and binary precision supplied. Supply only one. ",
        );
    }
    let default = dps.is_none() && precision.is_none();
    // `''`: as many digits as the string has
    let counted = [&dps, &precision]
        .iter()
        .any(|o| o.as_ref().is_some_and(Obj::is_null));

    // The first pass: what is infinite, and what is read from a string.
    let text = match n {
        Obj::Str(t) => {
            let t = super::pyrepr::strip(t);
            // (a string that is no number, or an infinite one, before the
            // precision is looked at)
            // (the empty string passes that test, and fails when it is read)
            if !t.is_empty() {
                let v = numbers::float_from_str(t, None, None);
                if !v.is_Float() {
                    return v;
                }
            }
            Some(t.to_string())
        }
        Obj::Int(i) => Some(i.to_string()),
        Obj::Float(x) if !x.is_finite() => return numbers::float_from_f64(*x),
        Obj::Float(x) if *x == 0.0 => Some("0".to_string()),
        Obj::Expr(e) => match e.as_int() {
            Some(i) => Some(i.to_string()),
            None if matches!(e.cls(), C::Infinity | C::NegativeInfinity | C::NaN) => {
                return e.clone();
            }
            None if e.is_Float() && default => return e.clone(),
            None => None,
        },
        _ => None,
    };
    if counted {
        return match text {
            Some(t) if t.is_empty() => raise(
                ErrorKind::ValueError,
                "string-float not recognized by Decimal: ",
            ),
            Some(t) => numbers::float_from_str_counted(&t),
            None => raise(
                ErrorKind::ValueError,
                "The null string can only be used when the number to Float is passed as a \
                 string or an integer.",
            ),
        };
    }

    // `int(dps)` and `int(precision)`
    let int = |o: &Obj| match (o, index(o)) {
        (_, Some(i)) => i,
        (Obj::Str(t), _) => int_of_str(super::pyrepr::strip(t)),
        _ => new_integer(o).as_int().expect("an Integer").clone(),
    };
    let small = |i: Int| match i.as_i64() {
        Some(v) if v <= 1 << 20 => v,
        _ => not_ported("Float with a very large precision"),
    };
    let precision = match (dps, precision) {
        (None, Some(p)) => {
            let p = small(int(&p));
            if p < 1 {
                // (mpmath does not terminate for some of these)
                not_ported("Float with a precision below 1");
            }
            p
        }
        (Some(d), _) => rsympy_mpf::dps_to_prec(small(int(&d))),
        (None, None) => rsympy_mpf::dps_to_prec(15),
    };
    let invalid = |what: String| -> ! { type_error(format!("cannot create mpf from {what}")) };
    match (n, text) {
        (_, Some(t)) if default => numbers::float_from_str(&t, None, None),
        (_, Some(t)) => numbers::float_from_str(&t, None, Some(precision)),
        (Obj::Float(x), _) => numbers::float_from_f64_prec(*x, precision),
        (Obj::Expr(e), _) if e.is_Number() || e.is_NumberSymbol() => {
            numbers::float_new(numbers::as_mpf_val(e, precision), precision, false)
        }
        (Obj::Expr(e), _) if is_plain(e) => invalid(format!("a {}", e.class_name())),
        (Obj::Bool(_), _) => raise(
            ErrorKind::ValueError,
            "could not convert string to float: 'true'",
        ),
        // (its test asks for `type(i) in (int, int)`)
        (Obj::Tuple(t), _)
            if t.len() == 3 && !t.iter().all(|i| matches!(i, Obj::Int(_) | Obj::Str(_))) =>
        {
            raise(ErrorKind::ValueError, "malformed mpf")
        }
        // mpf((man, exp))
        (Obj::Tuple(t), _) if matches!(t.len(), 3 | 4) => float_of_mpf(t, precision),
        (Obj::Tuple(t), _) if t.len() < 2 => {
            raise(ErrorKind::ValueError, "unexpected tuple for an mpf")
        }
        (Obj::Tuple(t), _) if t.len() == 2 => match (&t[0], &t[1]) {
            (Obj::Int(man), Obj::Int(exp)) if exp.as_i64().is_some_and(|e| e.abs() < 1 << 20) => {
                let exp = exp.as_i64().expect("small");
                let m = rsympy_mpf::from_man_exp(man, exp, precision, rsympy_mpf::Rnd::Nearest);
                numbers::float_new(m, precision, false)
            }
            _ => not_ported("Float of a tuple"),
        },
        (
            Obj::None
            | Obj::Complex(..)
            | Obj::List(_)
            | Obj::Dict(_)
            | Obj::Ellipsis
            | Obj::UndefFunction(_),
            _,
        ) => invalid(type_name(n)),
        (Obj::Entry(e), _) if super::eval::is_opaque(e) => invalid(type_name(n)),
        _ => match super::numpy::converted(n) {
            // (what `complex` gives is no Float)
            Some(e) if e.is_Number() => {
                let precision = if default {
                    e.as_float().map_or(precision, |(_, p)| p)
                } else {
                    precision
                };
                numbers::float_new(numbers::as_mpf_val(&e, precision), precision, false)
            }
            Some(e) => invalid(format!("a {}", e.class_name())),
            None if matches!(standard_number(n), Some(StandardNumber::Fraction(_))) => {
                type_error(format!("cannot create mpf from {n:?}"))
            }
            None => not_ported(format!("Float of a {}", type_name(n))),
        },
    }
}

/// `Float((sign, man, exp, bc))`: `man` may be a hexadecimal `str`.
fn float_of_mpf(t: &[Obj], precision: i64) -> Expr {
    let small = |o: Option<&Obj>| match o {
        Some(o) => super::eval::index(o).and_then(|i| i.as_i64()),
        None => Some(0),
    };
    let exp = t.get(2).map_or(Some(Int::ZERO), super::eval::index);
    let (Obj::Int(sign), Some(exp), Some(bc)) = (&t[0], exp, small(t.get(3))) else {
        not_ported("Float of a tuple");
    };
    // (`Float._new` makes the zero S.Zero, but not of a pickled object)
    let ints = matches!(t[1], Obj::Int(_));
    let man = match &t[1] {
        Obj::Str(m) => {
            // the pickled form: strip a leading 0x and a trailing L
            let m = m.strip_prefix("0x").unwrap_or(m);
            let m = m.strip_suffix('L').unwrap_or(m);
            let sixteen = Int::from(16);
            m.chars().fold(Int::ZERO, |n, c| {
                let Some(digit) = c.to_digit(16) else {
                    raise(
                        ErrorKind::ValueError,
                        "invalid literal for int() with base 16",
                    )
                };
                &(&n * &sixteen) + &Int::from(i64::from(digit))
            })
        }
        Obj::Int(m) => m.clone(),
        _ => not_ported("Float of a tuple"),
    };
    let normal = matches!(sign.as_i64(), Some(0 | 1)) && !man.is_negative();
    if t.len() == 3 && ints && !normal {
        raise(ErrorKind::ValueError, "malformed mpf");
    }
    if !normal {
        not_ported("Float of a tuple");
    }
    if man.is_zero() || ints {
        // Float._new of the tuple as it is
        let m = rsympy_mpf::Mpf {
            sign: u8::from(!sign.is_zero()),
            exp,
            bc: if t.len() == 3 {
                man.bit_length() as i64
            } else {
                bc
            },
            man,
        };
        return numbers::float_new(m, precision, ints);
    }
    let man = if sign.is_zero() { man } else { -&man };
    let m = rsympy_mpf::from_man_exp(&man, exp, precision, rsympy_mpf::Rnd::Nearest);
    numbers::float_new(m, precision, false)
}

/// `factorint(n, limit, use_trial, use_rho, use_pm1, use_ecm, verbose,
/// visual, multiple)`.
pub(crate) fn call_factorint(mut args: Args) -> Obj {
    let names = [
        "n",
        "limit",
        "use_trial",
        "use_rho",
        "use_pm1",
        "use_ecm",
        "verbose",
        "visual",
        "multiple",
    ];
    let [n, limit, trial, rho, pm1, ecm, verbose, visual, multiple] = args.bind(names, 1);
    let flag = |o: Option<Obj>| o.is_none_or(|v| v.truthy());
    let opts = FactorOpts {
        limit: match limit {
            None | Some(Obj::None) => None,
            Some(o) => Some(index(&o).unwrap_or_else(|| not_ported("factorint with this limit"))),
        },
        use_trial: flag(trial),
        use_rho: flag(rho),
        use_pm1: flag(pm1),
        use_ecm: flag(ecm),
        verbose: verbose.is_some_and(|v| v.truthy()),
    };
    let multiple = multiple.is_some_and(|v| v.truthy());
    let n = n.expect("required");
    let n = match n.clone() {
        // (these print what they do with each part)
        Obj::Dict(_) | Obj::Expr(_)
            if opts.verbose && !matches!(&n, Obj::Expr(e) if is_plain(e)) =>
        {
            not_ported("factorint(verbose=True) of what is no integer");
        }
        o if matches!(&o, Obj::Dict(_)) || matches!(&o, Obj::Expr(e) if e.is_Mul()) => {
            return super::objects::factor_product(&o, &opts, visual.as_ref(), multiple);
        }
        Obj::Expr(e) if e.is_cls(C::Dict) => {
            let pairs = (e.args().iter())
                .map(|t| (Obj::Expr(t.arg(0).clone()), Obj::Expr(t.arg(1).clone())))
                .collect();
            let d = Obj::Dict(Rc::new(std::cell::RefCell::new(pairs)));
            return super::objects::factor_product(&d, &opts, visual.as_ref(), multiple);
        }
        Obj::Expr(e) if e.is_cls(C::Factorial) => {
            let Some(x) = e.arg(0).as_int() else {
                raise(ErrorKind::ValueError, format!("{e} is not an integer"));
            };
            // (its factors in the order of the primes)
            let f = ctx::with_nt(|nt| {
                rsympy_ntheory::primerange(&Int::from(2), &(x + 1))
                    .into_iter()
                    .map(|p| {
                        let e = rsympy_ntheory::multiplicity_in_factorial(nt, &p, x);
                        (Obj::Int(p), Obj::Int(e.expect("a prime")))
                    })
                    .collect()
            });
            let visual = Some(Obj::Bool(visual.is_some_and(|v| v.truthy())));
            let f = Obj::Dict(Rc::new(std::cell::RefCell::new(f)));
            return super::objects::factor_product(&f, &opts, visual.as_ref(), multiple);
        }
        // n = as_int(n)
        Obj::Bool(_) => raise(ErrorKind::ValueError, "True is not an integer"),
        Obj::Expr(e) if !is_plain(&e) => not_ported(format!("factorint of a {}", e.class_name())),
        o => index(&o).unwrap_or_else(|| super::routes::not_an_integer(&o)),
    };
    let (factors, printed) = ctx::with_nt(|nt| {
        let factors = factorint(nt, &n, &opts);
        (factors, std::mem::take(&mut nt.printed))
    });
    if !printed.is_empty() {
        super::pyrun::print(&printed);
    }
    if multiple {
        let mut out = Vec::new();
        for (p, e) in factors.sorted() {
            out.extend(rsympy_num::limit::repeated(Obj::Int(p), e as usize));
        }
        return Obj::list(out);
    }
    if visual.is_some_and(|v| v.truthy()) {
        let factors = factors.iter().map(|(p, e)| (p.clone(), e as i64));
        return Obj::Expr(super::objects::visual_factors(factors.collect()));
    }
    Obj::Dict(Rc::new(std::cell::RefCell::new(
        factors
            .iter()
            .map(|(p, e)| (Obj::Int(p.clone()), Obj::Int(Int::from(e as i64))))
            .collect(),
    )))
}

/// `int(s)` for a stripped string.
pub(crate) fn int_of_str(s: &str) -> Int {
    if !s.is_ascii() || s.len() > 4300 {
        not_ported("int() of this string");
    }
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    // digits, with single underscores between them
    if unsigned
        .split('_')
        .any(|g| g.is_empty() || !g.bytes().all(|b| b.is_ascii_digit()))
    {
        raise(ErrorKind::ValueError, "invalid literal for int()");
    }
    let v: Int = unsigned.replace('_', "").parse().expect("digits");
    if s.starts_with('-') { -v } else { v }
}

/// `UndefinedFunction(name, bases, __dict__)` with a sound `name`.
pub(crate) fn function_with_bases(bases: &Obj, dict: Option<&Obj>) -> ! {
    match dict {
        None => {}
        Some(d) if !d.truthy() => {}
        Some(Obj::Dict(_)) => not_ported("Function with a __dict__"),
        Some(d) => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'update'", type_name(d)),
        ),
    }
    match bases {
        Obj::Tuple(_) => not_ported("Function with bases"),
        b => type_error(format!(
            "type.__new__() argument 2 must be tuple, not {}",
            type_name(b)
        )),
    }
}

/// `text % value`. Every value must be used, unless it is a mapping.
pub(crate) fn format_str(text: &str, value: &Obj) -> Obj {
    let mut values = match value {
        Obj::Tuple(t) => t.to_vec(),
        v => vec![v.clone()],
    }
    .into_iter();
    let mut used = 0;
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        let mut conversion = chars.next();
        let mut named = None;
        if conversion == Some('(') {
            // %(key)s
            let mut key = String::new();
            loop {
                match chars.next() {
                    Some(')') => break,
                    Some('(') => not_ported("Python string formatting"),
                    Some(c) => key.push(c),
                    None => raise(ErrorKind::ValueError, "incomplete format key"),
                }
            }
            let Obj::Dict(d) = value else {
                type_error("format requires a mapping")
            };
            let item = d
                .borrow()
                .iter()
                .find(|(k, _)| matches!(k, Obj::Str(k) if **k == *key))
                .map(|(_, v)| v.clone());
            named = match item {
                None => raise(ErrorKind::KeyError, key),
                item => item,
            };
            conversion = chars.next();
        }
        if conversion == Some('%') {
            out.push('%');
            continue;
        }
        if conversion.is_none() {
            raise(ErrorKind::ValueError, "incomplete format");
        }
        // the flags, the width and the precision
        let mut next_number =
            |chars: &mut std::str::Chars, conversion: &mut Option<char>, what| -> Option<usize> {
                if *conversion == Some('*') {
                    *conversion = chars.next();
                    return match values.next() {
                        Some(Obj::Int(i)) => {
                            used += 1;
                            let n = i.as_i64().and_then(|i| usize::try_from(i).ok());
                            Some(n.unwrap_or_else(|| not_ported("Python string formatting")))
                        }
                        Some(_) => type_error("* wants int"),
                        None => type_error("not enough arguments for format string"),
                    };
                }
                let mut n = None;
                while let Some(d) = conversion.and_then(|c| c.to_digit(10)) {
                    let more = |n: usize| n.checked_mul(10)?.checked_add(d as usize);
                    let more = more(n.unwrap_or(0)).filter(|n| i64::try_from(*n).is_ok());
                    n = Some(more.unwrap_or_else(|| {
                        raise(ErrorKind::ValueError, format!("{what} too big"))
                    }));
                    *conversion = chars.next();
                }
                n
            };
        let mut flags = String::new();
        while let Some(c @ ('-' | '+' | ' ' | '#' | '0')) = conversion {
            flags.push(c);
            conversion = chars.next();
        }
        let width = next_number(&mut chars, &mut conversion, "width");
        let mut precision = None;
        if conversion == Some('.') {
            conversion = chars.next();
            precision = Some(next_number(&mut chars, &mut conversion, "precision").unwrap_or(0));
        }
        while let Some('l' | 'h' | 'L') = conversion {
            conversion = chars.next();
        }
        if conversion.is_none() {
            raise(ErrorKind::ValueError, "incomplete format");
        }
        let is_named = named.is_some();
        let Some(v) = named.or_else(|| values.next()) else {
            type_error("not enough arguments for format string")
        };
        used += usize::from(!is_named);
        // (`float()` and `int()` of numpy's numbers)
        let v = match conversion {
            Some('s' | 'r' | 'a') => v,
            _ if super::numpy::as_python(&v).is_none() && super::numpy::is_array(&v) => {
                type_error("only 0-dimensional arrays can be converted to Python scalars")
            }
            _ => super::numpy::as_python(&v).unwrap_or(v),
        };
        if let Some(c) = conversion.filter(|c| !"sradiuxXoeEfFgGc".contains(*c)) {
            raise(
                ErrorKind::ValueError,
                format!("unsupported format character '{c}' (0x{:x})", c as u32),
            );
        }
        // (`format` has the same types, but writes the flags in its own way)
        let spec = |kind: &str| -> String {
            let number = !matches!(kind, "" | "c");
            let has = |c: char| flags.contains(c);
            let mut spec = match has('-') {
                true => "<",
                false => ">",
            }
            .to_string();
            if number && has('+') {
                spec.push('+');
            } else if number && has(' ') {
                spec.push(' ');
            }
            if number && has('#') {
                spec.push('#');
            }
            if number && has('0') && !has('-') {
                // (without an alignment, zeros go behind the sign)
                spec.remove(0);
                spec.push('0');
            }
            if let Some(n) = width.filter(|n| *n > 0) {
                spec += &n.to_string();
            }
            if let Some(n) = precision.filter(|_| kind != "c") {
                spec += &format!(".{n}");
            }
            spec + kind.trim_end_matches('c')
        };
        let kind = conversion.expect("checked above");
        if let 'e' | 'E' | 'f' | 'F' | 'g' | 'G' = kind {
            let x = match &v {
                Obj::Float(x) => *x,
                Obj::Bool(b) => f64::from(u8::from(*b)),
                Obj::Int(i) => i.to_f64().filter(|x| x.is_finite()).unwrap_or_else(|| {
                    raise(
                        ErrorKind::OverflowError,
                        "int too large to convert to float",
                    )
                }),
                Obj::Expr(e) if e.is_a(Tag::Expr) => crate::rounding::py_float(e),
                Obj::Inst(_) if standard_number(&v).is_some() => {
                    match super::dispatch::method(&v, "__float__", vec![], vec![]) {
                        Obj::Float(x) => x,
                        _ => unreachable!("a float"),
                    }
                }
                Obj::Str(_)
                | Obj::None
                | Obj::List(_)
                | Obj::Tuple(_)
                | Obj::Dict(_)
                | Obj::Set(_)
                | Obj::FrozenSet(_) => {
                    type_error(format!("must be real number, not {}", type_name(&v)))
                }
                _ => not_ported("Python string formatting"),
            };
            let code = spec(&kind.to_string());
            out += &super::pyrun::format::format(&Obj::Float(x), &code);
            continue;
        }
        if let 'd' | 'i' | 'u' | 'x' | 'X' | 'o' = kind {
            let decimal = matches!(kind, 'd' | 'i' | 'u');
            let i = match &v {
                Obj::Int(i) => i.clone(),
                Obj::Bool(b) => Int::from(i64::from(*b)),
                // int(x), exactly; -0.5 is 0
                Obj::Float(x) if decimal => match Int::from_f64_trunc(*x) {
                    Some(i) => i,
                    None if x.is_nan() => {
                        raise(ErrorKind::ValueError, "cannot convert float NaN to integer")
                    }
                    None => raise(
                        ErrorKind::OverflowError,
                        "cannot convert float infinity to integer",
                    ),
                },
                // Integer.__index__
                Obj::Expr(e) if !decimal && e.is_Integer() => e.p(),
                Obj::Expr(e) if !decimal && e.is_a(Tag::Expr) => type_error(format!(
                    "%{kind} format: an integer is required, not {}",
                    type_name(&v)
                )),
                Obj::Inst(_) if standard_number(&v).is_some() => {
                    if !decimal {
                        type_error(format!(
                            "%{kind} format: an integer is required, not {}",
                            type_name(&v)
                        ));
                    }
                    match super::dispatch::method(&v, "__int__", vec![], vec![]) {
                        Obj::Int(i) => i,
                        _ => unreachable!("an int"),
                    }
                }
                Obj::Expr(e) if decimal => {
                    let i = e
                        .is_a(Tag::Expr)
                        .then(|| crate::functions::core_mod::py_int(e));
                    match i.flatten() {
                        Some(i) => i,
                        None => type_error("%d format: a real number is required"),
                    }
                }
                Obj::Float(_)
                | Obj::Str(_)
                | Obj::None
                | Obj::Tuple(_)
                | Obj::List(_)
                | Obj::Dict(_)
                | Obj::Set(_) => type_error(format!(
                    "%{kind} format: an integer is required, not {}",
                    type_name(&v)
                )),
                _ => not_ported("Python string formatting"),
            };
            out += &super::pyrun::format::percent_int(
                &i,
                kind,
                &flags,
                width.unwrap_or(0),
                precision.unwrap_or(0),
            );
            continue;
        }
        let plain = match (conversion, &v) {
            (Some('c'), Obj::Str(s)) if s.chars().count() == 1 => s.to_string(),
            (Some('c'), Obj::Int(i)) => match i.as_i64().and_then(|i| u32::try_from(i).ok()) {
                Some(i) if i < 0x11_0000 => char::from_u32(i)
                    .unwrap_or_else(|| not_ported("Python string formatting"))
                    .to_string(),
                _ => raise(ErrorKind::OverflowError, "%c arg not in range(0x110000)"),
            },
            (Some('c'), Obj::Bool(b)) => char::from(u8::from(*b)).to_string(),
            (
                Some('c'),
                Obj::Str(_)
                | Obj::Float(_)
                | Obj::None
                | Obj::List(_)
                | Obj::Tuple(_)
                | Obj::Dict(_)
                | Obj::Set(_),
            ) => type_error("%c requires int or char"),
            (Some('s'), Obj::Str(s)) => s.to_string(),
            (Some('r'), Obj::Str(_)) => format!("{v:?}"),
            (Some('a'), v) => super::pyrun::text(v, "ascii"),
            (Some(c @ ('s' | 'r')), v @ Obj::Inst(_)) => {
                super::pyrun::text(v, if c == 's' { "str" } else { "repr" })
            }
            (Some('s' | 'r'), v) => crate::printing::obj_from_py(v).to_string(),
            _ => not_ported("Python string formatting"),
        };
        if width.is_none() && precision.is_none() && flags.is_empty() {
            out += &plain;
        } else {
            let text = match kind {
                'c' => "c",
                _ => "",
            };
            out += &super::pyrun::format::format(&Obj::str(&plain), &spec(text));
        }
    }
    if values.next().is_none()
        || used == 0 && matches!(value, Obj::List(_) | Obj::Dict(_) | Obj::Bytes(_))
    {
        return Obj::str(&out);
    }
    match value {
        // (which has a __getitem__, like a mapping)
        Obj::Expr(e) if e.is_cls(C::IndexedBase) && used == 0 => Obj::str(&out),
        Obj::Expr(e) if !is_plain(e) => not_ported("Python string formatting"),
        Obj::Entry(e) if !super::eval::is_opaque(e) => not_ported("Python string formatting"),
        _ => type_error("not all arguments converted during string formatting"),
    }
}

/// `text % value` for a text whose conversions are all `%s`.
fn format_items(text: &str, value: &Obj) -> Obj {
    let values = match value {
        Obj::Tuple(t) => t.to_vec(),
        Obj::Dict(_) => not_ported("Python string formatting"),
        v => vec![v.clone()],
    };
    let mut values = values.into_iter();
    let mut parts = text.split('%');
    let mut out = parts.next().unwrap_or_default().to_string();
    while let Some(part) = parts.next() {
        if let Some(rest) = part.strip_prefix('s') {
            let Some(v) = values.next() else {
                type_error("not enough arguments for format string")
            };
            let v = match &v {
                Obj::Str(_) => v,
                _ => super::eval::call(
                    &super::dispatch::object("builtins.str", true),
                    vec![v],
                    vec![],
                ),
            };
            let Obj::Str(v) = v else {
                unreachable!("str() gives a str")
            };
            out.push_str(&v);
            out.push_str(rest);
        } else if part.is_empty() && parts.clone().next().is_some() {
            // "%%"
            out.push('%');
            out.push_str(parts.next().expect("checked"));
        } else {
            not_ported("Python string formatting");
        }
    }
    if values.next().is_some() {
        type_error("not all arguments converted during string formatting");
    }
    Obj::str(&out)
}

/// `(a + b*j)/(c + d*j)`, CPython's `_Py_c_quot`.
pub(crate) fn complex_div((ar, ai): (f64, f64), (br, bi): (f64, f64)) -> Obj {
    let (abs_re, abs_im) = (br.abs(), bi.abs());
    if abs_re >= abs_im {
        if abs_re == 0.0 {
            raise(ErrorKind::ZeroDivisionError, "division by zero");
        }
        let ratio = bi / br;
        let denom = br + bi * ratio;
        Obj::Complex((ar + ai * ratio) / denom, (ai - ar * ratio) / denom)
    } else if abs_im >= abs_re {
        let ratio = br / bi;
        let denom = br * ratio + bi;
        Obj::Complex((ar * ratio + ai) / denom, (ai * ratio - ar) / denom)
    } else {
        // At least one of br or bi is a NaN
        Obj::Complex(f64::NAN, f64::NAN)
    }
}

/// `Interval.open`, `Interval.Lopen` and `Interval.Ropen`: which ends are
/// open.
pub(crate) fn interval_method(name: &str) -> Option<(bool, bool)> {
    match name {
        "open" => Some((true, true)),
        "Lopen" => Some((true, false)),
        "Ropen" => Some((false, true)),
        _ => None,
    }
}

/// The option `chop=` of `evalf`.
pub fn chop_option(o: Option<Obj>) -> Chop {
    match o {
        None | Some(Obj::Bool(false)) => Chop::No,
        Some(Obj::Bool(true)) => Chop::Yes,
        Some(Obj::Float(x)) if x != 0.0 => Chop::Tol(x),
        Some(Obj::Int(i)) if !i.is_zero() && !i.is_negative() => Chop::Tol(
            i.to_f64()
                .unwrap_or_else(|| not_ported("evalf with this chop")),
        ),
        Some(Obj::Expr(e)) if e.is_Float() && e.is_zero() == Some(false) => {
            Chop::Tol(rsympy_mpf::pynum::to_f64(&numbers::as_mpf_val(&e, 53)))
        }
        _ => not_ported("evalf with this chop in evaluated code"),
    }
}

/// The error of `e.evalf(subs=o)` for an `o` that is no dictionary: that of
/// the first part of `e` that is a symbol or has no entry in `evalf_table`.
fn not_looked_up(e: &Expr, o: &Obj) -> ! {
    fn error(e: &Expr, o: &Obj) {
        if e.is_Symbol() {
            type_error(match o {
                Obj::Str(_) => format!("string indices must be integers, not '{}'", e.class_name()),
                o => format!("'{}' object is not subscriptable", type_name(o)),
            });
        }
        // (it asks `subs`)
        if e.is_cls(C::Sum) || e.is_cls(C::Product) {
            super::dispatch::method(&Obj::Expr(e.clone()), "subs", vec![o.clone()], vec![]);
        }
        let table = e.is_Number()
            || e.is_NumberSymbol()
            || matches!(
                e.cls(),
                C::ImaginaryUnit
                    | C::ComplexInfinity
                    | C::Exp
                    | C::Cos
                    | C::Sin
                    | C::Tan
                    | C::Add
                    | C::Mul
                    | C::Pow
                    | C::Log
                    | C::Atan
                    | C::Abs
                    | C::Max
                    | C::Min
                    | C::Re
                    | C::Im
                    | C::Floor
                    | C::Ceiling
                    | C::Integral
                    | C::Piecewise
                    | C::AlgebraicNumber
            );
        if !table {
            super::objects::attribute_error(o, "items");
        }
        e.args().iter().for_each(|a| error(a, o));
    }
    error(e, o);
    not_ported("evalf with this subs")
}
