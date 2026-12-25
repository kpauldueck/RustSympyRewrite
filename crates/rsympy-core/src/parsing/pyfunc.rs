//! `sympy_parser`'s functions, with token transformations that are any Python
//! function ([`super::pyrun`]) or what `split_symbols_custom` returned.

use crate::error::{ErrorKind, not_ported, raise};
use crate::py::PyDict;

use super::eval::{self, Args, type_error, type_name};
use super::instance::int;
use super::namespace::{Globals, Namespace};
use super::pyobj::Obj;
use super::pyrun::{Native, PyObj};
use super::tokenize::Token;
use super::transform;
use super::{Transformation, dispatch};

const PARSER: &str = "sympy.parsing.sympy_parser.";

/// Stands for the default `global_dict` as an argument.
const DEFAULT_GLOBALS: &str = "sympy.parsing.sympy_parser.<global_dict>";

/// The `(type, string)` tuples of tokens.
fn token_objs(tokens: &[Token]) -> Obj {
    let pair = |(n, s): &Token| Obj::tuple(vec![int(i64::from(*n)), Obj::str(s)]);
    Obj::list(tokens.iter().map(pair).collect())
}

fn tokens_from(o: &Obj) -> Vec<Token> {
    let token = |t: &Obj| match t {
        Obj::Tuple(t) => match &t[..] {
            [Obj::Int(n), Obj::Str(s)] => Some((i32::try_from(n.as_i64()?).ok()?, s.to_string())),
            _ => None,
        },
        _ => None,
    };
    let tokens: Option<Vec<Token>> = match o {
        Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(o).iter().map(token).collect(),
        _ => None,
    };
    tokens.unwrap_or_else(|| not_ported("a transformation that returns no list of tokens"))
}

fn dict_obj(d: &PyDict<String, Obj>) -> Obj {
    Obj::dict(d.iter().map(|(k, v)| (Obj::str(k), v.clone())).collect())
}

/// `transform(tokens, local_dict, global_dict)` for any object among the
/// transformations.
fn transformed(f: &Obj, tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    if let Obj::Entry(e) = f
        && let Some(name) = e.target.strip_prefix(PARSER)
        && let Some(t) = super::transformation(name)
    {
        return transform::apply(t, tokens, ns);
    }
    if let Obj::Run(p) = f
        && let PyObj::Native(n) = &**p
        && let (Native::SPLIT, [predicate]) = (n.target, &n.captured[..])
    {
        let predicate = |name: &str| eval::call(predicate, vec![Obj::str(name)], vec![]).truthy();
        return transform::split_symbols_custom(&predicate, tokens, ns);
    }
    let global = match &ns.global {
        Globals::Default(_) => dispatch::object(DEFAULT_GLOBALS, false),
        Globals::Custom(d) => dict_obj(d),
    };
    let args = vec![token_objs(&tokens), dict_obj(&ns.local), global];
    match f {
        Obj::Lambda(l) if matches!(ns.global, Globals::Default(_)) && l.reads(2) => {
            not_ported("a transformation that looks into the default global_dict")
        }
        Obj::Lambda(_) => tokens_from(&eval::call(f, args, vec![])),
        f if f.callable() => not_ported(format!("{f:?} as a transformation")),
        f => type_error(format!("'{}' object is not callable", type_name(f))),
    }
}

/// `stringify_expr(s, local_dict, global_dict, transformations)`.
fn stringify_expr(s: &Obj, ns: &mut Namespace, transformations: &Obj) -> String {
    let Obj::Str(s) = s else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'strip'", type_name(s)),
        )
    };
    let mut tokens = transform::tokens_of(s);
    let steps = match transformations {
        Obj::Lambda(_) | Obj::Entry(_) => type_error("'function' object is not iterable"),
        t => dispatch::iterate(t),
    };
    for f in &steps {
        tokens = transformed(f, tokens, ns);
    }
    super::tokenize::untokenize(&tokens)
}

/// A dict with only the names in it: no code has another key.
fn names_of(o: &Obj, what: &str) -> PyDict<String, Obj> {
    let Obj::Dict(d) = o else {
        type_error(format!("expecting {what} to be a dict"))
    };
    let mut out = PyDict::new();
    for (k, v) in d.borrow().iter() {
        if let Obj::Str(k) = k {
            out.insert(k.to_string(), v.clone());
        }
    }
    out
}

fn namespace(local: Option<Obj>, global: Option<Obj>) -> Namespace {
    let mut ns = Namespace::new();
    if let Some(local) = local.filter(|o| !matches!(o, Obj::None)) {
        ns.local = names_of(&local, "local_dict");
        if ns.local_contains("") {
            raise(ErrorKind::ValueError, "cannot use \"\" in local_dict");
        }
    }
    if let Some(global) = global.filter(|o| !matches!(o, Obj::None)) {
        ns.global = Globals::Custom(names_of(&global, "global_dict"));
    }
    ns
}

/// The functions of a tuple of transformations.
pub(super) fn named(transformations: &[Transformation]) -> Obj {
    let entry = |t: &Transformation| {
        let name = super::TRANSFORMATION_NAMES
            .iter()
            .find(|(_, x)| x == t)
            .expect("a name")
            .0;
        dispatch::object(&format!("{PARSER}{name}"), false)
    };
    Obj::tuple(transformations.iter().map(entry).collect())
}

/// `parse_expr(s, local_dict, transformations, global_dict, evaluate)`.
pub(super) fn parse_expr(args: &mut Args) -> Obj {
    let names = [
        "s",
        "local_dict",
        "transformations",
        "global_dict",
        "evaluate",
    ];
    let [s, local, transformations, global, evaluate] = args.bind(names, 1);
    let mut ns = namespace(local, global);
    if let (Some(Obj::Str(s)), None) = (&s, &transformations)
        && evaluate.as_ref().is_none_or(Obj::truthy)
        && let Some(v) = super::direct::evaluate(s, &mut ns, &super::STANDARD_TRANSFORMATIONS)
    {
        return v;
    }
    let transformations = match transformations {
        None => named(&super::STANDARD_TRANSFORMATIONS),
        Some(t) if !t.truthy() => Obj::tuple(vec![]),
        Some(Obj::Str(t)) => named(super::transformation_group(&t)),
        Some(t) => t,
    };
    let code = stringify_expr(&s.expect("required"), &mut ns, &transformations);
    super::evaluate_code(&code, &mut ns, evaluate.is_none_or(|e| e.truthy()))
}

/// `transform(tokens, local_dict, global_dict)` for a transformation of
/// SymPy's that is called by its name.
fn call_transformation(name: &str, t: Transformation, args: &mut Args) -> Obj {
    let names = ["tokens", "local_dict", "global_dict"];
    let [tokens, local, global] = args.bind(names, 3).map(|o| o.expect("required"));
    // (a ParenthesisGroup is a list)
    let tokens = super::pyrun::python_value(&tokens).unwrap_or(tokens);
    // (without tokens nothing looks into the dicts)
    if let Obj::List(l) = &tokens
        && l.borrow().is_empty()
        && matches!(
            name,
            "auto_symbol"
                | "convert_xor"
                | "auto_number"
                | "factorial_notation"
                | "repeated_decimals"
                | "rationalize"
        )
    {
        if t == Transformation::AutoSymbol {
            let end = Obj::tuple(vec![int(-1), Obj::str("")]);
            l.borrow_mut().push(end);
        }
        return Obj::list(vec![]);
    }
    if let Obj::Str(s) = &tokens
        && !s.is_empty()
        && matches!(
            name,
            "convert_xor"
                | "auto_number"
                | "factorial_notation"
                | "repeated_decimals"
                | "rationalize"
        )
    {
        // for toknum, tokval in tokens
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 1)",
        );
    }
    // One character has no second item that anything would ask for, and is
    // not a name, a number or an operator: it comes back as it is.
    if let Obj::Str(s) = &tokens
        && s.chars().count() == 1
        && matches!(
            name,
            "implicit_multiplication"
                | "implicit_application"
                | "implicit_multiplication_application"
                | "function_exponentiation"
                | "convert_equals_signs"
        )
    {
        return Obj::list(vec![tokens.clone()]);
    }
    let mut ns = namespace(Some(local.clone()), Some(global));
    let result = transform::apply(t, tokens_from(&tokens), &mut ns);
    if let (Transformation::AutoSymbol, Obj::List(l)) = (t, &tokens) {
        let end = Obj::tuple(vec![int(-1), Obj::str("")]);
        l.borrow_mut().push(end);
    }
    if let Obj::Dict(d) = &local {
        for (k, v) in ns.local.iter() {
            super::protocol::dict_set(d, &Obj::str(k), v.clone());
        }
    }
    token_objs(&result)
}

/// The other functions of `sympy_parser` that a caller may use.
pub(super) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(PARSER)? {
        "parse_expr" => parse_expr(args),
        "split_symbols_custom" => {
            let [predicate] = args.bind(["predicate"], 1);
            Native::returned(Native::SPLIT, vec![predicate.expect("required")])
        }
        "_token_splittable" => {
            let [name] = args.bind(["token_name"], 1);
            match name {
                Some(Obj::Str(s)) => Obj::Bool(transform::token_splittable(&s)),
                _ => type_error("argument is not iterable"),
            }
        }
        "eval_expr" => {
            let [code, local, global] = args.bind(["code", "local_dict", "global_dict"], 3);
            let mut ns = namespace(local, global);
            match code {
                Some(Obj::Str(code)) => super::evaluate_code(&code, &mut ns, true),
                _ => return None,
            }
        }
        "stringify_expr" => {
            let [s, local, global, t] = args
                .bind(["s", "local_dict", "global_dict", "transformations"], 4)
                .map(|o| o.expect("required"));
            let mut ns = namespace(Some(local), Some(global));
            Obj::str(&stringify_expr(&s, &mut ns, &t))
        }
        name => call_transformation(name, super::transformation(name)?, args),
    })
}

/// `T[index]`
pub(super) fn pick(index: &Obj) -> Obj {
    let all = &super::TRANSFORMATIONS;
    let places = Obj::tuple((0..all.len() as i64).map(int).collect());
    let index = match index {
        Obj::Tuple(t) => t.to_vec(),
        i => vec![i.clone()],
    };
    let mut out: Vec<Obj> = Vec::new();
    for i in &index {
        match i {
            Obj::Int(_) => out.push(eval::subscript(&places, i)),
            Obj::Slice(_) => out.extend(dispatch::iterate(&eval::subscript(&places, i))),
            _ => type_error("unexpected slice arg"),
        }
    }
    let picked: Vec<Transformation> = out
        .iter()
        .map(|i| match i {
            Obj::Int(i) => all[i.as_i64().expect("small") as usize],
            _ => unreachable!("places are ints"),
        })
        .collect();
    named(&picked)
}
