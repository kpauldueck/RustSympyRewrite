//! Python functions as values: those of SymPy's test files, by their source
//! (`PyFunction_` in `oracle/suite/codec.py`), and the ones that a function
//! of SymPy returned (`Closure_`). And `sympy_parser`'s token
//! transformations, which can be such functions.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::py::PyDict;

use super::ast::{Kind, N, V, kind, node};
use super::eval::{self, Args, type_error, type_name};
use super::instance::int;
use super::namespace::{Globals, Namespace};
use super::parser::parse_module;
use super::pyobj::Obj;
use super::pyrepr::str_repr;
use super::tokenize::Token;
use super::transform;
use super::{Transformation, dispatch, instance};

const PARSER: &str = "sympy.parsing.sympy_parser.";

/// A Python function that is no part of SymPy.
pub enum PyLambda {
    /// `lambda x: x + 2` or `def f(x): ...`, and the values of the names it
    /// takes from outside.
    Source {
        source: String,
        names: Vec<(String, Obj)>,
    },
    /// What the function of this dotted name returned for these arguments.
    Closure { make: String, args: Vec<Obj> },
    /// One that SymPy's own code compiled (`Lambda_`).
    Code(eval::PyCode),
}

impl PyLambda {
    pub(super) fn code(&self) -> Option<&eval::PyCode> {
        match self {
            PyLambda::Code(code) => Some(code),
            _ => None,
        }
    }

    /// The recorder's text.
    pub(super) fn text(&self) -> String {
        match self {
            PyLambda::Source { source, names } => {
                let names: Vec<String> = names
                    .iter()
                    .map(|(k, v)| format!("{}: {}", str_repr(k), instance::encode(v)))
                    .collect();
                format!(
                    "PyFunction_({}, {{{}}})",
                    str_repr(source),
                    names.join(", ")
                )
            }
            PyLambda::Closure { make, args } => {
                let args: String = args
                    .iter()
                    .map(|a| format!("{}, ", instance::encode(a)))
                    .collect();
                format!("Closure_({}, ({args}))", str_repr(make))
            }
            PyLambda::Code(_) => not_ported("writing down a lambda made while another ran"),
        }
    }

    /// `f(*args)`
    pub(super) fn call(&self, args: Args) -> Obj {
        match self {
            PyLambda::Source { source, names } => run(source, names, args),
            PyLambda::Closure { .. } => not_ported("calling a token transformation"),
            PyLambda::Code(code) => code.call(args.pos, args.kw),
        }
    }
}

/// The names a function's code reads.
fn reads(n: &N, id: &str) -> bool {
    let b = n.borrow();
    b.kind == Kind::Name && b.get("id").str() == Some(id)
        || b.fields.iter().any(|f| match f {
            V::Node(c) => reads(c, id),
            V::List(v) => v.iter().filter_map(V::node).any(|c| reads(c, id)),
            _ => false,
        })
}

fn run(source: &str, names: &[(String, Obj)], mut args: Args) -> Obj {
    let module = parse_module(source);
    let statement = module.borrow().children("body").remove(0);
    let function = match kind(&statement) {
        Kind::ExprStmt => statement.borrow().child("value"),
        _ => statement,
    };
    let function = function.borrow();
    let arguments = function.child("args");
    let arguments = arguments.borrow();
    let params: Vec<String> = arguments
        .children("args")
        .iter()
        .map(|a| a.borrow().get("arg").str().expect("arg.arg").to_string())
        .collect();
    // (the recorder writes no function with other parameters)
    let mut values: Vec<Obj> = std::mem::take(&mut args.pos);
    for p in params.iter().skip(values.len()) {
        values.push(args.take(p).unwrap_or_else(|| {
            type_error(format!("missing a required positional argument: '{p}'"))
        }));
    }
    args.no_more_keywords();
    if values.len() > params.len() {
        type_error(format!(
            "the function takes {} positional arguments but {} were given",
            params.len(),
            values.len()
        ));
    }
    let mut ns = Namespace::new();
    let mut globals = PyDict::new();
    for (k, v) in names {
        globals.insert(k.clone(), v.clone());
    }
    ns.global = Globals::Custom(globals);
    for (p, v) in params.iter().zip(values) {
        if matches!(&v, Obj::Entry(e) if e.target == DEFAULT_GLOBALS)
            && reads_in(&function.fields, p)
        {
            not_ported("a transformation that looks into the default global_dict");
        }
        ns.local_set(p, v);
    }
    if function.kind == Kind::Lambda {
        return evaluate(&function.child("body"), &mut ns);
    }
    body(&function.children("body"), &mut ns).unwrap_or(Obj::None)
}

fn reads_in(fields: &[V], id: &str) -> bool {
    fields.iter().any(|f| match f {
        V::Node(c) => reads(c, id),
        V::List(v) => v.iter().filter_map(V::node).any(|c| reads(c, id)),
        _ => false,
    })
}

fn evaluate(e: &N, ns: &mut Namespace) -> Obj {
    let code = node(Kind::Expression, vec![V::Node(Rc::clone(e))]);
    eval::eval_expr(&eval::compile_expression(code), ns)
}

/// Runs statements; what `return` gives, if one is reached.
fn body(statements: &[N], ns: &mut Namespace) -> Option<Obj> {
    for s in statements {
        let s = s.borrow();
        match s.kind {
            Kind::Return => {
                return Some(match s.get("value").node() {
                    Some(v) => evaluate(v, ns),
                    None => Obj::None,
                });
            }
            Kind::If => {
                let branch = if evaluate(&s.child("test"), ns).truthy() {
                    "body"
                } else {
                    "orelse"
                };
                let out = body(&s.children(branch), ns);
                if out.is_some() {
                    return out;
                }
            }
            Kind::ExprStmt => {
                evaluate(&s.child("value"), ns);
            }
            Kind::Pass => {}
            k => not_ported(format!("a Python function with {} statements", k.name())),
        }
    }
    None
}

// ---------------------------------------------------------------------------
// sympy_parser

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
    if let Obj::Lambda(l) = f
        && let PyLambda::Closure { make, args } = &**l
        && make.strip_prefix(PARSER) == Some("split_symbols_custom")
    {
        let predicate = |name: &str| eval::call(&args[0], vec![Obj::str(name)], vec![]).truthy();
        return transform::split_symbols_custom(&predicate, tokens, ns);
    }
    let global = match &ns.global {
        Globals::Default(_) => dispatch::object(DEFAULT_GLOBALS, false),
        Globals::Custom(d) => dict_obj(d),
    };
    let args = vec![token_objs(&tokens), dict_obj(&ns.local), global];
    match f {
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
fn named(transformations: &[Transformation]) -> Obj {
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
    let transformations = match transformations {
        None => named(&super::STANDARD_TRANSFORMATIONS),
        Some(t) if !t.truthy() => Obj::tuple(vec![]),
        Some(Obj::Str(t)) => named(super::transformation_group(&t)),
        Some(t) => t,
    };
    let code = stringify_expr(&s.expect("required"), &mut ns, &transformations);
    super::evaluate_code(&code, &mut ns, evaluate.is_none_or(|e| e.truthy()))
}

/// The other functions of `sympy_parser` that a caller may use.
pub(super) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(PARSER)? {
        "parse_expr" => parse_expr(args),
        "split_symbols_custom" => {
            let args = args.bind(["predicate"], 1).map(|o| o.expect("required"));
            Obj::Lambda(Rc::new(PyLambda::Closure {
                make: path.to_string(),
                args: args.to_vec(),
            }))
        }
        "_token_splittable" => {
            let [name] = args.bind(["token_name"], 1);
            match name {
                Some(Obj::Str(s)) => Obj::Bool(transform::token_splittable(&s)),
                _ => type_error("argument is not iterable"),
            }
        }
        "stringify_expr" => {
            let [s, local, global, t] = args
                .bind(["s", "local_dict", "global_dict", "transformations"], 4)
                .map(|o| o.expect("required"));
            let mut ns = namespace(Some(local), Some(global));
            Obj::str(&stringify_expr(&s, &mut ns, &t))
        }
        _ => return None,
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
