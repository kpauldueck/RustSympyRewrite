//! Python's own functions (`map`, `any`, `sorted`, ...) and the methods of
//! `str`, `list`, `dict`, `tuple` and `set`, for the code that
//! [`super`] runs.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::compare;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq, type_error, type_name};
use crate::parsing::pyobj::{Obj, PyIter};
use crate::parsing::routes_sets;
use crate::relational::CmpOp;

use super::{PyObj, classes, derived, items, multidispatch};

fn iterator(it: impl Iterator<Item = Obj> + 'static) -> Obj {
    Obj::Iter(Rc::new(PyIter::new(it)))
}

fn int(n: usize) -> Obj {
    Obj::Int(Int::from(n as i64))
}

/// `a < b` as a sort asks.
fn less(a: &Obj, b: &Obj) -> bool {
    eval::order(CmpOp::Lt, a, b).truthy()
}

/// `str(o)` and `repr(o)`.
pub(super) fn text(o: &Obj, name: &str) -> String {
    if let (Obj::Str(s), "str") = (o, name) {
        return s.to_string();
    }
    let f = dispatch::object(&format!("builtins.{name}"), true);
    match eval::call(&f, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("{name}() that gives a {}", type_name(&o))),
    }
}

/// `format(o, spec)` after `!s` or `!r`.
pub(super) fn format_value(o: &Obj, conversion: Option<char>, spec: &str) -> String {
    let t = match conversion {
        None => match o {
            // (their __format__ is that of object: str())
            Obj::Str(_) | Obj::Int(_) | Obj::Float(_) | Obj::Expr(_) | Obj::None => text(o, "str"),
            Obj::Tuple(_) | Obj::List(_) | Obj::Bool(_) => text(o, "str"),
            Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_) => text(o, "str"),
            o if classes::plain_format(o) => text(o, "str"),
            o => not_ported(format!("format() of a {}", type_name(o))),
        },
        Some('s') => text(o, "str"),
        Some('r') => text(o, "repr"),
        Some(_) => not_ported("this conversion in a format string"),
    };
    if !spec.is_empty() {
        not_ported("a format specification");
    }
    t
}

/// `sorted(items, key=key, reverse=reverse)`.
fn sorted(items: Vec<Obj>, key: Option<Obj>, reverse: bool) -> Vec<Obj> {
    let mut v: Vec<(Obj, Obj)> = items
        .into_iter()
        .map(|o| match &key {
            Some(k) => (eval::call(k, vec![o.clone()], vec![]), o),
            None => (o.clone(), o),
        })
        .collect();
    let lt = |a: &(Obj, Obj), b: &(Obj, Obj)| less(&a.0, &b.0);
    if reverse {
        compare::py_sort_by_reverse(&mut v, lt);
    } else {
        compare::py_sort_by(&mut v, lt);
    }
    v.into_iter().map(|p| p.1).collect()
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// The functions of `builtins` that the evaluator does not have, or has for
/// SymPy's objects only.
pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("builtins.") else {
        if let Some((module, f)) = target.rsplit_once('.')
            && let Some(Obj::Run(p)) = super::Native::named(module, f)
            && let PyObj::Native(n) = &*p
        {
            return Ok(derived::call_native(n, args));
        }
        // (SymPy asks a Basic for its methods where the port looks at the
        // class of an expression)
        if let Some(v) = derived::call(target, &args).or_else(|| multidispatch::call(target, &args))
        {
            return Ok(v);
        }
        // (the printers ask the object themselves)
        const PRINTERS: &[&str] = &[
            "sympy.sstr",
            "sympy.printing.str.sstr",
            "sympy.sstrrepr",
            "sympy.printing.str.sstrrepr",
            "sympy.srepr",
            "sympy.printing.repr.srepr",
            "sympy.printing.smtlib.smtlib_code",
            "sympy.smtlib_code",
            "sympy.pretty",
            "sympy.printing.pretty.pretty.pretty",
        ];
        if PRINTERS.contains(&target) {
            return Err(args);
        }
        // (is_sympy: the object itself)
        if matches!(target, "sympy.sympify" | "sympy.core.sympify.sympify")
            && let [o, ..] = &*args.pos
            && classes::is_basic_object(o)
        {
            return Ok(o.clone());
        }
        let mut given = args.pos.iter().chain(args.kw.iter().map(|(_, v)| v));
        if let Some(o) = given.find(|o| classes::is_basic_object(o)) {
            not_ported(format!(
                "{target} of a {}, whose class is Python code's",
                type_name(o)
            ));
        }
        return Err(args);
    };
    let plain = args.kw.is_empty();
    Ok(match (name, args.pos.as_slice()) {
        ("divmod", [a, b]) if plain => match classes::divmod(a, b) {
            Some(v) => v,
            None => return Err(args),
        },
        ("staticmethod", [f]) if plain => Obj::Run(Rc::new(PyObj::Static(f.clone()))),
        ("classmethod", [f]) if plain => Obj::Run(Rc::new(PyObj::ClassMethod(f.clone()))),
        ("property", [f]) if plain => Obj::Run(Rc::new(PyObj::Property(f.clone()))),
        ("str" | "repr" | "len" | "int" | "float" | "abs" | "hash", [o]) if plain => {
            match classes::builtin(name, o) {
                Some(v) => v,
                None => return number(name, args),
            }
        }
        ("int" | "float", []) if plain => match name {
            "int" => int(0),
            _ => Obj::Float(0.0),
        },
        ("callable", [o]) if plain && !matches!(o, Obj::Inst(_)) => Obj::Bool(o.callable()),
        ("getattr", [o, Obj::Str(n)]) if plain => crate::parsing::members::read(o, n),
        ("getattr", [o, Obj::Str(n), default]) if plain => {
            match catch(|| crate::parsing::members::read(o, n)) {
                Ok(v) => v,
                Err(e) if e.kind == ErrorKind::AttributeError => default.clone(),
                Err(e) => reraise(e),
            }
        }
        ("setattr", [o, Obj::Str(n), v]) if plain => {
            classes::set_attribute(o, n, v.clone());
            Obj::None
        }
        (
            "hasattr",
            [
                o @ (Obj::Inst(_) | Obj::Run(_) | Obj::Lambda(_)),
                Obj::Str(n),
            ],
        ) if plain => match catch(|| classes::attribute(o, n)) {
            Ok(Some(_)) => Obj::Bool(true),
            Ok(None) => return Err(args),
            Err(e) if e.kind == ErrorKind::AttributeError => Obj::Bool(false),
            Err(e) => reraise(e),
        },
        ("map", [f, rest @ ..]) if plain && !rest.is_empty() => {
            let f = f.clone();
            let mut rest: Vec<_> = rest.iter().map(items).collect();
            iterator(std::iter::from_fn(move || {
                let v: Option<Vec<Obj>> = rest.iter_mut().map(Iterator::next).collect();
                Some(eval::call(&f, v?, vec![]))
            }))
        }
        ("filter", [f, o]) if plain => {
            let f = f.clone();
            iterator(items(o).filter(move |x| match &f {
                Obj::None => x.truthy(),
                f => eval::call(f, vec![x.clone()], vec![]).truthy(),
            }))
        }
        ("zip", rest) if plain => {
            let mut rest: Vec<_> = rest.iter().map(items).collect();
            iterator(std::iter::from_fn(move || {
                if rest.is_empty() {
                    return None;
                }
                let v: Option<Vec<Obj>> = rest.iter_mut().map(Iterator::next).collect();
                v.map(Obj::tuple)
            }))
        }
        ("enumerate", _) => {
            let [o, start] = args.bind(["iterable", "start"], 1);
            let mut n = start.map_or(Int::from(0), |s| {
                eval::index(&s).unwrap_or_else(|| type_error("start must be an integer"))
            });
            iterator(items(&o.expect("required")).map(move |x| {
                let i = n.clone();
                n = &n + &Int::from(1);
                Obj::tuple(vec![Obj::Int(i), x])
            }))
        }
        ("any", [o]) if plain => Obj::Bool(items(o).any(|x| x.truthy())),
        ("all", [o]) if plain => Obj::Bool(items(o).all(|x| x.truthy())),
        ("iter", [Obj::Iter(_)]) if plain => args.pos.remove(0),
        ("iter", [o @ (Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..))]) if plain => {
            iterator(items(o))
        }
        ("iter", [Obj::Expr(e)]) if plain && routes_sets::gives_items(e) => {
            iterator(routes_sets::iterate(e))
        }
        ("next", [Obj::Iter(it)]) if plain => match it.next() {
            Some(v) => v,
            None => raise(ErrorKind::StopIteration, ""),
        },
        ("next", [Obj::Iter(it), default]) if plain => it.next().unwrap_or(default.clone()),
        ("reversed", [o @ (Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..))]) if plain => {
            iterator(items(o).collect::<Vec<_>>().into_iter().rev())
        }
        ("range", [_] | [_, _] | [_, _, _]) if plain => {
            let ends: Vec<i64> = args
                .pos
                .iter()
                .map(|o| match eval::index(o).map(|i| i.as_i64()) {
                    Some(Some(i)) => i,
                    Some(None) => not_ported("range() of large numbers"),
                    None => type_error(format!(
                        "'{}' object cannot be interpreted as an integer",
                        type_name(o)
                    )),
                })
                .collect();
            match ends[..] {
                [stop] => Obj::PyRange(0, stop, 1),
                [start, stop] => Obj::PyRange(start, stop, 1),
                [_, _, 0] => raise(ErrorKind::ValueError, "range() arg 3 must not be zero"),
                _ => Obj::PyRange(ends[0], ends[1], ends[2]),
            }
        }
        ("sum", [Obj::Iter(_), ..]) => {
            // (the sum runs along with a generator)
            let [o, start] = args.bind(["iterable", "start"], 1);
            let start = start.unwrap_or_else(|| int(0));
            items(&o.expect("required")).fold(start, |a, b| dispatch::binary("+", &a, &b))
        }
        ("sorted", [_]) if args.kw.iter().any(|(k, v)| k == "key" && plain_function(v)) => {
            let key = given(args.take("key"));
            let reverse = args.take("reverse").is_some_and(|v| v.truthy());
            args.no_more_keywords();
            Obj::list(sorted(items(&args.pos[0]).collect(), key, reverse))
        }
        ("max" | "min", [_, ..]) if !plain => {
            let key = given(args.take("key"));
            let default = args.take("default");
            args.no_more_keywords();
            let v: Vec<Obj> = match args.pos.as_slice() {
                [one] => items(one).collect(),
                many => many.to_vec(),
            };
            let op = if name == "max" { CmpOp::Gt } else { CmpOp::Lt };
            let mut best: Option<(Obj, Obj)> = None;
            for o in v {
                let k = match &key {
                    Some(k) => eval::call(k, vec![o.clone()], vec![]),
                    None => o.clone(),
                };
                if best
                    .as_ref()
                    .is_none_or(|(b, _)| eval::order(op, &k, b).truthy())
                {
                    best = Some((k, o));
                }
            }
            match best.map(|b| b.1).or(default) {
                Some(v) => v,
                None => raise(ErrorKind::ValueError, "the iterable argument is empty"),
            }
        }
        ("dict", []) => {
            let kw = std::mem::take(&mut args.kw);
            eval::new_dict(kw.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect())
        }
        ("dict", [o]) => {
            let mut pairs = match o {
                Obj::Dict(d) => d.borrow().clone(),
                Obj::Inst(i) if i.is("collections.defaultdict") => {
                    i.base().as_dict().borrow().clone()
                }
                Obj::List(_) | Obj::Tuple(_) | Obj::Iter(_) => items(o)
                    .map(|p| match <[Obj; 2]>::try_from(dispatch::iterate(&p)) {
                        Ok([k, v]) => (k, v),
                        Err(_) => raise(
                            ErrorKind::ValueError,
                            "dictionary update sequence element has the wrong length",
                        ),
                    })
                    .collect(),
                Obj::Inst(i)
                    if i.is("collections.defaultdict") && matches!(i.base(), Obj::Dict(_)) =>
                {
                    items(&dispatch::method(&i.base(), "items", vec![], vec![]))
                        .map(|p| match dispatch::iterate(&p).as_slice() {
                            [k, v] => (k.clone(), v.clone()),
                            _ => unreachable!("pairs"),
                        })
                        .collect()
                }
                o if matches!(&*type_name(o), "PolyElement" | "SDM") => {
                    let pairs = dispatch::method(o, "items", vec![], vec![]);
                    dispatch::iterate(&pairs)
                        .iter()
                        .map(|p| match dispatch::iterate(p).as_slice() {
                            [k, v] => (k.clone(), v.clone()),
                            _ => unreachable!("pairs"),
                        })
                        .collect()
                }
                o => not_ported(format!("dict() of a {}", type_name(o))),
            };
            let kw = std::mem::take(&mut args.kw);
            pairs.extend(kw.into_iter().map(|(k, v)| (Obj::str(&k), v)));
            eval::new_dict(pairs)
        }
        ("frozenset", [o]) if plain => match eval::new_set(items(o).collect()) {
            Obj::Set(v) => Obj::FrozenSet(v),
            _ => unreachable!("new_set makes a set"),
        },
        ("list" | "tuple", [o @ (Obj::Dict(_) | Obj::Iter(_))]) if plain => {
            let v = dispatch::iterate(o);
            if name == "list" {
                Obj::list(v)
            } else {
                Obj::tuple(v)
            }
        }
        _ => return Err(args),
    })
}

/// Whether this is a function that Python code defines, or one of Python's.
fn plain_function(o: &Obj) -> bool {
    match o {
        Obj::Lambda(_) | Obj::Run(_) => true,
        Obj::Entry(e) => e.target.starts_with("builtins."),
        _ => false,
    }
}

/// `str(o)` or `repr(o)` of a list or tuple that holds an object of ours.
fn sequence_text(o: &Obj) -> Option<Obj> {
    let (v, open, close) = match o {
        Obj::List(l) => (l.borrow().clone(), "[", "]"),
        Obj::Tuple(t) if t.len() == 1 => (t.to_vec(), "(", ",)"),
        Obj::Tuple(t) => (t.to_vec(), "(", ")"),
        _ => return None,
    };
    let ours = |o: &Obj| classes::class_of(o).is_some();
    if !v.iter().any(ours) {
        return None;
    }
    let v: Vec<String> = v.iter().map(|o| text(o, "repr")).collect();
    Some(Obj::str(&format!("{open}{}{close}", v.join(", "))))
}

/// `int(text)`.
fn int_of_text(text: &str) -> Obj {
    let t = text.trim();
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    if !text.is_ascii() || digits.contains('_') {
        not_ported("int() of this str");
    }
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        raise(
            ErrorKind::ValueError,
            "invalid literal for int() with base 10",
        );
    }
    Obj::Int(t.trim_start_matches('+').parse().expect("digits"))
}

/// `int(o)`, `float(o)`, `len(o)` of Python's own objects.
fn number(name: &str, args: Args) -> Result<Obj, Args> {
    Ok(match (name, &args.pos[0]) {
        ("int", Obj::Int(i)) => Obj::Int(i.clone()),
        ("int", Obj::Bool(b)) => int(usize::from(*b)),
        ("int", Obj::Float(x)) if x.is_finite() => match Int::from_f64_trunc(*x) {
            Some(i) => Obj::Int(i),
            None => return Err(args),
        },
        ("float", Obj::Float(x)) => Obj::Float(*x),
        ("float", Obj::Int(i)) => match i.to_f64() {
            Some(x) if x.is_finite() => Obj::Float(x),
            _ => raise(
                ErrorKind::OverflowError,
                "int too large to convert to float",
            ),
        },
        ("int", Obj::Str(s)) => int_of_text(s),
        ("str", Obj::Str(s)) => Obj::str(s),
        ("repr", Obj::Str(s)) => Obj::str(&crate::py::repr_str(s)),
        ("str" | "repr", o) => match sequence_text(o) {
            Some(v) => v,
            None => return Err(args),
        },
        ("len", Obj::Str(s)) => int(s.chars().count()),
        ("len", Obj::FrozenSet(v)) => int(v.len()),
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// methods

const LIST: &[&str] = &[
    "append", "extend", "insert", "remove", "pop", "clear", "index", "count", "sort", "reverse",
    "copy",
];
const DICT: &[&str] = &[
    "get",
    "keys",
    "values",
    "items",
    "setdefault",
    "update",
    "pop",
    "clear",
    "copy",
    "popitem",
    "fromkeys",
];
const STR: &[&str] = &[
    "join",
    "startswith",
    "endswith",
    "replace",
    "strip",
    "lstrip",
    "rstrip",
    "split",
    "upper",
    "lower",
    "isdigit",
    "isalpha",
    "find",
    "index",
    "count",
    "format",
    "splitlines",
    "capitalize",
    "title",
    "rsplit",
    "partition",
    "encode",
    "islower",
    "isupper",
    "isalnum",
    "isspace",
    "zfill",
    "ljust",
    "rjust",
    "center",
    "rfind",
];
const TUPLE: &[&str] = &["index", "count"];
const SET: &[&str] = &[
    "add",
    "discard",
    "remove",
    "pop",
    "clear",
    "copy",
    "update",
    "union",
    "intersection",
    "difference",
    "symmetric_difference",
    "issubset",
    "issuperset",
    "isdisjoint",
];

/// A bound method of a container or a `str`.
pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let known = match o {
        Obj::List(_) => LIST,
        Obj::Dict(_) => DICT,
        Obj::Str(_) => STR,
        Obj::Tuple(_) => TUPLE,
        Obj::Set(_) => SET,
        _ => return None,
    };
    if known.contains(&name) {
        return Some(Obj::Method(Rc::new((o.clone(), name.to_string()))));
    }
    if name.starts_with("__") {
        return None;
    }
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::List(l) if LIST.contains(&name) => Ok(list_method(l, name, args)),
        Obj::Dict(d) if DICT.contains(&name) => Ok(dict_method(d, name, args)),
        Obj::Str(s) if STR.contains(&name) => Ok(str_method(s, name, args)),
        Obj::Set(v) if SET.contains(&name) => Ok(set_method(v, name, args)),
        Obj::Tuple(t) if TUPLE.contains(&name) => Ok(sequence_method(t, name, &args)),
        Obj::Iter(it) if name == "skip" && it.skip() => Ok(Obj::None),
        _ => Err(args),
    }
}

/// `index` and `count`.
fn sequence_method(v: &[Obj], name: &str, args: &Args) -> Obj {
    match (name, args.pos.as_slice()) {
        ("count", [x]) => int(v.iter().filter(|o| py_eq(o, x)).count()),
        ("index", [x]) => match v.iter().position(|o| py_eq(o, x)) {
            Some(i) => int(i),
            None => raise(ErrorKind::ValueError, "the item is not in the sequence"),
        },
        _ => not_ported(format!("{name}() with these arguments")),
    }
}

/// The place an index means, of `len`.
fn place(i: &Obj, len: usize) -> usize {
    let Some(i) = eval::index(i) else {
        type_error("indices must be integers or slices")
    };
    let i = i.as_i64().map(|i| if i < 0 { i + len as i64 } else { i });
    match i {
        Some(i) if (0..len as i64).contains(&i) => i as usize,
        _ => raise(ErrorKind::IndexError, "index out of range"),
    }
}

fn list_method(l: &Rc<RefCell<Vec<Obj>>>, name: &str, mut args: Args) -> Obj {
    if name == "sort" {
        let key = given(args.take("key"));
        let reverse = args.take("reverse").is_some_and(|v| v.truthy());
        args.no_more_keywords();
        // (Python empties the list while it sorts)
        let v = std::mem::take(&mut *l.borrow_mut());
        let v = sorted(v, key, reverse);
        *l.borrow_mut() = v;
        return Obj::None;
    }
    args.no_more_keywords();
    match (name, args.pos.as_slice()) {
        ("append", [x]) => l.borrow_mut().push(x.clone()),
        ("extend", [o]) => {
            let more: Vec<Obj> = dispatch::iterate(o);
            l.borrow_mut().extend(more);
        }
        ("insert", [i, x]) => {
            let len = l.borrow().len() as i64;
            let Some(i) = eval::index(i).and_then(|i| i.as_i64()) else {
                type_error("the index must be an integer")
            };
            let at = if i < 0 { (i + len).max(0) } else { i.min(len) };
            l.borrow_mut().insert(at as usize, x.clone());
        }
        ("remove", [x]) => {
            let at = l.borrow().iter().position(|o| py_eq(o, x));
            match at {
                Some(i) => drop(l.borrow_mut().remove(i)),
                None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
            }
        }
        ("pop", rest @ ([] | [_])) => {
            let len = l.borrow().len();
            let at = match rest {
                [i] => place(i, len),
                _ => place(&Obj::Int(Int::from(-1)), len),
            };
            return l.borrow_mut().remove(at);
        }
        ("clear", []) => l.borrow_mut().clear(),
        ("reverse", []) => l.borrow_mut().reverse(),
        ("copy", []) => return Obj::list(l.borrow().clone()),
        ("index" | "count", _) => return sequence_method(&l.borrow(), name, &args),
        _ => type_error(format!("list.{name}() with these arguments")),
    }
    Obj::None
}

fn dict_method(d: &Rc<RefCell<Vec<(Obj, Obj)>>>, name: &str, mut args: Args) -> Obj {
    let find = |k: &Obj| {
        eval::check_hashable(k);
        let d = d.borrow();
        d.iter().position(|(q, _)| py_eq(q, k))
    };
    match (name, args.pos.as_slice()) {
        ("get", [k]) => find(k).map_or(Obj::None, |i| d.borrow()[i].1.clone()),
        ("get", [k, default]) => find(k).map_or(default.clone(), |i| d.borrow()[i].1.clone()),
        // (views of the dict: all that is done with them here is to go
        // through them)
        ("keys", []) => Obj::list(d.borrow().iter().map(|p| p.0.clone()).collect()),
        ("values", []) => Obj::list(d.borrow().iter().map(|p| p.1.clone()).collect()),
        ("items", []) => {
            let d = d.borrow();
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            Obj::list(d.iter().map(pair).collect())
        }
        ("setdefault", [k, rest @ ..]) if rest.len() < 2 => match find(k) {
            Some(i) => d.borrow()[i].1.clone(),
            None => {
                let v = rest.first().cloned().unwrap_or(Obj::None);
                d.borrow_mut().push((k.clone(), v.clone()));
                v
            }
        },
        ("update", rest @ ([] | [_])) => {
            let mut more = match rest {
                [Obj::Dict(o)] => o.borrow().clone(),
                [] => vec![],
                _ => not_ported("dict.update with this argument"),
            };
            let kw = std::mem::take(&mut args.kw);
            more.extend(kw.into_iter().map(|(k, v)| (Obj::str(&k), v)));
            for (k, v) in more {
                put(d, &k, v);
            }
            Obj::None
        }
        ("pop", [k, rest @ ..]) if rest.len() < 2 => match find(k) {
            Some(i) => d.borrow_mut().remove(i).1,
            None => match rest {
                [v] => v.clone(),
                _ => raise(ErrorKind::KeyError, format!("{k:?}")),
            },
        },
        ("clear", []) => {
            d.borrow_mut().clear();
            Obj::None
        }
        ("copy", []) => Obj::Dict(Rc::new(RefCell::new(d.borrow().clone()))),
        _ => not_ported(format!("dict.{name}() with these arguments")),
    }
}

fn put(d: &RefCell<Vec<(Obj, Obj)>>, k: &Obj, v: Obj) {
    eval::check_hashable(k);
    let at = d.borrow().iter().position(|(q, _)| py_eq(q, k));
    match at {
        Some(i) => d.borrow_mut()[i].1 = v,
        None => d.borrow_mut().push((k.clone(), v)),
    }
}

/// `o[index] = v`.
pub(super) fn set_item(o: &Obj, index: &Obj, v: Obj) {
    match o {
        Obj::List(_) if matches!(index, Obj::Slice(_)) => {
            not_ported("assignment to a slice of a list")
        }
        Obj::List(l) => {
            let at = place(index, l.borrow().len());
            l.borrow_mut()[at] = v;
        }
        Obj::Dict(d) => put(d, index, v),
        Obj::Tuple(_) | Obj::Str(_) => type_error(format!(
            "'{}' object does not support item assignment",
            type_name(o)
        )),
        o => {
            dispatch::set_subscript(o, index, &v);
        }
    }
}

/// `del o[index]`.
pub(super) fn delete_item(o: &Obj, index: &Obj) {
    match o {
        Obj::List(l) if !matches!(index, Obj::Slice(_)) => {
            let at = place(index, l.borrow().len());
            l.borrow_mut().remove(at);
        }
        Obj::Dict(d) => {
            let at = d.borrow().iter().position(|(k, _)| py_eq(k, index));
            match at {
                Some(i) => drop(d.borrow_mut().remove(i)),
                None => raise(ErrorKind::KeyError, format!("{index:?}")),
            }
        }
        Obj::Entry(_) if crate::parsing::objects::involved(o) => {
            dispatch::method(o, "__delitem__", vec![index.clone()], vec![]);
        }
        o => not_ported(format!("deleting an item of a {}", type_name(o))),
    }
}

/// The methods that make a new set. (One that changes a set is not ported:
/// [`Obj::Set`] cannot be changed.)
fn set_method(v: &Rc<Vec<Obj>>, name: &str, args: Args) -> Obj {
    args.no_more_keywords();
    let has = |v: &[Obj], x: &Obj| v.iter().any(|y| py_eq(x, y));
    let others: Vec<Vec<Obj>> = match name {
        "union" | "intersection" | "difference" | "issubset" | "issuperset" | "isdisjoint" => {
            args.pos.iter().map(set_items).collect()
        }
        "copy" if args.pos.is_empty() => vec![],
        _ => not_ported(format!("set.{name}()")),
    };
    let keep =
        |f: &dyn Fn(&Obj) -> bool| Obj::Set(Rc::new(v.iter().filter(|x| f(x)).cloned().collect()));
    match (name, others.as_slice()) {
        ("copy", _) => Obj::Set(Rc::new(v.to_vec())),
        ("union", o) => eval::new_set(v.iter().chain(o.iter().flatten()).cloned().collect()),
        ("intersection", o) => keep(&|x| o.iter().all(|w| has(w, x))),
        ("difference", o) => keep(&|x| !o.iter().any(|w| has(w, x))),
        ("issubset", [w]) => Obj::Bool(v.iter().all(|x| has(w, x))),
        ("issuperset", [w]) => Obj::Bool(w.iter().all(|x| has(v, x))),
        ("isdisjoint", [w]) => Obj::Bool(!v.iter().any(|x| has(w, x))),
        _ => type_error(format!("set.{name}() with these arguments")),
    }
}

/// The items of an operand of a set's method, whose order does not matter.
fn set_items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        o => dispatch::iterate(o),
    }
}

fn str_method(s: &Rc<str>, name: &str, args: Args) -> Obj {
    if name == "format" {
        return format(s, &args);
    }
    args.no_more_keywords();
    let str_arg = |o: &Obj| match o {
        Obj::Str(t) => t.clone(),
        o => type_error(format!("a string is needed, not a {}", type_name(o))),
    };
    let whitespace = |c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c);
    let strs = |v: Vec<&str>| Obj::list(v.into_iter().map(Obj::str).collect());
    match (name, args.pos.as_slice()) {
        ("join", [o]) => {
            let parts: Vec<Rc<str>> = dispatch::iterate(o).iter().map(str_arg).collect();
            Obj::str(&parts.join(&**s))
        }
        ("startswith" | "endswith", [o]) => {
            let is = |o: &Obj| {
                let t = str_arg(o);
                if name == "startswith" {
                    s.starts_with(&*t)
                } else {
                    s.ends_with(&*t)
                }
            };
            Obj::Bool(match o {
                Obj::Tuple(t) => t.iter().any(is),
                o => is(o),
            })
        }
        ("replace", [a, b]) => Obj::str(&s.replace(&*str_arg(a), &str_arg(b))),
        ("strip", []) => Obj::str(s.trim_matches(whitespace)),
        ("lstrip", []) => Obj::str(s.trim_start_matches(whitespace)),
        ("rstrip", []) => Obj::str(s.trim_end_matches(whitespace)),
        ("strip" | "lstrip" | "rstrip", [chars]) => {
            let chars = str_arg(chars);
            let is = |c: char| chars.contains(c);
            Obj::str(match name {
                "strip" => s.trim_matches(is),
                "lstrip" => s.trim_start_matches(is),
                _ => s.trim_end_matches(is),
            })
        }
        ("split", []) => strs(s.split(whitespace).filter(|t| !t.is_empty()).collect()),
        ("split", [sep]) => match &*str_arg(sep) {
            "" => raise(ErrorKind::ValueError, "empty separator"),
            sep => strs(s.split(sep).collect()),
        },
        ("upper", []) if s.is_ascii() => Obj::str(&s.to_ascii_uppercase()),
        ("lower", []) if s.is_ascii() => Obj::str(&s.to_ascii_lowercase()),
        ("isdigit", []) if s.is_ascii() => {
            Obj::Bool(!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        }
        ("isalpha", []) if s.is_ascii() => {
            Obj::Bool(!s.is_empty() && s.bytes().all(|b| b.is_ascii_alphabetic()))
        }
        ("find", [t]) => match s.find(&*str_arg(t)) {
            Some(i) => int(s[..i].chars().count()),
            None => Obj::Int(Int::from(-1)),
        },
        ("count", [t]) if !str_arg(t).is_empty() => int(s.matches(&*str_arg(t)).count()),
        _ => not_ported(format!("str.{name}() with these arguments")),
    }
}

/// `s.format(*args, **kwargs)`, for fields that are a number or a name.
fn format(s: &str, args: &Args) -> Obj {
    let mut out = String::new();
    let mut next = 0;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '{' | '}' if chars.peek() == Some(&c) => {
                chars.next();
                out.push(c);
            }
            '{' => {
                let field: String = chars.by_ref().take_while(|c| *c != '}').collect();
                let (field, spec) = field.split_once(':').unwrap_or((&field, ""));
                let (field, conversion) = match field.split_once('!') {
                    Some((f, c)) => (f, c.chars().next()),
                    None => (field, None),
                };
                let v = if field.is_empty() {
                    next += 1;
                    args.pos.get(next - 1).cloned()
                } else if let Ok(i) = field.parse::<usize>() {
                    args.pos.get(i).cloned()
                } else if field.contains(['.', '[']) {
                    not_ported("a field of this kind in str.format()");
                } else {
                    let found = args.kw.iter().find(|(k, _)| k == field);
                    match found {
                        Some((_, v)) => Some(v.clone()),
                        None => raise(ErrorKind::KeyError, field),
                    }
                };
                let Some(v) = v else {
                    raise(ErrorKind::IndexError, "Replacement index out of range");
                };
                out += &format_value(&v, conversion, spec);
            }
            '}' => raise(
                ErrorKind::ValueError,
                "Single '}' encountered in format string",
            ),
            c => out.push(c),
        }
    }
    Obj::str(&out)
}
