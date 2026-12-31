//! Python's own functions (`map`, `any`, `sorted`, ...) and the methods of
//! `str`, `list`, `dict`, `tuple` and `set`, for the code that
//! [`super`] runs.

use rsympy_num::limit::room;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;
use rsympy_poly::El;

use std::hash::{Hash, Hasher};

use crate::compare;
use crate::error::{ErrorKind, catch, needs_set_order, not_ported, raise, reraise};
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::members;
use crate::parsing::pyobj::{Obj, PyIter, PySet, Resume};
use crate::parsing::routes_sets;
use crate::printing::repr::{ReprSettings, srepr_obj};
use crate::relational::CmpOp;

use super::{PyObj, classes, derived, items, multidispatch};

pub(super) fn iterator(it: impl Iterator<Item = Obj> + 'static) -> Obj {
    Obj::Iter(Rc::new(PyIter::builtin(it)))
}

pub(super) fn int(n: usize) -> Obj {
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
    if conversion.is_none()
        && let Some(c) = classes::class_of(o)
        && classes::own_attribute(&c, "__format__").is_some()
    {
        return match dispatch::method(o, "__format__", vec![Obj::str(spec)], vec![]) {
            Obj::Str(s) => s.to_string(),
            v => type_error(format!(
                "__format__ must return a str, not {}",
                type_name(&v)
            )),
        };
    }
    if !spec.is_empty() {
        return match conversion {
            None => super::format::format(o, spec),
            Some('r') => super::format::format(&Obj::str(&text(o, "repr")), spec),
            Some('s') => super::format::format(&Obj::str(&text(o, "str")), spec),
            Some(_) => not_ported("this conversion in a format string"),
        };
    }
    match conversion {
        None => match o {
            // (their __format__ is that of object: str())
            Obj::Str(_) | Obj::Int(_) | Obj::Float(_) | Obj::Expr(_) | Obj::None => text(o, "str"),
            Obj::Tuple(_) | Obj::List(_) | Obj::Bool(_) => text(o, "str"),
            Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_) => text(o, "str"),
            o if classes::plain_format(o) || crate::parsing::core::views::is_view(o) => {
                text(o, "str")
            }
            o if crate::parsing::numpy::class_of(o).is_some() => text(o, "str"),
            // (where a function is in memory is not the same twice)
            Obj::Lambda(f) => format!("<function {} at 0x7f0000000000>", f.name),
            o => not_ported(format!("format() of a {}", type_name(o))),
        },
        Some('s') => text(o, "str"),
        Some('r') => text(o, "repr"),
        Some(_) => not_ported("this conversion in a format string"),
    }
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
        // (what is computed is not kept)
        if target == "sympy.core.cache.cacheit"
            && let [Obj::Lambda(f)] = &*args.pos
        {
            return Ok(Obj::Lambda(f.clone()));
        }
        if let Some((module, f)) = target.rsplit_once('.')
            && let Some(Obj::Run(p)) = super::Native::named(module, f)
            && let PyObj::Native(n) = &*p
        {
            return Ok(derived::call_native(n, args));
        }
        if let Some(name) = target.strip_prefix("itertools.") {
            return super::itertools::call(name, args);
        }
        let args = match super::library::call(target, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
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
        ("divmod", [a, b]) if plain && let Some(v) = classes::divmod(a, b) => v,
        ("eval" | "exec", [Obj::Str(source), Obj::Dict(names)]) if plain => {
            super::run_text(source, names, name == "exec")
        }
        ("eval" | "exec", [Obj::Str(source), Obj::Dict(names), Obj::Dict(locals)])
            if plain && Rc::ptr_eq(names, locals) =>
        {
            super::run_text(source, names, name == "exec")
        }
        ("format", [o]) if plain => Obj::str(&format_value(o, None, "")),
        ("format", [o, Obj::Str(spec)]) if plain => Obj::str(&format_value(o, None, spec)),
        ("bin", [o]) if plain => match eval::index(o) {
            Some(i) => Obj::str(&super::format::format(&Obj::Int(i), "#b")),
            None => type_error("an integer is required"),
        },
        ("object", []) if plain => Obj::Inst(Instance::new("builtins.object", Obj::None, vec![])),
        ("str", [Obj::Inst(i)])
            if plain
                && super::is_exception(&i.class())
                && classes::class_of(&args.pos[0])
                    .is_none_or(|c| classes::own_attribute(&c, "__str__").is_none()) =>
        {
            match i.args().as_slice() {
                [] => Obj::str(""),
                // (that of a KeyError is the repr of its argument)
                [o] if i.path() == "builtins.KeyError" && i.find(super::EXACT).is_none() => {
                    Obj::str(&text(o, "repr"))
                }
                [o] if i.is(super::warns::CIPHER) => Obj::str(&format!("\n\t{}", text(o, "str"))),
                [o] => Obj::str(&text(o, "str")),
                many => Obj::str(&text(&Obj::tuple(many.to_vec()), "str")),
            }
        }
        // (whose text is that of its argument)
        ("repr", [Obj::Inst(i)])
            if plain && i.path() == "builtins.KeyError" && i.find(super::EXACT).is_some() =>
        {
            Obj::str(&format!("KeyError({})", text(&args.pos[0], "str")))
        }
        ("staticmethod", [f]) if plain => Obj::Run(Rc::new(PyObj::Static(f.clone()))),
        ("classmethod", [f]) if plain => Obj::Run(Rc::new(PyObj::ClassMethod(f.clone()))),
        ("property", [get, more @ ..]) if plain && more.len() < 3 => {
            let other = |i: usize| more.get(i).cloned().unwrap_or(Obj::None);
            let others = [other(0), other(1)];
            Obj::Run(Rc::new(PyObj::Property(get.clone(), others)))
        }
        ("delattr", [o, Obj::Str(n)]) if plain => {
            classes::delete_attribute(o, n);
            Obj::None
        }
        ("reversed", [o]) if plain && classes::class_of(o).is_some() => {
            let c = classes::class_of(o).expect("checked");
            if classes::own_attribute(&c, "__reversed__").is_none() {
                return Err(args);
            }
            dispatch::method(o, "__reversed__", vec![], vec![])
        }
        ("round", [o, digits @ ..])
            if plain
                && digits.len() < 2
                && let Some(c) = classes::class_of(o)
                && classes::own_attribute(&c, "__round__").is_some() =>
        {
            dispatch::method(o, "__round__", digits.to_vec(), vec![])
        }
        ("type", [Obj::Run(p)]) if plain && let Some(c) = p.class() => {
            super::metaclass::class_of_class(c)
        }
        ("type", [Obj::Str(name), Obj::Tuple(bases), Obj::Dict(d)]) if plain => {
            let named = |(k, v): &(Obj, Obj)| match k {
                Obj::Str(k) => (k.to_string(), v.clone()),
                _ => not_ported("type() with attributes whose names are no text"),
            };
            let attributes = d.borrow().iter().map(named).collect();
            classes::dynamic(name, bases, attributes)
        }
        ("ascii", [o]) if plain => {
            let mut out = String::new();
            for c in text(o, "repr").chars() {
                match c as u32 {
                    0..0x80 => out.push(c),
                    n @ 0x80..0x100 => out += &format!("\\x{n:02x}"),
                    n @ 0x100..0x10000 => out += &format!("\\u{n:04x}"),
                    n => out += &format!("\\U{n:08x}"),
                }
            }
            Obj::str(&out)
        }
        ("bytes", [Obj::Bytes(_)]) if plain => args.pos[0].clone(),
        // (without an encoding it is an error)
        ("bytes", [Obj::Str(s), ..]) if args.pos.len() + args.kw.len() > 1 => {
            let s = s.clone();
            args.pos.remove(0);
            encode(&s, args)
        }
        ("bytes", [Obj::Str(_)]) if plain => type_error("string argument without an encoding"),
        ("bytes", [o @ (Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..))]) if plain => {
            let byte = |o: Obj| {
                let i = eval::index(&o).unwrap_or_else(|| {
                    type_error(format!(
                        "'{}' object cannot be interpreted as an integer",
                        type_name(&o)
                    ))
                });
                i.as_i64()
                    .and_then(|i| u8::try_from(i).ok())
                    .unwrap_or_else(|| {
                        raise(ErrorKind::ValueError, "bytes must be in range(0, 256)")
                    })
            };
            Obj::Bytes(items(o).map(byte).collect())
        }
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
        ("__import__", [Obj::Str(module)]) => {
            let module = module.to_string();
            let from = args.take("fromlist");
            args.no_more_keywords();
            // (without `fromlist` it gives the package)
            match from.is_some_and(|f| f.truthy()) || !module.contains('.') {
                true => crate::parsing::modules::module(&module),
                false => not_ported("__import__ of a part of a package"),
            }
        }
        ("callable", [o]) if plain && !matches!(o, Obj::Inst(_)) => Obj::Bool(o.callable()),
        ("getattr", [o, Obj::Str(n)]) if plain => members::attribute(o, n),
        ("getattr", [o, Obj::Str(n), default]) if plain => match catch(|| members::attribute(o, n))
        {
            Ok(v) => v,
            Err(e) if e.kind == ErrorKind::AttributeError => default.clone(),
            Err(e) => reraise(e),
        },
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
            Err(e) if e.kind == ErrorKind::NotPortedYet => return Err(args),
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
        ("iter", [Obj::PyRange(a, b, c)]) if plain => {
            iterator(crate::parsing::pyobj::py_range(*a, *b, *c).map(|i| Obj::Int(i.into())))
        }
        ("iter", [o @ (Obj::List(_) | Obj::Tuple(_))]) if plain => iterator(items(o)),
        // (`next` fails)
        ("iter", [Obj::Expr(e)])
            if plain
                && e.is_cls(crate::generated::ClassId::Range)
                && matches!(
                    e.arg(0).cls(),
                    crate::generated::ClassId::Infinity
                        | crate::generated::ClassId::NegativeInfinity
                ) =>
        {
            iterator(std::iter::from_fn(|| {
                type_error("Cannot iterate over Range with infinite start")
            }))
        }
        ("iter", [Obj::Expr(e)]) if plain && routes_sets::gives_items(e) => {
            iterator(routes_sets::iterate(e))
        }
        ("hex" | "oct" | "bin", [o]) if plain => {
            let Some(i) = eval::index(o) else {
                type_error(format!(
                    "'{}' object cannot be interpreted as an integer",
                    type_name(o)
                ));
            };
            let (prefix, base) = match name {
                "hex" => ("0x", 16),
                "oct" => ("0o", 8),
                _ => ("0b", 2),
            };
            let digits = i.to_ubig_abs().in_radix(base).to_string();
            let sign = if i.is_negative() { "-" } else { "" };
            Obj::str(&format!("{sign}{prefix}{digits}"))
        }
        ("divmod", [a, b]) if plain && matches!((a, b), (Obj::Bool(_), _) | (_, Obj::Bool(_))) => {
            let number = |o: &Obj| match o {
                Obj::Bool(b) => int(usize::from(*b)),
                o => o.clone(),
            };
            let f = dispatch::object("builtins.divmod", true);
            eval::call(&f, vec![number(a), number(b)], vec![])
        }
        ("round", [Obj::Bool(b), rest @ ..]) if plain && rest.len() < 2 => {
            let mut pos = vec![int(usize::from(*b))];
            pos.extend(rest.iter().cloned());
            eval::call(&dispatch::object("builtins.round", true), pos, vec![])
        }
        ("ord", [Obj::Str(s)]) if plain && s.chars().count() != 1 => type_error(format!(
            "ord() expected a character, but string of length {} found",
            s.chars().count()
        )),
        ("ord", [Obj::Str(s)]) if plain && s.chars().count() == 1 => {
            int(s.chars().next().expect("one") as usize)
        }
        (
            "divmod",
            [
                a @ (Obj::Int(_) | Obj::Float(_)),
                b @ (Obj::Int(_) | Obj::Float(_)),
            ],
        ) if plain => {
            let op = |k| eval::binop(k, a, b);
            Obj::tuple(vec![op(Kind::FloorDiv), op(Kind::Mod)])
        }
        ("vars", [o]) if plain && crate::parsing::core::stdlib::is_builtins(o) => {
            let all = crate::parsing::namespace::builtins().iter();
            let all = all.map(|e| (Obj::str(e.name), Obj::from_entry(e)));
            Obj::Dict(Rc::new(RefCell::new(all.collect())))
        }
        ("vars", [o @ Obj::Inst(_)]) if plain => eval::getattr(o, "__dict__"),
        ("iter", [o])
            if plain
                && let Some(c) = classes::class_of(o)
                && classes::own_attribute(&c, "__iter__").is_some() =>
        {
            dispatch::method(o, "__iter__", vec![], vec![])
        }
        ("next", [o, default @ ..])
            if plain && default.len() < 2 && classes::class_of(o).is_some() =>
        {
            match (classes::next(o), default) {
                (Some(v), _) => v,
                (None, [v]) => v.clone(),
                (None, _) => raise(ErrorKind::StopIteration, ""),
            }
        }
        ("next", [Obj::Iter(it)]) if plain => match it.next() {
            Some(v) => v,
            None => raise(ErrorKind::StopIteration, ""),
        },
        ("id", [o]) if plain && let Some(i) = identity(o) => Obj::Int(Int::from(i)),
        ("int", [Obj::Str(t), base]) if plain => {
            let base = eval::index(base).and_then(|b| b.as_i64());
            match base.and_then(|b| in_base(t, b)) {
                Some(i) => Obj::Int(i),
                None => {
                    let base = base.unwrap_or_default();
                    if base < 0 || base == 1 || base > 36 {
                        raise(
                            ErrorKind::ValueError,
                            "int() base must be >= 2 and <= 36, or 0",
                        );
                    }
                    let shown = text(&args.pos[0], "repr");
                    raise(
                        ErrorKind::ValueError,
                        format!("invalid literal for int() with base {base}: {shown}"),
                    )
                }
            }
        }
        ("next", [Obj::Iter(it), default]) if plain => it.next().unwrap_or(default.clone()),
        ("reversed", [Obj::Set(_) | Obj::FrozenSet(_)]) if plain => type_error(format!(
            "'{}' object is not reversible",
            type_name(&args.pos[0])
        )),
        (
            "reversed",
            [
                o @ (Obj::List(_)
                | Obj::Tuple(_)
                | Obj::PyRange(..)
                | Obj::Str(_)
                | Obj::Dict(_)
                | Obj::Bytes(_)),
            ],
        ) if plain => iterator(items(o).collect::<Vec<_>>().into_iter().rev()),
        ("reversed", [o]) if plain && crate::parsing::core::views::is_view(o) => {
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
        ("max" | "min", [_, ..]) if !plain || matches!(&*args.pos, [Obj::Str(_)]) => {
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
                Obj::Dict(d) => d.borrow().to_vec(),
                Obj::Inst(i) if i.is("collections.defaultdict") => {
                    i.base().as_dict().borrow().to_vec()
                }
                Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) => {
                    type_error(format!("'{}' object is not iterable", type_name(o)))
                }
                Obj::List(_)
                | Obj::Tuple(_)
                | Obj::Iter(_)
                | Obj::Set(_)
                | Obj::FrozenSet(_)
                | Obj::Str(_) => items(o)
                    .map(|p| match <[Obj; 2]>::try_from(dispatch::iterate(&p)) {
                        Ok([k, v]) => (k, v),
                        Err(_) => raise(
                            ErrorKind::ValueError,
                            "dictionary update sequence element has the wrong length",
                        ),
                    })
                    .collect(),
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
                Obj::Inst(i) if i.path().ends_with("dict_items") => items(o)
                    .map(|p| match dispatch::iterate(&p).as_slice() {
                        [k, v] => (k.clone(), v.clone()),
                        _ => unreachable!("pairs"),
                    })
                    .collect(),
                o if let Some(Obj::Dict(d)) = super::values::value(o) => d.borrow().to_vec(),
                Obj::Py(o) if let Some(Obj::Dict(d)) = o.builtin() => d.borrow().to_vec(),
                // (`cannot convert dictionary update sequence element #0`, or pairs)
                o if crate::parsing::core::views::is_view(o) => items(o)
                    .map(|p| match dispatch::iterate(&p).as_slice() {
                        [k, v] => (k.clone(), v.clone()),
                        _ => raise(
                            ErrorKind::ValueError,
                            "dictionary update sequence element has the wrong length",
                        ),
                    })
                    .collect(),
                o => not_ported(format!("dict() of a {}", type_name(o))),
            };
            let kw = std::mem::take(&mut args.kw);
            pairs.extend(kw.into_iter().map(|(k, v)| (Obj::str(&k), v)));
            eval::new_dict(pairs)
        }
        ("frozenset", [o]) if plain => match eval::new_set(items(o).collect()) {
            Obj::Set(v) => Obj::FrozenSet(v.copy()),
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
    // (an underscore between two digits means nothing)
    let parts: Vec<&str> = digits.split('_').collect();
    let number = |p: &&str| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit());
    if parts.len() > 1 && parts.iter().all(number) {
        return int_of_text(&t.replace('_', ""));
    }
    if !text.is_ascii() {
        not_ported("int() of this str");
    }
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        raise(
            ErrorKind::ValueError,
            format!(
                "invalid literal for int() with base 10: {}",
                crate::py::repr_str(text)
            ),
        );
    }
    too_many_digits(digits);
    Obj::Int(t.trim_start_matches('+').parse().expect("digits"))
}

/// `int(text)` raises an error for more than 4300 digits (letters in base 36).
pub(crate) fn too_many_digits(text: &str) {
    if text.len() <= 4300 {
        return;
    }
    let n = text.bytes().filter(u8::is_ascii_alphanumeric).count();
    if n > 4300 {
        raise(
            ErrorKind::ValueError,
            format!(
                "Exceeds the limit (4300 digits) for integer string conversion: value has {n} \
                 digits; use sys.set_int_max_str_digits() to increase the limit"
            ),
        );
    }
}

/// `int(text, base)` for 2 to 36.
fn in_base(text: &str, base: i64) -> Option<Int> {
    let base = u32::try_from(base).ok()?;
    let t = text.trim().to_ascii_lowercase();
    let (negative, t) = match t.strip_prefix('-') {
        Some(t) => (true, t),
        None => (false, t.strip_prefix('+').unwrap_or(&t)),
    };
    // (`int(text, 0)`: as in Python code)
    let base = match base {
        0 => match t.get(..2) {
            Some("0b") => 2,
            Some("0o") => 8,
            Some("0x") => 16,
            _ if t.starts_with('0') && t.chars().any(|c| !matches!(c, '0' | '_')) => return None,
            _ => 10,
        },
        2..=36 => base,
        _ => return None,
    };
    let mark = match base {
        2 => "0b",
        8 => "0o",
        16 => "0x",
        _ => "",
    };
    let t = t.strip_prefix(mark).unwrap_or(t);
    if t.is_empty() {
        return None;
    }
    // (bases like 16 do not have the limit)
    if !base.is_power_of_two() {
        too_many_digits(t);
    }
    let mut n = Int::from(0);
    for c in t.chars() {
        rsympy_num::limit::tick();
        n = &(&n * &Int::from(i64::from(base))) + &Int::from(i64::from(c.to_digit(base)?));
    }
    Some(if negative { -&n } else { n })
}

/// `id(o)` of an object that keeps its place.
fn identity(o: &Obj) -> Option<i64> {
    Some(match o {
        Obj::List(v) => Rc::as_ptr(v) as usize as i64,
        Obj::Dict(v) => Rc::as_ptr(v) as usize as i64,
        Obj::Matrix(v) => Rc::as_ptr(v) as *const u8 as usize as i64,
        Obj::Inst(v) => Rc::as_ptr(v) as usize as i64,
        // (SymPy keeps one of each)
        Obj::Expr(e) if e.is_Symbol() || e.is_Integer() => (e.hash_value() >> 4) as i64,
        Obj::Expr(e) => e.address() as i64,
        _ => return None,
    })
}

/// `hash(o)`: the same number for the same object. It is Python's for an int;
/// for the others Python's changes from process to process.
fn hash_of_ratio(p: &Int, q: &Int) -> Obj {
    let m = &(&Int::from(1_i64 << 61) - &Int::from(1));
    let part = |i: &Int| i.abs().py_mod(m).expect("not zero");
    let below = part(q);
    let size = if below.is_zero() {
        Int::from(314_159)
    } else if q == &Int::from(1) {
        part(p)
    } else {
        let inverse = below.pow_mod(&(m - &Int::from(2)), m).expect("not zero");
        (&part(p) * &inverse).py_mod(m).expect("not zero")
    };
    let h = if p.is_negative() { -&size } else { size };
    Obj::Int(if h == Int::from(-1) { Int::from(-2) } else { h })
}

pub(super) fn hash(o: &Obj) -> Obj {
    match o {
        Obj::Int(i) => hash_of_ratio(i, &Int::from(1)),
        Obj::Bool(b) => int(usize::from(*b)),
        Obj::Float(x) if x.is_finite() => {
            let bits = x.to_bits();
            let (exponent, digits) = ((bits >> 52 & 0x7ff) as i64, (bits & ((1 << 52) - 1)) as i64);
            let (digits, exponent) = match exponent {
                0 => (digits, -1074),
                e => (digits | 1 << 52, e - 1075),
            };
            let scale = Int::from(2).pow(exponent.unsigned_abs());
            let digits = Int::from(if *x < 0.0 { -digits } else { digits });
            if exponent >= 0 {
                hash_of_ratio(&(&digits * &scale), &Int::from(1))
            } else {
                hash_of_ratio(&digits, &scale)
            }
        }
        Obj::Float(x) if x.is_infinite() => {
            let inf = Int::from(314_159);
            Obj::Int(if *x < 0.0 { -&inf } else { inf })
        }
        // (an element of ZZ or QQ, `true` and `false`, and an Integer or
        // Float have the hash of the number they are equal to)
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::BooleanTrue) => int(1),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::BooleanFalse) => int(0),
        Obj::Expr(e) if e.is_Integer() => {
            hash_of_ratio(e.as_int().expect("an Integer"), &Int::from(1))
        }
        o if let Some(q) = crate::parsing::polyobj::rational(o) => {
            hash_of_ratio(q.numer(), q.denom())
        }
        // `tuplehash`
        Obj::Tuple(t) => {
            const PRIMES: [u64; 3] = [
                11_400_714_785_074_694_791,
                14_029_467_366_897_019_727,
                2_870_177_450_012_600_261,
            ];
            let mix = t.iter().fold(PRIMES[2], |acc, x| {
                let Obj::Int(lane) = hash(x) else {
                    unreachable!("a hash is an int")
                };
                let lane = lane.as_i64().expect("in 64 bits").cast_unsigned();
                let acc = acc.wrapping_add(lane.wrapping_mul(PRIMES[1]));
                acc.rotate_left(31).wrapping_mul(PRIMES[0])
            });
            let mix = mix.wrapping_add(t.len() as u64 ^ (PRIMES[2] ^ 3_527_539));
            Obj::Int(match mix.cast_signed() {
                -1 => Int::from(1_546_275_796),
                h => Int::from(h),
            })
        }
        o if let Obj::Elem(e) = o
            && let El::GaussZ(z) = &e.1 =>
        {
            hash(&Obj::tuple(vec![
                Obj::Int(z.0.clone()),
                Obj::Int(z.1.clone()),
            ]))
        }
        o if let Obj::Elem(e) = o
            && let El::GaussQ(z) = &e.1 =>
        {
            let part = |q: &rsympy_num::Rational| hash_of_ratio(q.numer(), q.denom());
            hash(&Obj::tuple(vec![part(&z.0), part(&z.1)]))
        }
        o if let Some((_, hash)) = crate::parsing::objects::facts::text_and_hash(o) => {
            Obj::Int(Int::from(hash))
        }
        // (equal ones that are written differently have the same hash)
        Obj::Expr(e) => int((e.hash_value() >> 4) as usize),
        Obj::List(_) | Obj::Dict(_) | Obj::Set(_) | Obj::Matrix(_) => {
            type_error(format!("unhashable type: '{}'", type_name(o)))
        }
        // (a class with its own `__eq__` and no `__hash__`)
        o if !crate::parsing::members::hashable(o) => {
            type_error(format!("unhashable type: '{}'", type_name(o)))
        }
        o => {
            let mut hasher = std::hash::DefaultHasher::new();
            let settings = ReprSettings {
                order: Some("none".into()),
                ..ReprSettings::default()
            };
            srepr_obj(&crate::printing::obj_from_py(o), settings).hash(&mut hasher);
            int((hasher.finish() >> 4) as usize)
        }
    }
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
        ("float", Obj::Str(s)) => {
            let t = crate::parsing::pyrepr::strip(s);
            if !t.is_ascii() && t.chars().any(|c| !c.is_ascii() && c.is_numeric()) {
                not_ported("float() of a str with other digits");
            }
            // (an underscore between two digits means nothing)
            let b = t.as_bytes();
            let digit = |i: Option<usize>| i.and_then(|i| b.get(i)).is_some_and(u8::is_ascii_digit);
            let right = |i: usize| b[i] != b'_' || digit(i.checked_sub(1)) && digit(Some(i + 1));
            let plain = match (0..b.len()).all(right) {
                true => t.replace('_', ""),
                false => String::new(),
            };
            // (Rust reads the same decimals, "inf" and "nan", but no blanks)
            match plain.parse() {
                Ok(x) => Obj::Float(x),
                Err(_) => raise(ErrorKind::ValueError, "could not convert string to float"),
            }
        }
        (
            "int" | "float",
            o @ (Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_)),
        ) => type_error(format!(
            "{name}() argument must be a string or a real number, not '{}'",
            type_name(o)
        )),
        ("str" | "repr", Obj::Slice(s)) => {
            let part = |o: &Obj| text(o, "repr");
            Obj::str(&format!(
                "slice({}, {}, {})",
                part(&s.0),
                part(&s.1),
                part(&s.2)
            ))
        }
        ("str" | "repr", o @ (Obj::Set(v) | Obj::FrozenSet(v)))
            if let Some(v) = match v.len() {
                0 | 1 => Some(v.to_vec()),
                _ => dispatch::known_set_order(&v.to_vec()),
            } =>
        {
            let items: Vec<String> = v.iter().map(|x| text(x, "repr")).collect();
            Obj::str(&match (o, items.as_slice()) {
                (Obj::Set(_), []) => "set()".to_string(),
                (Obj::Set(_), v) => format!("{{{}}}", v.join(", ")),
                (_, []) => "frozenset()".to_string(),
                (_, v) => format!("frozenset({{{}}})", v.join(", ")),
            })
        }
        ("str", Obj::Str(s)) => Obj::str(s),
        ("repr", Obj::Str(s)) => Obj::str(&crate::py::repr_str(s)),
        ("str" | "repr", o) => match sequence_text(o) {
            Some(v) => v,
            None => return Err(args),
        },
        ("len", Obj::Str(s)) => int(s.chars().count()),
        ("len", Obj::FrozenSet(v)) => int(v.len()),
        ("hash", o) => hash(o),
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// methods

/// Whether it is a method that [`method`] knows, of an object that nothing
/// but its own methods and operators changes.
pub(in crate::parsing) fn is_plain(o: &Obj, name: &str) -> bool {
    match o {
        Obj::List(_) => LIST.contains(&name),
        Obj::Dict(_) => DICT.contains(&name),
        Obj::Str(_) => STR.contains(&name),
        _ => false,
    }
}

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
    "rindex",
    "swapcase",
    "casefold",
    "isascii",
    "isidentifier",
    "isdecimal",
    "isnumeric",
    "removeprefix",
    "removesuffix",
    "rpartition",
    "expandtabs",
    "translate",
    "maketrans",
    "istitle",
    "isprintable",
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
    "intersection_update",
    "difference_update",
    "symmetric_difference_update",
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
        Obj::PyRange(..) => TUPLE,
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

/// Whether [`method`] has this method of an `int` or a `float`.
pub(in crate::parsing) fn has_number_method(o: &Obj, name: &str) -> bool {
    match name {
        "as_integer_ratio" | "is_integer" | "conjugate" => {
            matches!(o, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_))
        }
        "bit_length" | "bit_count" | "to_bytes" => matches!(o, Obj::Int(_) | Obj::Bool(_)),
        "hex" => matches!(o, Obj::Float(_)),
        _ => false,
    }
}

fn number_method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if name != "to_bytes" && !(args.pos.is_empty() && args.kw.is_empty()) {
        return Err(args);
    }
    let pair = |p: Int, q: Int| Obj::tuple(vec![Obj::Int(p), Obj::Int(q)]);
    if let Obj::Float(x) = o {
        return Ok(match name {
            "conjugate" => o.clone(),
            "is_integer" => Obj::Bool(x.is_finite() && x.fract() == 0.0),
            "hex" => Obj::str(&float_hex(*x)),
            _ if x.is_nan() => raise(ErrorKind::ValueError, "cannot convert NaN to integer ratio"),
            _ if x.is_infinite() => raise(
                ErrorKind::OverflowError,
                "cannot convert Infinity to integer ratio",
            ),
            _ => {
                let (man, exp) = parts_of_float(x.abs());
                let zeros = if man == 0 { 0 } else { man.trailing_zeros() };
                let (man, exp) = (man >> zeros, exp + zeros as i32);
                let man = Int::from(if *x < 0.0 { -(man as i64) } else { man as i64 });
                let power = Int::ONE << u64::from(exp.unsigned_abs());
                match (man.is_zero(), exp < 0) {
                    (true, _) => pair(man, Int::ONE),
                    (_, true) => pair(man, power),
                    (_, false) => pair(&man * &power, Int::ONE),
                }
            }
        });
    }
    let i = eval::index(o).expect("an int");
    Ok(match name {
        "conjugate" => Obj::Int(i),
        "is_integer" => Obj::Bool(true),
        "as_integer_ratio" => pair(i, Int::ONE),
        "bit_length" => int(i.bit_length() as usize),
        "bit_count" => {
            let i = i.abs();
            int((0..i.bit_length()).filter(|&k| i.bit(k)).count())
        }
        _ => {
            let (length, order) = match args.pos.as_slice() {
                [] => (1, "big".into()),
                [Obj::Int(n)] => (byte_count(n), "big".into()),
                [Obj::Int(n), Obj::Str(order)] => (byte_count(n), order.to_string()),
                _ => return Err(args),
            };
            if !args.kw.is_empty() || !matches!(&*order, "big" | "little") {
                return Err(args);
            }
            if i.is_negative() {
                raise(
                    ErrorKind::OverflowError,
                    "can't convert negative int to unsigned",
                );
            }
            if i.bit_length() as usize > 8 * length {
                raise(ErrorKind::OverflowError, "int too big to convert");
            }
            let byte =
                |k: usize| (0..8).fold(0u8, |b, j| b | u8::from(i.bit((8 * k + j) as u64)) << j);
            let mut bytes: Vec<u8> = (0..length).map(byte).collect();
            if &*order == "big" {
                bytes.reverse();
            }
            Obj::Bytes(bytes.into())
        }
    })
}

/// `int.from_bytes(...)` and `float.fromhex(...)`.
pub(in crate::parsing) fn made_from(name: &str, args: &Args) -> Option<Obj> {
    if !args.kw.is_empty() {
        return None;
    }
    match (name, args.pos.as_slice()) {
        ("from_bytes", [Obj::Bytes(b), more @ ..]) => {
            let little = match more {
                [] => false,
                [Obj::Str(order)] if &**order == "big" => false,
                [Obj::Str(order)] if &**order == "little" => true,
                _ => return None,
            };
            let mut bytes = b.to_vec();
            if little {
                bytes.reverse();
            }
            let n = bytes
                .iter()
                .fold(Int::from(0), |n, b| (n << 8) + Int::from(i64::from(*b)));
            Some(Obj::Int(n))
        }
        ("fromhex", [Obj::Str(s)]) => {
            let t = s.trim().to_ascii_lowercase();
            let (negative, t) = match t.strip_prefix('-') {
                Some(t) => (true, t),
                None => (false, t.strip_prefix('+').unwrap_or(&t)),
            };
            let t = t.strip_prefix("0x").unwrap_or(t);
            let (digits, exp) = t.split_once('p').unwrap_or((t, "0"));
            let (whole, part) = digits.split_once('.').unwrap_or((digits, ""));
            let digits = format!("{whole}{part}");
            // (more digits would have to be rounded once)
            if digits.is_empty() || digits.len() > 14 {
                return None;
            }
            let man = u64::from_str_radix(&digits, 16)
                .ok()
                .filter(|m| *m < 1 << 53)?;
            let exp = exp.parse::<i32>().ok()? - 4 * part.len() as i32;
            if !(-1000..=900).contains(&exp) {
                return None;
            }
            let x = man as f64 * 2f64.powi(exp);
            Some(Obj::Float(if negative { -x } else { x }))
        }
        _ => None,
    }
}

/// `x >= 0` as `man * 2**exp`.
fn parts_of_float(x: f64) -> (u64, i32) {
    let bits = x.to_bits();
    let exp = (bits >> 52 & 0x7ff) as i32;
    let man = bits & ((1 << 52) - 1);
    match exp {
        0 => (man, -1074),
        _ => (man | 1 << 52, exp - 1075),
    }
}

/// `x.hex()`
fn float_hex(x: f64) -> String {
    let sign = if x.is_sign_negative() && !x.is_nan() {
        "-"
    } else {
        ""
    };
    if !x.is_finite() {
        return format!("{sign}{}", if x.is_nan() { "nan" } else { "inf" });
    }
    if x == 0.0 {
        return format!("{sign}0x0.0p+0");
    }
    let (man, exp) = parts_of_float(x.abs());
    let whole = man >> 52;
    format!(
        "{sign}0x{whole}.{:013x}p{:+}",
        man & ((1 << 52) - 1),
        exp + 52
    )
}

pub(in crate::parsing) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Inst(i) if i.is(super::warns::CIPHER) && name == "warn" => {
            let mut args = args;
            let [level] = args.bind(["stacklevel"], 0);
            let level = level.unwrap_or(Obj::Int(rsympy_num::Int::from(3)));
            let kw = vec![("stacklevel".to_string(), level)];
            super::warns::call("warnings.warn", Args::new(vec![o.clone()], kw))
        }
        Obj::List(l) if LIST.contains(&name) => Ok(list_method(l, name, args)),
        Obj::Dict(d) if DICT.contains(&name) => Ok(dict_method(d, name, args)),
        Obj::Bytes(b) if matches!(name, "decode" | "hex") => Ok(bytes_method(b, name, args)),
        Obj::Str(s) if STR.contains(&name) => Ok(str_method(s, name, args)),
        Obj::Set(v) if SET.contains(&name) => Ok(set_method(v, name, args)),
        Obj::Tuple(t) if TUPLE.contains(&name) => Ok(sequence_method(t, name, &args)),
        Obj::PyRange(..) if TUPLE.contains(&name) => {
            Ok(sequence_method(&dispatch::iterate(o), name, &args))
        }
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) if has_number_method(o, name) => {
            number_method(o, name, args)
        }
        Obj::Iter(it) if name == "skip" && it.skip() => Ok(Obj::None),
        Obj::Iter(_) if name == "__iter__" && args.pos.is_empty() => Ok(o.clone()),
        Obj::Iter(it) if name == "__next__" && args.pos.is_empty() => Ok(it
            .next()
            .unwrap_or_else(|| raise(ErrorKind::StopIteration, ""))),
        Obj::Iter(it) if name == "close" && args.pos.is_empty() && !it.builtin => {
            match crate::error::catch(|| it.resume(Resume::Close)) {
                Ok(Some(Some(_))) => {
                    raise(ErrorKind::RuntimeError, "generator ignored GeneratorExit")
                }
                Ok(Some(None)) => Ok(Obj::None),
                Ok(None) => Err(args),
                Err(e) if e.kind == super::GENERATOR_EXIT => Ok(Obj::None),
                Err(e) => crate::error::reraise(e),
            }
        }
        Obj::Iter(it) if matches!(name, "send" | "throw") && args.pos.len() == 1 => {
            let how = match (name, &args.pos[0]) {
                ("send", v) => Resume::Send(v.clone()),
                (_, Obj::Inst(e)) => {
                    let e = crate::error::catch(|| -> Obj { super::raise_object(e) });
                    Resume::Throw(e.expect_err("it raises"))
                }
                _ => return Err(args),
            };
            match it.resume(how) {
                Some(Some(v)) => Ok(v),
                Some(None) => raise(ErrorKind::StopIteration, ""),
                None => Err(args),
            }
        }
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
        ("index", [x, ends @ ..]) if ends.len() <= 2 => {
            let end = |i: usize, default: usize| match ends.get(i).map(eval::index) {
                None => default,
                Some(None) => {
                    type_error("slice indices must be integers or have an __index__ method")
                }
                Some(Some(i)) if i.is_negative() => {
                    (i.as_i64()).map_or(0, |i| (i + v.len() as i64).max(0) as usize)
                }
                Some(Some(i)) => i.as_i64().map_or(v.len(), |i| (i as usize).min(v.len())),
            };
            let (from, to) = (end(0, 0), end(1, v.len()));
            match (from..to).find(|i| py_eq(&v[*i], x)) {
                Some(i) => int(i),
                None => raise(ErrorKind::ValueError, "the item is not in the sequence"),
            }
        }
        _ => not_ported(format!("{name}() with these arguments")),
    }
}

/// The place an index means, of `len`.
fn place(i: &Obj, len: usize, what: &str) -> usize {
    let Some(i) = eval::index(i) else {
        type_error("indices must be integers or slices")
    };
    let i = i.as_i64().map(|i| if i < 0 { i + len as i64 } else { i });
    match i {
        Some(i) if (0..len as i64).contains(&i) => i as usize,
        _ if what == "pop" && len == 0 => raise(ErrorKind::IndexError, "pop from empty list"),
        _ => raise(ErrorKind::IndexError, format!("{what} index out of range")),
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
                [i] => place(i, len, "pop"),
                _ => place(&Obj::Int(Int::from(-1)), len, "pop"),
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

pub(super) fn dict_method(
    d: &Rc<RefCell<crate::parsing::pydict::PyDict>>,
    name: &str,
    mut args: Args,
) -> Obj {
    let find = |k: &Obj| {
        eval::check_hashable(k);
        d.borrow().position(k)
    };
    match (name, args.pos.as_slice()) {
        ("get", [k]) => find(k).map_or(Obj::None, |i| d.borrow()[i].1.clone()),
        ("get", [k, default]) => find(k).map_or(default.clone(), |i| d.borrow()[i].1.clone()),
        ("keys" | "values" | "items", []) => crate::parsing::core::views::of_dict(name, d),
        ("popitem", []) => match d.borrow_mut().pop_last() {
            Some((k, v)) => Obj::tuple(vec![k, v]),
            None => raise(ErrorKind::KeyError, "popitem(): dictionary is empty"),
        },
        ("setdefault", [k, rest @ ..]) if rest.len() < 2 => match find(k) {
            Some(i) => d.borrow()[i].1.clone(),
            None => {
                let v = rest.first().cloned().unwrap_or(Obj::None);
                d.borrow_mut().push_new(k.clone(), v.clone());
                v
            }
        },
        ("update", rest @ ([] | [_])) => {
            let mut more = match rest {
                [Obj::Dict(o)] => o.borrow().clone(),
                [] => vec![].into(),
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

pub(super) fn put(d: &RefCell<crate::parsing::pydict::PyDict>, k: &Obj, v: Obj) {
    eval::check_hashable(k);
    let at = d.borrow().position(k);
    match at {
        Some(i) => d.borrow_mut().set_value(i, v),
        None => d.borrow_mut().push_new(k.clone(), v),
    }
}

/// `o[index] = v`.
pub(in crate::parsing) fn set_item(o: &Obj, index: &Obj, v: Obj) {
    match o {
        Obj::List(l) if let Obj::Slice(s) = index => {
            let new: Vec<Obj> = items(&v).collect();
            let len = l.borrow().len();
            let places: Vec<usize> = eval::slice_places(s, len).collect();
            let step = eval::index(&s.2).map_or(Some(1), |i| i.as_i64());
            if step == Some(1) {
                // (where an empty slice stands)
                let at = eval::slice_start(s, len);
                l.borrow_mut().splice(at..at + places.len(), new);
            } else if places.len() == new.len() {
                let mut l = l.borrow_mut();
                for (i, v) in places.into_iter().zip(new) {
                    l[i] = v;
                }
            } else {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "attempt to assign sequence of size {} to extended slice of size {}",
                        new.len(),
                        places.len()
                    ),
                );
            }
        }
        Obj::List(l) => {
            let at = place(index, l.borrow().len(), "list assignment");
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
pub(in crate::parsing) fn delete_item(o: &Obj, index: &Obj) {
    match o {
        Obj::List(l) if let Obj::Slice(s) = index => {
            let mut places: Vec<usize> = eval::slice_places(s, l.borrow().len()).collect();
            places.sort_unstable();
            let mut at = 0;
            l.borrow_mut().retain(|_| {
                at += 1;
                places.binary_search(&(at - 1)).is_err()
            });
        }
        Obj::List(l) => {
            let at = place(index, l.borrow().len(), "list assignment");
            l.borrow_mut().remove(at);
        }
        Obj::Dict(d) => {
            let at = d.borrow().position(index);
            match at {
                Some(i) => drop(d.borrow_mut().remove(i)),
                None => raise(ErrorKind::KeyError, format!("{index:?}")),
            }
        }
        Obj::Py(o) => o.delete_item(index),
        Obj::Entry(_) if crate::parsing::objects::involved(o) => {
            dispatch::method(o, "__delitem__", vec![index.clone()], vec![]);
        }
        o if classes::special(o, "__delitem__", vec![index.clone()]).is_some() => {}
        o => not_ported(format!("deleting an item of a {}", type_name(o))),
    }
}

/// The methods that make a new set. (One that changes a set is not ported:
/// [`Obj::Set`] cannot be changed.)
/// The items that `v.name(items)` asks for their hash: these methods stop
/// as soon as they know the answer.
fn looked_at(v: &PySet, name: &str, mut items: Vec<Obj>) -> Vec<Obj> {
    let has = |x: &Obj| !matches!(x, Obj::List(_) | Obj::Dict(_) | Obj::Set(_)) && v.has(x);
    let last = match name {
        "isdisjoint" => items.iter().position(has),
        "issuperset" => items.iter().position(|x| !has(x)),
        "intersection" | "intersection_update" => {
            let mut found: Vec<Obj> = vec![];
            items.iter().position(|x| {
                if has(x) && !found.iter().any(|y| eval::py_eq(x, y)) {
                    found.push(x.clone());
                }
                !found.is_empty() && found.len() == v.len()
            })
        }
        _ => None,
    };
    if let Some(i) = last {
        items.truncate(i + 1);
    }
    items
}

fn set_method(v: &PySet, name: &str, args: Args) -> Obj {
    args.no_more_keywords();
    let one = || match args.pos.as_slice() {
        [x] => {
            let x = match name {
                "add" => std::borrow::Cow::Borrowed(x),
                _ => eval::as_key(x),
            };
            eval::check_hashable(&x);
            x
        }
        all => type_error(format!(
            "set.{name}() takes exactly one argument ({} given)",
            all.len()
        )),
    };
    match name {
        "add" => {
            v.add(one().into_owned());
            return Obj::None;
        }
        "discard" => {
            v.discard(&one());
            return Obj::None;
        }
        "remove" => {
            if !v.discard(&one()) {
                raise(ErrorKind::KeyError, text(&args.pos[0], "repr"));
            }
            return Obj::None;
        }
        "clear" | "copy" | "pop" if !args.pos.is_empty() => type_error(format!(
            "set.{name}() takes no arguments ({} given)",
            args.pos.len()
        )),
        "clear" => {
            v.clear();
            return Obj::None;
        }
        "copy" => return Obj::Set(v.copy()),
        "pop" => {
            let Some(x) = v.first() else {
                raise(ErrorKind::KeyError, "'pop from an empty set'");
            };
            if v.len() > 1 {
                needs_set_order("set.pop(): Python's set order");
            }
            let x = x.clone();
            v.discard(&x);
            return x;
        }
        _ => {}
    }
    let others: Vec<PySet> = (args.pos.iter())
        .map(|o| match o {
            Obj::Set(w) | Obj::FrozenSet(w) => w.clone(),
            o => match eval::new_set(looked_at(v, name, dispatch::iterate(o))) {
                Obj::Set(w) => w,
                _ => unreachable!("a set"),
            },
        })
        .collect();
    let in_all = |x: &Obj| others.iter().all(|w| w.has(x));
    let in_one = |x: &Obj| others.iter().any(|w| w.has(x));
    let keep =
        |f: &dyn Fn(&Obj) -> bool| -> Vec<Obj> { v.iter().filter(|x| f(x)).cloned().collect() };
    let only_one = || match others.as_slice() {
        [w] => w,
        _ => type_error(format!(
            "set.{name}() takes exactly one argument ({} given)",
            others.len()
        )),
    };
    let replaced = |items: Vec<Obj>| {
        v.clear();
        items.into_iter().for_each(|x| v.add(x));
        Obj::None
    };
    match name {
        "union" => {
            let all = v.copy();
            others
                .iter()
                .flat_map(PySet::iter)
                .for_each(|x| all.add(x.clone()));
            Obj::Set(all)
        }
        "update" => {
            let new: Vec<Obj> = others.iter().flat_map(PySet::iter).cloned().collect();
            new.into_iter().for_each(|x| v.add(x));
            Obj::None
        }
        "intersection" => Obj::Set(keep(&in_all).into()),
        "difference" => Obj::Set(keep(&|x| !in_one(x)).into()),
        "intersection_update" => replaced(keep(&in_all)),
        "difference_update" => replaced(keep(&|x| !in_one(x))),
        "symmetric_difference" | "symmetric_difference_update" => {
            let w = only_one();
            let mut all = keep(&|x| !w.has(x));
            all.extend(w.iter().filter(|x| !v.has(x)).cloned());
            match name {
                "symmetric_difference" => Obj::Set(all.into()),
                _ => replaced(all),
            }
        }
        "issubset" => {
            let w = only_one();
            Obj::Bool(v.iter().all(|x| w.has(x)))
        }
        "issuperset" => Obj::Bool(only_one().iter().all(|x| v.has(x))),
        "isdisjoint" => {
            let w = only_one();
            Obj::Bool(!v.iter().any(|x| w.has(x)))
        }
        _ => not_ported(format!("set.{name}()")),
    }
}

/// `table[ord(c)]` for `str.translate`; `None` if it is not there.
fn in_table(table: &Obj, c: char) -> Option<Obj> {
    let key = int(c as usize);
    match table {
        Obj::Dict(d) => d.borrow().get_key(&key).cloned(),
        o => not_ported(format!("str.translate with a {}", type_name(o))),
    }
}

/// `str.maketrans(...)`.
pub(super) fn make_translation(args: &[Obj]) -> Obj {
    let chars = |o: &Obj| match o {
        Obj::Str(s) => s.chars().map(|c| int(c as usize)).collect::<Vec<_>>(),
        o => type_error(format!("a string is needed, not a {}", type_name(o))),
    };
    let mut pairs = match args {
        [Obj::Dict(d)] => {
            let d = d.borrow();
            let key = |k: &Obj| match k {
                Obj::Str(_) => match chars(k).as_slice() {
                    [c] => c.clone(),
                    _ => raise(
                        ErrorKind::ValueError,
                        "string keys in translate table must be of length 1",
                    ),
                },
                k => k.clone(),
            };
            d.iter().map(|(k, v)| (key(k), v.clone())).collect()
        }
        [a, b, ..] => {
            let (a, b) = (chars(a), chars(b));
            if a.len() != b.len() {
                raise(
                    ErrorKind::ValueError,
                    "the first two maketrans arguments must have equal length",
                );
            }
            a.into_iter().zip(b).collect::<Vec<_>>()
        }
        _ => type_error("if you give only one argument to maketrans it must be a dict"),
    };
    if let [_, _, gone] = args {
        pairs.extend(chars(gone).into_iter().map(|c| (c, Obj::None)));
    }
    eval::new_dict(pairs)
}

/// `s.encode(encoding)`.
fn encode(s: &str, mut args: Args) -> Obj {
    let [encoding, errors] = args.bind(["encoding", "errors"], 0);
    let encoding = match (&encoding, errors) {
        (None, None) => "utf-8".to_string(),
        (Some(Obj::Str(e)), None) => e.to_ascii_lowercase().replace('_', "-"),
        _ => not_ported("str.encode() with these arguments"),
    };
    match encoding.as_str() {
        "utf-8" | "utf8" => {}
        "ascii" | "us-ascii" => {
            if let Some(at) = s.chars().position(|c| !c.is_ascii()) {
                let bad: Vec<char> = s.chars().skip(at).take_while(|c| !c.is_ascii()).collect();
                let what = match (bad.as_slice(), at + bad.len() - 1) {
                    ([c], _) => match u32::from(*c) {
                        n @ 0..=0xff => format!("character '\\x{n:02x}' in position {at}"),
                        n @ 0..=0xffff => format!("character '\\u{n:04x}' in position {at}"),
                        n => format!("character '\\U{n:08x}' in position {at}"),
                    },
                    (_, last) => format!("characters in position {at}-{last}"),
                };
                raise(
                    ErrorKind::UnicodeEncodeError,
                    format!("'ascii' codec can't encode {what}: ordinal not in range(128)"),
                );
            }
        }
        _ => not_ported("this encoding"),
    }
    Obj::Bytes(s.as_bytes().into())
}

fn bytes_method(b: &[u8], name: &str, args: Args) -> Obj {
    if name == "hex" && args.pos.is_empty() && args.kw.is_empty() {
        return Obj::str(&b.iter().map(|b| format!("{b:02x}")).collect::<String>());
    }
    let encoding = match (args.pos.as_slice(), args.kw.is_empty()) {
        ([], true) => "utf-8".to_string(),
        ([Obj::Str(e)], true) => e.to_lowercase().replace('_', "-"),
        _ => not_ported(format!("bytes.{name} with these arguments")),
    };
    if name != "decode" || !matches!(&*encoding, "utf-8" | "utf8" | "ascii") {
        not_ported(format!("bytes.{name} with these arguments"));
    }
    match std::str::from_utf8(b) {
        Ok(s) if encoding != "ascii" || s.is_ascii() => Obj::str(s),
        _ => not_ported("bytes that this encoding cannot have made"),
    }
}

/// Whether the letters of `s` are of scripts where Rust and Python have the
/// same rules for upper and lower case: a letter of one case has one of the
/// other (but `'ß'`).
fn simple(s: &str) -> bool {
    s.is_ascii()
        || s.chars().all(|c| {
            c.is_ascii()
                || matches!(c, 'À'..='ń' | 'Ņ'..='ň' | 'Ŋ'..='ž' | 'Α'..='Ρ' | 'Σ'..='Ϋ')
                    && c != 'İ'
                    && c != 'ı'
                || matches!(c, 'ά'..='ί' | 'α'..='ρ' | 'σ'..='ώ' | 'Ѐ'..='ҁ')
        })
}

fn is_cased(c: char) -> bool {
    c.is_uppercase() || c.is_lowercase()
}

/// `s.splitlines(keep)`
fn lines(s: &str, keep: bool) -> Vec<&str> {
    let ends = |c: char| matches!(c, '\n'..='\r' | '\u{1c}'..='\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}');
    let mut lines = vec![];
    let mut rest = s;
    while let Some(at) = rest.find(ends) {
        let end = match &rest[at..] {
            t if t.starts_with("\r\n") => at + 2,
            t => at + t.chars().next().map_or(0, char::len_utf8),
        };
        lines.push(&rest[..if keep { end } else { at }]);
        rest = &rest[end..];
    }
    if !rest.is_empty() {
        lines.push(rest);
    }
    lines
}

fn str_method(s: &Rc<str>, name: &str, args: Args) -> Obj {
    if name == "format" {
        return format(s, &args);
    }
    if name == "encode" {
        return encode(s, args);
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
            let gaps = parts.len().saturating_mul(s.len());
            room(
                parts
                    .iter()
                    .map(|t| t.len())
                    .sum::<usize>()
                    .saturating_add(gaps),
            );
            Obj::str(&parts.join(&**s))
        }
        ("swapcase", []) if simple(s) => {
            let mut out = String::new();
            for c in s.chars() {
                match c.is_uppercase() {
                    true => out.extend(c.to_lowercase()),
                    false => out.extend(c.to_uppercase()),
                }
            }
            Obj::str(&out)
        }
        ("casefold", []) if simple(s) => Obj::str(&s.to_lowercase().replace('ß', "ss")),
        ("isprintable", []) => Obj::Bool(s.chars().all(crate::parsing::pyrepr::isprintable)),
        ("isascii", []) => Obj::Bool(s.is_ascii()),
        ("isidentifier", []) => {
            let mut c = s.chars();
            let first = c.next().is_some_and(crate::parsing::pyrepr::is_xid_start);
            Obj::Bool(first && c.all(crate::parsing::pyrepr::is_xid_continue))
        }
        ("isdecimal" | "isnumeric", []) if simple(s) => {
            Obj::Bool(!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        }
        ("removeprefix", [t]) => {
            let t = str_arg(t);
            Obj::str(s.strip_prefix(&*t).unwrap_or(s))
        }
        ("removesuffix", [t]) => {
            let t = str_arg(t);
            Obj::str(s.strip_suffix(&*t).unwrap_or(s))
        }
        ("rpartition", [sep]) => {
            let sep = str_arg(sep);
            if sep.is_empty() {
                raise(ErrorKind::ValueError, "empty separator");
            }
            let (a, b, c) = match s.rsplit_once(&*sep) {
                Some((a, c)) => (a, &*sep, c),
                None => ("", "", &**s),
            };
            Obj::tuple(vec![Obj::str(a), Obj::str(b), Obj::str(c)])
        }
        ("expandtabs", [] | [_]) => {
            let size = args
                .pos
                .first()
                .map_or(Some(8), |o| eval::index(o).and_then(|i| i.as_usize()));
            let size = size.unwrap_or(0);
            let (mut out, mut column) = (String::new(), 0);
            for c in s.chars() {
                match c {
                    '\t' => {
                        let n = if size == 0 { 0 } else { size - column % size };
                        room(out.len().saturating_add(n));
                        out.extend(std::iter::repeat_n(' ', n));
                        column += n;
                    }
                    c => {
                        out.push(c);
                        column = if matches!(c, '\n' | '\r') {
                            0
                        } else {
                            column + 1
                        };
                    }
                }
            }
            Obj::str(&out)
        }
        ("translate", [table]) => {
            let mut out = String::new();
            for c in s.chars() {
                room(out.len());
                match in_table(table, c) {
                    None => out.push(c),
                    Some(Obj::None) => {}
                    Some(Obj::Str(t)) => out += &t,
                    Some(o) => out.push(
                        eval::index(&o)
                            .and_then(|i| i.as_usize())
                            .and_then(|i| char::from_u32(u32::try_from(i).ok()?))
                            .unwrap_or_else(|| {
                                type_error("character mapping must return integer, None or str")
                            }),
                    ),
                }
            }
            Obj::str(&out)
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
        ("replace", [a, b]) => {
            let (a, b) = (str_arg(a), str_arg(b));
            if b.len() > a.len() {
                room(s.matches(&*a).count().saturating_mul(b.len()));
            }
            Obj::str(&s.replace(&*a, &b))
        }
        ("replace", [a, b, n]) => {
            let n = eval::index(n).unwrap_or_else(|| type_error("an integer is needed"));
            let n = if n.is_negative() { None } else { n.as_usize() };
            let (a, b, n) = (str_arg(a), str_arg(b), n.unwrap_or(usize::MAX));
            if b.len() > a.len() {
                room(s.matches(&*a).count().min(n).saturating_mul(b.len()));
            }
            Obj::str(&s.replacen(&*a, &b, n))
        }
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
        ("split", [sep]) if !matches!(sep, Obj::None) => match &*str_arg(sep) {
            "" => raise(ErrorKind::ValueError, "empty separator"),
            sep => strs(s.split(sep).collect()),
        },
        ("split" | "rsplit", [sep, max]) if !matches!(sep, Obj::None) => {
            let sep = str_arg(sep);
            if sep.is_empty() {
                raise(ErrorKind::ValueError, "empty separator");
            }
            let max = eval::index(max).unwrap_or_else(|| type_error("an integer is needed"));
            let max = if max.is_negative() {
                None
            } else {
                max.as_usize()
            };
            let parts = max.unwrap_or(usize::MAX - 1).saturating_add(1);
            strs(if name == "split" {
                s.splitn(parts, &*sep).collect()
            } else {
                let mut v: Vec<&str> = s.rsplitn(parts, &*sep).collect();
                v.reverse();
                v
            })
        }
        ("split" | "rsplit", [Obj::None]) | ("rsplit", []) => {
            strs(s.split(whitespace).filter(|t| !t.is_empty()).collect())
        }
        ("split" | "rsplit", [Obj::None, max]) => {
            let max = eval::index(max).unwrap_or_else(|| type_error("an integer is needed"));
            let max = max.as_usize().unwrap_or(usize::MAX);
            let mut rest = s.trim_matches(whitespace);
            // (the blanks at the far end stay when `max` ends it)
            let (near, far) = match name {
                "split" => (s.trim_start_matches(whitespace), true),
                _ => (s.trim_end_matches(whitespace), false),
            };
            let mut parts = vec![];
            while parts.len() < max && !rest.is_empty() {
                let cut = match far {
                    true => rest.split_once(whitespace),
                    false => rest.rsplit_once(whitespace).map(|(a, b)| (b, a)),
                };
                let Some((part, more)) = cut else {
                    parts.push(rest);
                    rest = "";
                    break;
                };
                parts.push(part);
                rest = more.trim_matches(whitespace);
            }
            if !rest.is_empty() {
                // (`rest` is a part of `near`, up to its end)
                let at = rest.as_ptr() as usize - near.as_ptr() as usize;
                parts.push(match far {
                    true => &near[at..],
                    false => &near[..at + rest.len()],
                });
            }
            if !far {
                parts.reverse();
            }
            strs(parts)
        }
        ("rsplit", [sep]) if !str_arg(sep).is_empty() => strs(s.split(&*str_arg(sep)).collect()),
        ("upper", []) => Obj::str(&s.to_uppercase()),
        ("lower", []) => Obj::str(&s.to_lowercase()),
        ("isdigit", []) => {
            Obj::Bool(!s.is_empty() && s.chars().all(crate::parsing::pyrepr::isdigit))
        }
        ("isalpha", []) if simple(s) => {
            Obj::Bool(!s.is_empty() && s.chars().all(char::is_alphabetic))
        }
        ("find" | "index" | "rfind" | "rindex" | "count", [t, more @ ..]) if more.len() <= 2 => {
            // (where each character begins)
            let at: Vec<usize> = s.char_indices().map(|(i, _)| i).chain([s.len()]).collect();
            let size = at.len() - 1;
            // (a place counts from the end when it is negative)
            let place = |o: Option<&Obj>, default: usize| match o {
                None | Some(Obj::None) => default,
                Some(o) => {
                    let i = eval::index(o).unwrap_or_else(|| {
                        type_error(
                            "slice indices must be integers or None or have an __index__ method",
                        )
                    });
                    let i = if i.is_negative() {
                        &i + &Int::from(size as i64)
                    } else {
                        i
                    };
                    if i.is_negative() {
                        0
                    } else {
                        i.as_usize().unwrap_or(usize::MAX)
                    }
                }
            };
            let start = place(more.first(), 0);
            let end = place(more.get(1), size).min(size);
            let t = str_arg(t);
            let part = (start <= end).then(|| &s[at[start]..at[end]]);
            if name == "count" {
                return int(match part {
                    Some(p) if t.is_empty() => p.chars().count() + 1,
                    Some(p) => p.matches(&*t).count(),
                    None => 0,
                });
            }
            let found = part.and_then(|p| match name {
                "find" | "index" => p.find(&*t),
                _ => p.rfind(&*t),
            });
            match found {
                Some(i) => int(at.partition_point(|a| *a < at[start] + i)),
                None if name.ends_with("index") => {
                    raise(ErrorKind::ValueError, "substring not found")
                }
                None => Obj::Int(Int::from(-1)),
            }
        }
        ("maketrans", _) => make_translation(&args.pos),
        ("capitalize" | "title", []) if simple(s) => {
            let mut inside = false;
            let mut out = String::new();
            for c in s.chars() {
                match c {
                    c if inside => out.extend(c.to_lowercase()),
                    'ß' => out += "Ss",
                    c => out.extend(c.to_uppercase()),
                }
                inside = name == "capitalize" || is_cased(c);
            }
            Obj::str(&out)
        }
        ("istitle", []) if simple(s) => {
            // (an upper case letter begins each word, and nothing else)
            let (mut inside, mut any, mut right) = (false, false, true);
            for c in s.chars() {
                right &= !(c.is_uppercase() && inside || c.is_lowercase() && !inside);
                inside = is_cased(c);
                any |= inside;
            }
            Obj::Bool(right && any)
        }
        ("islower" | "isupper", []) if simple(s) => {
            let (lower, upper) = (
                s.chars().any(char::is_lowercase),
                s.chars().any(char::is_uppercase),
            );
            Obj::Bool(lower != upper && lower == (name == "islower"))
        }
        ("isalnum", []) if simple(s) => {
            let is = |c: char| c.is_alphabetic() || c.is_ascii_digit();
            Obj::Bool(!s.is_empty() && s.chars().all(is))
        }
        ("isspace", []) => Obj::Bool(!s.is_empty() && s.chars().all(whitespace)),
        ("ljust" | "rjust" | "center", [width, fill @ ..]) if fill.len() <= 1 => {
            let fill = fill.first().map_or(Rc::from(" "), str_arg);
            if fill.chars().count() != 1 {
                type_error("The fill character must be exactly one character long");
            }
            let width = eval::index(width).unwrap_or_else(|| type_error("an integer is needed"));
            let width = if width.is_negative() {
                0
            } else {
                width.as_usize().unwrap_or(usize::MAX)
            };
            let more = width.saturating_sub(s.chars().count());
            room(more.saturating_mul(fill.len()));
            let left = match name {
                "ljust" => 0,
                "rjust" => more,
                // (as `unicode.center` rounds)
                _ => more / 2 + (more & width & 1),
            };
            Obj::str(&format!(
                "{}{s}{}",
                fill.repeat(left),
                fill.repeat(more - left)
            ))
        }
        ("zfill", [width]) => {
            let width = eval::index(width).unwrap_or_else(|| type_error("an integer is needed"));
            let more = width
                .as_usize()
                .unwrap_or(if width.is_negative() { 0 } else { usize::MAX })
                .saturating_sub(s.chars().count());
            room(more);
            let sign = usize::from(s.starts_with(['+', '-']));
            Obj::str(&format!("{}{}{}", &s[..sign], "0".repeat(more), &s[sign..]))
        }
        ("splitlines", keep @ ([] | [_])) => {
            let keep = keep.first().is_some_and(Obj::truthy);
            strs(lines(s, keep))
        }
        ("partition", [sep]) => {
            let sep = str_arg(sep);
            if sep.is_empty() {
                raise(ErrorKind::ValueError, "empty separator");
            }
            let (a, b, c) = match s.split_once(&*sep) {
                Some((a, c)) => (a, &*sep, c),
                None => (&**s, "", ""),
            };
            Obj::tuple(vec![Obj::str(a), Obj::str(b), Obj::str(c)])
        }
        _ => not_ported(format!("str.{name}() with these arguments")),
    }
}

/// What `.name` and `[key]` behind the name of a field give.
fn field_of(mut v: Obj, mut path: &str, whole: &str) -> Obj {
    while !path.is_empty() {
        if let Some(rest) = path.strip_prefix('.') {
            let end = rest.find(['.', '[']).unwrap_or(rest.len());
            v = members::attribute(&v, &rest[..end]);
            path = &rest[end..];
        } else {
            let Some((key, rest)) = path[1..].split_once(']') else {
                raise(ErrorKind::ValueError, "expected '}' before end of string");
            };
            if !path.starts_with('[') || key.is_empty() {
                not_ported(format!("the field {whole} in str.format()"));
            }
            let key = key.parse().map_or_else(|_| Obj::str(key), Obj::Int);
            v = eval::subscript(&v, &key);
            path = rest;
        }
    }
    v
}

/// `s.format(*args, **kwargs)`.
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
                // (the format can have fields itself)
                let mut depth = 1;
                let field: String = (chars.by_ref())
                    .take_while(|c| {
                        depth += i32::from(*c == '{') - i32::from(*c == '}');
                        depth > 0
                    })
                    .collect();
                if depth > 0 {
                    raise(ErrorKind::ValueError, "expected '}' before end of string");
                }
                let (field, spec) = field.split_once(':').unwrap_or((&field, ""));
                let (field, conversion) = match field.split_once('!') {
                    Some((f, c)) => (f, c.chars().next()),
                    None => (field, None),
                };
                let whole = field;
                let (field, inner) = field.split_at(field.find(['.', '[']).unwrap_or(field.len()));
                let v = if field.is_empty() {
                    next += 1;
                    args.pos.get(next - 1).cloned()
                } else if let Ok(i) = field.parse::<usize>() {
                    args.pos.get(i).cloned()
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
                let v = field_of(v, inner, whole);
                let spec = match spec.contains('{') {
                    false => spec.to_string(),
                    true => {
                        let mut names = args.clone();
                        names.pos.drain(..next.min(names.pos.len()));
                        next += spec.matches("{}").count() + spec.matches("{:").count();
                        match format(spec, &names) {
                            Obj::Str(s) => s.to_string(),
                            _ => unreachable!("a text"),
                        }
                    }
                };
                out += &format_value(&v, conversion, &spec);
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

/// The `length` of `int.to_bytes`.
fn byte_count(n: &Int) -> usize {
    if n.is_negative() {
        raise(
            ErrorKind::ValueError,
            "length argument must be non-negative",
        );
    }
    crate::py::repeats(n)
}
