//! The objects that `oracle/suite/codec.py` writes, for the suite and for
//! `examples/ask.rs`.

use std::rc::Rc;

use rsympy::core::kind::Kind;
use rsympy::core::parsing::{self, Obj, dispatch, ext, instance, matobj};
use rsympy::core::{ctx, testing};
use serde_json::Value as Json;

pub const SUBS_SET: &str = "sympy.series.gruntz.SubsSet";

pub fn unported(what: impl std::fmt::Display) -> ! {
    rsympy::core::error::not_ported(what.to_string())
}

/// The object of a recorded value. Making it is no Python call.
pub fn decode(j: &Json) -> Obj {
    ctx::without_warnings(|| decode_value(j))
}

fn decode_value(j: &Json) -> Obj {
    let (tag, v) = j
        .as_object()
        .and_then(|o| o.iter().next())
        .expect("a tagged value");
    let text = || v.as_str().expect("text");
    let items = || v.as_array().expect("a list").iter().map(decode).collect();
    match tag.as_str() {
        "expr" => {
            let text = text();
            if text.contains("_(") || instance::is_instance(text) {
                return testing::parse_object(text);
            }
            // Function('f'), not applied
            if let Some(f) = text
                .starts_with("Function(")
                .then(|| testing::parse_function(text))
                .flatten()
            {
                return Obj::UndefFunction(f);
            }
            if text.starts_with("Basic(") || text.starts_with("Subs(") {
                // (which may hold a Python number, or a function class)
                return testing::parse_object(text);
            }
            Obj::Expr(testing::parse(text))
        }
        "bool" => Obj::Bool(v.as_bool().expect("bool")),
        "none" => Obj::None,
        "int" => Obj::Int(text().parse().expect("an int")),
        "float" => Obj::Float(float(text())),
        "complex" => Obj::Complex(
            float(v[0].as_str().expect("text")),
            float(v[1].as_str().expect("text")),
        ),
        "str" => Obj::str(text()),
        "file" => Obj::TextFile(Rc::new(std::cell::RefCell::new(text().to_string()))),
        "tuple" => Obj::tuple(items()),
        "list" => Obj::list(items()),
        "set" => Obj::Set(Rc::new(items())),
        "dict" => Obj::Dict(Rc::new(std::cell::RefCell::new(
            v.as_array()
                .expect("pairs")
                .iter()
                .map(|kv| (decode(&kv[0]), decode(&kv[1])))
                .collect(),
        ))),
        "slice" => Obj::Slice(Rc::new((decode(&v[0]), decode(&v[1]), decode(&v[2])))),
        "global" if text().ends_with("Kind") && kind_from(text()).is_some() => {
            Obj::Kind(Rc::new(kind_from(text()).expect("one")))
        }
        "obj"
            if v[0].as_str().expect("a type").starts_with("sympy.")
                && kind_from(v[1].as_str().expect("text")).is_some() =>
        {
            Obj::Kind(Rc::new(
                kind_from(v[1].as_str().expect("text")).expect("one"),
            ))
        }
        "class" => dispatch::object(text(), true),
        "global" => dispatch::object(text(), false),
        "fset" => Obj::FrozenSet(Rc::new(items())),
        "bytes" => unported("bytes"),
        "obj" if v[0] == SUBS_SET => {
            let text = v[1].as_str().expect("text");
            Obj::SubsSet(Rc::new(testing::parse_subs_set(text)))
        }
        "obj"
            if v[0]
                .as_str()
                .expect("a type")
                .starts_with("sympy.matrices.")
                && v[1].as_str().expect("text").starts_with("Mutable") =>
        {
            matobj::wrap(testing::parse_matrix(v[1].as_str().expect("text")))
        }
        "obj" if v[0] == "mpmath" => testing::parse_object(v[1].as_str().expect("text")),
        "obj" if v[0] == "builtins.range" => range(v[1].as_str().expect("text")),
        "obj" => ext::read_object(v[0].as_str().expect("a type"), v[1].as_str().expect("text"))
            // (its value at 53 bits is what tells here)
            .or_else(|| (v[1] == "mpmath_('pi')").then(|| testing::parse_object(MPMATH_PI)))
            .or_else(|| printer(v))
            .or_else(|| testing::parse_obj(v[1].as_str()?))
            .unwrap_or_else(|| match v[1].as_str().expect("a text") {
                text if instance::is_instance(text)
                    || [
                        "PyFunction_(",
                        "Closure_(",
                        "Method_(",
                        "mpmatrix_(",
                        "Pattern_(",
                        "Keys_(",
                        "Values_(",
                        "ItemsView_(",
                        "Callable_(",
                    ]
                    .iter()
                    .any(|p| text.starts_with(p)) =>
                {
                    testing::parse_object(text)
                }
                text if instance::is_instance(text) => testing::parse_object(text),
                _ => unported(format!("objects of {}", v[0].as_str().expect("a type"))),
            }),
        _ => panic!("unknown value tag {tag}"),
    }
}

/// `mpmath.pi + 0`.
const MPMATH_PI: &str = "mpf_((0, 884279719003555, -48, 50))";

/// The dict that the attribute `name` of an object is, in the object's text.
fn attribute<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let mark = format!("'{name}': {{");
    dict_from(&text[text.find(&mark)? + mark.len() - 1..])
}

/// The first dict in the text.
fn dict_from(text: &str) -> Option<&str> {
    let start = text.find('{')?;
    let (mut depth, mut quote, mut escaped) = (0, None, false);
    let end = text[start..].char_indices().find_map(|(i, c)| {
        match (quote, c) {
            (Some(_), _) if escaped => escaped = false,
            (Some(_), '\\') => escaped = true,
            (Some(q), c) if q == c => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') => quote = Some(c),
            (None, '{') => depth += 1,
            (None, '}') => depth -= 1,
            _ => {}
        }
        (depth == 0).then_some(start + i + 1)
    })?;
    Some(&text[start..end])
}

/// The text of the class in that of an object of a class derived in Python:
/// `New_(1, PyClass_(...), ...)`.
fn python_class(text: &str) -> Option<&str> {
    let start = text.find("PyClass_(")?;
    let (mut depth, mut quote, mut escaped) = (0, None, false);
    let end = text[start..].char_indices().find_map(|(i, c)| {
        match (quote, c) {
            (Some(_), _) if escaped => escaped = false,
            (Some(_), '\\') => escaped = true,
            (Some(q), c) if q == c => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') => quote = Some(c),
            (None, '(') => depth += 1,
            (None, ')') => {
                depth -= 1;
                return (depth == 0).then_some(start + i + 1);
            }
            _ => {}
        }
        None
    })?;
    Some(&text[start..end])
}

/// A recorded code printer, by its settings and what printing has changed:
/// what else it holds follows from the settings.
pub fn printer(v: &Json) -> Option<Obj> {
    let target = v[0].as_str().expect("a type");
    let text = v[1].as_str().expect("text");
    // (an object of a class that the test derives)
    let derived = target.starts_with("test.") && text.contains("'_settings': {");
    let known = target.starts_with("sympy.printing.")
        || target.starts_with("sympy.physics.vector.printing.") && target.ends_with("Printer");
    if !known && !derived {
        return None;
    }
    let settings = attribute(text, "_settings")?;
    if settings.contains("New_(") || settings.contains("Ref_(") {
        return None;
    }
    // (the constructor takes these out of the settings)
    if let Some(aliases) = attribute(text, "type_aliases") {
        const DEFAULT: [&str; 5] = ["real", "float64", "complex", "complex128", "integer"];
        const FORTRAN: &str = "sympy.printing.fortran.FCodePrinter";
        let fortran = target == FORTRAN || derived && python_class(text)?.contains(FORTRAN);
        let integer = if fortran { "int32" } else { "intc" };
        let default = |n: &str| DEFAULT.contains(&n) || n == integer;
        let mut names = aliases.split("'text': '").skip(1);
        if !names.all(|n| default(n.split('\'').next().unwrap_or_default())) {
            return None;
        }
    }
    // (what it is without being given)
    let settings = settings.replace(", 'dereference': Set_([])", "");
    let settings = parsing::parse_expr_with(&settings, None, &[], None, true);
    if let Obj::Dict(d) = &settings {
        // (what `LatexPrinter` works out from the others)
        const MADE: [&str; 4] = [
            "mul_symbol_latex",
            "mul_symbol_latex_numbers",
            "imaginary_unit_latex",
            "diff_operator_latex",
        ];
        let made = |k: &Obj| matches!(k, Obj::Str(s) if MADE.contains(&&**s));
        d.borrow_mut().retain(|(k, _)| !made(k));
    }
    let class = match derived {
        true => testing::parse_object(python_class(text)?),
        false => dispatch::object(target, true),
    };
    let Obj::Printer(p) = dispatch::call(&class, vec![settings], vec![]) else {
        return None;
    };
    if let Some(mangled) = attribute(text, "mangled_symbols") {
        if mangled.contains("New_(") || mangled.contains("Ref_(") {
            return None;
        }
        let Obj::Dict(d) = parsing::parse_expr_with(mangled, None, &[], None, true) else {
            return None;
        };
        let pair = |(k, v): &(Obj, Obj)| Some((k.as_expr()?.clone(), v.as_expr()?.clone()));
        *p.mangled.borrow_mut() = d.borrow().iter().map(pair).collect::<Option<_>>()?;
    }
    const MODULES: &str = "'module_imports': New_(";
    if let Some((_, rest)) = text.split_once(MODULES)
        && let Some(modules) = dict_from(rest)
    {
        let Obj::Dict(d) = testing::parse_object(modules) else {
            return None;
        };
        p.module_imports().swap(&d);
    }
    for name in ["headers", "libraries", "macros"] {
        if let Some((_, words)) = text.split_once(&format!("'{name}': Set_([")) {
            let words = words.split("])").next().unwrap_or_default().split('\'');
            let words: Vec<Obj> = words.skip(1).step_by(2).map(Obj::str).collect();
            if !words.is_empty() {
                p.set(name, Obj::Set(Rc::new(words)));
            }
        }
    }
    // (what tests set, for older versions of the printers)
    for name in ["_not_c", "_not_r"] {
        if text.contains(&format!("'{name}': Set_([])")) {
            p.set(name, Obj::Set(Rc::default()));
        }
    }
    // (the only one whose words are its own, not the class's)
    if target == "sympy.printing.codeprinter.CodePrinter"
        && let Some((_, words)) = text.split_once("'reserved_words': Set_([")
    {
        let words = words.split("])").next().unwrap_or_default().split('\'');
        let words = words.skip(1).step_by(2).map(String::from);
        *p.reserved.borrow_mut() = words.collect();
    }
    p.printed.set(text.contains("'_not_supported': "));
    Some(Obj::Printer(p))
}

/// `range(start, stop)`, as the `Range` that `sympify` makes of it.
fn range(text: &str) -> Obj {
    let ends = text
        .strip_prefix("range(")
        .and_then(|t| t.strip_suffix(')'))
        .expect("a range");
    let v: Vec<i64> = ends
        .split(", ")
        .map(|n| n.parse().expect("an integer"))
        .collect();
    Obj::PyRange(v[0], v[1], v.get(2).copied().unwrap_or(1))
}

/// How codec.py writes `VectorKind()`: it has no form of its own there.
pub const VECTOR_KIND: &str =
    "New_(1, 'sympy.vector.kind.VectorKind', None, {'element_kind': sympy.core.NumberKind})";

/// A `Kind` as codec.py writes it, if `text` is one.
fn kind_from(text: &str) -> Option<Kind> {
    match text {
        VECTOR_KIND => return Some(Kind::Vector(Box::new(Kind::Number))),
        "sympy.core.NumberKind" => return Some(Kind::Number),
        "sympy.core.UndefinedKind" => return Some(Kind::Undefined),
        "sympy.core.BooleanKind" => return Some(Kind::Boolean),
        _ => {}
    }
    let (name, args) = text.strip_suffix(')')?.split_once("Kind_(")?;
    let one = || Some(Box::new(kind_from(args)?));
    match name {
        "Matrix" => Some(Kind::Matrix(one()?)),
        "Array" => Some(Kind::Array(one()?)),
        "Set" if args == "None" => Some(Kind::Set(None)),
        "Set" => Some(Kind::Set(Some(one()?))),
        "Tuple" => {
            let mut parts = Vec::new();
            let (mut depth, mut start) = (0, 0);
            for (i, c) in args.char_indices() {
                match c {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    ',' if depth == 0 => {
                        parts.push(&args[start..i]);
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            parts.push(&args[start..]);
            parts
                .into_iter()
                .filter(|p| !p.is_empty())
                .map(|p| kind_from(p.trim()))
                .collect::<Option<Vec<Kind>>>()
                .map(Kind::Tuple)
        }
        _ => None,
    }
}

fn float(text: &str) -> f64 {
    text.parse().expect("a float")
}
