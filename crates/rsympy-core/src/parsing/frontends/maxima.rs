//! `sympy.parsing.maxima.parse_maxima`: Maxima's text made into Python's by
//! replacing words, then `sympify`.

use crate::error::{ErrorKind, raise};
use crate::parsing::ast::Kind;
use crate::parsing::calls::call_sympify;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, binop, call_global, type_error};
use crate::parsing::instance::int;
use crate::parsing::protocol::{ObjectArea, dict_set};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::{isspace, strip};

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.parsing.maxima.",
    function,
    ..ObjectArea::NONE
};

/// `sub_dict`: what is found (`\b` at which ends), and what it becomes.
const SUB_DICT: [(&str, bool, bool, &str); 15] = [
    ("%pi", false, false, "pi"),
    ("%e", false, false, "E"),
    ("%i", false, false, "I"),
    ("^", false, false, "**"),
    ("inf", true, true, "oo"),
    ("minf", true, true, "-oo"),
    ("minus", true, true, "'-'"),
    ("expand", true, true, "maxima_expand"),
    ("float", true, true, "maxima_float"),
    ("trigexpand", true, false, "maxima_trigexpand"),
    ("sum", true, true, "maxima_sum"),
    ("product", true, true, "maxima_product"),
    ("ratsimp", true, true, "cancel"),
    ("csc", true, true, "maxima_csc"),
    ("sec", true, true, "maxima_sec"),
];

/// The functions of `MaximaHelpers`, by their names.
const HELPERS: [&str; 7] = [
    "maxima_expand",
    "maxima_float",
    "maxima_trigexpand",
    "maxima_sum",
    "maxima_product",
    "maxima_csc",
    "maxima_sec",
];

/// `MaximaHelpers.name`.
pub(crate) fn helper_object(name: &str) -> Option<Obj> {
    let path = format!("sympy.parsing.maxima.MaximaHelpers.{name}");
    HELPERS
        .contains(&name)
        .then(|| dispatch::object(&path, false))
}

/// `\w`: `str.isalnum()` or an underscore. (`char::is_alphanumeric` has the
/// combining marks that count as alphabetic too.)
fn is_word(c: char) -> bool {
    c == '_'
        || c.is_numeric()
        || c.is_alphabetic()
            && !matches!(c, '\u{24b6}'..='\u{24e9}' | '\u{1f130}'..='\u{1f189}')
            && !(crate::parsing::pyrepr::is_xid_continue(c)
                && !crate::parsing::pyrepr::is_xid_start(c)
                && !matches!(c, '\u{e33}' | '\u{eb3}' | '\u{ff9e}' | '\u{ff9f}'))
}

/// `re.sub(word, by, s)`, with `\b` before and after the word.
fn substitute(s: &str, (word, start, end, by): (&str, bool, bool, &str)) -> String {
    let mut out = String::new();
    let mut last = 0;
    for (i, _) in s.match_indices(word) {
        let after = i + word.len();
        if start && s[..i].chars().next_back().is_some_and(is_word)
            || end && s[after..].chars().next().is_some_and(is_word)
        {
            continue;
        }
        out.push_str(&s[last..i]);
        out.push_str(by);
        last = after;
    }
    out.push_str(&s[last..]);
    out
}

/// `var_name.search(str)`: `name:` at the start, as the name and the rest.
fn assignment(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start_matches(isspace);
    let end = s.find(|c| !is_word(c)).unwrap_or(s.len());
    let rest = s[end..].trim_start_matches(isspace).strip_prefix(':')?;
    (end > 0).then_some((&s[..end], rest))
}

/// `parse_maxima(str, globals, name_dict)`
fn parse_maxima(s: &str, globals: Option<Obj>, names: Option<Obj>) -> Obj {
    let mut s = strip(s).trim_end_matches([';', ' ']).to_string();
    for rule in SUB_DICT {
        s = substitute(&s, rule);
    }
    let mut assign_var = None;
    if let Some((name, rest)) = assignment(&s) {
        assign_var = Some(name.to_string());
        s = strip(rest).to_string();
    }

    // MaximaHelpers.__dict__, without what no Maxima text names
    let module = Obj::str("sympy.parsing.maxima");
    let mut pairs = vec![(Obj::str("__module__"), module)];
    pairs.extend(HELPERS.map(|h| {
        let path = format!("sympy.parsing.maxima.MaximaHelpers.{h}");
        (Obj::str(h), dispatch::object(&path, false))
    }));
    pairs.push((Obj::str("__doc__"), Obj::None));
    let dct = Obj::dict(pairs);
    let Obj::Dict(d) = &dct else {
        unreachable!("a dict")
    };
    match names {
        None => {}
        Some(Obj::Dict(names)) => {
            for (k, v) in names.borrow().iter() {
                dict_set(d, k, v.clone());
            }
        }
        Some(_) => crate::error::not_ported("parse_maxima with names that are no dict"),
    }
    let obj = call_sympify(Args {
        name: "sympify".to_string(),
        pos: vec![Obj::str(&s), dct],
        kw: vec![],
    });
    if let (Some(name), Some(g)) = (assign_var, globals.filter(Obj::truthy)) {
        match &g {
            Obj::Dict(g) => dict_set(g, &Obj::str(&name), obj.clone()),
            Obj::Py(g) => g.set_item(&Obj::str(&name), &obj),
            _ => type_error("object does not support item assignment"),
        }
    }
    obj
}

/// The functions of `MaximaHelpers`.
fn helper(name: &str, args: &mut Args) -> Option<Obj> {
    let expr = |args: &mut Args| {
        let [e] = args.bind(["expr"], 1);
        e.expect("required")
    };
    let four = |args: &mut Args| {
        let [a1, a2, a3, a4] = args
            .bind(["a1", "a2", "a3", "a4"], 4)
            .map(|o| o.expect("required"));
        vec![a1, Obj::tuple(vec![a2, a3, a4])]
    };
    let inverse = |f: &str, e: Obj| binop(Kind::Div, &int(1), &call_global(f, vec![e], vec![]));
    Some(match name {
        "maxima_expand" => dispatch::method(&expr(args), "expand", vec![], vec![]),
        "maxima_float" => dispatch::method(&expr(args), "evalf", vec![], vec![]),
        "maxima_trigexpand" => dispatch::method(
            &expr(args),
            "expand",
            vec![],
            vec![("trig".to_string(), Obj::Bool(true))],
        ),
        "maxima_sum" => {
            let sum = call_global("Sum", four(args), vec![]);
            dispatch::method(&sum, "doit", vec![], vec![])
        }
        "maxima_product" => call_global("product", four(args), vec![]),
        "maxima_csc" => inverse("sin", expr(args)),
        "maxima_sec" => inverse("cos", expr(args)),
        _ => return None,
    })
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    let name = path.strip_prefix(OBJECTS.prefix)?;
    if let Some(name) = name.strip_prefix("MaximaHelpers.") {
        return helper(name, args);
    }
    if name != "parse_maxima" {
        return None;
    }
    let [s, globals, names] = args.bind(["str", "globals", "name_dict"], 1);
    let Some(Obj::Str(s)) = &s else {
        raise(ErrorKind::AttributeError, "object has no attribute 'strip'")
    };
    Some(parse_maxima(s, globals, names))
}
