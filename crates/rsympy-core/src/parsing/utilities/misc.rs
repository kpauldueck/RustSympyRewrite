//! `sympy.utilities.misc`: strings, ordinals and `as_int`.

use super::*;
use crate::parsing::calls;
use crate::parsing::pyrepr::str_repr;
use crate::parsing::pyrun::Native;

fn text(o: &Obj, what: &str) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported(format!("{what} of a {}", type_name(o))),
    }
}

/// `as_int(n, strict=True)`.
pub(crate) fn as_int(n: &Obj, strict: bool) -> Int {
    let bad = || -> ! { crate::parsing::routes::not_an_integer(n) };
    if strict {
        return match n {
            Obj::Bool(_) => bad(),
            Obj::Expr(e) if !eval::is_plain(e) => {
                not_ported(format!("as_int of a {}", e.class_name()))
            }
            n => eval::index(n).unwrap_or_else(|| bad()),
        };
    }
    // int(n), a TypeError becoming a ValueError; then `if n - result`
    let result = match n {
        Obj::Int(_) | Obj::Bool(_) => eval::index(n).expect("an int"),
        Obj::Float(x) if x.is_nan() => value_error("cannot convert float NaN to integer"),
        Obj::Float(x) => Int::from_f64_trunc(*x)
            .unwrap_or_else(|| raise(ErrorKind::OverflowError, "cannot convert float infinity")),
        Obj::Expr(e) if eval::is_plain(e) => {
            match crate::error::catch_kind(ErrorKind::TypeError, || eval::new_integer(n)) {
                Some(i) => i.as_int().expect("an Integer").clone(),
                None => bad(),
            }
        }
        Obj::Str(s) => {
            // int('1') works; '1' - 1 is the TypeError it is outside `try`
            calls::int_of_str(s);
            type_error("unsupported operand type(s) for -: 'str' and 'int'")
        }
        Obj::None | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) => bad(),
        o => not_ported(format!("as_int(strict=False) of a {}", type_name(o))),
    };
    if eval::binop(Kind::Sub, n, &Obj::Int(result.clone())).truthy() {
        bad();
    }
    result
}

/// `ordinal(num)`.
pub(crate) fn ordinal(num: &Obj) -> String {
    let n = as_int(num, true);
    let k = n
        .abs()
        .py_mod(&Int::from(100))
        .expect("nonzero")
        .as_i64()
        .expect("small");
    let suffix = match (k, k % 10) {
        (11..=13, _) => "th",
        (_, 1) => "st",
        (_, 2) => "nd",
        (_, 3) => "rd",
        _ => "th",
    };
    format!("{n}{suffix}")
}

/// `rawlines(s)`.
pub fn rawlines(s: &str) -> String {
    let lines: Vec<&str> = s.split('\n').collect();
    if lines.len() == 1 {
        return str_repr(lines[0]);
    }
    let triple = [s.contains("'''"), s.contains("\"\"\"")];
    if lines.iter().any(|l| l.ends_with(' ')) || s.contains('\\') || triple == [true, true] {
        let trailing = s.ends_with('\n');
        let last = lines.len() - 1;
        let rv: Vec<String> = lines
            .iter()
            .enumerate()
            .map(|(i, li)| {
                if i != last || trailing {
                    str_repr(&format!("{li}\n"))
                } else {
                    str_repr(li)
                }
            })
            .collect();
        return format!("(\n    {}\n)", rv.join("\n    "));
    }
    let rv = lines.join("\n    ");
    if triple[0] {
        format!("dedent(\"\"\"\\\n    {rv}\"\"\")")
    } else {
        format!("dedent('''\\\n    {rv}''')")
    }
}

/// `strlines(s, c=64, short=False)`.
pub fn strlines(s: &str, c: i64, short: bool) -> String {
    if s.contains('\n') {
        return rawlines(s);
    }
    let q = if str_repr(s).starts_with('"') {
        "\""
    } else {
        "'"
    };
    let (r, c) = if s.contains('\\') {
        ("r", c - 3)
    } else {
        ("", c - 2)
    };
    let chars: Vec<char> = s.chars().collect();
    if c <= 0 && !chars.is_empty() {
        not_ported("strlines with lines this short"); // (it may never end)
    }
    let out: Vec<String> = chars
        .chunks(c.max(1) as usize)
        .map(|c| c.iter().collect())
        .collect();
    // `m % ...` leaves text that has % signs alone: only m is a format
    if short && out.len() == 1 {
        let whole = format!("(\n{r}{q}{}{q}\n)", out[0]);
        // str.splitlines()[1]
        return splitlines(&whole)[1].to_string();
    }
    format!("(\n{r}{q}{}{q}\n)", out.join(&format!("{q}\n{r}{q}")))
}

/// `s.splitlines()`.
fn splitlines(s: &str) -> Vec<&str> {
    let ends = |c: char| {
        matches!(
            c,
            '\n' | '\r' | '\x0b' | '\x0c' | '\x1c'..='\x1e' | '\u{85}' | '\u{2028}' | '\u{2029}'
        )
    };
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(i) = rest.find(ends) {
        out.push(&rest[..i]);
        let n = if rest[i..].starts_with("\r\n") {
            2
        } else {
            rest[i..].chars().next().map_or(1, char::len_utf8)
        };
        rest = &rest[i + n..];
    }
    if !rest.is_empty() {
        out.push(rest);
    }
    out
}

/// `_replace(reps)(string)`: `'|'.join(map(re.escape, reps))` tries the
/// alternatives in order at each place.
fn replace_all(string: &str, reps: &[(String, String)]) -> String {
    if reps.is_empty() {
        return string.to_string();
    }
    let mut out = String::new();
    let mut rest = string;
    loop {
        match reps.iter().find(|(k, _)| rest.starts_with(k.as_str())) {
            Some((k, _)) if k.is_empty() => not_ported("replace of an empty string"),
            Some((k, v)) => {
                out.push_str(v);
                rest = &rest[k.len()..];
            }
            None => match rest.chars().next() {
                Some(c) => {
                    out.push(c);
                    rest = &rest[c.len_utf8()..];
                }
                None => return out,
            },
        }
    }
}

/// `_replace(reps)(string)` for the objects.
pub(crate) fn replaced(reps: &Obj, string: Obj) -> Obj {
    if !reps.truthy() {
        return string;
    }
    Obj::str(&replace_all(&text(&string, "replace"), &str_pairs(reps)))
}

fn str_pairs(o: &Obj) -> Vec<(String, String)> {
    let Obj::Dict(d) = o else {
        not_ported("replacements that are no dict")
    };
    d.borrow()
        .iter()
        .map(|(k, v)| (text(k, "a replacement"), text(v, "a replacement")))
        .collect()
}

/// `translate(s, a, b=None, c=None)`.
pub(crate) fn translate(s: &Obj, a: &Obj, b: Option<Obj>, c: Option<Obj>) -> Obj {
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let (b, c) = (given(b), given(c));
    let mut mr = Vec::new();
    let (from, to, delete): (String, String, Option<Obj>) = match a {
        Obj::None => {
            if c.is_some() {
                value_error("c should be None when a=None is passed");
            }
            let Some(b) = b else {
                return s.clone();
            };
            (String::new(), String::new(), Some(b))
        }
        Obj::Dict(d) => {
            // (one-character replacements leave the caller's dict)
            let one = |o: &Obj| matches!(o, Obj::Str(s) if s.chars().count() == 1);
            let pairs = str_pairs(a);
            d.borrow_mut().retain(|(k, v)| !(one(k) && one(v)));
            let (mut from, mut to) = (String::new(), String::new());
            for (k, v) in pairs {
                if k.chars().count() == 1 && v.chars().count() == 1 {
                    from.push_str(&k);
                    to.push_str(&v);
                } else {
                    mr.push((k, v));
                }
            }
            (from, to, b)
        }
        a => {
            let a = text(a, "translate");
            let b = text(&b.unwrap_or(Obj::None), "translate");
            if a.chars().count() != b.chars().count() {
                value_error("oldchars and newchars have different lengths");
            }
            (a, b, c)
        }
    };
    let mut s = text(s, "translate");
    if let Some(c) = delete.filter(Obj::truthy) {
        let c = text(&c, "translate");
        s.retain(|x| !c.contains(x));
    }
    s = replace_all(&s, &mr);
    // str.maketrans: the last of a repeated character counts
    let table: Vec<(char, char)> = from.chars().zip(to.chars()).collect();
    Obj::str(
        &s.chars()
            .map(|x| {
                table
                    .iter()
                    .rev()
                    .find(|(k, _)| *k == x)
                    .map_or(x, |(_, v)| *v)
            })
            .collect::<String>(),
    )
}

/// `get_mod_func(callback)`.
fn get_mod_func(callback: &str) -> (&str, &str) {
    callback.rsplit_once('.').unwrap_or((callback, ""))
}

/// `sympy.utilities.source.<name>`.
pub(super) fn source(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "get_mod_func" => {
            let [callback] = args.bind(["callback"], 1);
            let callback = callback.expect("required");
            let (module, name) = get_mod_func(match &callback {
                Obj::Str(s) => s,
                o => not_ported(format!("get_mod_func of a {}", type_name(o))),
            });
            Obj::tuple(vec![Obj::str(module), Obj::str(name)])
        }
        "get_class" => {
            let [lookup_view] = args.bind(["lookup_view"], 1);
            let view = lookup_view.expect("required");
            let Obj::Str(path) = &view else {
                return Ok(view);
            };
            if get_mod_func(path).1.is_empty() {
                return Ok(view.clone());
            }
            // (Python imports the module; here only the classes that the
            // tables name by the module that defines them are known)
            if !crate::parsing::members::is_class(path) {
                not_ported(format!("importing {path}"));
            }
            dispatch::object(path, true)
        }
        _ => return Err(args),
    })
}

/// `find_executable(executable, path=None)` on a POSIX system.
fn find_executable(executable: &str, path: Option<String>) -> Option<String> {
    crate::ctx::need_files();
    let file = |p: &str| std::path::Path::new(p).is_file();
    if file(executable) {
        return Some(executable.to_string());
    }
    let path = path
        .or_else(|| std::env::var("PATH").ok())
        .unwrap_or_else(|| raise(ErrorKind::KeyError, "'PATH'"));
    path.split(':')
        .map(|p| match p {
            // os.path.join(p, executable)
            _ if executable.starts_with('/') => executable.to_string(),
            "" => executable.to_string(),
            p if p.ends_with('/') => format!("{p}{executable}"),
            p => format!("{p}/{executable}"),
        })
        .find(|f| file(f))
}

pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "_replace" => {
            let [reps] = args.bind(["reps"], 1);
            let reps = reps.expect("required");
            Native::returned(Native::REPLACE, vec![reps])
        }
        "as_int" => {
            let [n, strict] = args.bind(["n", "strict"], 1);
            let strict = strict.is_none_or(|s| s.truthy());
            Obj::Int(as_int(&n.expect("required"), strict))
        }
        "find_executable" => {
            crate::ctx::warn_deprecated();
            let [executable, path] = args.bind(["executable", "path"], 1);
            let path = path
                .filter(|p| !matches!(p, Obj::None))
                .map(|p| text(&p, "a path"));
            let executable = text(&executable.expect("required"), "find_executable");
            find_executable(&executable, path).map_or(Obj::None, |f| Obj::str(&f))
        }
        // (SYMPY_DEBUG is False)
        "debug" => {
            args.no_more_keywords();
            Obj::None
        }
        "debugf" => {
            args.bind(["string", "args"], 2);
            Obj::None
        }
        "debug_decorator" => {
            let [func] = args.bind(["func"], 1);
            func.expect("required")
        }
        "ordinal" => {
            let [n] = args.bind(["num"], 1);
            Obj::str(&ordinal(&n.expect("required")))
        }
        "rawlines" => {
            let [s] = args.bind(["s"], 1);
            Obj::str(&rawlines(&text(&s.expect("required"), "rawlines")))
        }
        "filldedent" => {
            let [s, w] = args.bind(["s", "w"], 1);
            let s = match s.expect("required") {
                Obj::Str(s) => s.to_string(),
                o => match dispatch::call(&dispatch::object("builtins.str", true), vec![o], vec![])
                {
                    Obj::Str(s) => s.to_string(),
                    _ => unreachable!("str() gives a str"),
                },
            };
            let w = w.map_or(70, |w| small(&w, "a width"));
            if w <= 0 {
                value_error(format!("invalid width {w} (must be > 0)"));
            }
            let s = textwrap::dedent(&s);
            let s = s.trim_matches('\n');
            Obj::str(&format!("\n{}", textwrap::fill(s, w as usize)))
        }
        "strlines" => {
            let [s, c, short] = args.bind(["s", "c", "short"], 1);
            let Some(Obj::Str(s)) = s else {
                value_error("expecting string input");
            };
            let c = c.map_or(64, |c| small(&c, "a width"));
            Obj::str(&strlines(&s, c, short.is_some_and(|v| v.truthy())))
        }
        "replace" => {
            args.no_more_keywords();
            let Some((s, reps)) = args.pos.split_first() else {
                type_error("replace() missing 1 required positional argument: 'string'");
            };
            let s = text(s, "replace");
            if let [kv] = reps {
                if matches!(kv, Obj::Dict(_)) {
                    return Ok(Obj::str(&replace_all(&s, &str_pairs(kv))));
                }
                let kv = items(kv);
                let [k, v] = kv.as_slice() else {
                    not_ported("replace with other than a pair");
                };
                return Ok(Obj::str(
                    &s.replace(&text(k, "replace"), &text(v, "replace")),
                ));
            }
            // dict(reps): a repeated key keeps its place and takes the
            // later value
            let mut pairs: Vec<(String, String)> = Vec::new();
            for kv in reps {
                let kv = items(kv);
                let [k, v] = kv.as_slice() else {
                    value_error("dictionary update sequence element has the wrong length");
                };
                let (k, v) = (text(k, "replace"), text(v, "replace"));
                match pairs.iter_mut().find(|(k2, _)| *k2 == k) {
                    Some(p) => p.1 = v,
                    None => pairs.push((k, v)),
                }
            }
            Obj::str(&replace_all(&s, &pairs))
        }
        "translate" => {
            let [s, a, b, c] = args.bind(["s", "a", "b", "c"], 2);
            translate(&s.expect("required"), &a.expect("required"), b, c)
        }
        "func_name" => {
            let [x, short] = args.bind(["x", "short"], 1);
            let name = match x.expect("required") {
                Obj::Expr(e) => e.class_name().to_string(),
                Obj::Entry(e) if e.target.starts_with("sympy.") => e.name.to_string(),
                o => match o {
                    Obj::Entry(_) | Obj::UndefFunction(_) | Obj::Lambda(_) | Obj::Method(_) => {
                        not_ported("func_name of this object")
                    }
                    o => type_name(&o),
                },
            };
            let name = if short.is_some_and(|v| v.truthy()) {
                match name.as_str() {
                    "GreaterThan" => "Ge".to_string(),
                    "StrictGreaterThan" => "Gt".to_string(),
                    "LessThan" => "Le".to_string(),
                    "StrictLessThan" => "Lt".to_string(),
                    "Equality" => "Eq".to_string(),
                    "Unequality" => "Ne".to_string(),
                    _ => name,
                }
            } else {
                name
            };
            Obj::str(&name)
        }
        _ => return Err(args),
    })
}
