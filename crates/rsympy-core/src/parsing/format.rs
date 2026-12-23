//! `text % value` of Python strings, with the conversions `%s`, `%d`, `%i`,
//! `%r` of strings and `%%`, and no widths or flags.

use crate::error::{ErrorKind, not_ported, raise};

use super::dispatch;
use super::eval::{py_eq, type_error, type_name};
use super::pyobj::Obj;
use super::pyrepr;

/// `str(o)`.
fn str_of(o: &Obj) -> String {
    if let Obj::Str(s) = o {
        return s.to_string();
    }
    let f = dispatch::object("builtins.str", true);
    match dispatch::call(&f, vec![o.clone()], Vec::new()) {
        Obj::Str(s) => s.to_string(),
        _ => type_error("__str__ returned non-string"),
    }
}

/// `text % value` where `text` has a conversion.
pub(super) fn percent(text: &str, value: &Obj) -> Obj {
    let args = match value {
        Obj::Tuple(t) => t.to_vec(),
        v => vec![v.clone()],
    };
    let is_mapping = matches!(value, Obj::Dict(_) | Obj::List(_) | Obj::Bytes(_));
    let mut args = args.into_iter();
    let mut by_name = false;
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('%') {
        out.push_str(&rest[..at]);
        rest = &rest[at + 1..];
        let mut named = None;
        if let Some(inner) = rest.strip_prefix('(') {
            let Some(end) = inner.find(')').filter(|e| !inner[..*e].contains('(')) else {
                not_ported("a format with this key");
            };
            let Obj::Dict(d) = value else {
                type_error("format requires a mapping");
            };
            let key = Obj::str(&inner[..end]);
            let found = d.borrow().iter().find(|(k, _)| py_eq(k, &key)).cloned();
            match found {
                Some((_, v)) => named = Some(v),
                None => raise(ErrorKind::KeyError, inner[..end].to_string()),
            }
            by_name = true;
            rest = &inner[end + 1..];
        }
        let Some(kind) = rest.chars().next() else {
            raise(ErrorKind::ValueError, "incomplete format");
        };
        rest = &rest[kind.len_utf8()..];
        if kind == '%' {
            out.push('%');
            continue;
        }
        if !matches!(kind, 's' | 'd' | 'i' | 'r') {
            not_ported(format!("the format %{kind}"));
        }
        let Some(v) = named.or_else(|| args.next()) else {
            type_error("not enough arguments for format string");
        };
        match (kind, &v) {
            ('s', v) => out.push_str(&str_of(v)),
            ('r', Obj::Str(s)) => out.push_str(&pyrepr::str_repr(s)),
            ('d' | 'i', Obj::Int(i)) => out.push_str(&i.to_string()),
            _ => not_ported(format!("the format %{kind} of a {}", type_name(&v))),
        }
    }
    out.push_str(rest);
    if args.next().is_some() && !by_name && !is_mapping {
        type_error("not all arguments converted during string formatting");
    }
    Obj::str(&out)
}
