//! `user_functions` of the code printers: names, or lists of conditions
//! with names or Python functions that write the code themselves.

use super::Obj;
use super::codeprinter::CodePrinter;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::parsing::Obj as Py;
use crate::parsing::eval::call;

/// What an entry `(cond, func)` or `(cond, func, style)` gives: `func` (a
/// `Str`, `None` or a Python function in `Other`) and the style.
pub(super) struct Chosen {
    /// Whether the condition holds. Python's loop goes on with the last
    /// entry if none does.
    pub holds: bool,
    pub func: Obj,
    pub style: i64,
}

fn no_iterable(what: &Obj) -> ! {
    raise(
        ErrorKind::TypeError,
        format!("{what:?} in user_functions is not iterable"),
    )
}

/// The value of `dict(known, **user_functions)` or
/// `known.update(user_functions)`, as far as that has to be a mapping.
pub(super) fn check(language: &str, given: &Obj) {
    let by_keyword = matches!(language, "C" | "C++");
    match given {
        Obj::Dict(d) => {
            if by_keyword && d.iter().any(|(k, _)| !matches!(k, Obj::Str(_))) {
                raise(ErrorKind::TypeError, "keywords must be strings");
            }
        }
        Obj::List(v) | Obj::Tuple(v) if v.is_empty() && !by_keyword => {}
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::Str(_) if !by_keyword => {
            not_ported("user_functions that are not a dict")
        }
        _ => raise(ErrorKind::TypeError, "user_functions that are no mapping"),
    }
}

/// `for cond, func in value: if cond(*args): break`, with the style as a
/// third item for Rust.
pub(super) fn choose(value: &Obj, args: &[Py], styles: bool) -> Chosen {
    let (Obj::List(entries) | Obj::Tuple(entries)) = value else {
        match value {
            Obj::Dict(_) | Obj::Set(_) => not_ported("a dict or set among user_functions"),
            v => no_iterable(v),
        }
    };
    if styles && entries.is_empty() {
        // `_print_Function` of Rust returns None then.
        not_ported("an empty list among the user_functions of Rust")
    }
    let mut last = None;
    for entry in entries {
        let (Obj::Tuple(entry) | Obj::List(entry)) = entry else {
            match entry {
                Obj::Str(_) | Obj::Dict(_) | Obj::Set(_) => {
                    not_ported("this entry of user_functions")
                }
                v => no_iterable(v),
            }
        };
        let (cond, func, style) = match (&entry[..], styles) {
            ([cond, func], false) => (cond, func, 1),
            ([cond, func, style], true) => {
                let Obj::Int(style) = style else {
                    not_ported("a style that is no int")
                };
                (cond, func, style.as_i64().unwrap_or(4))
            }
            _ => raise(ErrorKind::ValueError, "wrong number of values to unpack"),
        };
        let Obj::Other(cond) = cond else {
            match cond {
                Obj::Class(_) | Obj::UndefFunction(_) => {
                    not_ported("a function of SymPy as a condition")
                }
                c => raise(ErrorKind::TypeError, format!("{c:?} is not callable")),
            }
        };
        let chosen = Chosen {
            holds: call(cond, args.to_vec(), vec![]).truthy(),
            func: func.clone(),
            style,
        };
        if chosen.holds {
            return chosen;
        }
        last = Some(chosen);
    }
    last.unwrap_or_else(|| {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'func' where it is not associated with a value",
        )
    })
}

/// The code that a user's Python function returned.
pub(super) fn code(o: Py) -> String {
    match o {
        Py::Str(s) => s.to_string(),
        _ => not_ported("a function of user_functions that returns no str"),
    }
}

impl CodePrinter {
    /// `func(*args)`, or `func(args)` as text if that is a TypeError: a name
    /// cannot be called. `None` if `func` is.
    pub(super) fn call_user_function(
        &self,
        func: &Obj,
        args: impl FnOnce() -> Vec<String>,
        text: impl FnOnce() -> String,
    ) -> Option<String> {
        match func {
            Obj::None => None,
            Obj::Str(f) => Some(format!("{f}({})", text())),
            Obj::Other(f) => {
                let args = args().iter().map(|a| Py::str(a)).collect();
                match catch(|| call(f, args, vec![])) {
                    Ok(o) => Some(code(o)),
                    Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => {
                        not_ported("the text of a Python function in the code")
                    }
                    Err(e) => reraise(e),
                }
            }
            f => not_ported(format!("{f:?} in user_functions")),
        }
    }

    /// `func(*[self.parenthesize(item, 0) for item in expr.args])` for the
    /// function of the first condition that holds.
    pub(super) fn print_user_conditions(&self, value: &Obj, e: &Expr) -> Option<String> {
        let args: Vec<Py> = e.args().iter().cloned().map(Py::Expr).collect();
        let chosen = choose(value, &args, false);
        self.call_user_function(
            &chosen.func,
            || {
                let v = e.args().iter();
                v.map(|a| self.base.parenthesize_at(a, 0.0, false))
                    .collect()
            },
            || self.stringify(e.args()),
        )
    }
}
