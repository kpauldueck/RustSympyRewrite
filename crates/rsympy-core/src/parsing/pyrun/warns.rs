//! Python's `warnings` module, and what `sympy.testing.pytest` and
//! `sympy.utilities.exceptions` make of it, over [`crate::warnings`].

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::textwrap;
use crate::warnings::{self, Action, Warning};
use rsympy_num::Int;

/// Its text is `'\n\t' + msg`; the text of a [`Warning`] has that already.
pub(in crate::parsing) const CIPHER: &str = "sympy.crypto.crypto.NonInvertibleCipherWarning";
const SYMPY_DEPRECATION: &str = "sympy.utilities.exceptions.SymPyDeprecationWarning";

/// The class of the warnings of this kind.
fn path(category: ErrorKind) -> String {
    match category {
        ErrorKind::SymPyDeprecationWarning => SYMPY_DEPRECATION.to_string(),
        ErrorKind::AmbiguityWarning => {
            "sympy.multipledispatch.conflict.AmbiguityWarning".to_string()
        }
        ErrorKind::NonInvertibleCipherWarning => CIPHER.to_string(),
        k => format!("builtins.{}", k.python_name()),
    }
}

/// Whether objects of this class are warnings.
pub(in crate::parsing) fn is_warning(class: &str) -> bool {
    class.ends_with("Warning")
}

/// The kind of a class of warnings; `None` for `Warning` itself.
fn kind(class: &Obj) -> Option<ErrorKind> {
    // (a class of Python code's counts as the class of Python's that it is
    // made from)
    if matches!(class, Obj::Run(_)) {
        for name in ["UserWarning", "RuntimeWarning", "DeprecationWarning"] {
            let base = dispatch::object(crate::py::intern(&format!("builtins.{name}")), true);
            if super::classes::issubclass(class, &base) {
                return ErrorKind::from_python_name(name);
            }
        }
    }
    let Obj::Entry(e) = class else {
        type_error("category must be a Warning subclass");
    };
    if matches!(e.target, "builtins.Warning" | "builtins.Exception") {
        return None;
    }
    let name = e.target.rsplit('.').next().unwrap_or_default();
    if !is_warning(name) {
        type_error(format!(
            "category must be a Warning subclass, not '{}'",
            type_name(class)
        ));
    }
    match ErrorKind::from_python_name(name) {
        Some(k) => Some(k),
        None => not_ported(format!("warnings of the class {name}")),
    }
}

/// The object that is the warning.
fn object(w: &Warning) -> Obj {
    let given = |m: &String| match w.category {
        ErrorKind::NonInvertibleCipherWarning => {
            Obj::str(m.strip_prefix("\n\t").unwrap_or(m.as_str()))
        }
        _ => Obj::str(m),
    };
    let args = w.message.iter().map(given).collect();
    Obj::Inst(Instance::new(&path(w.category), Obj::tuple(args), vec![]))
}

/// `warnings.WarningMessage`.
fn record(w: &Warning) -> Obj {
    Obj::Inst(Instance::new(
        "warnings.WarningMessage",
        Obj::None,
        vec![
            ("message", object(w)),
            ("category", dispatch::object(&path(w.category), true)),
        ],
    ))
}

/// Whether `re.compile(pattern, re.IGNORECASE).match(text)`, for a pattern
/// that is plain text with a `.` here and there.
fn starts_with(pattern: &str, text: &str) -> bool {
    if pattern.contains(['\\', '[', '(', '*', '+', '?', '{', '|', '^', '$']) {
        not_ported("a pattern like this for the message of a warning");
    }
    let mut text = text.chars();
    pattern.chars().all(|p| {
        text.next()
            .is_some_and(|t| p == '.' && t != '\n' || p.to_lowercase().eq(t.to_lowercase()))
    })
}

/// A context manager.
pub(super) enum Manager {
    /// `catch_warnings(record=...)`, with the list that takes them.
    Catch(Option<Rc<RefCell<Vec<Obj>>>>),
    /// `ignore_warnings(category)`.
    Ignore(Option<ErrorKind>),
    /// `warns(category, match=..., test_stacklevel=...)`.
    Warns {
        category: Obj,
        pattern: String,
        stacklevel: bool,
    },
}

impl Manager {
    pub(super) fn new(target: &str, args: &mut Args) -> Option<Manager> {
        let made = match target {
            "warnings.catch_warnings" => {
                let record = args.take("record").is_some_and(|r| r.truthy());
                Manager::Catch(record.then(Rc::default))
            }
            "sympy.utilities.exceptions.ignore_warnings" => {
                let [class] = args.bind(["warningcls"], 1);
                return Some(Manager::Ignore(kind(&class.expect("required"))));
            }
            "sympy.testing.pytest.warns" => {
                let pattern = match args.take("match") {
                    None => String::new(),
                    Some(Obj::Str(s)) => s.to_string(),
                    Some(_) => type_error("first argument must be string or compiled pattern"),
                };
                let stacklevel = args.take("test_stacklevel").is_none_or(|v| v.truthy());
                let [class] = args.bind(["warningcls"], 1);
                return Some(Manager::Warns {
                    category: class.expect("required"),
                    pattern,
                    stacklevel,
                });
            }
            "sympy.testing.pytest.warns_deprecated_sympy" => Manager::Warns {
                category: dispatch::object(SYMPY_DEPRECATION, true),
                pattern: String::new(),
                stacklevel: true,
            },
            _ => return None,
        };
        let [] = args.bind([], 0);
        Some(made)
    }

    /// What `__enter__` gives.
    pub(super) fn entered(&self) -> Obj {
        match self {
            Manager::Catch(Some(list)) => Obj::List(list.clone()),
            Manager::Catch(None) | Manager::Ignore(_) => Obj::None,
            Manager::Warns { .. } => not_ported("the name of what warns() gives"),
        }
    }

    /// Runs the body of the `with` statement.
    pub(super) fn run<T>(self, body: impl FnOnce() -> T) -> T {
        let found: Rc<RefCell<Vec<Warning>>> = Rc::default();
        let into = found.clone();
        let listener = Rc::new(move |w: &Warning| into.borrow_mut().push(w.clone()));
        match self {
            Manager::Catch(None) => warnings::catch(None, body),
            Manager::Catch(Some(list)) => {
                let listener = move |w: &Warning| list.borrow_mut().push(record(w));
                warnings::catch(Some(Rc::new(listener)), body)
            }
            Manager::Ignore(category) => {
                let answer = warnings::catch(Some(listener), || {
                    warnings::filter(Action::Show, category, |_| true);
                    body()
                });
                for w in found.take() {
                    if category.is_some_and(|c| !w.category.is_subclass_of(c)) {
                        warnings::give(w);
                    }
                }
                answer
            }
            Manager::Warns {
                category,
                pattern,
                stacklevel,
            } => {
                let class = kind(&category);
                let answer = warnings::catch(Some(listener), || {
                    warnings::filter(Action::Error, None, |_| true);
                    warnings::filter(Action::Show, class, |_| true);
                    body()
                });
                let failed = |text: String| raise(ErrorKind::Failed, text);
                let found = found.take();
                // (another warning is an error: the filters see to it)
                if found.is_empty() {
                    failed(format!(
                        "Failed: DID NOT WARN. No warnings of type {} was emitted. The list of \
                         emitted warnings is: [].",
                        crate::physics::py::str(&category)
                    ));
                }
                for w in &found {
                    let wrong = !pattern.is_empty()
                        && match &w.message {
                            Some(m) => !starts_with(&pattern, m),
                            None => not_ported("the text of this warning"),
                        };
                    if wrong {
                        failed(format!(
                            "Failed: WRONG MESSAGE. A warning with of the correct category ({}) \
                             was issued, but it did not match the given match regex ({})",
                            class.map_or("Warning", ErrorKind::python_name),
                            crate::parsing::pyrepr::str_repr(&pattern)
                        ));
                    }
                }
                if stacklevel && found.iter().any(|w| !w.of_user) {
                    failed("Failed: Warning has the wrong stacklevel.".to_string());
                }
                answer
            }
        }
    }
}

fn action(o: &Obj) -> Action {
    match o {
        Obj::Str(s) => match &**s {
            "error" => Action::Error,
            "ignore" => Action::Ignore,
            "always" => Action::Show,
            "default" | "module" | "once" => not_ported("warnings that are shown only once"),
            s => raise(ErrorKind::ValueError, format!("invalid action: '{s}'")),
        },
        o => type_error(format!("action must be a string, not {}", type_name(o))),
    }
}

fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => type_error(format!("expected a string, got {}", type_name(o))),
    }
}

/// The functions of `warnings`, and `sympy_deprecation_warning`.
pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        // (it is a function of C)
        "warnings.warn" | "_warnings.warn" => {
            let of_user = !matches!(args.take("stacklevel"), Some(Obj::Int(n)) if n > Int::from(2));
            let [message, category] = args.bind(["message", "category"], 1);
            let message = message.expect("required");
            let warning = match &message {
                Obj::Inst(i) if is_warning(i.path()) => Warning {
                    category: kind(&dispatch::object(i.path(), true))
                        .unwrap_or(ErrorKind::UserWarning),
                    message: match i.args().first() {
                        Some(Obj::Str(s)) if i.is(CIPHER) => Some(format!("\n\t{s}")),
                        Some(Obj::Str(s)) => Some(s.to_string()),
                        _ => None,
                    },
                    of_user,
                },
                message => Warning {
                    category: match category.filter(|c| !matches!(c, Obj::None)) {
                        None => ErrorKind::UserWarning,
                        Some(c) => {
                            kind(&c).unwrap_or_else(|| not_ported("warnings of the class Warning"))
                        }
                    },
                    message: Some(text(message)),
                    of_user,
                },
            };
            warnings::give(warning);
        }
        "warnings.simplefilter" => {
            let [shown, category] = args.bind(["action", "category"], 1);
            let category = category.as_ref().and_then(kind);
            warnings::filter(action(&shown.expect("required")), category, |_| true);
        }
        "warnings.filterwarnings" => {
            let [shown, message, category] = args.bind(["action", "message", "category"], 1);
            let category = category.as_ref().and_then(kind);
            let pattern = message.map_or(String::new(), |m| text(&m));
            let shown = action(&shown.expect("required"));
            warnings::filter(shown, category, move |w| {
                pattern.is_empty()
                    || match &w.message {
                        Some(m) => starts_with(&pattern, m),
                        None => not_ported("the text of this warning"),
                    }
            });
        }
        "warnings.resetwarnings" => {
            let [] = args.bind([], 0);
            warnings::reset_filters();
        }
        "sympy.utilities.exceptions.sympy_deprecation_warning" => {
            let mut needed = |name: &str| match args.take(name) {
                Some(v) if name == "deprecated_since_version" && !matches!(v, Obj::Str(_)) => {
                    type_error(format!("'{name}' should be a string, got {v:?}"))
                }
                Some(v) => text(&v),
                None => type_error(format!(
                    "sympy_deprecation_warning() missing 1 required keyword-only argument: '{name}'"
                )),
            };
            let version = needed("deprecated_since_version");
            let page = needed("active_deprecations_target");
            // (1 is the line of SymPy's that calls `warn`)
            let of_user = !matches!(args.take("stacklevel"), Some(Obj::Int(n)) if n <= Int::ONE);
            let [message] = args.bind(["message"], 1);
            let message = textwrap::dedent(&text(&message.expect("required")));
            if page.contains(['(', ')', '=']) {
                raise(
                    ErrorKind::ValueError,
                    "active_deprecations_target be the part inside of the '(...)='",
                );
            }
            warnings::give(Warning {
                category: ErrorKind::SymPyDeprecationWarning,
                message: Some(format!(
                    "\n\n{}\n\nSee https://docs.sympy.org/latest/explanation/\
                     active-deprecations.html#{page}\nfor details.\n\nThis has been deprecated \
                     since SymPy version {version}. It\nwill be removed in a future version of \
                     SymPy.\n",
                    message.trim()
                )),
                of_user,
            });
        }
        _ => return Err(args),
    }
    Ok(Obj::None)
}
