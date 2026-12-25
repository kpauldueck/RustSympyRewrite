//! The `TypeError`s of calls that do not fit the parameters of SymPy's
//! functions ([`SIGNATURES`]), which Python raises before a function runs.

use std::cell::RefCell;
use std::sync::{LazyLock, Mutex, PoisonError};

use rsympy_num::HashMap;

use crate::generated::ClassId;
use crate::places::{Places, places};

use super::eval::{Args, type_error};
use super::generated_signatures::SIGNATURES;
use super::members;
use super::namespace::{NsEntry, NsKind};
use super::pyobj::Obj;

/// What a method gets before the arguments of a call.
#[derive(Clone, Copy, PartialEq, Debug)]
enum First {
    /// The object, unless the class is asked for the function.
    Object,
    /// The class.
    Class,
    /// Nothing.
    Nothing,
}

#[derive(Debug)]
struct Signature {
    /// What errors call the function.
    name: &'static str,
    first: First,
    /// The parameters that can be given by place.
    places: Vec<&'static str>,
    /// How many of them have no default.
    least: usize,
    /// How many of them have no name in a call.
    unnamed: usize,
    /// Those that are given by name only, and whether they have a default.
    named: Vec<(&'static str, bool)>,
    more_places: bool,
    more_names: bool,
}

impl Signature {
    fn new(path: &'static str, text: &'static str) -> Signature {
        let (first, text) = match text.strip_prefix('@').and_then(|t| t.split_once(' ')) {
            Some(("static", t)) => (First::Nothing, t),
            Some((_, t)) => (First::Class, t),
            None => (First::Object, text),
        };
        let (name, text) = match text.split_once(": ") {
            Some(parts) => parts,
            None => {
                // (`Class.method`, or a function)
                let mut dots = path.rmatch_indices('.').map(|(i, _)| i);
                let last = dots.next().map_or(0, |i| i + 1);
                let before = dots.next().map_or(0, |i| i + 1);
                let is_class = path[before..].starts_with(|c: char| c.is_uppercase())
                    || super::members::is_known(&path[..last.max(1) - 1]);
                (&path[if is_class { before } else { last }..], text)
            }
        };
        let mut s = Signature {
            name,
            first,
            places: vec![],
            least: 0,
            unnamed: 0,
            named: vec![],
            more_places: false,
            more_names: false,
        };
        let mut by_name = false;
        for word in text.split_whitespace() {
            match word {
                "/" => s.unnamed = s.places.len(),
                "*" => by_name = true,
                "*," => (by_name, s.more_places) = (true, true),
                "**" => s.more_names = true,
                _ => {
                    let name = word.trim_end_matches('=');
                    let default = name.len() < word.len();
                    if by_name {
                        s.named.push((name, default));
                    } else {
                        s.places.push(name);
                        s.least += usize::from(!default);
                    }
                }
            }
        }
        s
    }

    /// Raises the `TypeError` of a call that does not fit; `first` is how many
    /// arguments the call gets before `args`.
    fn check(&self, first: usize, args: &Args) {
        let given = first + args.pos.len();
        let name = self.name;
        let has = |n: &str| args.kw.iter().any(|(k, _)| k == n);
        for (k, _) in &args.kw {
            match self.places.iter().position(|p| p == k) {
                Some(i) if i < self.unnamed && !self.more_names => {
                    let wrong = self.places[..self.unnamed].iter().filter(|n| has(n));
                    let wrong: Vec<&str> = wrong.copied().collect();
                    type_error(format!(
                        "{name}() got some positional-only arguments passed as keyword \
                         arguments: '{}'",
                        wrong.join(", ")
                    ));
                }
                Some(i) if i >= self.unnamed => {
                    if i < given {
                        type_error(format!("{name}() got multiple values for argument '{k}'"));
                    }
                }
                _ if self.more_names || self.named.iter().any(|(n, _)| n == k) => {}
                _ => {
                    let known = self.places[self.unnamed..].iter().copied();
                    let known = known.chain(self.named.iter().map(|(n, _)| *n));
                    unexpected_keyword(name, k, known)
                }
            }
        }
        let most = self.places.len();
        if given > most && !self.more_places {
            let takes = match self.least {
                least if least < most => format!("from {least} to {most}"),
                _ => most.to_string(),
            };
            let s = |n: usize| if n == 1 { "" } else { "s" };
            let by_name = self.named.iter().filter(|(n, _)| has(n)).count();
            let extra = match by_name {
                0 => String::new(),
                n => format!(
                    " positional argument{} (and {n} keyword-only argument{})",
                    s(given),
                    s(n)
                ),
            };
            type_error(format!(
                "{name}() takes {takes} positional argument{} but {given}{extra} {} given",
                if takes == "1" { "" } else { "s" },
                if given == 1 && by_name == 0 {
                    "was"
                } else {
                    "were"
                }
            ));
        }
        if given < self.least {
            let missing = self.places[given..self.least].iter();
            lacks(name, "positional", missing.filter(|n| !has(n)).copied());
        }
        if self.named.iter().any(|(_, default)| !default) {
            let missing = self.named.iter().filter(|(n, d)| !d && !has(n));
            lacks(name, "keyword-only", missing.map(|(n, _)| *n));
        }
    }
}

/// Raises the error of a call without these arguments, if there are any.
fn lacks<'a>(function: &str, kind: &str, names: impl Iterator<Item = &'a str>) {
    let quoted: Vec<String> = names.map(|n| format!("'{n}'")).collect();
    let text = match quoted.as_slice() {
        [] => return,
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        [all @ .., last] => format!("{}, and {last}", all.join(", ")),
    };
    type_error(format!(
        "{function}() missing {} required {kind} argument{}: {text}",
        quoted.len(),
        if quoted.len() == 1 { "" } else { "s" }
    ))
}

/// Raises the error of a keyword that the function does not have.
pub(super) fn unexpected_keyword<'a>(
    function: &str,
    name: &str,
    known: impl Iterator<Item = &'a str>,
) -> ! {
    let hint = suggestion(name, known)
        .map(|s| format!(". Did you mean '{s}'?"))
        .unwrap_or_default();
    type_error(format!(
        "{function}() got an unexpected keyword argument '{name}'{hint}"
    ))
}

const MOVE: usize = 2;

/// `_Py_CalculateSuggestions`
fn suggestion<'a>(name: &str, known: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let mut best: Option<(usize, &str)> = None;
    for item in known.filter(|k| *k != name) {
        let mut limit = (name.len() + item.len() + 3) * MOVE / 6;
        if let Some((d, _)) = best {
            limit = limit.min(d - 1);
        }
        let d = distance(name.as_bytes(), item.as_bytes());
        if d <= limit {
            best = Some((d, item));
        }
        if d == 0 {
            break;
        }
    }
    best.map(|b| b.1)
}

/// The edit distance, where a change of case costs less.
fn distance(a: &[u8], b: &[u8]) -> usize {
    if a.len() > 40 || b.len() > 40 {
        return usize::MAX;
    }
    let swap = |x: u8, y: u8| match (x == y, x.eq_ignore_ascii_case(&y)) {
        (true, _) => 0,
        (_, true) => 1,
        _ => MOVE,
    };
    let mut row: Vec<usize> = (0..=b.len()).map(|i| i * MOVE).collect();
    for (i, x) in a.iter().enumerate() {
        let mut above = row[0];
        row[0] = (i + 1) * MOVE;
        for (j, y) in b.iter().enumerate() {
            let new = (above + swap(*x, *y)).min((row[j] + MOVE).min(row[j + 1] + MOVE));
            above = std::mem::replace(&mut row[j + 1], new);
        }
    }
    row[b.len()]
}

/// The parameters of the function with this path.
fn signature(path: &str) -> Option<&'static Signature> {
    /// Those that were asked for. (A map of all would cost the first call of
    /// each process 1.6 ms.)
    static PARSED: LazyLock<Mutex<HashMap<usize, &'static Signature>>> =
        LazyLock::new(Mutex::default);
    let at = PLACES.find(path, |i| SIGNATURES[i].0)?;
    let mut parsed = PARSED.lock().unwrap_or_else(PoisonError::into_inner);
    Some(parsed.entry(at).or_insert_with(|| {
        let (path, text) = SIGNATURES[at];
        Box::leak(Box::new(Signature::new(path, text)))
    }))
}

#[allow(long_running_const_eval)]
static PLACES: Places<16384> = places!(16384; i < SIGNATURES.len() => SIGNATURES[i].0);

/// The parameters of the method `name` of a class.
fn of_method(class: &str, name: &str) -> Option<&'static Signature> {
    let owner = members::owner(class, name)?;
    signature(&format!("{owner}.{name}"))
}

type Known = Option<&'static Signature>;

thread_local! {
    /// The functions and classes that were called, by the address of their
    /// path.
    static CALLED: RefCell<HashMap<usize, Known>> = RefCell::default();
    /// The methods of expressions that were called.
    static METHODS: RefCell<HashMap<ClassId, HashMap<String, Known>>> = RefCell::default();
}

/// Raises the `TypeError` of a call of a function or a class that does not
/// fit.
pub(super) fn check_call(e: &NsEntry, args: &Args) {
    let at = e.target.as_ptr().addr();
    let known = CALLED.with(|c| c.borrow().get(&at).copied());
    let s = known.unwrap_or_else(|| {
        let s = if e.kind == NsKind::Type {
            // (`__new__` comes first)
            ["__new__", "__init__"]
                .into_iter()
                .find_map(|n| signature(&format!("{}.{n}", members::owner(e.target, n)?)))
        } else {
            signature(e.target)
        };
        CALLED.with(|c| c.borrow_mut().insert(at, s));
        s
    });
    if let Some(s) = s {
        // (a class method, as an attribute of the class, gets it too)
        let first = e.kind == NsKind::Type || s.first == First::Class;
        s.check(usize::from(first), args);
    }
}

/// Raises the `TypeError` of a call of a method that does not fit.
pub(super) fn check_method(o: &Obj, name: &str, args: &Args) {
    let s = match o {
        Obj::Expr(e) => {
            let cls = e.cls();
            let known = METHODS.with(|m| m.borrow().get(&cls)?.get(name).copied());
            known.unwrap_or_else(|| {
                let s = of_method(crate::generated::CLASSES[cls as usize].path, name);
                METHODS.with(|m| {
                    let mut m = m.borrow_mut();
                    m.entry(cls).or_default().insert(name.to_string(), s);
                });
                s
            })
        }
        // (the metaclass of the functions has its own `xreplace`)
        Obj::Entry(_) if name == "xreplace" => None,
        Obj::Entry(e) if e.kind == NsKind::Type => of_method(e.target, name),
        Obj::Int(_) | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) => None,
        o => members::path_of(o).and_then(|p| of_method(&p, name)),
    };
    let Some(s) = s else { return };
    let first = match (s.first, o) {
        (First::Nothing, _) | (First::Object, Obj::Entry(_)) => 0,
        _ => 1,
    };
    s.check(first, args);
}
