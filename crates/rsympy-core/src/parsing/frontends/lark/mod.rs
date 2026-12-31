//! `sympy.parsing.latex.lark`: LaTeX to SymPy with Lark's Earley parser.
//!
//! LaTeX is ambiguous (`f(x)` is a function or a product), and the parser
//! keeps every reading: such a text gives a `lark.Tree` named `_ambig` with
//! the results of all readings, in an order that comes out of Lark's
//! algorithm. So [`earley`] and [`forest`] follow Lark 1.3.1 step by step.
//! The grammar is in `generated_lark.rs`, as Lark compiles SymPy's file.

mod earley;
mod forest;
mod generated_lark;
mod regex;
mod transformer;

use rsympy_num::InOrder;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args};
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;
pub use forest::{Node, Tree};
use generated_lark::{MATRIX_DELIMS, TERMINALS};
pub use transformer::Value;

/// A terminal of the grammar.
pub(crate) struct Terminal {
    name: &'static str,
    pattern: &'static [regex::Node],
}

/// What a rule expands to: a terminal (its index in `TERMINALS`), or the
/// rules of an origin (its index in `ORIGINS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Symbol {
    Terminal(u16),
    Rule(u16),
}

/// A `lark.grammar.Rule`; `order` counts the rules of its origin.
pub(crate) struct Rule {
    origin: u16,
    order: u16,
    expansion: &'static [Symbol],
}

/// `lark.Token`: a `str` that knows its terminal. (Its place in the text is
/// left out: nothing in SymPy looks at it.)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    terminal: u16,
    pub text: Rc<str>,
}

impl Token {
    /// `token.type`.
    pub fn kind(&self) -> &'static str {
        TERMINALS[self.terminal as usize].name
    }
}

/// `sympy.parsing.latex.check_matrix_delimiters(latex_str)`.
pub fn check_matrix_delimiters(latex_str: &str) {
    let text: Vec<char> = latex_str.chars().collect();
    // (where it starts, which pair it belongs to, whether it is the end)
    let mut spans = Vec::new();
    for (i, (begin, end)) in MATRIX_DELIMS.iter().enumerate() {
        for (pattern, is_end) in [(begin, false), (end, true)] {
            let found = regex::find_all(pattern, &text);
            spans.extend(found.into_iter().map(|at| (at, i, is_end)));
        }
    }
    spans.in_order_by_key(|&(at, ..)| at);
    for pair in spans.chunks(2) {
        let (at, kind, is_end) = pair[0];
        let wrong = if is_end {
            "Extra end of a matrix, or missing begin,"
        } else if pair.len() == 1 {
            "Extra begin of a matrix, or missing end,"
        } else if (pair[1].1, pair[1].2) != (kind, true) {
            "Another end of a matrix than expected for the begin"
        } else {
            continue;
        };
        raise(
            ErrorKind::LaTeXParsingError,
            format!("{wrong} at index {at} of LaTeX string: {latex_str}"),
        );
    }
}

/// `Lark.parse(s)` with the grammar of SymPy's parser.
pub fn parse_tree(s: &str) -> Node {
    forest::Builder::new(&earley::parse(s)).tree()
}

/// `parse_latex_lark(s)`.
pub fn parse_latex_lark(s: &str) -> Value {
    transformer::transform(&parse_tree(s))
}

/// `parse_latex_lark(s)` as an object of the evaluator.
pub(crate) fn parse_object(s: &str) -> Obj {
    object(&parse_latex_lark(s))
}

fn object(v: &Value) -> Obj {
    match v {
        Value::Obj(o) => o.clone(),
        Value::Tuple(items) => Obj::tuple(items.iter().map(object).collect()),
        Value::Tree(data, children) => Obj::Py(Rc::new(LarkTree {
            data,
            children: children.iter().map(object).collect(),
        })),
        Value::Token(_) => not_ported("a lark.Token as an object"),
    }
}

/// The `lark.Tree` that `parse_latex_lark` returns for an ambiguous text: the
/// expressions that it can mean.
struct LarkTree {
    data: &'static str,
    children: Vec<Obj>,
}

/// The class of [`LarkTree`].
pub(crate) const TREE: &str = "lark.tree.Tree";

/// What a `lark.Tree` has, besides what every object has.
const MEMBERS: [&str; 17] = [
    "_meta",
    "_pretty",
    "_pretty_label",
    "_rich",
    "children",
    "copy",
    "data",
    "expand_kids_by_data",
    "find_data",
    "find_pred",
    "find_token",
    "iter_subtrees",
    "iter_subtrees_topdown",
    "meta",
    "pretty",
    "scan_values",
    "set",
];

/// The AttributeError for a name that no `lark.Tree` has.
fn check_member(name: &str) {
    if !name.starts_with("__") && !MEMBERS.contains(&name) {
        let what = format!("'Tree' object has no attribute '{name}'");
        raise(ErrorKind::AttributeError, what);
    }
}

impl PyObject for LarkTree {
    fn class(&self) -> &'static str {
        TREE
    }

    fn method(&self, name: &str, _: Args) -> Obj {
        check_member(name);
        not_ported(format!("the method {name} of a {TREE}"))
    }

    fn length(&self) -> usize {
        raise(ErrorKind::TypeError, "object of type 'Tree' has no len()")
    }

    fn iterate(&self) -> Vec<Obj> {
        raise(ErrorKind::TypeError, "'Tree' object is not iterable")
    }

    fn subscript(&self, _: &Obj) -> Obj {
        raise(ErrorKind::TypeError, "'Tree' object is not subscriptable")
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of a lark.Tree")
    }

    fn repr(&self) -> Option<String> {
        let f = dispatch::object("builtins.repr", false);
        let children = Obj::list(self.children.clone());
        let children = match &self.children[..] {
            v if v.iter().any(|c| matches!(c, Obj::Py(_))) => {
                let text = |c: &Obj| match dispatch::call(&f, vec![c.clone()], vec![]) {
                    Obj::Str(s) => s.to_string(),
                    _ => unreachable!("a str"),
                };
                format!("[{}]", v.iter().map(text).collect::<Vec<_>>().join(", "))
            }
            _ => match dispatch::call(&f, vec![children], vec![]) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("a str"),
            },
        };
        Some(format!("Tree('{}', {children})", self.data))
    }

    fn eq(&self, other: &Obj) -> bool {
        let Obj::Py(o) = other else { return false };
        o.as_any().downcast_ref::<LarkTree>().is_some_and(|o| {
            o.data == self.data
                && o.children.len() == self.children.len()
                && (self.children.iter().zip(&o.children)).all(|(a, b)| eval::py_eq(a, b))
        })
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match name {
            "data" => Some(Obj::str(self.data)),
            "children" => Some(Obj::list(self.children.clone())),
            _ => {
                check_member(name);
                None
            }
        }
    }
}

/// The functions of `sympy.parsing.latex` that use Lark.
pub(crate) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let text = |o: Option<Obj>| match o {
        Some(Obj::Str(s)) => s,
        _ => not_ported("parsing LaTeX that is no str"),
    };
    match target {
        "sympy.parsing.latex.lark.latex_parser.parse_latex_lark" => {
            let [s] = args.bind(["s"], 1);
            Ok(parse_object(&text(s)))
        }
        // (with its defaults it is what the module makes for itself)
        "sympy.parsing.latex.lark.latex_parser.LarkLaTeXParser"
            if args.pos.is_empty() && args.kw.is_empty() =>
        {
            Ok(crate::parsing::dispatch::object(
                "sympy.parsing.latex.lark.latex_parser._lark_latex_parser",
                false,
            ))
        }
        "sympy.parsing.latex.check_matrix_delimiters" => {
            let [s] = args.bind(["latex_str"], 1);
            check_matrix_delimiters(&text(s));
            Ok(Obj::None)
        }
        "sympy.parsing.latex.parse_latex" => {
            let backend = args.kw.iter().find(|(k, _)| k == "backend");
            match backend.map(|(_, v)| v).or(args.pos.get(2)) {
                Some(Obj::Str(b)) if &**b == "lark" => {
                    let [s, _, _] = args.bind(["s", "strict", "backend"], 1);
                    let s = text(s);
                    check_matrix_delimiters(&s);
                    Ok(parse_object(&s))
                }
                _ => Err(args),
            }
        }
        _ => Err(args),
    }
}
