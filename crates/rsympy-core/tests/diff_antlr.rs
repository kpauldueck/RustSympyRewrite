//! `oracle/diff/core_antlr.json`: whole trees and error messages of SymPy's
//! LaTeX and Autolev parsers.

use crate::common::Value;
use rsympy_core::parsing::frontends::antlr::{Ctx, Language, Node, Token, parse};

fn token(t: &Option<Token>) -> String {
    t.as_ref()
        .map_or("-".to_string(), |t| format!("{}@{}", t.kind, t.index))
}

/// `show` of the generator.
fn show(c: &Ctx) -> String {
    let mut out = format!("({} {} {}", c.label, token(&c.start), token(&c.stop));
    for child in &c.children {
        let (mark, t) = match child {
            Node::Ctx(c) => {
                out += &format!(" {}", show(c));
                continue;
            }
            Node::Token(t) => ("", t),
            Node::Error(t) => ("!", t),
        };
        let at = format!("{}:{}:{}:{}", t.line, t.column, t.start, t.stop);
        out += &format!(
            " {mark}{}@{}:{at}:{}",
            t.kind,
            t.index,
            rsympy_core::py::repr_str(&t.text)
        );
    }
    out + ")"
}

#[test]
fn antlr() {
    crate::common::run("antlr", |v| {
        let lang = match v.str(0) {
            "latex" => Language::Latex,
            _ => Language::Autolev,
        };
        let (tree, errors) = parse(lang, v.str(1), v.str(2)).expect("a rule of the grammar");
        let errors = errors
            .iter()
            .map(|e| Value::Str(format!("{}:{} {}", e.line, e.column, e.msg)));
        Value::List(vec![
            Value::Str(tree.to_string_tree()),
            Value::Str(show(&tree)),
            Value::List(errors.collect()),
        ])
    });
}
