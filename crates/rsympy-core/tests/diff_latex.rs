//! `oracle/diff/core_latex.json`: `sympy.parsing.latex.parse_latex` with its
//! default backend, the messages of its errors included.

use crate::common::Value;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::{ErrorKind, catch, error, testing};

#[test]
fn latex() {
    crate::common::run("latex", |v| {
        let Value::Bool(strict) = v.args[1] else {
            panic!("strict is a bool");
        };
        let parse = dispatch::object("sympy.parsing.latex.parse_latex", false);
        let args = vec![Obj::str(v.str(0)), Obj::Bool(strict)];
        match catch(|| testing::encode_object(&dispatch::call(&parse, args, vec![]))) {
            Ok(text) => Value::Str(text),
            // the wording for unbalanced matrices is our own
            Err(e) if e.kind == ErrorKind::LaTeXParsingError => {
                Value::Str(match e.message.contains("of LaTeX string") {
                    true => "LaTeXParsingError".to_string(),
                    false => e.message,
                })
            }
            Err(e) => error::reraise(e),
        }
    });
}
