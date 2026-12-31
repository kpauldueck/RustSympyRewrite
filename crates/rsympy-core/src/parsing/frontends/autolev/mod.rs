//! `sympy.parsing.autolev`: Autolev programs to Python source that uses
//! `sympy.physics.mechanics`.
//!
//! SymPy walks the parse tree with an ANTLR listener that writes the code
//! as it goes (`_listener_autolev_antlr.py`). [`listener`] has its state and
//! the statements, [`expressions`] the annotations of expressions,
//! [`declarations`] the declarations and [`commands`] what a function name
//! means as a statement. Its many `try`/`except Exception` are kept: every
//! function answers a [`tree::Py`], and where Python would stop in the
//! middle of an expression, so does `?`.

mod commands;
mod declarations;
mod expressions;
mod generated_autolev;
mod listener;
mod tree;

use super::antlr;
use crate::error::{not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;

/// `parse_autolev(autolev_code, include_numeric=False)`, for a `str` or an
/// open text file, which it reads to the end.
pub(crate) fn route(mut args: Args) -> Obj {
    let [code, include_numeric] = args.bind(["autolev_code", "include_numeric"], 1);
    let code = match code.expect("required") {
        Obj::Str(s) => s.to_string(),
        Obj::TextFile(f) => std::mem::take(&mut *f.borrow_mut()),
        o if crate::parsing::stringio::StringIO::of(&o).is_some() => {
            match crate::parsing::dispatch::method(&o, "read", vec![], vec![]) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("read() gives a str"),
            }
        }
        o => not_ported(format!("parse_autolev of {o:?}")),
    };
    Obj::str(&parse_autolev(
        &code,
        include_numeric.is_some_and(|v| v.truthy()),
    ))
}

/// `parse_autolev(autolev_code, include_numeric)` of
/// `_parse_autolev_antlr.py`, for a `str`.
pub fn parse_autolev(autolev_code: &str, include_numeric: bool) -> String {
    let (tree, _errors) = match antlr::parse(antlr::Language::Autolev, "prog", autolev_code) {
        Ok(v) => v,
        Err(e) => crate::error::reraise(e),
    };
    let written = tree::Tree::new(tree).and_then(|tree| {
        let mut l = listener::Listener::new(tree, include_numeric);
        l.walk()?;
        Ok(l.output_code)
    });
    written.unwrap_or_else(|kind| raise(kind, "parse_autolev"))
}
