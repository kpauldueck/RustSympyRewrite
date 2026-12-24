//! How the objects of `sympy.vector` are drawn: `_print_BasisDependent`,
//! `_print_Cross` and its neighbours of `sympy/printing/pretty/pretty.py`,
//! and `BaseScalar._pretty`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::printing::pretty::PrettyPrinter;
use crate::printing::stringpict::Pict;

use super::basisdependent as bd;
use super::printing::sorted_components;
use super::vector;

const TIMES: &str = "\u{d7}";
const NABLA: &str = "\u{2207}";
const DOT: &str = "\u{22c5}";
const INCREMENT: &str = "\u{2206}";
/// `xobj(')_ext', 1)` and `xobj(')_lower_hook', 1)`.
const EXTENSION: char = '\u{239f}';
const LOWER_HOOK: char = '\u{23a0}';

/// `e._pretty_form`.
pub(crate) fn pretty_form(e: &Expr) -> String {
    match e.cls() {
        C::VectorZero => "0".to_string(),
        C::DyadicZero => "(0|0)".to_string(),
        C::BaseDyadic => format!("({}|{})", pretty_form(e.arg(0)), pretty_form(e.arg(1))),
        _ => match e.attr_str("_pretty_form") {
            Some(t) => t.to_string(),
            None => format!("x{}", e.arg(0)),
        },
    }
}

/// `PrettyPrinter._print(e)`, for the classes of this package; `name` is the
/// method it finds.
pub(crate) fn pretty(p: &PrettyPrinter, name: &str, e: &Expr) -> Option<Pict> {
    let sym = p.sym;
    // ``(e)``
    let wrapped = |e: &Expr| p.print(e).left("(").right(")");
    let binary = |op: &str| {
        let right = wrapped(e.arg(1)).left(op).left(")");
        right.left(p.print(e.arg(0))).left("(")
    };
    Some(match name {
        _ if e.is_cls(C::BaseScalar) => Pict::from(pretty_form(e)),
        "_print_Cross" => binary(TIMES),
        "_print_Dot" => binary(DOT),
        "_print_Curl" => wrapped(e.arg(0)).left(TIMES).left(NABLA),
        "_print_Divergence" => wrapped(e.arg(0)).left(DOT).left(NABLA),
        "_print_Gradient" => wrapped(e.arg(0)).left(NABLA),
        "_print_Laplacian" => wrapped(e.arg(0)).left(INCREMENT),
        "_print_BasisDependent" => {
            if !sym.unicode {
                raise(
                    ErrorKind::NotImplementedError,
                    "ASCII pretty printing of BasisDependent is not implemented",
                );
            }
            basis_dependent(p, e)
        }
        _ => return None,
    })
}

fn basis_dependent(p: &PrettyPrinter, e: &Expr) -> Pict {
    if bd::is_zero(e) {
        return Pict::from(pretty_form(e));
    }
    let items: Vec<Expr> = if vector::is_vector(e) {
        vector::separate(e).iter().map(|(_, v)| v.clone()).collect()
    } else {
        vec![e.clone()]
    };
    let mut o1: Vec<String> = Vec::new();
    let mut vectors: Vec<String> = Vec::new();
    for vect in &items {
        for (k, v) in &sorted_components(vect) {
            let k = pretty_form(k);
            o1.push(if py_eq(v, &s::one()) {
                k.clone()
            } else if py_eq(v, &s::negative_one()) {
                format!("(-1) {k}")
            } else {
                // We always wrap the measure numbers in parentheses
                format!("{} {k}", p.print(v).parens(p.sym).text())
            });
            vectors.push(k);
        }
    }
    if let Some(t) = o1[0].strip_prefix(" + ") {
        o1[0] = t.to_string();
    } else if let Some(t) = o1[0].strip_prefix(' ') {
        o1[0] = t.to_string();
    }
    // Fixing the newlines
    let mut flag = vec![0; o1.len()];
    for (i, part) in o1.iter_mut().enumerate() {
        // XXX: What is this hack?
        if part.contains('\n') {
            let text = part.replace(&vectors[i], "");
            *part = place(&text, &vectors[i], &mut flag[i]);
        }
    }
    let mut o1: Vec<Vec<String>> = o1
        .iter()
        .map(|x| x.split('\n').map(str::to_string).collect())
        .collect();
    let height = o1.iter().map(Vec::len).max().expect("a part");
    let len = |t: &str| t.chars().count();
    if flag.contains(&1) {
        // If there was a fractional scalar
        for (parts, flag) in o1.iter_mut().zip(&mut flag) {
            if parts.len() == 1 {
                parts.insert(0, " ".repeat(len(&parts[0])));
                *flag = 1;
            }
        }
    }
    let mut strs = vec![String::new()];
    // sum(lengths[:-1]) + 3*(len(lengths) - 1)
    let mut before = 0;
    for (parts, &flag) in o1.iter().zip(&flag) {
        let width = len(&parts[flag]);
        for j in 0..height {
            if j >= strs.len() {
                strs.push(" ".repeat(before));
            }
            match parts.get(j) {
                Some(t) if j == flag => strs[j] += &format!("{t} + "),
                Some(t) => {
                    let fill = (width + 3).saturating_sub(len(t));
                    strs[j] += &format!("{t}{}", " ".repeat(fill));
                }
                None => strs[j] += &" ".repeat(width + 3),
            }
        }
        before += width + 3;
    }
    let cut = |t: &String| -> String {
        let n = len(t).saturating_sub(3);
        t.chars().take(n).collect()
    };
    Pict::from(strs.iter().map(cut).collect::<Vec<_>>().join("\n"))
}

/// Puts `vector` after the right parenthesis of a measure number of several
/// lines: in the first line that ends with its middle part, or else after
/// its last corner.
fn place(text: &str, vector: &str, flag: &mut usize) -> String {
    let put = |at: usize, c: char| {
        let (head, tail) = (&text[..at], &text[at + c.len_utf8()..]);
        format!("{head}{c} {vector}{tail}")
    };
    if text.contains(EXTENSION) {
        // If scalar is a fraction
        *flag = 1;
        if let Some(at) = text.find(&format!("{EXTENSION}\n")) {
            return put(at, EXTENSION);
        }
    } else if let Some(at) = text.rfind(LOWER_HOOK) {
        *flag = 1;
        return put(at, LOWER_HOOK);
    }
    text.to_string()
}
