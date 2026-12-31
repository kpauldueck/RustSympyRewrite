//! `_print_NDimArray` of the LaTeX and the pretty printer, and the array
//! expressions that have methods of their own.

use super::latex::LatexPrinter;
use super::precedence::PREC_FUNC;
use super::pretty::PrettyPrinter;
use super::str::StrPrinter;
use super::stringpict::Pict;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::matrices::{Mat, MatClass};
use crate::tensor::array;

/// The items of the array `e`, nested two axes at a time: `row` joins the
/// last of them, `block` rows. The first axis of an odd rank is one `row`
/// more, for the caller.
fn nest<R: Clone, T>(
    e: &Expr,
    mut item: impl FnMut(&Expr) -> T,
    row: impl Fn(Vec<T>) -> R,
    block: impl Fn(Vec<R>) -> T,
) -> Nested<R, T> {
    let shape = array::shape(e);
    let mut items: Vec<T> = Vec::new();
    if shape.contains(&0) {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    for x in array::flat(e) {
        items.push(item(&x));
    }
    let mut axes = shape.iter().rev().map(|n| *n as usize);
    while let Some(n) = axes.next() {
        let rows = group(items, n).into_iter().map(&row).collect();
        let Some(m) = axes.next() else {
            return Nested::Row(first(rows));
        };
        items = group(rows, m).into_iter().map(&block).collect();
    }
    Nested::Item(first(items))
}

enum Nested<R, T> {
    Row(R),
    Item(T),
}

fn first<T>(v: Vec<T>) -> T {
    v.into_iter().next().expect("one")
}

fn group<T>(v: Vec<T>, n: usize) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    let mut v = v.into_iter().peekable();
    while v.peek().is_some() {
        out.push(v.by_ref().take(n).collect());
    }
    out
}

impl StrPrinter {
    pub(super) fn print_array_expr(&self, method: &str, e: &Expr) -> Option<String> {
        Some(match method {
            "_print_ArraySymbol" => self.print(e.arg(0)),
            "_print_ArrayElement" => {
                let indices: Vec<String> = e.arg(1).args().iter().map(|i| self.print(i)).collect();
                let name = self.parenthesize(e.arg(0), PREC_FUNC, true);
                format!("{name}[{}]", indices.join(", "))
            }
            _ => return None,
        })
    }
}

impl LatexPrinter {
    pub(super) fn print_array_expr(&self, method: &str, e: &Expr) -> Option<String> {
        Some(match method {
            "_print_ArraySymbol" => self.print(e.arg(0)),
            "_print_ArrayElement" => {
                let indices: Vec<String> = e.arg(1).args().iter().map(|i| self.print(i)).collect();
                let name = self.parenthesize(e.arg(0), PREC_FUNC, true);
                format!("{{{{{name}}}_{{{}}}}}", indices.join(", "))
            }
            "_print_NDimArray" => self.print_NDimArray(e),
            _ => return None,
        })
    }

    #[allow(non_snake_case)]
    fn print_NDimArray(&self, e: &Expr) -> String {
        let shape = array::shape(e);
        let Some(last) = shape.last() else {
            return self.print(&array::getitem(e, &[]));
        };
        let env = match &self.settings.mat_str {
            Some(t) => t.as_str(),
            None if self.settings.mode == "inline" => "smallmatrix",
            None if *last <= 10 => "matrix",
            None => "array",
        };
        let columns = match env {
            "array" => format!("{{{}}}", "c".repeat(shape[0] as usize)),
            _ => String::new(),
        };
        let left = self.settings.mat_delim.as_str();
        let right = match left {
            "" => "",
            "(" => ")",
            "[" => "]",
            _ => raise(ErrorKind::KeyError, left.to_string()),
        };
        let delimited = |s: String| match left {
            "" => s,
            _ => format!(r"\left{left}{s}\right{right}"),
        };
        let block = |s: &str| delimited(format!(r"\begin{{{env}}}{columns}{s}\end{{{env}}}"));
        let nested = nest(
            e,
            |x| self.print(x),
            |items| items.join(" & "),
            |rows| {
                let s = block(&rows.join(r"\\"));
                match rows.len() {
                    1 => format!(r"\left[{s}\right]"),
                    _ => s,
                }
            },
        );
        match nested {
            Nested::Row(r) => block(&r),
            Nested::Item(s) => s,
        }
    }
}

impl PrettyPrinter {
    /// `_print_NDimArray`: the array as matrices of matrices.
    pub(super) fn print_array(&self, e: &Expr) -> Pict {
        if array::shape(e).is_empty() {
            return self.print(&array::getitem(e, &[]));
        }
        let mat = |rows: Vec<Vec<Expr>>| {
            let (r, c) = (rows.len(), rows[0].len());
            Mat::new(MatClass::ImmutableDense, r, c, rows.concat()).to_expr()
        };
        let nested = nest(
            e,
            Expr::clone,
            |items| items,
            |rows| {
                let one = rows.len() == 1;
                let m = mat(rows);
                if one { mat(vec![vec![m]]) } else { m }
            },
        );
        self.print(&match nested {
            Nested::Row(r) => mat(vec![r]),
            Nested::Item(m) => m,
        })
    }
}
