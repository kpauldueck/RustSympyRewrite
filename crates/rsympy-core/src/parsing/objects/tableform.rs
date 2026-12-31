//! `sympy.printing.tableform.TableForm`: tables with headings, for `str` and
//! `latex`.

use std::rc::Rc;

use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::expr::Expr;

use super::super::dispatch;
use super::super::eval::{self, Args, py_eq, sympify, sympify_expr, type_error, type_name};
use super::super::instance::{Inst, int};
use super::super::protocol::{ObjectArea, Print};
use super::super::pyobj::Obj;
use super::{items, required, value_error};

pub(crate) const OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.printing.tableform.",
    method,
    print,
    ..ObjectArea::NONE
};

/// `str(o)`.
fn str_of(o: &Obj) -> String {
    let f = dispatch::object("builtins.str", true);
    match dispatch::call(&f, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("str() gives a string"),
    }
}

/// `o == "automatic"`.
fn automatic(o: &Obj) -> bool {
    matches!(o, Obj::Str(s) if &**s == "automatic")
}

fn std_align(a: &str) -> String {
    let a = a.trim().to_lowercase();
    let known = match a.as_str() {
        "left" | "<" => "l",
        "right" | ">" => "r",
        "center" | "^" => "c",
        _ => return a,
    };
    known.to_string()
}

/// An item of the table as an expression.
fn cell(o: &Obj, pad: &Expr, ok_none: bool) -> Expr {
    if matches!(o, Obj::None) && !ok_none {
        return pad.clone();
    }
    if matches!(o, Obj::None) {
        // Tuple(None): sympify(None) is None
        not_ported("a TableForm with None in it");
    }
    match catch(|| sympify(o)) {
        Ok(Obj::Expr(e)) => e,
        Ok(o) => sympify_expr(&o),
        Err(e) if e.kind == ErrorKind::SympifyError => crate::symbol::symbol(&str_of(o)),
        Err(e) => crate::error::reraise(e),
    }
}

/// `TableForm.__init__(data, **kwarg)`.
fn init(t: &Inst, args: &mut Args) {
    let mut take = |name: &str| {
        let i = args.kw.iter().position(|(k, _)| k == name)?;
        Some(args.kw.remove(i).1)
    };
    let names = ["pad", "headings", "alignments", "formats", "wipe_zeros"];
    let [pad, headings, alignments, formats, wipe_zeros] = names.map(&mut take);
    // (other keywords are ignored)
    args.kw.clear();
    let [data] = args.bind(["data"], 1);
    let data = match required(data) {
        m @ Obj::Matrix(_) => dispatch::call(&dispatch::attribute(&m, "tolist"), vec![], vec![]),
        data => data,
    };
    let Obj::List(data) = &data else {
        // (`data[i] = line`)
        not_ported(format!("a TableForm of a {}", type_name(&data)));
    };
    let rows = data.borrow().clone();
    let h = rows.len() as i64;
    // fill out any short lines
    let (pad, ok_none) = match pad {
        None | Some(Obj::None) => (crate::symbol::symbol(" "), true),
        Some(Obj::Str(p)) => (crate::symbol::symbol(&p), false),
        Some(_) => type_error("name should be a string, not something else"),
    };
    let Some(w) = rows.iter().map(|l| items(l).len()).max() else {
        value_error("max() iterable argument is empty");
    };
    let line = |line: &Obj| {
        // (the lists that were given are changed)
        let Obj::List(line) = line else {
            not_ported(format!("a {} as a line of a TableForm", type_name(line)));
        };
        let given = line.borrow().clone();
        let mut row: Vec<Expr> = given.iter().map(|o| cell(o, &pad, ok_none)).collect();
        row.resize(w, pad.clone());
        *line.borrow_mut() = row.iter().cloned().map(Obj::Expr).collect();
        crate::containers::tuple(row)
    };
    let lines = crate::containers::tuple(rows.iter().map(line).collect());
    let numbers = [h, w as i64].map(|n| Obj::PyRange(1, n + 1, 1));
    let headings = match headings {
        None => vec![Obj::None, Obj::None],
        Some(o) if automatic(&o) => numbers.to_vec(),
        Some(o) => {
            let given = items(&o);
            match given.len() {
                2 => {}
                0 | 1 => value_error(format!(
                    "not enough values to unpack (expected 2, got {})",
                    given.len()
                )),
                _ => value_error("too many values to unpack (expected 2)"),
            }
            let pick = |(o, n): (Obj, Obj)| if automatic(&o) { n } else { o };
            given.into_iter().zip(numbers).map(pick).collect()
        }
    };
    let alignments = alignments.unwrap_or_else(|| Obj::str("l"));
    let allowed = |a: &str| matches!(a, "l" | "r" | "c");
    let all = match &alignments {
        Obj::Str(s) => std_align(s),
        a => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'strip'", type_name(a)),
        ),
    };
    let mut align: Vec<Obj> = if allowed(&all) {
        vec![Obj::str(&all); w]
    } else {
        let one = |a: char| match std_align(&a.to_string()) {
            a if allowed(&a) => Obj::str(&a),
            _ => value_error(format!(
                "alignment \"{}\" unrecognized",
                str_of(&alignments)
            )),
        };
        str_of(&alignments).chars().map(one).collect()
    };
    let mut head_align = Obj::str("r");
    if headings[0].truthy() && align.len() == w + 1 {
        head_align = align.remove(0);
    }
    if align.len() != w {
        value_error(format!(
            "wrong number of alignments: expected {w} but got {}",
            align.len()
        ));
    }
    for (name, v) in [
        ("_w", int(w as i64)),
        ("_h", int(h)),
        ("_lines", Obj::Expr(lines)),
        ("_headings", Obj::list(headings)),
        ("_head_align", head_align),
        ("_alignments", Obj::list(align)),
        (
            "_column_formats",
            formats.unwrap_or_else(|| Obj::list(vec![Obj::None; w])),
        ),
        ("_wipe_zeros", wipe_zeros.unwrap_or(Obj::Bool(true))),
    ] {
        t.set(name, v);
    }
}

/// What both printers need of a table. Reading it turns the headings into
/// strings, as printing does.
struct Table {
    width: usize,
    lines: Vec<Vec<Expr>>,
    /// Of the rows, and of the columns.
    headings: [Option<Vec<String>>; 2],
    head_align: String,
    alignments: Vec<String>,
    wipe_zeros: bool,
}

impl Table {
    fn read(t: &Rc<Inst>) -> Table {
        let width = eval::index(&t.attr("_w"))
            .and_then(|n| n.as_i64())
            .unwrap_or(0) as usize;
        let lines = sympify_expr(&t.attr("_lines"));
        let headings = items(&t.attr("_headings"));
        let texts = |o: &Obj| {
            o.truthy()
                .then(|| items(o).iter().map(str_of).collect::<Vec<_>>())
        };
        let rows = texts(&headings[0]);
        let columns = texts(&headings[1]).map(|mut v| {
            if v.len() < width {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            v.truncate(width);
            v
        });
        let object = |v: &Option<Vec<String>>, old: &Obj| match v {
            Some(v) => Obj::list(v.iter().map(|s| Obj::str(s)).collect()),
            None => old.clone(),
        };
        let printed = vec![object(&rows, &headings[0]), object(&columns, &headings[1])];
        match t.attr("_headings") {
            Obj::List(l) => *l.borrow_mut() = printed,
            _ => unreachable!("a list"),
        }
        Table {
            width,
            lines: lines.args().iter().map(|l| l.args().to_vec()).collect(),
            headings: [rows, columns],
            head_align: str_of(&t.attr("_head_align")),
            alignments: items(&t.attr("_alignments")).iter().map(str_of).collect(),
            wipe_zeros: t.attr("_wipe_zeros").truthy(),
        }
    }

    /// The heading of row `i`.
    fn row_heading(&self, i: usize) -> Option<&str> {
        let v = self.headings[0].as_ref()?;
        match v.get(i) {
            Some(s) => Some(s),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    }
}

fn len(s: &str) -> usize {
    s.chars().count()
}

/// `s.center(w)`.
fn center(s: &str, w: usize) -> String {
    let pad = w.saturating_sub(len(s));
    let left = pad / 2 + (pad & w & 1);
    format!("{}{s}{}", " ".repeat(left), " ".repeat(pad - left))
}

/// `TableForm._sympystr(p)`.
fn text(t: &Rc<Inst>) -> String {
    let t = Table::read(t);
    let item = |e: &Expr| match crate::printing::str_of(e) {
        s if t.wipe_zeros && s == "0" => " ".to_string(),
        s => s,
    };
    let lines: Vec<Vec<String>> = (t.lines.iter())
        .map(|l| l.iter().map(item).collect())
        .collect();
    let widest = |j: usize| {
        let head = t.headings[1].iter().map(|v| len(&v[j]));
        lines.iter().map(|l| len(&l[j])).chain(head).max()
    };
    let widths: Vec<usize> = (0..t.width).map(|j| widest(j).unwrap_or(0)).collect();
    let head_width = (t.headings[0].iter().flatten())
        .map(|s| len(s))
        .max()
        .unwrap_or(0);
    // '%-5s' or '%5s'
    let aligned = |s: &str, align: &str, w: usize| {
        let pad = " ".repeat(w.saturating_sub(len(s)));
        match align {
            "l" => format!("{s}{pad}"),
            _ => format!("{pad}{s}"),
        }
    };
    let format = |head: Option<&str>, cells: &[String]| {
        let mut v: Vec<String> = Vec::new();
        if let Some(head) = head {
            v.push(aligned(head, &t.head_align, head_width));
            v.push("|".to_string());
        }
        v.extend(
            (cells.iter().zip(&t.alignments).zip(&widths)).map(|((s, a), w)| aligned(s, a, *w)),
        );
        v.join(" ")
    };
    let mut out = Vec::new();
    if let Some(d) = &t.headings[1] {
        let first = format(t.headings[0].as_ref().map(|_| ""), d);
        out.push(first.clone());
        out.push("-".repeat(len(&first)));
    }
    for (i, line) in lines.iter().enumerate() {
        let centered = |(j, s): (usize, &String)| match t.alignments[j].as_str() {
            "c" => center(s, widths[j]),
            _ => s.clone(),
        };
        let cells: Vec<String> = line.iter().enumerate().map(centered).collect();
        let head = t.row_heading(i).map(|s| match t.head_align.as_str() {
            "c" => center(s, head_width),
            _ => s.to_string(),
        });
        out.push(format(head.as_deref(), &cells));
    }
    out.join("\n")
}

/// `TableForm._latex(printer)`; `print` is `printer._print`.
fn latex(t: &Rc<Inst>, print: &Print) -> String {
    let formats = items(&t.attr("_column_formats"));
    let t = Table::read(t);
    let mut alignments = t.alignments.clone();
    if t.headings[0].is_some() {
        alignments.insert(0, t.head_align.clone());
    }
    let mut s = format!("\\begin{{tabular}}{{{}}}\n", alignments.join(" "));
    let row = |head: Option<&str>, d: &[String]| {
        let cells: Vec<&str> = (head.into_iter())
            .chain(d.iter().map(String::as_str))
            .collect();
        format!("{} \\\\\n", cells.join(" & "))
    };
    if let Some(d) = &t.headings[1] {
        s += &row(t.headings[0].as_ref().map(|_| ""), d);
        s += "\\hline\n";
    }
    for (i, line) in t.lines.iter().enumerate() {
        let cell = |(j, x): (usize, &Expr)| {
            if t.wipe_zeros && py_eq(&Obj::Expr(x.clone()), &Obj::Int(0.into())) {
                return " ".to_string();
            }
            match formats.get(j) {
                None => raise(ErrorKind::IndexError, "list index out of range"),
                Some(f @ Obj::Str(_)) if f.truthy() => {
                    str_of(&dispatch::binary("%", f, &Obj::Expr(x.clone())))
                }
                // (a function: isinstance(f, FunctionType))
                Some(f) if f.truthy() && type_name(f) == "function" => {
                    let given = vec![Obj::Expr(x.clone()), int(i as i64), int(j as i64)];
                    match eval::call(f, given, vec![]) {
                        Obj::None => print(&Obj::Expr(x.clone())),
                        Obj::Str(s) => s.to_string(),
                        o => type_error(format!(
                            "sequence item {}: expected str instance, {} found",
                            j + usize::from(t.headings[0].is_some()),
                            type_name(&o)
                        )),
                    }
                }
                Some(f) if f.truthy() => not_ported("a TableForm with this format"),
                Some(_) => format!("${}$", print(&Obj::Expr(x.clone()))),
            }
        };
        let cells: Vec<String> = line.iter().enumerate().map(cell).collect();
        s += &row(t.row_heading(i), &cells);
    }
    s + "\\end{tabular}"
}

fn method(_owner: &str, name: &str, t: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "__init__" => {
            init(t, args);
            Obj::None
        }
        "as_matrix" => {
            let f = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
            dispatch::call(&f, vec![t.attr("_lines")], vec![])
        }
        "as_str" | "__str__" | "__repr__" => Obj::str(&text(t)),
        "as_latex" => {
            let f = dispatch::object("sympy.latex", false);
            dispatch::call(&f, vec![Obj::Inst(t.clone())], vec![])
        }
        _ => return None,
    })
}

fn print(_owner: &str, name: &str, o: &Obj, print: &Print) -> Option<String> {
    let Obj::Inst(t) = o else { return None };
    match name {
        "_sympystr" => Some(text(t)),
        "_latex" => Some(latex(t, print)),
        _ => None,
    }
}
