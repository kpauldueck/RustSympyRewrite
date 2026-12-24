//! Objects of `sympy.printing` that Python code can hold: a `TableForm`, and
//! the printers `StrPrinter`, `ReprPrinter` and `PrettyPrinter`. (Those of
//! code are `parsing::routes_printing`'s, `LatexPrinter` is in
//! `physics::vector::printing`.)

use std::rc::Rc;

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated_codeprinters::PRINT_NAMES;
use crate::parsing::eval::{self, Args, index, sympify, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{ObjectArea, Print};
use crate::parsing::routes::{repr_settings, str_settings};
use crate::parsing::routes_printing::pretty_settings;
use crate::parsing::{Obj, dispatch};

use super::obj_from_py;
use super::pretty::pretty;
use super::repr::ReprPrinter;
use super::str::StrPrinter;

pub(crate) static STR: ObjectArea = ObjectArea {
    prefix: "sympy.printing.str.",
    method: str_printer,
    ..ObjectArea::NONE
};

pub(crate) static REPR: ObjectArea = ObjectArea {
    prefix: "sympy.printing.repr.",
    method: repr_printer,
    ..ObjectArea::NONE
};

pub(crate) static PRETTY: ObjectArea = ObjectArea {
    prefix: "sympy.printing.pretty.pretty.",
    method: pretty_printer,
    ..ObjectArea::NONE
};

/// `Printer.__init__`, which `StrPrinter` and the like do not override.
pub(crate) static PRINTER: ObjectArea = ObjectArea {
    prefix: "sympy.printing.printer.",
    method: |_, name, obj, args| match obj.path() {
        STR_PRINTER | STR_REPR_PRINTER => str_printer("", name, obj, args),
        REPR_PRINTER => repr_printer("", name, obj, args),
        PRETTY_PRINTER => pretty_printer("", name, obj, args),
        LATEX_PRINTER => crate::physics::vector::printing::latex_printer(name, obj, args),
        _ => None,
    },
    ..ObjectArea::NONE
};

pub(crate) static TABLE_FORM: ObjectArea = ObjectArea {
    prefix: "sympy.printing.tableform.",
    method: table_method,
    print: |_, name, obj, print| {
        let Obj::Inst(t) = obj else { return None };
        match name {
            "_sympystr" => Some(table_str(t)),
            "_latex" => Some(table_latex(t, print)),
            _ => None,
        }
    },
    ..ObjectArea::NONE
};

const STR_PRINTER: &str = "sympy.printing.str.StrPrinter";
const STR_REPR_PRINTER: &str = "sympy.printing.str.StrReprPrinter";
const REPR_PRINTER: &str = "sympy.printing.repr.ReprPrinter";
const PRETTY_PRINTER: &str = "sympy.printing.pretty.pretty.PrettyPrinter";
const LATEX_PRINTER: &str = "sympy.printing.latex.LatexPrinter";

// ---------------------------------------------------------------------------
// printers

/// `Printer.__init__(settings)`, `defaults` being `_default_settings`.
fn init(obj: &Rc<Inst>, args: &mut Args, defaults: Vec<(&str, Obj)>) -> Obj {
    let [settings] = args.bind(["settings"], 0);
    let mut all: Vec<(Obj, Obj)> = defaults
        .into_iter()
        .map(|(k, v)| (Obj::str(k), v))
        .collect();
    match settings {
        None | Some(Obj::None) => {}
        Some(Obj::Dict(d)) => {
            for (k, v) in d.borrow().iter() {
                match all.iter_mut().find(|(name, _)| eval::py_eq(name, k)) {
                    Some(slot) => slot.1 = v.clone(),
                    None => type_error(format!("Unknown setting '{}'.", obj_from_py(k))),
                }
            }
        }
        Some(_) => not_ported("a printer's settings that are no dict"),
    }
    obj.set("_str", dispatch::object("builtins.str", true));
    obj.set("_settings", Obj::dict(all));
    obj.set("_context", Obj::dict(vec![]));
    obj.set("_print_level", int(0));
    Obj::None
}

/// The settings as keyword arguments, without those that are `None`.
fn settings(obj: &Rc<Inst>) -> Args {
    let given = obj.attr("_settings");
    let given = given.as_dict().borrow();
    let kw = given.iter().filter(|(_, v)| !matches!(v, Obj::None));
    Args {
        name: obj.class_name(),
        pos: vec![],
        kw: kw
            .map(|(k, v)| (obj_from_py(k).to_string(), v.clone()))
            .collect(),
    }
}

/// Whether `printer._print(e)` calls the method `name` (`_print_Pow`), the
/// class of `e` being one of those that the core prints.
pub(crate) fn is_method_for(e: &Expr, name: &str, has: impl Fn(&str) -> bool) -> bool {
    let first = PRINT_NAMES[e.cls() as usize].iter().find(|n| has(n));
    !e.has_hooks() && first.is_some_and(|n| name.strip_prefix("_print_") == Some(n))
}

/// Whether the class of `obj` has the method for `class`.
pub(crate) fn has_method(obj: &Rc<Inst>, class: &str) -> bool {
    obj.class.lookup(&format!("_print_{class}")).is_some()
}

fn str_printer(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        let defaults = vec![
            ("order", Obj::None),
            ("full_prec", Obj::str("auto")),
            ("sympy_integers", Obj::Bool(false)),
            ("abbrev", Obj::Bool(false)),
            ("perm_cyclic", Obj::Bool(true)),
            ("min", Obj::None),
            ("max", Obj::None),
            ("dps", Obj::None),
        ];
        return Some(init(obj, args, defaults));
    }
    let printer = StrPrinter::new(str_settings(&mut settings(obj)));
    let printer = match obj.path() {
        STR_PRINTER => printer,
        STR_REPR_PRINTER => printer.with_repr_strings(),
        _ => return None,
    };
    Some(Obj::str(&match name {
        "doprint" | "_print" => {
            let [e] = args.bind(["expr"], 1);
            printer.print_obj(&obj_from_py(&e?))
        }
        "emptyPrinter" => {
            let [e] = args.bind(["expr"], 1);
            obj_from_py(&e?).to_string()
        }
        "parenthesize" => {
            let [item, level, strict] = args.bind(["item", "level", "strict"], 2);
            let level = index(&level?)?.as_i64()?.try_into().ok()?;
            printer.parenthesize(&basic(&item?)?, level, strict.is_some_and(|s| s.truthy()))
        }
        "stringify" => {
            let [items, sep, level] = args.bind(["args", "sep", "level"], 2);
            let items: Option<Vec<Expr>> = dispatch::iterate(&items?).iter().map(basic).collect();
            let level = match level {
                Some(l) => index(&l)?.as_i64()?.try_into().ok()?,
                None => 0,
            };
            printer.stringify(&items?, &obj_from_py(&sep?).to_string(), level)
        }
        "_print_Pow" => {
            let [e, rational] = args.bind(["expr", "rational"], 1);
            let e = basic(&e?).filter(Expr::is_Pow)?;
            printer.print_Pow(&e, rational.is_some_and(|r| r.truthy()))
        }
        name => {
            let [e] = args.bind(["expr"], 1);
            let e = basic(&e?)?;
            if !is_method_for(&e, name, |c| has_method(obj, c)) {
                return None;
            }
            printer.print(&e)
        }
    }))
}

fn basic(o: &Obj) -> Option<Expr> {
    match o {
        Obj::Expr(e) => Some(e.clone()),
        _ => None,
    }
}

fn repr_printer(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        let defaults = vec![("order", Obj::None), ("perm_cyclic", Obj::Bool(true))];
        return Some(init(obj, args, defaults));
    }
    let printer = ReprPrinter::new(repr_settings(&mut settings(obj)));
    Some(Obj::str(&match name {
        "doprint" | "_print" => {
            let [e] = args.bind(["expr"], 1);
            printer.print_obj(&obj_from_py(&e?))
        }
        "reprify" => {
            let [items, sep] = args.bind(["args", "sep"], 2);
            let items = dispatch::iterate(&items?);
            let items: Vec<String> = items
                .iter()
                .map(|x| printer.print_obj(&obj_from_py(x)))
                .collect();
            items.join(&obj_from_py(&sep?).to_string())
        }
        name => {
            let [e] = args.bind(["expr"], 1);
            let e = basic(&e?)?;
            if !is_method_for(&e, name, |c| has_method(obj, c)) {
                return None;
            }
            printer.print(&e)
        }
    }))
}

fn pretty_printer(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    match name {
        "__init__" => {
            let defaults = vec![
                ("order", Obj::None),
                ("full_prec", Obj::str("auto")),
                ("use_unicode", Obj::None),
                ("wrap_line", Obj::Bool(true)),
                ("num_columns", Obj::None),
                ("use_unicode_sqrt_char", Obj::Bool(true)),
                ("root_notation", Obj::Bool(true)),
                ("mat_symbol_style", Obj::str("plain")),
                ("imaginary_unit", Obj::str("i")),
                ("perm_cyclic", Obj::Bool(true)),
            ];
            let none = init(obj, args, defaults);
            let unit = obj.attr("_settings");
            let unit = eval::subscript(&unit, &Obj::str("imaginary_unit"));
            match &unit {
                Obj::Str(s) if matches!(&**s, "i" | "j") => {}
                Obj::Str(_) => raise(
                    ErrorKind::ValueError,
                    "'imaginary_unit' must be either 'i' or 'j'",
                ),
                _ => type_error("'imaginary_unit' must a string"),
            }
            Some(none)
        }
        "doprint" => {
            let [e] = args.bind(["expr"], 1);
            let settings = pretty_settings(&mut settings(obj));
            Some(Obj::str(&pretty(&obj_from_py(&e?), settings)))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// TableForm

fn len(o: &Obj) -> usize {
    let len = dispatch::object("builtins.len", false);
    match dispatch::call(&len, vec![o.clone()], vec![]) {
        Obj::Int(n) => n.as_usize().expect("a length"),
        _ => unreachable!("len() gives an int"),
    }
}

/// `str(o)`.
fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => crate::physics::py::str(o),
    }
}

fn symbol(name: &str) -> Obj {
    Obj::Expr(crate::symbol::symbol(name))
}

/// The entry `lj` as `TableForm.__init__` keeps it.
fn entry(lj: &Obj, pad: &Expr, ok_none: bool) -> Obj {
    match lj {
        Obj::None if ok_none => Obj::None,
        Obj::None => Obj::Expr(pad.clone()),
        lj => catch_kind(ErrorKind::SympifyError, || sympify(lj))
            .unwrap_or_else(|| symbol(&text(lj))),
    }
}

/// `_std_align(a)`.
fn std_align(a: &str) -> String {
    let a = a.trim().to_lowercase();
    match a.as_str() {
        "left" | "<" => "l",
        "right" | ">" => "r",
        "center" | "^" => "c",
        a => a,
    }
    .to_string()
}

/// `TableForm.__init__(data, **kwarg)`.
fn table_init(t: &Rc<Inst>, args: &mut Args) -> Obj {
    let mut take = |name: &str| args.take(name);
    let given = ["pad", "headings", "alignments", "formats", "wipe_zeros"].map(&mut take);
    args.kw.retain(|(k, _)| k == "data"); // (any other is ignored)
    let [data] = args.bind(["data"], 1);
    let [pad, headings, alignments, formats, wipe_zeros] = given;
    let data = match data.expect("required") {
        m @ Obj::Matrix(_) => dispatch::method(&m, "tolist", vec![], vec![]),
        data => data,
    };
    let h = len(&data);

    // fill out any short lines
    let pad = pad.filter(|p| !matches!(p, Obj::None));
    let ok_none = pad.is_none();
    let pad = match pad {
        None => crate::symbol::symbol(" "),
        Some(Obj::Str(s)) => crate::symbol::symbol(&s),
        Some(_) => type_error("name should be a string"),
    };
    let lines = dispatch::iterate(&data);
    let Some(w) = lines.iter().map(len).max() else {
        raise(ErrorKind::ValueError, "max() iterable argument is empty")
    };
    let mut rows = vec![];
    for line in &lines {
        let line = match line {
            Obj::List(l) => l,
            _ if len(line) != w => raise(ErrorKind::AttributeError, "no attribute 'extend'"),
            _ if w == 0 => not_ported("a TableForm of empty lines that are no lists"),
            _ => type_error("object does not support item assignment"),
        };
        line.borrow_mut().resize(w, Obj::Expr(pad.clone()));
        for j in 0..w {
            let lj = line.borrow()[j].clone();
            let lj = entry(&lj, &pad, ok_none);
            line.borrow_mut()[j] = lj;
        }
        let row = line.borrow().clone().into_iter().map(|x| match x {
            Obj::Expr(e) => e,
            _ => not_ported("a TableForm with this entry"),
        });
        rows.push(crate::containers::tuple(row.collect()));
    }
    if !matches!(data, Obj::List(_)) {
        type_error("object does not support item assignment");
    }

    let automatic = |o: &Obj| matches!(o, Obj::Str(s) if &**s == "automatic");
    let numbers = |n: usize| Obj::PyRange(1, n as i64 + 1, 1);
    let headings = match headings {
        None => [Obj::None, Obj::None],
        Some(a) if automatic(&a) => [numbers(h), numbers(w)],
        Some(o) => {
            let [h1, h2] = <[Obj; 2]>::try_from(dispatch::iterate(&o)).unwrap_or_else(|_| {
                raise(ErrorKind::ValueError, "values to unpack (expected 2)")
            });
            [
                if automatic(&h1) { numbers(h) } else { h1 },
                if automatic(&h2) { numbers(w) } else { h2 },
            ]
        }
    };

    let alignments = match alignments {
        None => "l".to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => raise(ErrorKind::AttributeError, "no attribute 'strip'"),
    };
    let allowed = |a: &str| matches!(a, "l" | "r" | "c");
    let all = std_align(&alignments);
    let mut aligned = match allowed(&all) {
        true => vec![all; w],
        false => alignments
            .chars()
            .map(|a| std_align(&a.to_string()))
            .collect(),
    };
    if !aligned.iter().all(|a| allowed(a)) {
        raise(
            ErrorKind::ValueError,
            format!("alignment \"{alignments}\" unrecognized"),
        );
    }
    let mut head_align = "r".to_string();
    if headings[0].truthy() && aligned.len() == w + 1 {
        head_align = aligned.remove(0);
    }
    if aligned.len() != w {
        raise(
            ErrorKind::ValueError,
            format!(
                "wrong number of alignments: expected {w} but got {}",
                aligned.len()
            ),
        );
    }

    t.set("_w", int(w as i64));
    t.set("_h", int(h as i64));
    t.set("_lines", Obj::Expr(crate::containers::tuple(rows)));
    t.set("_headings", Obj::list(headings.to_vec()));
    t.set("_head_align", Obj::str(&head_align));
    let aligned = aligned.iter().map(|a| Obj::str(a)).collect();
    t.set("_alignments", Obj::list(aligned));
    let formats = formats.unwrap_or_else(|| Obj::list(vec![Obj::None; w]));
    t.set("_column_formats", formats);
    t.set("_wipe_zeros", wipe_zeros.unwrap_or(Obj::Bool(true)));
    Obj::None
}

/// What the printing methods read.
struct Table {
    w: usize,
    lines: Vec<Vec<Expr>>,
    /// The labels of the rows, if there are any.
    rows: Option<Vec<String>>,
    /// The labels of the columns.
    columns: Option<Vec<String>>,
    head_align: String,
    alignments: Vec<String>,
    wipe_zeros: bool,
}

impl Table {
    fn of(t: &Rc<Inst>) -> Table {
        let w = index(&t.attr("_w"))
            .and_then(|w| w.as_usize())
            .expect("an int");
        let Obj::Expr(lines) = t.attr("_lines") else {
            not_ported("a changed TableForm")
        };
        let headings = t.attr("_headings");
        let labels = |i: usize| Some(headings.as_list().borrow()[i].clone()).filter(Obj::truthy);
        let keep = |i: usize, v: &[String]| {
            headings.as_list().borrow_mut()[i] = Obj::list(v.iter().map(|x| Obj::str(x)).collect());
        };
        let rows = labels(0).map(|h| dispatch::iterate(&h).iter().map(text).collect::<Vec<_>>());
        if let Some(v) = &rows {
            keep(0, v);
        }
        let columns = labels(1).map(|h| {
            let of = |i: usize| text(&eval::subscript(&h, &int(i as i64)));
            (0..w).map(of).collect::<Vec<_>>()
        });
        if let Some(v) = &columns {
            keep(1, v);
        }
        Table {
            w,
            lines: lines.args().iter().map(|l| l.args().to_vec()).collect(),
            rows,
            columns,
            head_align: text(&t.attr("_head_align")),
            alignments: dispatch::iterate(&t.attr("_alignments"))
                .iter()
                .map(text)
                .collect(),
            wipe_zeros: t.attr("_wipe_zeros").truthy(),
        }
    }

    /// `self._headings[0][i]`.
    fn row_label(&self, i: usize) -> Option<String> {
        let rows = self.rows.as_ref()?;
        let label = rows.get(i).cloned();
        Some(label.unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range")))
    }
}

fn width(s: &str) -> usize {
    s.chars().count()
}

/// `s.center(w)`.
fn center(s: &str, w: usize) -> String {
    let marg = w.saturating_sub(width(s));
    let left = marg / 2 + (marg & w & 1);
    format!("{}{s}{}", " ".repeat(left), " ".repeat(marg - left))
}

/// `TableForm._sympystr(p)`.
fn table_str(t: &Rc<Inst>) -> String {
    let t = Table::of(t);
    let mut widths = vec![0; t.w];
    let cells = |line: &Vec<Expr>| -> Vec<String> {
        let wiped = |s: String| match t.wipe_zeros && s == "0" {
            true => " ".to_string(),
            false => s,
        };
        line.iter().map(|x| wiped(super::str_of(x))).collect()
    };
    let lines: Vec<Vec<String>> = t.lines.iter().map(cells).collect();
    for line in lines.iter().chain(&t.columns) {
        for (w, s) in widths.iter_mut().zip(line) {
            *w = width(s).max(*w);
        }
    }
    let head_width = t.rows.iter().flatten().map(|s| width(s)).max();
    let pad = |s: &str, align: &str, w: usize| match align {
        "l" => format!("{s:<w$}"),
        _ => format!("{s:>w$}"),
    };
    // `format_str % (head, *line)`
    let format = |head: Option<&str>, line: &[String]| {
        let mut parts = vec![];
        if let (Some(head), Some(w)) = (head, head_width) {
            parts.extend([pad(head, &t.head_align, w), "|".to_string()]);
        }
        let columns = line.iter().zip(&t.alignments).zip(&widths);
        parts.extend(columns.map(|((s, align), w)| pad(s, align, *w)));
        parts.join(" ")
    };
    let mut out = vec![];
    if let Some(columns) = &t.columns {
        let first_line = format(Some(""), columns);
        let dashes = "-".repeat(width(&first_line));
        out.extend([first_line, dashes]);
    }
    for (i, line) in lines.iter().enumerate() {
        let centered = |(j, s): (usize, &String)| match t.alignments[j].as_str() {
            "c" => center(s, widths[j]),
            _ => s.clone(),
        };
        let line: Vec<String> = line.iter().enumerate().map(centered).collect();
        let head = t.row_label(i).map(|l| match t.head_align.as_str() {
            "c" => center(&l, head_width.unwrap_or(0)),
            _ => l,
        });
        out.push(format(head.as_deref(), &line));
    }
    out.join("\n")
}

/// `TableForm._latex(printer)`.
fn table_latex(obj: &Rc<Inst>, print: &Print) -> String {
    let t = Table::of(obj);
    let formats = obj.attr("_column_formats");
    let head = t.rows.as_ref().map(|_| t.head_align.clone());
    let alignments: Vec<String> = head.into_iter().chain(t.alignments.clone()).collect();
    let mut s = format!("\\begin{{tabular}}{{{}}}\n", alignments.join(" "));
    if let Some(columns) = &t.columns {
        let corner = t.rows.as_ref().map(|_| String::new());
        let d: Vec<String> = corner.into_iter().chain(columns.clone()).collect();
        s += &format!("{} \\\\\n\\hline\n", d.join(" & "));
    }
    for (i, line) in t.lines.iter().enumerate() {
        let mut d: Vec<String> = t.row_label(i).into_iter().collect();
        for (j, x) in line.iter().enumerate() {
            let x = Obj::Expr(x.clone());
            if t.wipe_zeros && eval::py_eq(&x, &int(0)) {
                d.push(" ".to_string());
                continue;
            }
            let f = eval::subscript(&formats, &int(j as i64));
            let v = match &f {
                f if !f.truthy() => {
                    d.push(format!("${}$", print(&x)));
                    continue;
                }
                Obj::Lambda(_) => {
                    let at = [int(i as i64), int(j as i64)];
                    let args = std::iter::once(x.clone()).chain(at).collect();
                    match dispatch::call(&f, args, vec![]) {
                        Obj::None => Obj::str(&print(&x)),
                        v => v,
                    }
                }
                f => dispatch::binary("%", f, &x),
            };
            match v {
                Obj::Str(v) => d.push(v.to_string()),
                _ => type_error("sequence item: expected str instance"),
            }
        }
        s += &format!("{} \\\\\n", d.join(" & "));
    }
    s + "\\end{tabular}"
}


fn table_method(_: &str, name: &str, t: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        return Some(table_init(t, args));
    }
    let _: [Option<Obj>; 0] = args.bind([], 0);
    Some(match name {
        "__str__" | "__repr__" | "as_str" => Obj::str(&table_str(t)),
        "as_latex" => {
            let latex = dispatch::object("sympy.printing.latex.latex", false);
            dispatch::call(&latex, vec![Obj::Inst(t.clone())], vec![])
        }
        "as_matrix" => {
            let matrix = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
            dispatch::call(&matrix, vec![t.attr("_lines")], vec![])
        }
        _ => return None,
    })
}
