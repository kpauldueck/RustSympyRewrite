//! How the objects of `sympy.tensor.tensor` print: their `_print` methods,
//! and the `_print_<Class>` of `sympy.printing.latex`.

use super::tensor::*;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::printing::latex::LatexPrinter;
use crate::printing::precedence::{PREC_MUL, precedence, precedence_traditional};
use crate::printing::pretty::PrettyPrinter;
use crate::printing::pretty_symbology::Symbology;
use crate::printing::stringpict::{FUNC, MUL, Pict, row};
use crate::py::PyDict;
use rsympy_num::InOrder;

/// `expr._print()`.
pub(crate) fn own_str(e: &Expr) -> String {
    match e.cls() {
        C::TensorHead | C::WildTensorHead => {
            // "%s(%s)" % (self.name, ",".join([str(x) for x in self.index_types]))
            let types: Vec<String> = head_index_types(e).iter().map(py_str).collect();
            format!("{}({})", head_name(e), types.join(","))
        }
        C::Tensor | C::WildTensor => {
            let indices: Vec<String> = get_indices(e).iter().map(Expr::to_string).collect();
            let name = head_name(e.arg(0));
            if ext_rank(e) == 0 {
                name.to_string()
            } else {
                format!("{name}({})", indices.join(", "))
            }
        }
        C::TensAdd => {
            let terms: Vec<String> = e.args().iter().map(Expr::to_string).collect();
            join_terms(&terms)
        }
        _ => {
            let minus = if is_up(e) { "" } else { "-" };
            format!("{minus}{}", index_name(e))
        }
    }
}

/// `str(e)`, which `TensorIndexType` has a method for.
pub(crate) fn py_str(e: &Expr) -> String {
    if e.is_cls(C::TensorIndexType) {
        type_name(e).to_string()
    } else {
        e.to_string()
    }
}

/// The `__str__` and `__repr__` of the classes that have their own.
pub(super) fn text(e: &Expr, name: &str) -> Option<String> {
    match e.cls() {
        C::TensorIndexType => Some(type_name(e).to_string()),
        C::TensorType if name == "__str__" => {
            let types: Vec<String> = (e.arg(0).args().iter())
                .map(|t| crate::py::repr_str(&py_str(t)))
                .collect();
            Some(format!("TensorType([{}])", types.join(", ")))
        }
        _ => None,
    }
}

/// `LatexPrinter._printer_tensor_indices(name, indices, index_map)`.
fn latex_indices(p: &LatexPrinter, name: &Expr, indices: &[Expr], map: &Repl) -> String {
    let mut out = p.print(name);
    let mut last: Option<bool> = None;
    let mut prev_map = false;
    for index in indices {
        let up = is_up(index);
        let value = map.get(index);
        if (value.is_some() || prev_map) && last == Some(up) {
            out.push(',');
        }
        if last != Some(up) {
            if last.is_some() {
                out.push('}');
            }
            out.push_str(if up { "{}^{" } else { "{}_{" });
        }
        out.push_str(&p.print(index.arg(0)));
        if let Some(v) = value {
            out.push('=');
            out.push_str(&p.print(v));
        }
        prev_map = value.is_some();
        last = Some(up);
    }
    if last.is_some() {
        out.push('}');
    }
    out
}

/// `LatexPrinter._print_<Class>(expr)`.
pub(crate) fn latex(p: &LatexPrinter, e: &Expr) -> String {
    let parts = |args: &[Expr]| -> Vec<String> {
        args.iter()
            .map(|a| p.parenthesize(a, precedence(e), false))
            .collect()
    };
    match e.cls() {
        C::Tensor | C::WildTensor => {
            latex_indices(p, e.arg(0).arg(0), &get_indices(e), &PyDict::new())
        }
        C::TensorElement => {
            let t = e.arg(0);
            let map = crate::containers::dict_items(e.arg(1))
                .into_iter()
                .collect();
            latex_indices(p, t.arg(0).arg(0), &get_indices(t), &map)
        }
        C::TensMul => {
            let (minus, args) = args_for_printer(e);
            let sign = if minus { "-" } else { "" };
            format!("{sign}{}", parts(&args).concat())
        }
        C::TensAdd => {
            let mut a = parts(e.args());
            a.in_order();
            join_terms(&a)
        }
        C::PartialDerivative => {
            let variables: Vec<String> = e.args()[1..]
                .iter()
                .map(|v| format!(r"\partial {{{}}}", p.print(v)))
                .collect();
            let expr = p.parenthesize(e.arg(0), PREC_MUL, false);
            match variables.as_slice() {
                [v] => format!(r"\frac{{\partial}}{{{v}}}{{{expr}}}"),
                v => format!(
                    r"\frac{{\partial^{{{}}}}}{{{}}}{{{expr}}}",
                    v.len(),
                    v.join(" ")
                ),
            }
        }
        _ => format!(
            "{{}}{}{{{}}}",
            if is_up(e) { "^" } else { "_" },
            p.print(e.arg(0))
        ),
    }
}

/// `PrettyPrinter._printer_tensor_indices(name, indices, index_map)`.
fn pretty_indices(p: &PrettyPrinter, name: &str, indices: &[Expr], map: &Repl) -> Pict {
    let mut center = Pict::from(name);
    let mut top = Pict::from(" ".repeat(center.width()));
    let mut bottom = top.clone();
    let mut last: Option<bool> = None;
    let mut prev_map = false;
    for index in indices {
        let up = is_up(index);
        let value = map.get(index);
        let mut pict = p.print(index.arg(0));
        let line = if up { &mut top } else { &mut bottom };
        if (value.is_some() || prev_map) && last == Some(up) {
            *line = line.right(",");
        }
        if let Some(v) = value {
            pict = row![pict, "=", p.print(v)];
        }
        prev_map = value.is_some();
        let blank = " ".repeat(pict.width());
        *line = line.right(pict);
        let other = if up { &mut bottom } else { &mut top };
        *other = other.right(blank.as_str());
        center = center.right(blank.as_str());
        last = Some(up);
    }
    center.above(top).below(bottom)
}

/// `PrettyPrinter._print_<Class>(expr)`.
pub(crate) fn pretty(p: &PrettyPrinter, sym: Symbology, e: &Expr) -> Pict {
    let parts = |args: &[Expr]| -> Vec<Pict> {
        args.iter()
            .map(|a| match p.print(a) {
                x if precedence_traditional(a) < PREC_MUL => x.parens(sym),
                x => x,
            })
            .collect()
    };
    match e.cls() {
        C::Tensor | C::WildTensor => {
            pretty_indices(p, head_name(e.arg(0)), &get_indices(e), &PyDict::new())
        }
        C::TensorElement => {
            let t = e.arg(0);
            let map = crate::containers::dict_items(e.arg(1))
                .into_iter()
                .collect();
            pretty_indices(p, head_name(t.arg(0)), &get_indices(t), &map)
        }
        C::TensMul => {
            let (minus, args) = args_for_printer(e);
            let pict = Pict::mul(sym, parts(&args));
            if minus { pict.left("-") } else { pict }
        }
        C::TensAdd => Pict::add(sym, parts(e.args())),
        C::PartialDerivative => {
            let d = if sym.unicode { "\u{2202}" } else { "d" };
            let variables = &e.args()[1..];
            let x = (variables.iter().rev())
                .map(|v| p.print(v).left(d))
                .reduce(|x, ds| x.right(" ").right(ds));
            let Some(x) = x else {
                raise(
                    ErrorKind::AttributeError,
                    "'NoneType' object has no attribute 'width'",
                )
            };
            let f = p.print(e.arg(0)).parens(sym).bind(FUNC);
            let mut pict = Pict::from(d);
            if variables.len() > 1 {
                pict = pict.pow(sym, &Pict::from(variables.len().to_string()));
            }
            let baseline = pict.baseline + 1;
            row![pict.over(sym, &x).base(baseline), f].bind(MUL)
        }
        _ => {
            let name = e.arg(0);
            if is_up(e) {
                p.print(name)
            } else {
                p.print(&crate::ops::neg(name))
            }
        }
    }
}
