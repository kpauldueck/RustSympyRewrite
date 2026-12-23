//! How the objects of `sympy.tensor.tensor` print: their `_print` methods,
//! and the `_print_<Class>` of `sympy.printing.latex`.

use super::tensor::*;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::printing::latex::LatexPrinter;
use crate::printing::precedence::{PREC_MUL, precedence};
use crate::py::PyDict;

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
            a.sort();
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
