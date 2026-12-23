//! How the objects of `sympy.vector` print: their `_sympystr` and
//! `_sympyrepr`, `_print_BasisDependent` and its neighbours of
//! `sympy.printing.latex`, and the two methods for a matrix.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::printing::latex::LatexPrinter;
use crate::printing::precedence::PREC_MUL;
use crate::printing::repr::ReprPrinter;
use crate::printing::str::StrPrinter;

use super::basisdependent as bd;
use super::{coordsys, dyadic, point, tmp_matrix, vector};

/// `e._name` of a base vector or scalar: `C.i`.
fn base_name(e: &Expr) -> String {
    let system = e.arg(1);
    let names = if e.is_cls(C::BaseVector) {
        coordsys::vector_names(system)
    } else {
        coordsys::variable_names(system)
    };
    let i = super::vector::component_index(e.arg(0)).expect("an index");
    format!("{}.{}", coordsys::name(system), names[i])
}

/// `StrPrinter._print(e)`, for the classes with a `_sympystr`.
pub(crate) fn sympystr(p: &StrPrinter, e: &Expr) -> Option<String> {
    Some(match e.cls() {
        C::VectorZero | C::DyadicZero => "0".to_string(),
        C::BaseVector | C::BaseScalar => base_name(e),
        C::CoordSys3D => coordsys::name(e).to_string(),
        C::VectorPoint => point::name(e).to_string(),
        C::Del => "delop".to_string(),
        C::BaseDyadic => format!("({}|{})", p.print(e.arg(0)), p.print(e.arg(1))),
        C::VectorMul | C::DyadicMul => {
            let mut measure = p.print(&bd::measure_number(e));
            if measure.contains(['(', '-', '+']) {
                measure = format!("({measure})");
            }
            format!("{measure}*{}", p.print(&bd::base_instance(e)))
        }
        C::VectorAdd => {
            let components = bd::components(e);
            let mut items: Vec<(String, Expr, Expr)> = vector::separate(e)
                .iter()
                .map(|(system, v)| (system.to_string(), system.clone(), v.clone()))
                .collect();
            items.sort_by(|a, b| a.0.cmp(&b.0));
            let mut terms = Vec::new();
            for (_, system, vect) in &items {
                let vect = bd::components(vect);
                for x in &coordsys::base_vectors(system) {
                    if vect.contains_key(x) {
                        let v = components.get(x).expect("a component");
                        terms.push(p.print(&ops::mul(v, x)));
                    }
                }
            }
            terms.join(" + ")
        }
        C::DyadicAdd => {
            let terms: Vec<String> = sorted_components(e)
                .iter()
                .map(|(k, v)| p.print(&ops::mul(k, v)))
                .collect();
            terms.join(" + ")
        }
        C::ImmutableDenseMatrix => not_ported("StrPrinter._print_MatrixBase"),
        _ => return None,
    })
}

/// `sorted(e.components.items(), key=lambda x: x[0].__str__())`.
fn sorted_components(e: &Expr) -> Vec<(Expr, Expr)> {
    let mut items: Vec<(String, (Expr, Expr))> = bd::components(e)
        .iter()
        .map(|(k, v)| (k.to_string(), (k.clone(), v.clone())))
        .collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    items.into_iter().map(|(_, kv)| kv).collect()
}

/// `ReprPrinter._print(e)`, for the classes with a `_sympyrepr` (and
/// matrices).
pub(crate) fn sympyrepr(p: &ReprPrinter, e: &Expr) -> Option<String> {
    Some(match e.cls() {
        C::BaseVector => {
            let system = e.arg(1);
            let i = super::vector::component_index(e.arg(0)).expect("an index");
            format!("{}.{}", p.print(system), coordsys::vector_names(system)[i])
        }
        // (_print_AtomicExpr)
        C::BaseScalar => base_name(e),
        C::BaseDyadic => format!("BaseDyadic({}, {})", p.print(e.arg(0)), p.print(e.arg(1))),
        C::VectorPoint => {
            let args: Vec<String> = e.args().iter().map(|a| p.print(a)).collect();
            format!("Point({})", args.join(", "))
        }
        C::VectorAdd
        | C::VectorMul
        | C::DyadicAdd
        | C::DyadicMul
        | C::VectorZero
        | C::DyadicZero
        | C::Cross
        | C::Dot
        | C::CoordSys3D
        | C::Del => {
            let args: Vec<String> = e.args().iter().map(|a| p.print(a)).collect();
            format!("{}({})", e.class_name(), args.join(", "))
        }
        C::ImmutableDenseMatrix => {
            let (rows, cols) = tmp_matrix::shape(e);
            if rows * cols == 0 {
                not_ported("ReprPrinter._print_MatrixBase of an empty matrix");
            }
            let rows: Vec<String> = tmp_matrix::flat(e)
                .chunks(cols)
                .map(|r| {
                    let r: Vec<String> = r.iter().map(|x| p.print(x)).collect();
                    format!("[{}]", r.join(", "))
                })
                .collect();
            format!("ImmutableDenseMatrix([{}])", rows.join(", "))
        }
        _ => return None,
    })
}

/// `e._latex_form`.
pub(crate) fn latex_form(e: &Expr) -> String {
    match e.cls() {
        C::VectorZero => r"\mathbf{\hat{0}}".to_string(),
        C::DyadicZero => r"(\mathbf{\hat{0}}|\mathbf{\hat{0}})".to_string(),
        C::BaseDyadic => format!(
            r"\left({}{{\middle|}}{}\right)",
            latex_form(e.arg(0)),
            latex_form(e.arg(1))
        ),
        _ => match e.attr_str("_latex_form") {
            Some(t) => t.to_string(),
            None => format!("x_{}", e.arg(0)),
        },
    }
}

/// `LatexPrinter._print(e)`, for vectors, dyadics and their parts.
pub(crate) fn latex(p: &LatexPrinter, e: &Expr) -> Option<String> {
    let par = |i: usize| p.parenthesize(e.arg(i), PREC_MUL, false);
    Some(match e.cls() {
        C::BaseScalar => latex_form(e),
        C::Cross => format!(r"{} \times {}", par(0), par(1)),
        C::Dot => format!(r"{} \cdot {}", par(0), par(1)),
        _ if vector::is_vector(e) || dyadic::is_dyadic(e) => print_basis_dependent(p, e),
        C::ImmutableDenseMatrix => not_ported("LatexPrinter._print_MatrixBase"),
        _ => return None,
    })
}

/// `LatexPrinter._print_BasisDependent(expr)`.
fn print_basis_dependent(p: &LatexPrinter, e: &Expr) -> String {
    if bd::is_zero(e) {
        return latex_form(e);
    }
    let items: Vec<Expr> = if vector::is_vector(e) {
        vector::separate(e).iter().map(|(_, v)| v.clone()).collect()
    } else {
        vec![e.clone()]
    };
    let mut out = String::new();
    for vect in &items {
        for (k, v) in &sorted_components(vect) {
            let k = latex_form(k);
            if py_eq(v, &s::one()) {
                out.push_str(&format!(" + {k}"));
            } else if py_eq(v, &s::negative_one()) {
                out.push_str(&format!(" - {k}"));
            } else {
                out.push_str(&format!(r" + \left({}\right){k}", p.print(v)));
            }
        }
    }
    if out.starts_with(" -") {
        out[1..].to_string()
    } else {
        out[3..].to_string()
    }
}
