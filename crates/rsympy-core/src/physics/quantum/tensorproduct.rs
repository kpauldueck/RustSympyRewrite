//! `sympy.physics.quantum.tensorproduct`: `TensorProduct`.

use std::cell::Cell;

use super::commutator::pair_kind;
use super::matrixutils;
use super::operator::expand_with;
use super::{Module, Printer, args_cnc, construct, doit, expr, is, option, print, text_value};
use crate::add::add;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::mul::{from_args, mul};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::matobj::{matrix, wrap};
use crate::physics::quantum::dagger::dagger;
use crate::physics::quantum::trace::traced;

pub(super) static MODULE: Module = Module {
    name: "tensorproduct",
    method,
    class_method,
    print: printing,
    function,
};

thread_local! {
    /// `_combined_printing`
    static COMBINED_PRINTING: Cell<bool> = const { Cell::new(false) };
}

/// `TensorProduct(*args)`.
pub(crate) fn tensor(args: &[Expr]) -> Expr {
    construct(C::QuantumTensorProduct, args)
}

fn is_tensor(e: &Expr) -> bool {
    is(e, "tensorproduct.TensorProduct")
}

/// `TensorProduct.flatten(args)`.
fn flatten(args: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let mut c_part = vec![];
    let mut nc_parts = vec![];
    for arg in args {
        let (c, nc) = args_cnc(arg);
        c_part.extend(c);
        nc_parts.push(from_args(nc, None));
    }
    (c_part, nc_parts)
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if class != "TensorProduct" {
        return None;
    }
    match name {
        "__new__" => {
            // (a sparse matrix is an expression like any other)
            if a.pos
                .first()
                .is_some_and(|o| matrix(o).is_some_and(|m| !m.cls.is_sparse()))
            {
                let v: Vec<_> = a.pos.iter().map(matrixutils::to_mat).collect();
                return Some(wrap(matrixutils::tensor_product(&v)));
            }
            if a.pos.first().is_some_and(crate::parsing::numpy::is_foreign) {
                let pos = Args::new(a.pos.clone(), vec![]);
                return super::packages("matrixutils", "matrix_tensor_product", &pos);
            }
            let v: Vec<Expr> = a.pos.iter().map(sympify_expr).collect();
            if v.first()?.is_cls(C::Tuple) {
                return None;
            }
            let (c, mut nc) = flatten(&v);
            let c = mul(c);
            Some(Obj::Expr(match nc.len() {
                0 => c,
                1 => ops::mul(&c, &nc.remove(0)),
                _ => ops::mul(&c, &crate::construct::raw(cls, nc)),
            }))
        }
        "flatten" => {
            let v: Vec<Expr> = super::items(&a.pos[0]).into_iter().map(expr).collect();
            let (c, nc) = flatten(&v);
            Some(Obj::tuple(vec![
                Obj::list(super::objs(&c)),
                Obj::list(super::objs(&nc)),
            ]))
        }
        _ => None,
    }
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "TensorProduct" {
        return None;
    }
    let args = e.args();
    Some(match name {
        "kind" => pair_kind(e).to_obj(),
        "_eval_adjoint" => {
            let v: Vec<Expr> = args.iter().map(dagger).collect();
            Obj::Expr(tensor(&v))
        }
        "_eval_rewrite" => {
            let v: Vec<Expr> = super::items(&a.pos[1]).into_iter().map(expr).collect();
            Obj::Expr(expand_with(&tensor(&v), "tensorproduct"))
        }
        "doit" => {
            let v: Vec<Expr> = args.iter().map(|x| doit(x, &a.kw)).collect();
            Obj::Expr(tensor(&v))
        }
        "_eval_expand_tensorproduct" => Obj::Expr(expand(e)),
        "_eval_trace" => {
            let indices = match option(&a.kw, "indices") {
                None | Some(Obj::None) => vec![],
                Some(o) => super::items(o),
            };
            let v = args.iter().enumerate().map(|(i, x)| {
                let i = Obj::Expr(Expr::integer(i as i64));
                if indices.is_empty() || indices.iter().any(|k| crate::parsing::eval::py_eq(k, &i))
                {
                    traced(x)
                } else {
                    x.clone()
                }
            });
            Obj::Expr(mul(v.collect()))
        }
        _ => return None,
    })
}

/// `TensorProduct._eval_expand_tensorproduct(e)`: distributes over the
/// first `Add` among the args.
fn expand(e: &Expr) -> Expr {
    let args = e.args();
    let Some(i) = args.iter().position(Expr::is_Add) else {
        return e.clone();
    };
    let terms = args[i].args().iter().map(|aa| {
        let mut v = args.to_vec();
        v[i] = aa.clone();
        let (c, mut nc) = args_cnc(&tensor(&v));
        // Check for TensorProduct object: is the one object in nc_part
        if nc.len() == 1 && is_tensor(&nc[0]) {
            nc[0] = expand(&nc[0]);
        }
        ops::mul(&mul(c), &mul(nc))
    });
    add(terms.collect())
}

/// Whether all args are `Ket`s or all are `Bra`s, and are to be printed as
/// one.
pub(super) fn is_combined(e: &Expr) -> bool {
    COMBINED_PRINTING.with(Cell::get)
        && (e.args().iter().all(|x| is(x, "state.Ket"))
            || e.args().iter().all(|x| is(x, "state.Bra")))
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    if class != "TensorProduct" {
        return None;
    }
    let args = e.args();
    match name {
        "_sympystr" => {
            let v = args.iter().map(|x| {
                let s = p.print(x);
                if x.is_Add() || x.is_Pow() || x.is_Mul() {
                    format!("({s})")
                } else {
                    s
                }
            });
            Some(v.collect::<Vec<_>>().join("x"))
        }
        "_latex" if is_combined(e) => {
            let v = args.iter().map(|x| {
                let label = print(x, "_print_label_latex", p);
                if x.args().len() == 1 {
                    label
                } else {
                    format!(r"\left\{{{label}\right\}}")
                }
            });
            Some(format!(
                "{{{}{}{}}}",
                text_value(&args[0], "lbracket_latex"),
                v.collect::<Vec<_>>().join(", "),
                text_value(&args[0], "rbracket_latex")
            ))
        }
        "_latex" => {
            let v = args.iter().map(|x| {
                let s = p.print(x);
                if x.is_Add() || x.is_Mul() {
                    format!(r"\left({{{s}}}\right)")
                } else {
                    format!("{{{s}}}")
                }
            });
            Some(v.collect::<Vec<_>>().join(r"\otimes "))
        }
        _ => None,
    }
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    Some(match name {
        "combined_tensor_printing" => {
            COMBINED_PRINTING.with(|c| c.set(a.pos[0].truthy()));
            Obj::None
        }
        "tensor_product_simp" | "tensor_product_simp_Mul" | "tensor_product_simp_Pow" => {
            crate::ctx::warn_deprecated();
            a.pos.first()?.clone()
        }
        _ => return None,
    })
}
