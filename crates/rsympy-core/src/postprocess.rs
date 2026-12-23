//! `Basic._constructor_postprocessor_mapping`: what a package does to an
//! `Add`, `Mul` or `Pow` that has one of its objects among its args.
//!
//! In SymPy a package registers functions by class; here [`MAPPING`] has
//! them all. The functions are only looked for when an arg is of a class
//! outside the core (`ClassInfo::area`).

use crate::error::not_ported;
use crate::expr::Expr;

/// A package's functions for one of its classes: (the class by its
/// `module.qualname`, the class of the new object, the function).
type Row = (&'static str, &'static str, fn(&Expr) -> Expr);

const MAPPING: [Row; 7] = [
    ("sympy.physics.quantum.state.StateBase", "Mul", unported),
    ("sympy.physics.quantum.state.StateBase", "Pow", unported),
    (
        "sympy.physics.quantum.tensorproduct.TensorProduct",
        "Mul",
        unported,
    ),
    (
        "sympy.physics.quantum.tensorproduct.TensorProduct",
        "Pow",
        unported,
    ),
    ("sympy.physics.quantum.operator.Operator", "Mul", unported),
    ("sympy.vector.vector.Vector", "Add", unported),
    ("sympy.tensor.tensor.TensExpr", "Mul", unported),
];

fn unported(e: &Expr) -> Expr {
    not_ported(format!(
        "Basic._exec_constructor_postprocessors: {} of {}",
        e.class_name(),
        e.args()
            .iter()
            .map(Expr::class_name)
            .collect::<Vec<_>>()
            .join(", ")
    ))
}

/// `cls._exec_constructor_postprocessors(obj)`.
pub(crate) fn exec(obj: Expr) -> Expr {
    if !obj.args().iter().any(|a| a.info().area) {
        return obj;
    }
    let name = obj.class_name();
    let mut done: Vec<fn(&Expr) -> Expr> = vec![];
    for (class, of, f) in MAPPING {
        if of == name
            && obj.args().iter().any(|a| a.is_instance(class))
            && !done.iter().any(|g| std::ptr::fn_addr_eq(*g, f))
        {
            done.push(f);
        }
    }
    done.iter().fold(obj, |obj, f| f(&obj))
}
