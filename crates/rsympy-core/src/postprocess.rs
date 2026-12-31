//! `Basic._constructor_postprocessor_mapping`: what a package does to an
//! `Add`, `Mul` or `Pow` that has one of its objects among its args.
//!
//! In SymPy a package registers functions by class; here [`MAPPING`] has
//! them all. The functions are only looked for when an arg is of a class
//! outside the core (`ClassInfo::area`).

use crate::error::not_ported;
use crate::expr::Expr;
use crate::names::ClassAnswers;
use crate::physics::quantum::transforms::{state_mul, state_pow, tensor_product_pow};

/// A package's functions for one of its classes: (the class by its
/// `module.qualname`, the class of the new object, the function).
/// `None` stands for Python's, which then is the value of the call.
type Row = (&'static str, &'static str, fn(&Expr) -> Option<Expr>);

const MAPPING: [Row; 6] = [
    ("sympy.physics.quantum.state.StateBase", "Mul", state_mul),
    ("sympy.physics.quantum.state.StateBase", "Pow", state_pow),
    (
        "sympy.physics.quantum.tensorproduct.TensorProduct",
        "Mul",
        state_mul,
    ),
    (
        "sympy.physics.quantum.tensorproduct.TensorProduct",
        "Pow",
        tensor_product_pow,
    ),
    ("sympy.physics.quantum.operator.Operator", "Mul", state_mul),
    // (Vector's, for an Add, is in add.rs)
    ("sympy.tensor.tensor.TensExpr", "Mul", unported),
];

fn unported(e: &Expr) -> Option<Expr> {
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
    let obj = crate::parsing::pyrun::postprocess(obj);
    static MAPPED: ClassAnswers = ClassAnswers::new();
    let mapped = |a: &Expr| {
        a.info().area && MAPPED.get(a.cls(), |_| MAPPING.iter().any(|(c, ..)| a.is_instance(c)))
    };
    if !obj.args().iter().any(mapped) {
        return obj;
    }
    let name = obj.class_name().to_string();
    let mut done: Vec<fn(&Expr) -> Option<Expr>> = vec![];
    for (class, of, f) in MAPPING {
        if of == name
            && obj.args().iter().any(|a| a.is_instance(class))
            && !done.iter().any(|g| std::ptr::fn_addr_eq(*g, f))
        {
            done.push(f);
        }
    }
    done.iter().fold(obj, |obj, f| {
        f(&obj).unwrap_or_else(|| not_ported(format!("a {name} whose constructor gives None")))
    })
}
