//! Routes to `sympy.codegen` (see [`super::routes`]).

use crate::codegen::rewriting::{self, Optim};
use crate::error::not_ported;

use super::eval::{Args, sympify_expr, type_name};
use super::pyobj::Obj;

/// Calls the function (or class) `sympy.codegen.<name>`; gives the
/// arguments back if there is no route for it.
pub(super) fn call_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "rewriting.optimize" => {
            let [e, optimizations] = args.bind(["expr", "optimizations"], 2);
            let optims = optims(&optimizations.expect("required"));
            let e = sympify_expr(&e.expect("required"));
            Obj::Expr(rewriting::optimize(&e, &optims))
        }
        _ => return Err(args),
    })
}

/// `optimizations`: the name of a tuple of the module, or a list.
fn optims(o: &Obj) -> Vec<Optim> {
    match o {
        Obj::Entry(e) => e
            .target
            .strip_prefix("sympy.codegen.rewriting.")
            .and_then(rewriting::named)
            .unwrap_or_else(|| not_ported(format!("optimize with {}", e.target))),
        Obj::List(l) => l.borrow().iter().flat_map(optims).collect(),
        Obj::Tuple(t) => t.iter().flat_map(optims).collect(),
        o => not_ported(format!("optimize with a {}", type_name(o))),
    }
}
