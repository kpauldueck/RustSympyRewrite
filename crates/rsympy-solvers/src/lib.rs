//! SymPy's `solvers` package (1.14), ported to behave 1:1. One module for
//! each of SymPy's, with the same name.
//!
//! [`install`] makes the functions known by their SymPy names (see
//! `rsympy_core::parsing::ext`). Each module's `route` binds the Python
//! arguments of its functions.

#![allow(clippy::mutable_key_type)]
#![allow(clippy::if_same_then_else)]

use rsympy_core::Expr;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::parsing::ext;
use rsympy_core::parsing::{Obj, dispatch};

pub mod bivariate;
pub mod decompogen;
pub mod deutils;
pub mod diophantine;
pub mod exprs;
pub mod inequalities;
#[allow(dead_code)]
mod need;
#[allow(dead_code)]
mod need_dioph;
#[allow(dead_code)]
mod need_solve;
#[allow(dead_code)]
mod need_solveset;
#[allow(dead_code)]
mod need_systems;
pub mod ode;
pub mod pde;
pub mod polysys;
#[doc(hidden)]
pub mod recorded;
pub mod recurr;
pub mod simplex;
pub mod solvers;
pub mod solveset;
#[allow(dead_code)]
mod table;

/// Adds this crate's functions to the names that `parse_expr` and the
/// replay of SymPy's tests can call.
pub fn install() {
    ext::register(route);
    ode::single::install();
    ext::register_reader(diophantine::read);
    ext::register_reader(polysys::read);
}

/// A call that needs integrals, whose sets have no known order.
fn in_both_orders(args: Args, f: impl Fn(Args) -> Result<Obj, Args>) -> Result<Obj, Args> {
    let call = || {
        f(Args {
            name: args.name.clone(),
            pos: args.pos.clone(),
            kw: args.kw.clone(),
        })
    };
    let same = |a: &Result<Obj, Args>, b: &Result<Obj, Args>| match (a, b) {
        (Ok(a), Ok(b)) => rsympy_core::parsing::eval::py_eq(a, b),
        (a, b) => a.is_err() == b.is_err(),
    };
    rsympy_core::integrals::set_order::in_both_orders(call, same)
}

fn route(target: &str, args: Args) -> Result<Obj, Args> {
    let Some((module, name)) = target
        .strip_prefix("sympy.")
        .and_then(|t| t.rsplit_once('.'))
    else {
        return Err(args);
    };
    match module {
        "polys.polyutils" if name == "_nsort" && args.kw.is_empty() => {
            let roots: Vec<Expr> = dispatch::iterate(&args.pos[0])
                .iter()
                .map(sympify_expr)
                .collect();
            let roots = need_systems::nsort(&roots);
            Ok(Obj::list(roots.into_iter().map(Obj::Expr).collect()))
        }
        "polys.matrices.linsolve" => solveset::linsolve_route(name, args),
        "solvers.bivariate" => bivariate::route(name, args),
        "solvers.decompogen" => decompogen::route(name, args),
        "solvers.deutils" => deutils::route(name, args),
        "solvers.diophantine.diophantine" => diophantine::route(name, args),
        "solvers.inequalities" => inequalities::route(name, args),
        "solvers.pde" if matches!(name, "pdsolve" | "checkpdesol") => {
            in_both_orders(args, |args| pde::route(name, args))
        }
        "solvers.pde" => pde::route(name, args),
        "solvers.polysys" => polysys::route(name, args),
        "solvers.recurr" => recurr::route(name, args),
        "solvers.simplex" => simplex::route(name, args),
        "solvers.solvers" => solvers::route(name, args),
        "solvers.solveset" => solveset::route(name, args),
        "solvers.ode.hypergeometric" => ode::hypergeometric::route(name, args),
        "solvers.ode.lie_group" => ode::lie_group::route(name, args),
        "solvers.ode.nonhomogeneous" => ode::nonhomogeneous::route(name, args),
        "solvers.ode.ode" if name == "dsolve" => {
            in_both_orders(args, |args| ode::ode::route(name, args))
        }
        "solvers.ode.ode" => ode::ode::route(name, args),
        "solvers.ode.riccati" => ode::riccati::route(name, args),
        "solvers.ode.single" => ode::single::route(name, args),
        "solvers.ode.subscheck" if name == "checkodesol" => {
            in_both_orders(args, |args| ode::subscheck::route(name, args))
        }
        "solvers.ode.subscheck" => ode::subscheck::route(name, args),
        "solvers.ode.systems" => ode::systems::route(name, args),
        _ => Err(args),
    }
}
