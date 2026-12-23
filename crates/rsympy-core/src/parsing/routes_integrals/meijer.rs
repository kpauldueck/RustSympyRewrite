//! Names of the meijer area.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;

use crate::parsing::routes::{basic, expr, flag};
use crate::simplify::gammasimp;

use super::Method;

pub(super) const METHODS: &[Method] = &[];

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.simplify.gammasimp.gammasimp" => {
            let [e] = args.bind(["expr"], 1);
            expr(gammasimp::gammasimp(&basic(e, "gammasimp")))
        }
        "sympy.simplify.gammasimp._gammasimp" => {
            let [e, as_comb] = args.bind(["expr", "as_comb"], 2);
            let e = basic(e, "_gammasimp");
            expr(gammasimp::gammasimp_(&e, flag(as_comb, false)))
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
