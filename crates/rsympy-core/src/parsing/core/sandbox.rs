//! The wildcards of `sympy.utilities.matchpy_connector`.

use crate::error::not_ported;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;

use super::{dict, expr, int};

const WILD_DOT: &str = "sympy.utilities.matchpy_connector.WildDot";
const WILD_PLUS: &str = "sympy.utilities.matchpy_connector.WildPlus";
const WILD_STAR: &str = "sympy.utilities.matchpy_connector.WildStar";

pub(super) const CLASSES: &[&str] = &[WILD_DOT, WILD_PLUS, WILD_STAR];

pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    Ok(match target {
        WILD_DOT => wild(target, args, 1, true),
        WILD_PLUS => wild(target, args, 1, false),
        WILD_STAR => wild(target, args, 0, false),
        _ => return Err(args),
    })
}

/// `_WildAbstract.__new__` and `__init__`.
fn wild(target: &str, mut args: Args, min_length: i64, fixed_size: bool) -> Obj {
    let [name, optional] = args.bind(["variable_name", "optional"], 0);
    let Some(Obj::Str(name)) = name else {
        not_ported("a matchpy wildcard without a name");
    };
    let optional = match optional {
        None | Some(Obj::None) => Obj::None,
        Some(o) => expr(sympify_expr(&o)),
    };
    let commutative = Obj::tuple(vec![Obj::str("commutative"), Obj::Bool(true)]);
    let attributes = vec![
        ("name", Obj::Str(name.clone())),
        ("_assumptions_orig", dict(vec![])),
        ("_assumptions0", Obj::tuple(vec![commutative])),
        ("min_count", int(min_length)),
        ("fixed_size", Obj::Bool(fixed_size)),
        ("variable_name", Obj::Str(name)),
        ("optional", optional),
    ];
    Obj::Inst(Instance::new(target, Obj::tuple(vec![]), attributes))
}
