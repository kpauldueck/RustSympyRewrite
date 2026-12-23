//! What the evaluator sees of `stats::compound` (see `parsing::areas`).

use super::compound::{self, Kind, kind};
use super::routes_crv::new_object;
use super::value::V;
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, flag};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    new_object("sympy.stats.compound_rv", target, args)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(d) if d.is_cls(C::CompoundDistribution) && name == "pdf" => {
            let [x, evaluate] = args.bind(["x", "evaluate"], 1);
            let x = V(x.expect("required"));
            Ok(expr(compound::pdf(d, &x, flag(evaluate, false))))
        }
        _ => Err(args),
    }
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = obj.as_expr()?;
    if !e.is_cls(C::CompoundDistribution) {
        return None;
    }
    let is = |k: Kind| Obj::Bool(kind(e.arg(0)) == Some(k));
    Some(match name {
        // self.args[0].set, which is a Python set for the finite ones
        "set" => dispatch::attribute(&Obj::Expr(e.arg(0).clone()), "set"),
        "is_Continuous" => is(Kind::Continuous),
        "is_Finite" => is(Kind::Finite),
        "is_Discrete" => is(Kind::Discrete),
        _ => return None,
    })
}
