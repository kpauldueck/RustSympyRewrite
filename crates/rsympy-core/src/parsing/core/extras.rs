//! Single methods and properties that give or take Python's own objects.

use crate::error::{ErrorKind, raise};
use crate::evalf;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Closure;
use crate::parsing::routes::sympified;
use crate::parsing::{dispatch, matobj};
use crate::random;

use super::{expr, int, mpnum, required};

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        // (sympify makes a matrix immutable)
        "sympy.core.evalf.N" if args.pos.first().is_some_and(matobj::is_matrix) => {
            let m = dispatch::method(&args.pos.remove(0), "as_immutable", vec![], vec![]);
            Ok(dispatch::method(&m, "evalf", args.pos, args.kw))
        }
        "sympy.core.decorators._sympifyit" => {
            let [arg, retval] = args.bind(["arg", "retval"], 1);
            let captured = vec![
                ("arg".to_string(), required(arg)),
                ("retval".to_string(), retval.unwrap_or(Obj::None)),
            ];
            let name = "_sympifyit.<locals>.deco";
            Ok(Closure::object("sympy.core.decorators", name, 0, captured))
        }
        "builtins.hasattr" => match args.pos.as_slice() {
            // the methods that a class defines or inherits
            [Obj::Entry(class), Obj::Str(name)]
                if class.target == "sympy.assumptions.wrapper.AssumptionsWrapper" =>
            {
                match name.strip_prefix("_eval_is_") {
                    Some(fact) if crate::facts::Fact::from_name(fact).is_some() => {
                        Ok(Obj::Bool(true))
                    }
                    _ => Err(args),
                }
            }
            _ => Err(args),
        },
        _ => Err(args),
    }
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::Expr(e), "doit_numerically") if e.is_cls(C::Derivative) => {
            let [z0] = args.bind(["z0"], 1);
            let z0 = required(z0);
            Ok(expr(random::doit_numerically(e, &sympified(Some(z0)))))
        }
        _ => Err(args),
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match (o, name) {
        // mpmath.mpf(self._mpf_), rounded to mpmath's precision
        (Obj::Expr(e), "num") if e.is_cls(C::Float) => {
            let raw = mpnum::from_mpm(evalf::to_mpmath(e, evalf_prec(e), false));
            mpnum::unary(Some(Kind::UAdd), &raw)
        }
        (Obj::Expr(e), "numerator" | "denominator") if e.is_Rational() => {
            Some(int(if name == "numerator" { e.p() } else { e.q() }))
        }
        _ => None,
    }
}

/// `PartComponent.__eq__`.
pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let part = |o: &Obj| match o {
        Obj::Inst(i) if i.is("sympy.utilities.enumerative.PartComponent") => {
            Some(["c", "u", "v"].map(|n| i.find(n)))
        }
        _ => None,
    };
    let (x, y) = (part(a)?, part(b)?);
    Some(x.iter().zip(&y).all(|(x, y)| match (x, y) {
        (Some(x), Some(y)) => py_eq(x, y),
        _ => raise(ErrorKind::AttributeError, "c"),
    }))
}

fn evalf_prec(e: &crate::expr::Expr) -> i64 {
    e.as_float().expect("a Float").1
}
