//! The class methods of `Basic` and of function classes, called on the
//! class: `sin.eval(x)`, `Add.class_key()`, `gamma.is_singular(a)`, ...

use crate::compare;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions;
use crate::generated::ClassId as C;
use crate::generated_function::{FUNCTION_INFO, Hook};
use crate::numbers::s;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::small;
use crate::parsing::{dispatch, members, objects};
use crate::series::meromorphic;
use crate::traversal;

use super::{expr, int, required};

/// `cls.name(*args)`.
pub(in crate::parsing) fn call(cls: C, name: &str, mut args: Args) -> Result<Obj, Args> {
    let info = &FUNCTION_INFO[cls as usize];
    let function = info.supers.contains(&C::Application);
    Ok(match name {
        // def eval(cls, arg, H0=S.Half)
        "eval" if cls == C::Heaviside && args.pos.len() == 1 && args.kw.is_empty() => {
            args.pos.push(expr(s::half()));
            return call(cls, name, args);
        }
        "eval" if cls == C::LeviCivita && args.pos.is_empty() && args.kw.is_empty() => int(1),
        // (base classes, whose eval decides nothing)
        "eval"
            if args.kw.is_empty()
                && match cls {
                    C::BesselBase | C::SphericalBesselBase | C::SphericalHankelBase => {
                        args.pos.len() == 2
                    }
                    C::HyperRep => args.pos.is_empty(),
                    C::TrigonometricFunction
                    | C::InverseTrigonometricFunction
                    | C::HyperbolicFunction
                    | C::InverseHyperbolicFunction
                    | C::CombinatorialFunction
                    | C::ExpBase
                    | C::TupleParametersBase
                    | C::MathieuBase
                    | C::OrthogonalPolynomial => true,
                    _ => false,
                } =>
        {
            Obj::None
        }
        "eval" if function && args.kw.is_empty() => {
            let n = args.pos.len();
            let (least, most) = info.eval_args;
            if n < least {
                type_error(format!("eval() missing {} required arguments", least - n));
            }
            if most.is_some_and(|most| n > most) {
                type_error(format!(
                    "eval() takes {most:?} arguments but {n} were given"
                ));
            }
            let mut given = Vec::with_capacity(n);
            for o in &args.pos {
                given.push(match o {
                    Obj::Expr(e) => e.clone(),
                    Obj::Tuple(_) if cls == C::Hyper => eval::sympify_expr(o),
                    Obj::Int(_) if info.eval_takes_ints => eval::sympify_expr(o),
                    _ => return Err(args),
                });
            }
            (functions::head(cls).eval(&given)).map_or(Obj::None, expr)
        }
        "taylor_term" if function && args.pos.len() >= 2 && args.kw.is_empty() => {
            let n = small(&args.pos[0], "a term number");
            let rest: Vec<_> = args.pos[1..].iter().map(eval::sympify_expr).collect();
            if functions::hook_owner(functions::head(cls), Hook::TaylorTerm) == "Expr" {
                type_error("taylor_term() of a class needs an object");
            }
            expr(functions::head(cls).taylor_term(n, &rest[0], &rest[1..]))
        }
        "class_key" => {
            args.bind::<0>([], 0);
            let (a, b, name) = compare::key_of_class(cls);
            Obj::tuple(vec![int(i64::from(a)), int(i64::from(b)), Obj::str(&name)])
        }
        "is_singular" if function => {
            let [a] = args.bind(["a"], 1);
            let a = eval::sympify_expr(&required(a));
            meromorphic::is_singular(cls, &a).map_or(Obj::None, Obj::Bool)
        }
        _ => return Err(args),
    })
}

/// Whether `e.name` is what [`basic_method`] answers: a method of `Basic`
/// that the class of `e` does not define again.
pub(super) fn has_basic_method(e: &Expr, name: &str) -> bool {
    const NAMES: [&str; 8] = [
        "as_content_primitive",
        "compare",
        "copy",
        "could_extract_minus_sign",
        "count_ops",
        "is_same",
        "simplify",
        "sort_key",
    ];
    let owner = || members::owner(e.info().path, name);
    e.python().is_none()
        && match name {
            // (Atom's is written there for all)
            "sort_key" => owner().is_some_and(|o| !o.ends_with(".Expr")),
            _ => owner() == Some("sympy.core.basic.Basic"),
        }
        && NAMES.contains(&name)
}

/// `e.name(*args)`, see [`has_basic_method`].
pub(super) fn basic_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "copy" => {
            args.bind::<0>([], 0);
            let func = dispatch::attribute(&expr(e.clone()), "func");
            dispatch::call(&func, e.args().iter().cloned().map(expr).collect(), vec![])
        }
        "as_content_primitive" => {
            args.bind(["radical", "clear"], 0);
            Obj::tuple(vec![expr(s::one()), expr(e.clone())])
        }
        "simplify" => {
            args.pos.insert(0, expr(e.clone()));
            let simplify = dispatch::object("sympy.simplify.simplify.simplify", false);
            dispatch::call(&simplify, args.pos, args.kw)
        }
        "count_ops" => {
            args.pos.insert(0, expr(e.clone()));
            let count_ops = dispatch::object("sympy.core.function.count_ops", false);
            dispatch::call(&count_ops, args.pos, args.kw)
        }
        "could_extract_minus_sign" => {
            args.bind::<0>([], 0);
            Obj::Bool(false)
        }
        // (what is no Basic is always greater)
        "compare" if args.kw.is_empty() && args.pos.len() == 1 => match &args.pos[0] {
            Obj::Expr(_) | Obj::Inst(_) | Obj::Run(_) => return Err(args),
            _ => int(-1),
        },
        "sort_key" => {
            let [order] = args.bind(["order"], 0);
            let order = match order {
                None | Some(Obj::None) => None,
                Some(Obj::Str(t)) => Some(t.to_string()),
                Some(_) => not_ported("sort_key with this order"),
            };
            objects::default_sort_key(&expr(e.clone()), order.as_deref())
        }
        "is_same" => {
            let [b, approx] = args.bind(["b", "approx"], 1);
            is_same(e, &required(b), approx.filter(|a| a.truthy()).as_ref())
        }
        _ => return Err(args),
    })
}

/// `Basic.is_same(a, b, approx)`.
fn is_same(a: &Expr, b: &Obj, approx: Option<&Obj>) -> Obj {
    let Obj::Expr(b) = b else {
        // the last node of b is b, which is of another class
        if approx.is_some() && !matches!(b, Obj::Int(_) | Obj::Float(_) | Obj::Str(_) | Obj::None) {
            not_ported("is_same of this object");
        }
        return Obj::Bool(false);
    };
    let nodes = |e: &Expr| traversal::postorder_traversal(e, traversal::Keys::None);
    let (a, b) = (nodes(a), nodes(b));
    for i in 0..a.len().max(b.len()) {
        let (Some(a), Some(b)) = (a.get(i), b.get(i)) else {
            return Obj::Bool(false);
        };
        if a.is_Number() {
            if !b.is_Number() {
                return Obj::Bool(false);
            }
            if let Some(approx) = approx {
                return dispatch::call(approx, vec![expr(a.clone()), expr(b.clone())], vec![]);
            }
        }
        if a != b || a.cls() != b.cls() {
            return Obj::Bool(false);
        }
    }
    Obj::Bool(true)
}
