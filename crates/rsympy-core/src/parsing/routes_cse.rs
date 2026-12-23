//! Routes of `simplify.cse_main`, `cse_opts`, `epathtools` and `traversaltools`: see [`super::routes`].

use crate::epathtools::{EPath, PathValue, ordered_args};
use crate::error::not_ported;
use crate::expr::Expr;

use super::eval::{self, Args, type_name};
use super::pyobj::Obj;
use super::routes::{expr, exprs, given, small, string, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.simplify.epathtools.EPath" => {
            let [path] = args.bind(["path"], 1);
            compile_path(path);
            not_ported("objects of EPath")
        }
        "sympy.simplify.epathtools.epath" => {
            let [path, value, func, more, kwargs] =
                args.bind(["path", "expr", "func", "args", "kwargs"], 1);
            let path = compile_path(path);
            let Some(value) = given(value) else {
                not_ported("objects of EPath");
            };
            match given(func) {
                None => Obj::list(path.select(&value)),
                Some(func) => path.apply(&value, &|v| {
                    let (more, kwargs) = extra_arguments(more.clone(), kwargs.clone());
                    eval::call(&func, [vec![v.clone()], more].concat(), kwargs)
                }),
            }
        }
        "sympy.core.traversal.use" | "sympy.simplify.traversaltools.use" => {
            let [e, func, level, more, kwargs] =
                args.bind(["expr", "func", "level", "args", "kwargs"], 2);
            let func = func.expect("required");
            let level = level.map_or(0, |l| small(&l, "a level"));
            // (from a negative level the count never gets to 0)
            let level = usize::try_from(level).unwrap_or(usize::MAX);
            let f = |x: &Expr| {
                let (more, kwargs) = extra_arguments(more.clone(), kwargs.clone());
                eval::sympify_expr(&eval::call(
                    &func,
                    [vec![expr(x.clone())], more].concat(),
                    kwargs,
                ))
            };
            expr(crate::traversal::use_at_level(&sympified(e), &f, level))
        }
        _ => return Err(args),
    })
}

fn compile_path(path: Option<Obj>) -> EPath {
    EPath::new(&string(&path.expect("required"), "a path"))
}

/// The `args` and `kwargs` that `epath` and `use` hand on to a function.
fn extra_arguments(args: Option<Obj>, kwargs: Option<Obj>) -> (Vec<Obj>, Vec<(String, Obj)>) {
    let args = match given(args) {
        None => vec![],
        Some(Obj::Tuple(t)) => t.to_vec(),
        Some(Obj::List(l)) => l.borrow().clone(),
        Some(_) => not_ported("extra arguments that are not a tuple"),
    };
    let kwargs = match given(kwargs) {
        None => vec![],
        Some(Obj::Dict(d)) => d
            .borrow()
            .iter()
            .map(|(k, v)| (string(k, "a keyword"), v.clone()))
            .collect(),
        Some(_) => not_ported("keyword arguments that are not a dict"),
    };
    (args, kwargs)
}

/// A path goes through Python's containers as well as expressions.
impl PathValue for Obj {
    fn items(&self) -> Option<Vec<Obj>> {
        match self {
            Obj::Expr(e) => Some(exprs(ordered_args(e))),
            Obj::Tuple(t) => Some(t.to_vec()),
            Obj::List(l) => Some(l.borrow().clone()),
            Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => None,
            o => not_ported(format!("an epath through a {}", type_name(o))),
        }
    }

    fn is_leaf(&self) -> bool {
        matches!(self, Obj::Expr(e) if e.is_Atom())
    }

    fn rebuild(&self, items: Vec<Obj>) -> Obj {
        match self {
            Obj::Expr(e) => expr(e.func(items.iter().map(eval::sympify_expr).collect())),
            Obj::List(_) => Obj::list(items),
            _ => Obj::tuple(items),
        }
    }

    fn has_attribute(&self, name: &str) -> bool {
        match self {
            Obj::Expr(e) => e.has_attribute(name),
            o if name == "__iter__" => match o {
                Obj::Tuple(_)
                | Obj::List(_)
                | Obj::Dict(_)
                | Obj::Set(_)
                | Obj::Str(_)
                | Obj::Bytes(_) => true,
                Obj::None
                | Obj::Bool(_)
                | Obj::Int(_)
                | Obj::Float(_)
                | Obj::Complex(..)
                | Obj::Ellipsis
                | Obj::Slice(_) => false,
                o => not_ported(format!("hasattr of a {}", type_name(o))),
            },
            o => not_ported(format!("hasattr of a {}", type_name(o))),
        }
    }

    fn has_type(&self, name: &str) -> bool {
        match self {
            Obj::Expr(e) => e.has_type(name),
            Obj::Bool(_) if name == "int" => true,
            Obj::UndefFunction(_) | Obj::Entry(_) => {
                not_ported(format!("the class of a {}", type_name(self)))
            }
            o => name == "object" || type_name(o) == name,
        }
    }
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[];

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
