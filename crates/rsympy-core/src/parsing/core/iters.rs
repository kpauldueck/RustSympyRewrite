//! Functions that take a `range`, and those that `sympy.utilities.iterables`
//! keeps for old code.

use super::super::dispatch;
use super::super::eval::Args;
use super::super::pyobj::Obj;

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.combinatorics.permutations.Permutation" => match args.pos.as_slice() {
            [o @ Obj::PyRange(..)] => {
                args.pos[0] = Obj::list(dispatch::iterate(o));
                dispatch::call(&dispatch::object(target, true), args.pos, args.kw)
            }
            _ => return Err(args),
        },
        "sympy.utilities.iterables.ordered" | "sympy.utilities.iterables.default_sort_key" => {
            crate::ctx::warn_deprecated();
            let name = target.rsplit('.').next().expect("a name");
            super::function_kw(&format!("sympy.core.sorting.{name}"), args)
        }
        "builtins.sorted" => {
            let key = args.kw.iter().position(|(k, v)| {
                k == "key"
                    && matches!(v, Obj::Entry(e)
                        if e.target == "sympy.utilities.iterables.default_sort_key")
            });
            let Some(i) = key else {
                return Err(args);
            };
            crate::ctx::warn_deprecated();
            args.kw[i].1 = dispatch::object("sympy.core.sorting.default_sort_key", false);
            super::function_kw(target, args)
        }
        _ => return Err(args),
    })
}
