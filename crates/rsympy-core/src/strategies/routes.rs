//! Routes of `sympy.strategies`: the calls whose arguments are objects (see
//! `parsing::areas`). (Most of the strategies take Python functions, which
//! no recording can hold; tests/diff_strategies.rs has those.)

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::strategies::rl;
use crate::strategies::util::basic_new_class;
use crate::symbol;

use crate::parsing::areas::Area;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, given};

pub(crate) static AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};

/// `Basic.__new__(cls, *args)`, and what the tests of these packages build
/// their trees from: `Basic(*args)` and `Str(name)`.
fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let (Obj::Entry(of), "__new__", Some(Obj::Entry(e))) = (obj, name, args.pos.first()) else {
        return Err(args);
    };
    if of.target != "sympy.core.basic.Basic" || !args.kw.is_empty() {
        return Err(args);
    }
    let Some(cls) = eval::basic_class(e) else {
        return Err(args);
    };
    Ok(Obj::Expr(basic_new_class(cls, objects(&args.pos[1..]))))
}

/// The args of a node: SymPy objects.
fn objects(args: &[Obj]) -> Vec<Expr> {
    let args = args.iter().map(|a| match a {
        Obj::Expr(e) => e.clone(),
        a => not_ported(format!("a {} among the args of a Basic", type_name(a))),
    });
    args.collect()
}

/// `e` for a function that gives other objects back as they are.
fn object(o: Option<Obj>, f: impl Fn(&Expr) -> Expr, what: &str) -> Obj {
    Obj::Expr(f(&basic(o, what)))
}

/// Calls the function called `target`; gives the arguments back if there
/// is no route for it.
fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.core.basic.Basic" if args.kw.is_empty() => {
            Obj::Expr(basic_new_class(C::Basic, objects(&args.pos)))
        }
        "sympy.core.symbol.Str" => {
            let [name] = args.bind(["name"], 1);
            match name.expect("required") {
                Obj::Str(t) => Obj::Expr(symbol::str(&t)),
                Obj::Expr(e) if e.is_cls(C::Str) => Obj::Expr(e),
                _ => type_error("name should be a string"),
            }
        }
        "sympy.strategies.rl.rebuild" => {
            let [e] = args.bind(["expr"], 1);
            object(e, rl::rebuild, "rebuild")
        }
        "sympy.strategies.rl.unpack" => {
            let [e] = args.bind(["expr"], 1);
            object(e, rl::unpack, "unpack")
        }
        "sympy.strategies.rl.flatten" => {
            let [e, new] = args.bind(["expr", "new"], 1);
            if new.is_some() {
                not_ported("flatten with new");
            }
            object(e, rl::flatten, "flatten")
        }
        "sympy.strategies.core.identity" => {
            let [x] = args.bind(["x"], 1);
            x.expect("required")
        }
        "sympy.strategies.tree.treeapply" => {
            let [tree, join, leaf] = args.bind(["tree", "join", "leaf"], 2);
            let Some(Obj::Dict(join)) = &join else {
                not_ported("treeapply with this join");
            };
            let join = join.borrow().clone();
            treeapply(&tree.expect("required"), &join, given(leaf).as_ref())
        }
        _ => return Err(args),
    })
}

/// `treeapply(tree, join, leaf)` for a `join` from `list` and `tuple` to
/// named functions.
fn treeapply(tree: &Obj, join: &[(Obj, Obj)], leaf: Option<&Obj>) -> Obj {
    for (typ, f) in join {
        let items = match (typ, tree) {
            (Obj::Entry(t), Obj::List(l)) if t.target == "builtins.list" => l.borrow().clone(),
            (Obj::Entry(t), Obj::Tuple(v)) if t.target == "builtins.tuple" => v.to_vec(),
            (Obj::Entry(t), _) if matches!(t.target, "builtins.list" | "builtins.tuple") => {
                continue;
            }
            _ => not_ported("treeapply with other containers than list and tuple"),
        };
        let items = items.iter().map(|t| treeapply(t, join, leaf)).collect();
        return eval::call(f, items, vec![]);
    }
    match leaf {
        Some(f) => eval::call(f, vec![tree.clone()], vec![]),
        None => tree.clone(),
    }
}
