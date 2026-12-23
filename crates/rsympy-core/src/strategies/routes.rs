//! Routes of `sympy.strategies` and `sympy.unify`: the calls whose
//! arguments are objects (see `parsing::areas`). (Most of the strategies take Python functions,
//! which no recording can hold; tests/diff_strategies.rs has those.)

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::py::PyDict;
use crate::strategies::rl;
use crate::strategies::util::basic_new_class;
use crate::symbol;
use crate::unify;

use crate::parsing::areas::Area;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, dict, expr_items, given};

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
                Obj::Str(t) => Obj::Expr(symbol::str_(&t)),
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
        "sympy.unify.usympy.rebuild" => {
            let [s] = args.bind(["s"], 1);
            object(s, unify::rebuild, "rebuild")
        }
        "sympy.unify.usympy.unify" => {
            let [x, y, s, variables] = args.bind(["x", "y", "s", "variables"], 2);
            let mut python_values = false;
            let mut start = PyDict::new();
            match given(s) {
                None => {}
                Some(Obj::Dict(d)) => {
                    for (k, v) in d.borrow().iter() {
                        python_values |= k.as_expr().is_none() || v.as_expr().is_none();
                        start.insert(eval::sympify_expr(k), eval::sympify_expr(v));
                    }
                }
                Some(o) => not_ported(format!("unify with a {}", type_name(&o))),
            }
            let variables = variables.map_or_else(Vec::new, |v| expr_items(&v, "unify"));
            let matches: Vec<Obj> =
                unify::unify(&basic(x, "unify"), &basic(y, "unify"), &start, &variables)
                    .map(|m| dict(m.into_iter().map(|(k, v)| (k, Obj::Expr(v))), Obj::Expr))
                    .collect();
            // (they would be in the answer as they are)
            if python_values && !matches.is_empty() {
                not_ported("unify from a dict of Python objects");
            }
            Obj::list(matches)
        }
        "sympy.unify.core.allcombinations" => {
            let [a, b, ordered] = args.bind(["A", "B", "ordered"], 3);
            allcombinations(
                &a.expect("required"),
                &b.expect("required"),
                &ordered.expect("required"),
            )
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

/// A Python object with its `==`.
#[derive(Clone)]
struct Item(Obj);

impl PartialEq for Item {
    fn eq(&self, other: &Item) -> bool {
        eval::py_eq(&self.0, &other.0)
    }
}

fn allcombinations(a: &Obj, b: &Obj, ordered: &Obj) -> Obj {
    let items = |o: &Obj| -> (Vec<Item>, bool) {
        let (v, tuple) = match o {
            Obj::Tuple(t) => (t.to_vec(), true),
            Obj::List(l) => (l.borrow().clone(), false),
            _ => not_ported("allcombinations of other than lists and tuples"),
        };
        (v.into_iter().map(Item).collect(), tuple)
    };
    let commutative = match ordered {
        Obj::Str(s) if &**s == "commutative" => true,
        Obj::Str(s) if &**s == "associative" => false,
        Obj::None => false,
        _ => not_ported("allcombinations with this order"),
    };
    let ((va, ta), (vb, tb)) = (items(a), items(b));
    let regroups_b = |pb: &[Vec<Item>]| pb.iter().any(|g| g.len() != 1);
    let combs = unify::core::allcombinations(&va, &vb, ta == tb, commutative);
    let seq = |tuple: bool, v: Vec<Obj>| if tuple { Obj::tuple(v) } else { Obj::list(v) };
    let out = combs.map(|(pa, pb)| {
        // the singles are tuples whatever their list is; what is regrouped
        // keeps its type
        if (!ta || !tb) && va.len() == vb.len() {
            not_ported("allcombinations of lists of one length");
        }
        let b_grouped = va.len() < vb.len() || regroups_b(&pb);
        let side = |v: Vec<Vec<Item>>, tuple: bool| {
            let groups = v
                .into_iter()
                .map(|g| seq(tuple, g.into_iter().map(|x| x.0).collect()));
            seq(tuple, groups.collect())
        };
        Obj::tuple(vec![side(pa, b_grouped || ta), side(pb, !b_grouped || tb)])
    });
    Obj::list(out.collect())
}
