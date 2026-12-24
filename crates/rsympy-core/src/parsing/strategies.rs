//! `sympy.strategies`: rules (functions of an expression) and the functions
//! that combine them. What those return are functions made in SymPy's own
//! source, [`Closure`]s, which [`call_closure`] runs.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, catch, not_ported, reraise};
use crate::expr::Expr;
use crate::relational::CmpOp;

use super::ast::Kind;
use super::eval::{self, Args, py_eq, type_name};
use super::pyobj::Obj;
use super::pyrun::{Closure, PyObj};
use super::{dispatch, routes};

const PREFIX: &str = "sympy.strategies.";

thread_local! {
    /// The function objects that modules hold: `Basic.__new__` and the
    /// lambdas of `util.basic_fns`. Each is one object.
    static SHARED: RefCell<Vec<Obj>> = const { RefCell::new(Vec::new()) };
}

/// A function that `name` of the module `sympy.strategies.<module>` returns.
fn made(module: &str, name: &str, captured: Vec<(&str, Obj)>) -> Obj {
    let captured = captured.into_iter().map(|(k, v)| (k.to_string(), v));
    Closure::object(&format!("{PREFIX}{module}"), name, 0, captured.collect())
}

/// The function object that a module holds, if it is one of those.
pub(crate) fn shared(module: &str, name: &str, index: i64) -> Option<Obj> {
    let known = match (module, name) {
        ("sympy.core.basic", "Basic.__new__") => index == 0,
        // the lambdas of a module or of a class body are made once
        _ => name.contains('<') && !name.contains("<locals>"),
    };
    known.then(|| {
        SHARED.with(|s| {
            let mut s = s.borrow_mut();
            let same = |o: &&Obj| {
                matches!(o, Obj::Run(p) if matches!(&**p, PyObj::Closure(c)
                    if c.module == module && c.name == name && c.index == index))
            };
            if let Some(o) = s.iter().find(same) {
                return o.clone();
            }
            s.push(Closure::object(module, name, index, vec![]));
            s.last().expect("just pushed").clone()
        })
    })
}

fn basic_new() -> Obj {
    shared("sympy.core.basic", "Basic.__new__", 0).expect("known")
}

/// `util.basic_fns`.
pub(super) fn basic_fns() -> Obj {
    let lambda = |i| shared("sympy.strategies.util", "<lambda>", i).expect("known");
    let fns = [
        ("op", dispatch::object("builtins.type", true)),
        ("new", basic_new()),
        ("leaf", lambda(0)),
        ("children", lambda(1)),
    ];
    let fns = fns.into_iter().map(|(k, v)| (Obj::str(k), v)).collect();
    Obj::Dict(Rc::new(RefCell::new(fns)))
}

/// `f(x)`.
fn call1(f: &Obj, x: &Obj) -> Obj {
    eval::call(f, vec![x.clone()], vec![])
}

/// `list(f(x))` of a generator function.
fn branches(f: &Obj, x: &Obj) -> Vec<Obj> {
    dispatch::iterate(&call1(f, x))
}

fn args_of(o: &Obj) -> Vec<Obj> {
    dispatch::iterate(&dispatch::attribute(o, "args"))
}

fn class_of(o: &Obj) -> Obj {
    dispatch::attribute(o, "__class__")
}

/// `new(cls, *args)`.
fn new(new: &Obj, cls: Obj, mut args: Vec<Obj>) -> Obj {
    args.insert(0, cls);
    eval::call(new, args, vec![])
}

/// Adds `x` to a set, and whether it is new there.
fn add(seen: &mut Vec<Obj>, x: &Obj) -> bool {
    eval::check_hashable(x);
    let new = !seen.iter().any(|y| py_eq(x, y));
    if new {
        seen.push(x.clone());
    }
    new
}

/// `min(items, key=key)`.
fn min_by(items: Vec<Obj>, key: &Obj) -> Obj {
    let mut items = items.into_iter();
    let Some(mut best) = items.next() else {
        crate::error::raise(ErrorKind::ValueError, "min() iterable argument is empty")
    };
    let mut least = call1(key, &best);
    for x in items {
        let k = call1(key, &x);
        if eval::order(CmpOp::Lt, &k, &least).truthy() {
            (best, least) = (x, k);
        }
    }
    best
}

fn list(v: Vec<Obj>) -> Obj {
    Obj::iter(v.into_iter())
}

// ---------------------------------------------------------------------------
// the functions of the modules

fn do_one(rules: Vec<Obj>) -> Obj {
    let rules = vec![("rules", Obj::tuple(rules))];
    made("core", "do_one.<locals>.do_one_rl", rules)
}

fn chain(rules: Vec<Obj>) -> Obj {
    let rules = vec![("rules", Obj::tuple(rules))];
    made("core", "chain.<locals>.chain_rl", rules)
}

fn exhaust(rule: Obj) -> Obj {
    made(
        "core",
        "exhaust.<locals>.exhaustive_rl",
        vec![("rule", rule)],
    )
}

fn minimize(rules: Vec<Obj>, objective: Obj) -> Obj {
    let captured = vec![("objective", objective), ("rules", Obj::tuple(rules))];
    made("core", "minimize.<locals>.minrule", captured)
}

fn branch_chain(brules: Vec<Obj>) -> Obj {
    let brules = vec![("brules", Obj::tuple(brules))];
    made("branch.core", "chain.<locals>.chain_brl", brules)
}

fn multiplex(brules: Vec<Obj>) -> Obj {
    let brules = vec![("brules", Obj::tuple(brules))];
    made("branch.core", "multiplex.<locals>.multiplex_brl", brules)
}

fn yieldify(rl: Obj) -> Obj {
    made("branch.core", "yieldify.<locals>.brl", vec![("rl", rl)])
}

fn branch_exhaust(brule: Obj) -> Obj {
    let name = "exhaust.<locals>.exhaust_brl";
    let o = made("branch.core", name, vec![("brule", brule)]);
    let Obj::Run(p) = &o else { unreachable!() };
    let PyObj::Closure(c) = &**p else {
        unreachable!()
    };
    // (it calls itself)
    let me = ("exhaust_brl".to_string(), o.clone());
    c.captured.borrow_mut().push(me);
    o
}

fn branch_do_one(brules: Vec<Obj>) -> Obj {
    let brules = vec![("brules", Obj::tuple(brules))];
    made("branch.core", "do_one.<locals>.do_one_brl", brules)
}

/// `traverse.top_down(rule, fns)` and the others, by name.
fn traversal(name: &str, rule: Obj, fns: Obj) -> Obj {
    let captured = vec![("fns", fns), ("rule", rule.clone())];
    let below = made("traverse", &format!("{name}.<locals>.<lambda>"), captured);
    match name {
        "top_down" => chain(vec![rule, below]),
        "bottom_up" => chain(vec![below, rule]),
        "top_down_once" => do_one(vec![rule, below]),
        _ => do_one(vec![below, rule]),
    }
}

fn branch_top_down(brule: Obj, fns: Obj) -> Obj {
    let captured = vec![("brule", brule.clone()), ("fns", fns)];
    let below = made("branch.traverse", "top_down.<locals>.<lambda>", captured);
    let identity = dispatch::object("sympy.strategies.branch.core.identity", false);
    branch_chain(vec![branch_do_one(vec![brule, identity]), below])
}

/// `traverse.sall(rule, fns)`, or `branch.traverse.sall(brule, fns)`.
fn sall(module: &str, rule: Obj, fns: &Obj) -> Obj {
    let get = |k: &str| dispatch::method(fns, "get", vec![Obj::str(k)], vec![]);
    let mut captured: Vec<(&str, Obj)> = ["children", "leaf", "new", "op"]
        .map(|k| (k, get(k)))
        .to_vec();
    match module {
        "traverse" => captured.push(("rule", rule)),
        _ => captured.insert(0, ("brule", rule)),
    }
    made(module, "sall.<locals>.all_rl", captured)
}

type Join<'a> = &'a dyn Fn(Vec<Obj>) -> Obj;
type OwnedJoin = Box<dyn Fn(Vec<Obj>) -> Obj>;

/// `treeapply(tree, join, leaf)` for pairs of a class and what joins it.
fn treeapply(tree: &Obj, join: &[(Obj, Join)], leaf: &dyn Fn(&Obj) -> Obj) -> Obj {
    for (class, f) in join {
        if routes::isinstance(tree, class) {
            let parts = dispatch::iterate(tree);
            return f(parts.iter().map(|t| treeapply(t, join, leaf)).collect());
        }
    }
    leaf(tree)
}

/// `[(list, one), (tuple, two)]`.
fn lists_and_tuples<'a>(one: Join<'a>, two: Join<'a>) -> [(Obj, Join<'a>); 2] {
    [
        (dispatch::object("builtins.list", true), one),
        (dispatch::object("builtins.tuple", true), two),
    ]
}

fn allresults(tree: &Obj, leaf: Option<Obj>) -> Obj {
    let leaf = |t: &Obj| match &leaf {
        Some(f) => call1(f, t),
        None => yieldify(t.clone()),
    };
    treeapply(tree, &lists_and_tuples(&multiplex, &branch_chain), &leaf)
}

fn rebuild(e: &Expr) -> Expr {
    match e.is_Atom() {
        true => e.clone(),
        false => e.func(e.args().iter().map(rebuild).collect()),
    }
}

/// `sympy.strategies.<name>(*args)`.
pub(super) fn call_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    let required = |o: Option<Obj>| o.expect("required");
    let fns = |o: Option<Obj>| o.unwrap_or_else(basic_fns);
    let (module, function) = name.rsplit_once('.').unwrap_or(("", name));
    // (functions of one rule, and what they call it)
    let captured_as = match name {
        "core.memoize" | "core.null_safe" => "rule",
        "branch.core.notempty" => "brule",
        "branch.core.yieldify" => "rl",
        _ => "",
    };
    if !captured_as.is_empty() {
        let [rule] = args.bind([captured_as], 1).map(required);
        return Ok(match name {
            "core.memoize" => made(
                "core",
                "memoize.<locals>.memoized_rl",
                vec![
                    ("cache", Obj::Dict(Rc::new(RefCell::new(vec![])))),
                    ("rule", rule),
                ],
            ),
            "core.null_safe" => {
                let name = "null_safe.<locals>.null_safe_rl";
                made("core", name, vec![("rule", rule)])
            }
            "branch.core.yieldify" => yieldify(rule),
            _ => {
                let name = "notempty.<locals>.notempty_brl";
                made("branch.core", name, vec![("brule", rule)])
            }
        });
    }
    // (functions of two values, both captured)
    let two: Option<([&str; 2], &str)> = match name {
        "core.condition" => Some((["cond", "rule"], "conditioned_rl")),
        "core.tryit" => Some((["rule", "exception"], "try_rl")),
        "core.switch" => Some((["key", "ruledict"], "switch_rl")),
        "rl.subs" => Some((["a", "b"], "subs_rl")),
        "rl.distribute" => Some((["A", "B"], "distribute_rl")),
        "branch.core.condition" => Some((["cond", "brule"], "conditioned_brl")),
        "branch.core.sfilter" => Some((["pred", "brule"], "filtered_brl")),
        "branch.core.onaction" => Some((["brule", "fn"], "onaction_brl")),
        _ => None,
    };
    if let Some((names, made_name)) = two {
        let [a, b] = args.bind(names, 2).map(required);
        let mut captured = vec![(names[0], a), (names[1], b)];
        captured.sort_by_key(|(k, _)| *k);
        let made_name = format!("{function}.<locals>.{made_name}");
        return Ok(made(module, &made_name, captured));
    }
    Ok(match name {
        "core.debug" | "branch.core.debug" => {
            let [rule, file] =
                args.bind([if module == "core" { "rule" } else { "brule" }, "file"], 1);
            let Some(file) = file.filter(|f| !matches!(f, Obj::None)) else {
                not_ported("a rule that prints to the terminal");
            };
            let (rule, file) = (required(rule), ("file", file));
            if module == "core" {
                let name = "debug.<locals>.debug_rl";
                return Ok(made(module, name, vec![file, ("rule", rule)]));
            }
            let write = made(module, "debug.<locals>.write", vec![file]);
            let name = "onaction.<locals>.onaction_brl";
            made(module, name, vec![("brule", rule), ("fn", write)])
        }
        "core.identity" | "core._identity" => required(args.bind(["x"], 1)[0].take()),
        "branch.core.identity" => list(vec![required(args.bind(["x"], 1)[0].take())]),
        "core.exhaust" => exhaust(required(args.bind(["rule"], 1)[0].take())),
        "branch.core.exhaust" => branch_exhaust(required(args.bind(["brule"], 1)[0].take())),
        "core.chain"
        | "core.do_one"
        | "branch.core.chain"
        | "branch.core.do_one"
        | "branch.core.multiplex"
            if args.kw.is_empty() =>
        {
            match name {
                "core.chain" => chain(args.pos),
                "core.do_one" => do_one(args.pos),
                "branch.core.chain" => branch_chain(args.pos),
                "branch.core.do_one" => branch_do_one(args.pos),
                _ => multiplex(args.pos),
            }
        }
        "core.minimize" => {
            let objective = match args.kw.as_slice() {
                [] => dispatch::object("sympy.strategies.core._identity", false),
                [(k, f)] if k == "objective" => f.clone(),
                _ => return Err(args),
            };
            minimize(args.pos, objective)
        }
        "rl.rm_id" | "rl.sort" => {
            let (first, made_name) = match name {
                "rl.rm_id" => ("isid", "rm_id.<locals>.ident_remove"),
                _ => ("key", "sort.<locals>.sort_rl"),
            };
            let [f, new] = args.bind([first, "new"], 1);
            let new = new.unwrap_or_else(basic_new);
            made("rl", made_name, vec![(first, required(f)), ("new", new)])
        }
        "rl.glom" => {
            let [key, count, combine] = args.bind(["key", "count", "combine"], 3).map(required);
            let captured = vec![("combine", combine), ("count", count), ("key", key)];
            made("rl", "glom.<locals>.conglomerate", captured)
        }
        "rl.unpack" => {
            let [e] = args.bind(["expr"], 1).map(required);
            match args_of(&e).as_slice() {
                [one] => one.clone(),
                _ => e,
            }
        }
        "rl.flatten" => {
            let [e, make] = args.bind(["expr", "new"], 1);
            let e = required(e);
            let class = class_of(&e);
            let mut out = vec![];
            for a in args_of(&e) {
                match a.as_expr().is_some() && py_eq(&class_of(&a), &class) {
                    true => out.extend(args_of(&a)),
                    false => out.push(a),
                }
            }
            new(&make.unwrap_or_else(basic_new), class, out)
        }
        "rl.rebuild" => match args.bind(["expr"], 1).map(required) {
            [Obj::Expr(e)] => Obj::Expr(rebuild(&e)),
            [o] => not_ported(format!("rebuild of a {}", type_name(&o))),
        },
        "traverse.top_down"
        | "traverse.bottom_up"
        | "traverse.top_down_once"
        | "traverse.bottom_up_once" => {
            let [rule, f] = args.bind(["rule", "fns"], 1);
            traversal(function, required(rule), fns(f))
        }
        "traverse.sall" => {
            let [rule, f] = args.bind(["rule", "fns"], 1);
            sall(module, required(rule), &fns(f))
        }
        "branch.traverse.sall" => {
            let [rule, f] = args.bind(["brule", "fns"], 1);
            sall(module, required(rule), &fns(f))
        }
        "branch.traverse.top_down" => {
            let [rule, f] = args.bind(["brule", "fns"], 1);
            branch_top_down(required(rule), fns(f))
        }
        "branch.tools.canon" if args.kw.is_empty() => {
            let below = args.pos.into_iter();
            branch_exhaust(multiplex(
                below.map(|r| branch_top_down(r, basic_fns())).collect(),
            ))
        }
        "tools.subs" => {
            let Some(d) = (!args.pos.is_empty()).then(|| args.pos.remove(0)) else {
                return Err(args);
            };
            let [f] = args.bind(["fns"], 0);
            let Obj::Dict(d) = &d else {
                not_ported("subs without a dict")
            };
            let d = d.borrow();
            if d.is_empty() {
                return Ok(made("tools", "subs.<locals>.<lambda>", vec![]));
            }
            let one = |(a, b): &(Obj, Obj)| {
                let captured = vec![("a", a.clone()), ("b", b.clone())];
                made("rl", "subs.<locals>.subs_rl", captured)
            };
            traversal("top_down", do_one(d.iter().map(one).collect()), fns(f))
        }
        "tools.canon" => {
            let rules = std::mem::take(&mut args.pos);
            let [f] = args.bind(["fns"], 0);
            exhaust(traversal("top_down", exhaust(do_one(rules)), fns(f)))
        }
        "tools.typed" => {
            let [types] = args.bind(["ruletypes"], 1).map(required);
            let key = dispatch::object("builtins.type", true);
            let captured = vec![("key", key), ("ruledict", types)];
            made("core", "switch.<locals>.switch_rl", captured)
        }
        "tree.treeapply" => {
            let [tree, join, leaf] = args.bind(["tree", "join", "leaf"], 2);
            let join = required(join);
            let Obj::Dict(d) = &join else {
                not_ported("treeapply without a dict")
            };
            let d = d.borrow().clone();
            let functions: Vec<(Obj, OwnedJoin)> = (d.into_iter())
                .map(|(class, f)| {
                    let f = move |parts| eval::call(&f, parts, vec![]);
                    (class, Box::new(f) as OwnedJoin)
                })
                .collect();
            let join: Vec<(Obj, Join)> = (functions.iter())
                .map(|(class, f)| (class.clone(), &**f as Join))
                .collect();
            treeapply(&required(tree), &join, &|t| match &leaf {
                Some(f) => call1(f, t),
                None => t.clone(),
            })
        }
        "tree.greedy" => {
            let [tree, objective, leaf] = args.bind(["tree", "objective", "leaf"], 1);
            let objective = objective
                .unwrap_or_else(|| dispatch::object("sympy.strategies.core.identity", false));
            let least = |rules| minimize(rules, objective.clone());
            treeapply(
                &required(tree),
                &lists_and_tuples(&least, &chain),
                &|t| match &leaf {
                    Some(f) => call1(f, t),
                    None => t.clone(),
                },
            )
        }
        "tree.allresults" => {
            let [tree, leaf] = args.bind(["tree", "leaf"], 1);
            allresults(&required(tree), leaf)
        }
        "tree.brute" => {
            let [tree, objective, leaf] = args.bind(["tree", "objective", "leaf"], 1);
            let kwargs: Vec<(Obj, Obj)> = leaf.map(|f| (Obj::str("leaf"), f)).into_iter().collect();
            let objective = objective
                .unwrap_or_else(|| dispatch::object("sympy.strategies.core.identity", false));
            let captured = vec![
                ("kwargs", Obj::Dict(Rc::new(RefCell::new(kwargs)))),
                ("objective", objective),
                ("tree", required(tree)),
            ];
            made("tree", "brute.<locals>.<lambda>", captured)
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// the functions they return

/// `f(*args)` of a [`Closure`].
pub(crate) fn call_closure(f: &Closure, mut args: Args) -> Obj {
    let get = |name: &str| {
        let captured = f.captured.borrow();
        let found = captured.iter().find(|(k, _)| k == name);
        found.expect("it is captured").1.clone()
    };
    let rules = |name: &str| dispatch::iterate(&get(name));
    let module = f.module.strip_prefix(PREFIX).unwrap_or(&f.module);
    if (module, f.name.as_str()) == ("sympy.core.basic", "Basic.__new__") {
        return basic(args.pos);
    }
    if (module, f.name.as_str(), f.index) == ("util", "<lambda>", 2) && args.kw.is_empty() {
        let op = args.pos.remove(0);
        return eval::call(&op, args.pos, vec![]);
    }
    match (module, f.name.as_str()) {
        ("sympy.core.containers", "tuple_wrapper.<locals>.wrap_tuples") => {
            let wrap = |o: Obj| match &o {
                Obj::Tuple(_) => Obj::Expr(eval::sympify_expr(&o)),
                _ => o,
            };
            let pos = args.pos.into_iter().map(wrap).collect();
            return eval::call(&get("method"), pos, args.kw);
        }
        ("sympy.integrals.laplace", "DEBUG_WRAP.<locals>.wrap") => {
            return eval::call(&get("func"), args.pos, args.kw);
        }
        ("branch.core", "debug.<locals>.write") if args.pos.len() == 3 => {
            log(
                &get("file"),
                &args.pos[0],
                ("In: ", &args.pos[1], "Out: "),
                &args.pos[2],
            );
            return Obj::None;
        }
        _ => {}
    }
    if (f.module.as_str(), f.name.as_str()) == ("sympy.integrals.laplace", "_laplace_deep_collect")
    {
        let f = dispatch::object("sympy.integrals.laplace._laplace_deep_collect", false);
        return eval::call(&f, args.pos, args.kw);
    }
    if let Some(v) = super::objects::unify::call_closure(f, &mut args) {
        return v;
    }
    if let Some(v) = crate::vector::routes_core::call_inverse(f, &args) {
        return v;
    }
    let x = match (args.pos.len(), args.kw.is_empty()) {
        (1, true) => args.pos.remove(0),
        _ => not_ported(format!("calling {} with these arguments", f.name)),
    };
    if let Some(v) = super::routes_trig::call_closure(f, &x)
        .or_else(|| super::routes_integrals::hyper::objects::call_closure(f, &x))
        .or_else(|| super::core::registry::call_closure(f, &x))
        .or_else(|| crate::vector::routes_core::call_closure(f, &x))
    {
        return v;
    }
    match (module, f.name.as_str()) {
        // lambda x: not isinstance(x, Basic) or x.is_Atom
        ("util", "<lambda>") if f.index == 0 => match &x {
            Obj::Expr(e) => Obj::Bool(e.is_Atom()),
            Obj::Inst(i) if super::instance::is_basic(i) => dispatch::attribute(&x, "is_Atom"),
            _ => Obj::Bool(true),
        },
        ("util", "<lambda>") => dispatch::attribute(&x, "args"),
        ("core", "exhaust.<locals>.exhaustive_rl") => {
            let rule = get("rule");
            let (mut new, mut old) = (call1(&rule, &x), x);
            while !py_eq(&new, &old) {
                (new, old) = (call1(&rule, &new), new);
            }
            new
        }
        ("core", "memoize.<locals>.memoized_rl") => {
            let Obj::Dict(cache) = get("cache") else {
                unreachable!("it is a dict")
            };
            let known = |(k, _): &&(Obj, Obj)| py_eq(k, &x);
            if let Some((_, v)) = cache.borrow().iter().find(known) {
                return v.clone();
            }
            let result = call1(&get("rule"), &x);
            cache.borrow_mut().push((x, result.clone()));
            result
        }
        ("core", "condition.<locals>.conditioned_rl") => match call1(&get("cond"), &x).truthy() {
            true => call1(&get("rule"), &x),
            false => x,
        },
        ("core", "chain.<locals>.chain_rl") => {
            (rules("rules").iter()).fold(x, |x, rule| call1(rule, &x))
        }
        ("core", "debug.<locals>.debug_rl") => {
            let result = call1(&get("rule"), &x);
            if !py_eq(&result, &x) {
                log(
                    &get("file"),
                    &get("rule"),
                    ("In:   ", &x, "Out:  "),
                    &result,
                );
            }
            result
        }
        ("core", "null_safe.<locals>.null_safe_rl") => match call1(&get("rule"), &x) {
            Obj::None => x,
            v => v,
        },
        ("core", "tryit.<locals>.try_rl") => {
            let exception = get("exception");
            let Obj::Entry(class) = &exception else {
                not_ported("tryit with several exceptions")
            };
            match catch(|| call1(&get("rule"), &x)) {
                Ok(v) => v,
                Err(e)
                    if e.kind != ErrorKind::NotPortedYet
                        && class.target == format!("builtins.{}", e.kind.python_name()) =>
                {
                    x
                }
                Err(e) => reraise(e),
            }
        }
        ("core", "do_one.<locals>.do_one_rl") => {
            for rule in rules("rules") {
                let result = call1(&rule, &x);
                if !py_eq(&result, &x) {
                    return result;
                }
            }
            x
        }
        ("core", "switch.<locals>.switch_rl") => {
            let key = call1(&get("key"), &x);
            match dispatch::method(&get("ruledict"), "get", vec![key], vec![]) {
                Obj::None => x,
                rl => call1(&rl, &x),
            }
        }
        ("core", "minimize.<locals>.minrule") => {
            let results = rules("rules").iter().map(|r| call1(r, &x)).collect();
            min_by(results, &get("objective"))
        }
        ("rl", "rm_id.<locals>.ident_remove") => {
            let isid = get("isid");
            let parts = args_of(&x);
            let ids: Vec<bool> = parts.iter().map(|a| call1(&isid, a).truthy()).collect();
            let kept: Vec<Obj> = (parts.iter().zip(&ids))
                .filter(|(_, id)| !**id)
                .map(|(a, _)| a.clone())
                .collect();
            if kept.len() == parts.len() {
                return x; // No identities. Common case
            }
            // there is at least one non-identity, or the first one is kept
            let kept = match kept.is_empty() {
                true => parts[..1].to_vec(),
                false => kept,
            };
            new(&get("new"), class_of(&x), kept)
        }
        ("rl", "glom.<locals>.conglomerate") => {
            let (key, count, combine) = (get("key"), get("count"), get("combine"));
            let parts = args_of(&x);
            let mut groups: Vec<(Obj, Obj)> = vec![];
            for a in &parts {
                let (k, n) = (call1(&key, a), call1(&count, a));
                match groups.iter_mut().find(|(l, _)| py_eq(l, &k)) {
                    Some((_, total)) => *total = eval::binop(Kind::Add, total, &n),
                    None => {
                        let zero = Obj::Int(rsympy_num::Int::ZERO);
                        groups.push((k, eval::binop(Kind::Add, &zero, &n)));
                    }
                }
            }
            let args: Vec<Obj> = (groups.into_iter())
                .map(|(mat, n)| eval::call(&combine, vec![n, mat], vec![]))
                .collect();
            let within = |a: &[Obj], b: &[Obj]| a.iter().all(|x| b.iter().any(|y| py_eq(x, y)));
            if within(&args, &parts) && within(&parts, &args) {
                return x;
            }
            new(&basic_new(), class_of(&x), args)
        }
        ("rl", "sort.<locals>.sort_rl") => {
            let sorted = dispatch::call(
                &dispatch::object("builtins.sorted", false),
                vec![dispatch::attribute(&x, "args")],
                vec![("key".to_string(), get("key"))],
            );
            new(&get("new"), class_of(&x), dispatch::iterate(&sorted))
        }
        ("rl", "distribute.<locals>.distribute_rl") => {
            let (a, b) = (get("A"), get("B"));
            let parts = args_of(&x);
            let Some(i) = parts.iter().position(|p| routes::isinstance(p, &b)) else {
                return x;
            };
            let one = |arg: Obj| {
                let mut v = parts.clone();
                v[i] = arg;
                eval::call(&a, v, vec![])
            };
            eval::call(
                &b,
                args_of(&parts[i]).into_iter().map(one).collect(),
                vec![],
            )
        }
        ("rl", "subs.<locals>.subs_rl") => match py_eq(&x, &get("a")) {
            true => get("b"),
            false => x,
        },
        ("tools", "subs.<locals>.<lambda>") => x,
        ("traverse", "bottom_up.<locals>.<lambda>" | "bottom_up_once.<locals>.<lambda>") => {
            let below = traversal("bottom_up", get("rule"), get("fns"));
            call1(&sall(module, below, &get("fns")), &x)
        }
        ("traverse", "top_down.<locals>.<lambda>" | "top_down_once.<locals>.<lambda>") => {
            let below = traversal("top_down", get("rule"), get("fns"));
            call1(&sall(module, below, &get("fns")), &x)
        }
        ("traverse", "sall.<locals>.all_rl") => {
            if call1(&get("leaf"), &x).truthy() {
                return x;
            }
            let rule = get("rule");
            let parts = dispatch::iterate(&call1(&get("children"), &x));
            let op = call1(&get("op"), &x);
            new(
                &get("new"),
                op,
                parts.iter().map(|a| call1(&rule, a)).collect(),
            )
        }
        ("tree", "brute.<locals>.<lambda>") => {
            let leaf = dispatch::method(&get("kwargs"), "get", vec![Obj::str("leaf")], vec![]);
            let leaf = (!matches!(leaf, Obj::None)).then_some(leaf);
            min_by(
                branches(&allresults(&get("tree"), leaf), &x),
                &get("objective"),
            )
        }
        ("branch.core" | "branch.traverse", name) => list(branch(name, &get, x)),
        _ if f.name == "__cacheit.<locals>.func_wrapper" => super::pyrun::library::cacheit(&x),
        _ => not_ported(format!("calling {} that {} made", f.name, f.module)),
    }
}

/// What the `debug` functions write: the rule, the object before it and the
/// one after it.
fn log(file: &Obj, rule: &Obj, (label, before, out): (&str, &Obj, &str), after: &Obj) {
    let write = |text: String| {
        let f = dispatch::attribute(file, "write");
        eval::call(&f, vec![Obj::Str(text.into())], vec![]);
    };
    let text = |o: &Obj| {
        let str = dispatch::object("builtins.str", true);
        match eval::call(&str, vec![o.clone()], vec![]) {
            Obj::Str(s) => s.to_string(),
            _ => unreachable!("str() gives a str"),
        }
    };
    write(format!(
        "Rule: {}\n",
        text(&dispatch::attribute(rule, "__name__"))
    ));
    write(format!("{label}{}\n{out}{}\n\n", text(before), text(after)));
}

/// What the generator that a rule with branches returns gives.
fn branch(name: &str, get: &dyn Fn(&str) -> Obj, x: Obj) -> Vec<Obj> {
    let rules = |name: &str| dispatch::iterate(&get(name));
    match name {
        "exhaust.<locals>.exhaust_brl" => {
            fn all(rule: &Obj, x: &Obj, out: &mut Vec<Obj>) {
                let mut seen = vec![];
                add(&mut seen, x);
                for y in branches(rule, x) {
                    if add(&mut seen, &y) {
                        all(rule, &y, out);
                    }
                }
                if seen.len() == 1 {
                    out.push(x.clone());
                }
            }
            let mut out = vec![];
            all(&get("brule"), &x, &mut out);
            out
        }
        "onaction.<locals>.onaction_brl" => {
            let (rule, f) = (get("brule"), get("fn"));
            let results = branches(&rule, &x);
            for r in &results {
                if !py_eq(r, &x) {
                    eval::call(&f, vec![rule.clone(), x.clone(), r.clone()], vec![]);
                }
            }
            results
        }
        "multiplex.<locals>.multiplex_brl" => {
            let mut seen = vec![];
            for rule in rules("brules") {
                for y in branches(&rule, &x) {
                    add(&mut seen, &y);
                }
            }
            seen
        }
        "condition.<locals>.conditioned_brl" => match call1(&get("cond"), &x).truthy() {
            true => branches(&get("brule"), &x),
            false => vec![],
        },
        "sfilter.<locals>.filtered_brl" => {
            let pred = get("pred");
            let mut v = branches(&get("brule"), &x);
            v.retain(|y| call1(&pred, y).truthy());
            v
        }
        "notempty.<locals>.notempty_brl" => match branches(&get("brule"), &x) {
            v if v.is_empty() => vec![x],
            v => v,
        },
        "do_one.<locals>.do_one_brl" => (rules("brules").iter())
            .map(|rule| branches(rule, &x))
            .find(|v| !v.is_empty())
            .unwrap_or_default(),
        "chain.<locals>.chain_brl" => (rules("brules").iter()).fold(vec![x], |v, rule| {
            v.iter().flat_map(|y| branches(rule, y)).collect()
        }),
        "yieldify.<locals>.brl" => vec![call1(&get("rl"), &x)],
        "top_down.<locals>.<lambda>" => {
            let below = branch_top_down(get("brule"), get("fns"));
            branches(&sall("branch.traverse", below, &get("fns")), &x)
        }
        "sall.<locals>.all_rl" => {
            if call1(&get("leaf"), &x).truthy() {
                return vec![x];
            }
            let op = call1(&get("op"), &x);
            let rule = get("brule");
            let mut out: Vec<Vec<Obj>> = vec![vec![]];
            for child in dispatch::iterate(&call1(&get("children"), &x)) {
                let ways = branches(&rule, &child);
                let longer = |v: &Vec<Obj>| {
                    let v = v.clone();
                    let with = move |y: &Obj| [v.as_slice(), std::slice::from_ref(y)].concat();
                    ways.iter().map(with).collect::<Vec<_>>()
                };
                out = out.iter().flat_map(longer).collect();
            }
            let make = get("new");
            out.into_iter()
                .map(|args| new(&make, op.clone(), args))
                .collect()
        }
        _ => not_ported(format!("calling {name}")),
    }
}

/// `Basic.__new__(cls, *args)`.
fn basic(mut args: Vec<Obj>) -> Obj {
    if args.is_empty() {
        eval::type_error("Basic.__new__(): not enough arguments");
    }
    let class = args.remove(0);
    if matches!(&class, Obj::Run(p) if p.class().is_some()) {
        args.insert(0, class);
        let basic = dispatch::object("sympy.core.basic.Basic", true);
        return dispatch::method(&basic, "__new__", args, vec![]);
    }
    let Obj::Entry(entry) = &class else {
        not_ported(format!("Basic.__new__ of a {}", type_name(&class)))
    };
    let Some(cls) = eval::basic_class(entry) else {
        not_ported(format!("Basic.__new__ of {}", entry.target))
    };
    let part = |o: Obj| match o {
        Obj::Expr(e) => e,
        o => super::pyrun::nodes::node(&o)
            .unwrap_or_else(|| not_ported(format!("a Basic with a {} in its args", type_name(&o)))),
    };
    Obj::Expr(crate::construct::raw(
        cls,
        args.into_iter().map(part).collect(),
    ))
}
