//! The objects of `sympy.simplify.hyperexpand` that are no `Basic`: an
//! `Operator`, a `Formula` and a `FormulaCollection`, with the attributes
//! that SymPy's have.

use std::cell::RefCell;
use std::rc::Rc;

use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, sympify_expr, type_error};
use crate::parsing::instance::Instance;
use crate::parsing::matobj;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Closure;
use crate::parsing::routes::{expr, expr_items, given, sympified};
use crate::py::PyDict;
use crate::simplify::hyperexpand::formula::{
    Formula, FormulaCollection, MeijerFormulaCollection, find_instantiations,
};
use crate::simplify::hyperexpand::functions::HyperFunction;
use crate::simplify::hyperexpand::matrix::Mat;
use crate::simplify::hyperexpand::operators::{self, HyperParams, Kind, MeijerParams, Operator};

use super::{MODULE, count, counts, hyper_function};

const CLASSES: &[&str] = &[
    "Formula",
    "FormulaCollection",
    "MeijerFormula",
    "MeijerFormulaCollection",
    "MultOperator",
    "Operator",
    "ShiftA",
    "ShiftB",
    "UnShiftA",
    "UnShiftB",
    "MeijerShiftA",
    "MeijerShiftB",
    "MeijerShiftC",
    "MeijerShiftD",
    "MeijerUnShiftA",
    "MeijerUnShiftB",
    "MeijerUnShiftC",
    "MeijerUnShiftD",
    "ReduceOrder",
];

/// Whether `path` is one of these classes.
pub(in super::super) fn known(path: &str) -> bool {
    path.strip_prefix(MODULE)
        .is_some_and(|name| CLASSES.contains(&name))
}

/// `Operator()`, whose `_poly` is for its user to set.
pub(super) fn base_operator(mut args: Args) -> Obj {
    let [] = args.bind([], 0);
    Obj::Inst(instance("Operator", vec![]))
}

fn instance(name: &str, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
    Instance::new(&format!("{MODULE}{name}"), Obj::None, attributes)
}

fn list(l: &[Expr]) -> Obj {
    Obj::list(l.iter().cloned().map(expr).collect())
}

/// `sympify(o)` for a list or tuple of parameters: a list stays one.
fn sympified_params(o: &Obj) -> Obj {
    let items = expr_items(o, super::PARAMETERS);
    match o {
        Obj::List(_) => list(&items),
        _ => expr(tuple(items)),
    }
}

// ---------------------------------------------------------------------------
// operators

/// The object of an operator; `None` is Python's.
pub(super) fn operator(o: Option<Operator>) -> Obj {
    let Some(o) = o else { return Obj::None };
    let params = match &o.kind {
        Kind::UnShiftA(HyperParams { ap, bq, .. }) | Kind::UnShiftB(HyperParams { ap, bq, .. }) => {
            vec![list(ap), list(bq)]
        }
        Kind::MeijerUnShiftA(p)
        | Kind::MeijerUnShiftB(p)
        | Kind::MeijerUnShiftC(p)
        | Kind::MeijerUnShiftD(p) => {
            let MeijerParams { an, ap, bm, bq, .. } = p;
            [an, ap, bm, bq].map(|l| list(l)).to_vec()
        }
        _ => vec![],
    };
    let i = match &o.kind {
        Kind::UnShiftA(p) | Kind::UnShiftB(p) => p.i,
        Kind::MeijerUnShiftA(p)
        | Kind::MeijerUnShiftB(p)
        | Kind::MeijerUnShiftC(p)
        | Kind::MeijerUnShiftD(p) => p.i,
        _ => 0,
    };
    made_operator(&o, &params, &count(i))
}

/// The object of an operator that was made from these parameters, if it
/// keeps them.
pub(super) fn made_operator(o: &Operator, params: &[Obj], i: &Obj) -> Obj {
    let poly = expr(o.poly().expr());
    let name = match &o.kind {
        Kind::ReduceOrder { a, b, plus, .. } => {
            let (a, b) = (("_a", expr(a.clone())), ("_b", expr(b.clone())));
            let [first, second] = if *plus { [b, a] } else { [a, b] };
            let attributes = vec![("_poly", poly), first, second];
            return Obj::Inst(instance("ReduceOrder", attributes));
        }
        Kind::Mult(_) => "MultOperator",
        Kind::ShiftA(_) => "ShiftA",
        Kind::ShiftB(_) => "ShiftB",
        Kind::UnShiftA(_) => "UnShiftA",
        Kind::UnShiftB(_) => "UnShiftB",
        Kind::MeijerShiftA(_) => "MeijerShiftA",
        Kind::MeijerShiftB(_) => "MeijerShiftB",
        Kind::MeijerShiftC(_) => "MeijerShiftC",
        Kind::MeijerShiftD(_) => "MeijerShiftD",
        Kind::MeijerUnShiftA(_) => "MeijerUnShiftA",
        Kind::MeijerUnShiftB(_) => "MeijerUnShiftB",
        Kind::MeijerUnShiftC(_) => "MeijerUnShiftC",
        Kind::MeijerUnShiftD(_) => "MeijerUnShiftD",
        Kind::Inverted(_) => unreachable!("only made inside _meijergexpand"),
    };
    let names: &[&str] = match params.len() {
        0 => &[],
        2 => &["_ap", "_bq"],
        _ => &["_an", "_ap", "_bm", "_bq"],
    };
    let mut attributes: Vec<_> = names
        .iter()
        .zip(params)
        .map(|(n, p)| (*n, sympified_params(p)))
        .collect();
    if !names.is_empty() {
        attributes.push(("_i", expr(sympify_expr(i))));
    }
    attributes.push(("_poly", poly));
    Obj::Inst(instance(name, attributes))
}

pub(super) fn operator_list(ops: Vec<Operator>) -> Obj {
    Obj::list(ops.into_iter().map(|o| operator(Some(o))).collect())
}

// ---------------------------------------------------------------------------
// formulae

fn matrix(m: &Mat) -> Obj {
    matobj::wrap(m.to_matrix())
}

/// The object of a formula.
pub(super) fn formula(f: &Formula) -> Obj {
    let i = instance(
        "Formula",
        vec![
            ("z", expr(f.z.clone())),
            ("symbols", list(&f.symbols)),
            ("B", matrix(&f.b)),
            ("C", matrix(&f.c)),
            ("M", matrix(&f.m)),
            ("func", expr(f.func.to_expr())),
        ],
    );
    Obj::Inst(i)
}

/// `Formula(func, z, res, symbols, B, C, M)`.
pub(super) fn new_formula(mut args: Args) -> Obj {
    let [func, z, res, symbols, b, c, m] =
        args.bind(["func", "z", "res", "symbols", "B", "C", "M"], 4);
    let func = hyper_function(&func.expect("required"));
    let z = sympified(z);
    let symbols = expr_items(&symbols.expect("required"), "the symbols of a Formula");
    if let Some(res) = given(res) {
        return formula(&Formula::from_closed_form(
            func,
            &z,
            &sympify_expr(&res),
            &symbols,
        ));
    }
    let of_func = |x: &Expr| func.ap.iter().chain(&func.bq).any(|e| e.has(x));
    let symbols: Vec<Expr> = symbols.into_iter().filter(of_func).collect();
    let attributes = vec![
        ("z", expr(z)),
        ("symbols", list(&symbols)),
        ("B", b.unwrap_or(Obj::None)),
        ("C", c.unwrap_or(Obj::None)),
        ("M", m.unwrap_or(Obj::None)),
        ("func", expr(func.to_expr())),
    ];
    Obj::Inst(instance("Formula", attributes))
}

type Pairs = Vec<(Obj, Obj)>;

fn dict(pairs: Pairs) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(pairs.into())))
}

/// `FormulaCollection()`.
pub(super) fn collection() -> Obj {
    let c = FormulaCollection::new();
    let formulae: Vec<Obj> = c.formulae.iter().map(|e| formula(&c.formula(e))).collect();
    // by sizes, in the order they come
    let mut symbolic: Vec<((usize, usize), Vec<Obj>)> = Vec::new();
    let mut concrete: Vec<((usize, usize), Vec<_>)> = Vec::new();
    for (e, f) in c.formulae.iter().zip(&formulae) {
        let sizes = e.func.sizes();
        if !e.symbols.is_empty() {
            match symbolic.iter_mut().find(|(s, _)| *s == sizes) {
                Some((_, l)) => l.push(f.clone()),
                None => symbolic.push((sizes, vec![f.clone()])),
            }
            continue;
        }
        if !concrete.iter().any(|(s, _)| *s == sizes) {
            concrete.push((sizes, vec![]));
        }
        let of_size = concrete.iter_mut().find(|(s, _)| *s == sizes);
        let of_size = &mut of_size.expect("just added").1;
        let inv = e.func.build_invariants();
        match of_size.iter_mut().find(|(i, _)| *i == inv) {
            Some(slot) => slot.1 = f.clone(),
            None => of_size.push((inv, f.clone())),
        }
    }
    let sizes = |(p, q): (usize, usize)| Obj::tuple(vec![count(p), count(q)]);
    let symbolic = symbolic
        .into_iter()
        .map(|(s, l)| (sizes(s), Obj::list(l)))
        .collect();
    let concrete = concrete
        .into_iter()
        .map(|(s, l)| {
            let item = |((gamma, a, b), f)| {
                let inv = Obj::tuple(vec![count(gamma), counts(a), counts(b)]);
                (inv, f)
            };
            (sizes(s), dict(l.into_iter().map(item).collect()))
        })
        .collect();
    let i = instance(
        "FormulaCollection",
        vec![
            ("symbolic_formulae", dict(symbolic)),
            ("concrete_formulae", dict(concrete)),
            ("formulae", Obj::list(formulae)),
        ],
    );
    Obj::Inst(i)
}

/// A function that `function` of this module makes.
fn closure(function: &str, name: &str, captured: Vec<(&str, Obj)>) -> Obj {
    let captured = captured
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    let name = format!("{function}.<locals>.{name}");
    Closure::object(MODULE.trim_end_matches('.'), &name, 0, captured)
}

/// `MeijerFormulaCollection()`.
pub(super) fn meijer_collection() -> Obj {
    let c = MeijerFormulaCollection::new();
    let formulae = c.formulae().into_iter().zip(c.matchers());
    let mut by_sizes: Pairs = vec![];
    for (f, (matcher, captured)) in formulae {
        let (n, p, m, q) = f.func.signature();
        let sizes = Obj::tuple([n, p, m, q].into_iter().map(count).collect());
        let captured = captured
            .into_iter()
            .map(|(name, e)| (name, expr(e)))
            .collect();
        let i = instance(
            "MeijerFormula",
            vec![
                ("func", expr(f.func.to_expr())),
                ("z", expr(f.z.clone())),
                ("symbols", list(&f.symbols)),
                (
                    "_matcher",
                    closure("add_meijerg_formulae", matcher, captured),
                ),
                ("B", matrix(&f.b)),
                ("C", matrix(&f.c)),
                ("M", matrix(&f.m)),
            ],
        );
        // (each has sizes of its own)
        by_sizes.push((sizes, Obj::list(vec![Obj::Inst(i)])));
    }
    let i = instance(
        "MeijerFormulaCollection",
        vec![("formulae", dict(by_sizes))],
    );
    Obj::Inst(i)
}

const DERIVATIVE: (&str, &str) = ("make_derivative_operator", "doit");

/// `make_derivative_operator(M, z)`.
pub(super) fn derivative_operator(mut args: Args) -> Obj {
    let [m, z] = args.bind(["M", "z"], 2);
    let captured = vec![("M", m.expect("required")), ("z", z.expect("required"))];
    closure(DERIVATIVE.0, DERIVATIVE.1, captured)
}

/// Calls what `make_derivative_operator` returned.
pub(in crate::parsing) fn call_closure(f: &Closure, c: &Obj) -> Option<Obj> {
    let (function, name) = DERIVATIVE;
    if !f.module.starts_with(MODULE.trim_end_matches('.'))
        || f.name != format!("{function}.<locals>.{name}")
    {
        return None;
    }
    let captured = f.captured.borrow();
    let get = |name| {
        &captured
            .iter()
            .find(|(k, _)| k == name)
            .expect("captured")
            .1
    };
    let part = |o: &Obj| match matobj::matrix(o) {
        Some(m) => Mat::from_matrix(&m),
        None => not_ported("make_derivative_operator without matrices"),
    };
    let (m, z) = (part(get("M")), sympify_expr(get("z")));
    let doit = operators::derivative_operator(&m, &z);
    Some(matrix(&doit(&part(c))))
}

/// `operator.apply(obj, op)`: the polynomial of the operator, with `op` for
/// its variable, on `obj`.
fn apply(operator: &Instance, obj: &Obj, op: &Obj) -> Obj {
    let poly = operator.get("_poly");
    let coeffs = dispatch::method(&poly, "all_coeffs", vec![], vec![]);
    let mut coeffs = dispatch::iterate(&coeffs);
    coeffs.reverse();
    let mut coeffs = coeffs.into_iter();
    let first = coeffs.next().expect("a polynomial has a coefficient");
    let mut power = obj.clone();
    let mut r = dispatch::binary("*", &first, obj);
    for c in coeffs {
        power = eval::call(op, vec![power], vec![]);
        r = dispatch::binary("+", &r, &dispatch::binary("*", &c, &power));
    }
    r
}

/// `apply_operators(obj, ops, op)`.
pub(super) fn apply_operators(mut args: Args) -> Obj {
    let [obj, ops, op] = args
        .bind(["obj", "ops", "op"], 3)
        .map(|o| o.expect("required"));
    let ops = dispatch::iterate(&ops);
    ops.iter().rev().fold(obj, |res, o| match o {
        Obj::Inst(o) if known(o.path()) => apply(o, &res, &op),
        _ => not_ported("apply_operators with other operators"),
    })
}

/// The methods of these classes.
/// `str(operator)`; `None` for another object, or one that keeps no text.
pub(in super::super) fn text(i: &Instance) -> Option<String> {
    let class = i.path().strip_prefix("sympy.simplify.hyperexpand.")?;
    let coeff = |k: usize| {
        let all = dispatch::method(&i.get("_poly"), "all_coeffs", vec![], vec![]);
        sympify_expr(&dispatch::iterate(&all)[k])
    };
    let (one, name) = (s::one(), |n: &str| crate::physics::py::str(&i.get(n)));
    let inverse = || ops::div(&one, &coeff(0));
    let of = |what: &str, names: &[&str]| {
        let lists: Vec<String> = names.iter().map(|n| name(n)).collect();
        format!("<{what} index #{} of {}.>", name("_i"), lists.join(", "))
    };
    let four = ["_an", "_ap", "_bm", "_bq"];
    Some(match class {
        "MultOperator" | "Operator" => return None,
        "ShiftA" => format!("<Increment upper {}.>", inverse()),
        "ShiftB" => format!("<Decrement lower {}.>", ops::add(&inverse(), &one)),
        "UnShiftA" => of("Decrement upper", &["_ap", "_bq"]),
        "UnShiftB" => of("Increment lower", &["_ap", "_bq"]),
        "MeijerShiftA" => format!("<Increment upper b={}.>", coeff(1)),
        "MeijerShiftB" => format!("<Decrement upper a={}.>", ops::sub(&one, &coeff(1))),
        "MeijerShiftC" => format!("<Increment lower b={}.>", ops::neg(&coeff(1))),
        "MeijerShiftD" => format!("<Decrement lower a={}.>", ops::add(&coeff(1), &one)),
        "MeijerUnShiftA" => of("Decrement upper b", &four),
        "MeijerUnShiftB" => of("Increment upper a", &four),
        "MeijerUnShiftC" => of("Decrement lower b", &four),
        "MeijerUnShiftD" => of("Increment lower a", &four),
        "ReduceOrder" => format!(
            "<Reduce order by cancelling upper {} with lower {}.>",
            name("_a"),
            name("_b")
        ),
        _ => return None,
    })
}

pub(in super::super) fn method(i: &Rc<Instance>, name: &str, args: &Args) -> Option<Obj> {
    if name == "lookup_origin" && i.path() == format!("{MODULE}FormulaCollection") {
        let mut args = Args {
            name: args.name.clone(),
            pos: args.pos.clone(),
            kw: args.kw.clone(),
        };
        let [func] = args.bind(["func"], 1);
        let func = hyper_function(&func.expect("required"));
        return Some(lookup_origin(i, &func));
    }
    if name == "find_instantiations" && i.path() == format!("{MODULE}Formula") {
        let [func] = args.pos.as_slice() else {
            type_error("find_instantiations() takes one argument");
        };
        let symbols: Vec<Expr> = dispatch::iterate(&i.get("symbols"))
            .iter()
            .map(sympify_expr)
            .collect();
        let own = hyper_function(&i.get("func"));
        let found = find_instantiations(&symbols, &own, &hyper_function(func));
        let one = |d: PyDict<Expr, Expr>| {
            let d = d.iter().map(|(k, v)| (expr(k.clone()), expr(v.clone())));
            Obj::Dict(Rc::new(std::cell::RefCell::new(d.collect())))
        };
        return Some(Obj::list(found.into_iter().map(one).collect()));
    }
    if name != "apply" || !known(i.path()) || i.find("_poly").is_none() {
        return None;
    }
    let mut args = Args {
        name: args.name.clone(),
        pos: args.pos.clone(),
        kw: args.kw.clone(),
    };
    let [obj, op] = args.bind(["obj", "op"], 2).map(|o| o.expect("required"));
    Some(apply(i, &obj, &op))
}

/// `FormulaCollection.lookup_origin(func)`.
fn lookup_origin(i: &Rc<Instance>, func: &HyperFunction) -> Obj {
    let own = dispatch::iterate(&i.get("formulae"));
    let c = FormulaCollection::new();
    let Some(first) = c.candidates(func).into_iter().next() else {
        return Obj::None;
    };
    if first.entry.symbols.is_empty() {
        let at = c.formulae.iter().position(|e| std::ptr::eq(e, first.entry));
        return own[at.expect("one of the collection")].clone();
    }
    let Some(mut f) = c.lookup_origin(func) else {
        return Obj::None;
    };
    // (all formulae of a collection have the same Dummy)
    let z = sympify_expr(&dispatch::attribute(&own[0], "z"));
    let rule: PyDict<Expr, Expr> = [(f.z.clone(), z.clone())].into_iter().collect();
    let renamed = |m: &Mat| m.applyfunc(|e| e.xreplace(&rule));
    (f.b, f.c, f.m) = (renamed(&f.b), renamed(&f.c), renamed(&f.m));
    f.z = z;
    formula(&f)
}

/// The properties of these classes.
pub(in super::super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    let of_class = matches!(
        i.path().strip_prefix(MODULE),
        Some("Formula" | "MeijerFormula")
    );
    if name != "closed_form" || !of_class {
        return None;
    }
    let part = |name: &str| match matobj::matrix(&i.get(name)) {
        Some(m) => Mat::from_matrix(&m),
        None => not_ported("Formula.closed_form without matrices"),
    };
    Some(expr(part("C").dot(&part("B"))))
}
