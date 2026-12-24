//! Replays `oracle/diff/core_strategies.json`
//! (`oracle/gen_diff_strategies.py`): `sympy.strategies` and
//! `sympy.unify`, with the rules that the generator names.

mod common;

use std::cell::RefCell;
use std::rc::Rc;

use common::{Value, Vector};
use rsympy_core::py::PyDict;
use rsympy_core::strategies::branch::{self, BRule, brule};
use rsympy_core::strategies::tree::{self, Tree};
use rsympy_core::strategies::util::{self, New, basic_fns, expr_fns};
use rsympy_core::strategies::{Rule, core, rl, rule, tools, traverse};
use rsympy_core::unify::core::{self as ucore, Seq, Subst, Term, Valid};
use rsympy_core::unify::rewrite;
use rsympy_core::unify::usympy::{self, Leaf};
use rsympy_core::{ClassId, ErrorKind, Expr, assumptions, error, functions, numbers, ops};
use rsympy_num::Int;

fn int(i: i64) -> Value {
    Value::Int(Int::from(i))
}

fn text(s: &str) -> Value {
    Value::Str(s.to_string())
}

// Rules on ints.

fn posdec(n: &i64) -> i64 {
    if *n > 0 { n - 1 } else { *n }
}

fn inc() -> Rule<i64> {
    rule(|n| n + 1)
}

fn dec() -> Rule<i64> {
    rule(|n| n - 1)
}

fn double() -> Rule<i64> {
    rule(|n| 2 * n)
}

fn square() -> Rule<i64> {
    rule(|n| n * n)
}

fn even(n: &i64) -> bool {
    n % 2 == 0
}

fn bad(_: &i64) -> i64 {
    error::raise(ErrorKind::ValueError, "bad")
}

fn branch5(n: &i64) -> Vec<i64> {
    match n {
        1..5 => vec![n - 1],
        6..10 => vec![n + 1],
        5 => vec![n + 1, n - 1],
        _ => vec![*n],
    }
}

fn if_even(n: &i64) -> Vec<i64> {
    if even(n) { vec![*n] } else { vec![] }
}

fn leaf(r: Rule<i64>) -> Tree<Rule<i64>> {
    Tree::Leaf(r)
}

/// `[inc, dec, [inc, dec, [(inc, inc), (dec, dec)]]]`.
fn choices() -> Tree<Rule<i64>> {
    let twice = |r: fn() -> Rule<i64>| Tree::Tuple(vec![leaf(r()), leaf(r())]);
    Tree::List(vec![
        leaf(inc()),
        leaf(dec()),
        Tree::List(vec![
            leaf(inc()),
            leaf(dec()),
            Tree::List(vec![twice(inc), twice(dec)]),
        ]),
    ])
}

/// `([inc, dec], square)`.
fn inc_dec_square() -> Tree<Rule<i64>> {
    Tree::Tuple(vec![
        Tree::List(vec![leaf(inc()), leaf(dec())]),
        leaf(square()),
    ])
}

fn tuple<F>(v: Vec<Tree<F>>) -> Tree<F> {
    Tree::Tuple(v)
}

/// `[(0, 2), (1, 2, 2)]`, with 0 for inc, 1 for dec and 2 for double.
fn numbered() -> Tree<Rule<i64>> {
    Tree::List(vec![
        tuple(vec![leaf(inc()), leaf(double())]),
        tuple(vec![leaf(dec()), leaf(double()), leaf(double())]),
    ])
}

fn int_rule(op: &str) -> Option<Rule<i64>> {
    let pos = || rule(posdec);
    let id = |n: &i64| *n;
    let neg = |n: &i64| -n;
    Some(match op {
        "null_safe" => core::null_safe(rule(|n| (*n == 1).then_some(2))),
        "exhaust" => core::exhaust(pos()),
        "memoize" => core::memoize(pos()),
        "condition" => core::condition(even, pos()),
        "chain" => core::chain(vec![pos(), double(), pos()]),
        "chain_empty" => core::chain(vec![]),
        "tryit" => core::tryit(rule(bad), &[ErrorKind::ValueError]),
        "tryit_subclass" => core::tryit(
            rule(|_| error::raise(ErrorKind::SympifyError, "bad")),
            &[ErrorKind::TypeError, ErrorKind::ValueError],
        ),
        "tryit_other" => core::tryit(rule(bad), &[ErrorKind::TypeError]),
        "do_one" => core::do_one(vec![pos(), dec(), double()]),
        "switch" => core::switch(
            |n: &i64| n.rem_euclid(3),
            [(0, inc()), (1, dec())].into_iter().collect(),
        ),
        "minimize" => core::minimize(vec![inc(), dec()], Rc::new(id)),
        "minimize_neg" => core::minimize(vec![inc(), dec()], Rc::new(neg)),
        "greedy" => tree::greedy(&choices(), id),
        "greedy_neg" => tree::greedy(&choices(), neg),
        "greedy_chain" => {
            let both = Tree::Tuple(vec![leaf(dec()), leaf(double())]);
            tree::greedy(&Tree::List(vec![leaf(inc()), both]), neg)
        }
        "identity" => rule(core::identity),
        "greedy_leaf" => tree::greedy(&numbered(), neg),
        "brute_leaf" => tree::brute(&numbered(), neg),
        "treeapply_rules" => tree::treeapply(
            &Tree::List(vec![tuple(vec![leaf(inc()), leaf(double())]), leaf(dec())]),
            &|rules: Vec<Rule<i64>>| {
                rule(move |n| rules.iter().map(|r| r(n)).max().expect("some rules"))
            },
            &core::chain,
            &Rc::clone,
        ),
        "brute" => tree::brute(&inc_dec_square(), id),
        "brute_neg" => tree::brute(&inc_dec_square(), neg),
        _ => return None,
    })
}

fn int_brule(op: &str) -> Option<BRule<i64>> {
    let b5 = || brule(branch5);
    let bbad = || brule(|n| vec![bad(n)]);
    Some(match op {
        "b_identity" => branch::identity(),
        "b_exhaust" => branch::exhaust(b5()),
        "b_multiplex" => branch::multiplex(vec![brule(|n| vec![posdec(n)]), b5()]),
        "b_condition" => branch::condition(even, b5()),
        "b_sfilter" => branch::sfilter(even, brule(|n| (0..*n).collect())),
        "b_notempty" => branch::notempty(brule(if_even)),
        "b_do_one" => branch::do_one(vec![brule(if_even), b5(), bbad()]),
        "b_do_one_bad" => branch::do_one(vec![brule(if_even), bbad()]),
        "b_chain" => branch::chain(vec![b5(), brule(|n| vec![n + 1]), b5()]),
        "b_chain_empty" => branch::chain(vec![]),
        "b_yieldify" => branch::yieldify(inc()),
        "allresults" => tree::allresults(&choices()),
        "allresults_leaf" => {
            let b = |i: &usize| match i {
                0 => b5(),
                1 => brule(|n| vec![posdec(n)]),
                _ => brule(|n| (0..*n).collect()),
            };
            tree::treeapply(
                &Tree::List(vec![
                    tuple(vec![Tree::Leaf(0), Tree::Leaf(1)]),
                    Tree::Leaf(1),
                    tuple(vec![Tree::Leaf(2)]),
                ]),
                &branch::multiplex,
                &branch::chain,
                &b,
            )
        }
        "allresults_chain" => {
            let below = Tree::List(vec![leaf(double()), leaf(square())]);
            let both = Tree::Tuple(vec![leaf(dec()), below]);
            tree::allresults(&Tree::List(vec![leaf(inc()), both]))
        }
        _ => return None,
    })
}

/// `debug(posdec, file)`: the result and what was written.
fn debug(n: i64) -> Value {
    let log = Rc::new(RefCell::new(String::new()));
    let to = log.clone();
    let out = core::debug(rule(posdec), "posdec", move |s| to.borrow_mut().push_str(s))(&n);
    let written = log.borrow().clone();
    Value::List(vec![int(out), Value::Str(written)])
}

fn ints(v: impl IntoIterator<Item = i64>) -> Value {
    Value::List(v.into_iter().map(int).collect())
}

/// `branch.debug(branch5, file)`: the results and what was written.
fn branch_debug(n: i64) -> Value {
    let log = Rc::new(RefCell::new(String::new()));
    let to = log.clone();
    let rl = branch::debug(brule(branch5), "branch5", move |s| {
        to.borrow_mut().push_str(s)
    });
    let out = ints(rl(&n));
    let written = log.borrow().clone();
    Value::List(vec![out, Value::Str(written)])
}

/// `branch.onaction(branch5, log)`: the results and what `log` was told.
fn onaction(n: i64) -> Value {
    let log = Rc::new(RefCell::new(Vec::new()));
    let to = log.clone();
    let rl = branch::onaction(brule(branch5), move |a, b| {
        to.borrow_mut().push(Value::Tuple(vec![int(*a), int(*b)]));
    });
    let out = ints(rl(&n));
    let told = log.borrow().clone();
    Value::List(vec![out, Value::List(told)])
}

/// `counted(memoize)`: the results for n, n, n + 1 and n, and the calls.
fn memoize_calls(n: i64) -> Value {
    let calls = Rc::new(RefCell::new(Vec::new()));
    let to = calls.clone();
    let rl = core::memoize(rule(move |n| {
        to.borrow_mut().push(*n);
        posdec(n)
    }));
    let out = ints([n, n, n + 1, n].map(|n| rl(&n)));
    let calls = calls.borrow().clone();
    Value::List(vec![out, ints(calls)])
}

/// A nested list and tuple of ints.
fn int_tree(v: &Value) -> Tree<i64> {
    match v {
        Value::Int(i) => Tree::Leaf(i.as_i64().expect("small")),
        Value::List(l) => Tree::List(l.iter().map(int_tree).collect()),
        Value::Tuple(l) => Tree::Tuple(l.iter().map(int_tree).collect()),
        v => panic!("not a tree: {v:?}"),
    }
}

fn treeapply(op: &str, v: &Value) -> Value {
    let max = |v: Vec<i64>| v.into_iter().max().expect("some items");
    let min = |v: Vec<i64>| v.into_iter().min().expect("some items");
    let sum = |v: Vec<i64>| v.into_iter().sum::<i64>();
    let product = |v: Vec<i64>| v.into_iter().product::<i64>();
    let t = int_tree(v);
    int(match op {
        "treeapply_max_min" => tree::treeapply(&t, &max, &min, &|n| *n),
        "treeapply_mul_add" => tree::treeapply(&t, &product, &sum, &|n| *n),
        _ => tree::treeapply(&t, &product, &sum, &|n| -n),
    })
}

// Rules on SymPy objects.

fn is_zero(e: &Expr) -> bool {
    *e == Expr::integer(0)
}

fn symbol(name: &str) -> Expr {
    rsympy_core::symbol::symbol(name)
}

fn positive_int(e: &Expr) -> Option<i64> {
    e.as_int().and_then(Int::as_i64)
}

fn zero_symbols(e: &Expr) -> Expr {
    if e.is_Symbol() {
        Expr::integer(0)
    } else {
        e.clone()
    }
}

fn ints_down(e: &Expr) -> Expr {
    match positive_int(e) {
        Some(n) if n > 0 => Expr::integer(n - 1),
        _ => e.clone(),
    }
}

fn expr_branch5(e: &Expr) -> Vec<Expr> {
    let n = positive_int(e);
    n.map_or_else(Vec::new, |n| {
        branch5(&n).into_iter().map(Expr::integer).collect()
    })
}

fn expr_branch5_id(e: &Expr) -> Vec<Expr> {
    match positive_int(e) {
        Some(_) => expr_branch5(e),
        None => vec![e.clone()],
    }
}

/// `new=lambda cls, *args: cls(*args)`.
fn call_class() -> New<Expr> {
    Rc::new(|e: &Expr, args| match e.cls() {
        // (`func` gives an atom back; the classes need a name or value)
        ClassId::Symbol | ClassId::Integer if args.is_empty() => {
            error::raise(ErrorKind::TypeError, "missing 1 required argument")
        }
        _ => e.func(args),
    })
}

fn expr_rule(op: &str) -> Option<Rule<Expr>> {
    let (x, y, z) = (symbol("x"), symbol("y"), symbol("z"));
    let rm_zeros = || rl::rm_id(is_zero, rl::basic_new());
    Some(match op {
        "rm_id" => rm_zeros(),
        "glom" => rl::glom(
            |e| e.as_coeff_Mul(false).1,
            |e| e.as_coeff_Mul(false).0,
            ops::mul,
        ),
        "sort_str" => rl::sort(|e| e.to_string(), rl::basic_new()),
        "distribute" => rl::distribute(rsympy_core::mul::mul, Expr::is_Add, rsympy_core::add::add),
        "rl_subs" => rl::subs(x, y),
        "unpack" => rule(rl::unpack),
        "flatten" => rule(rl::flatten),
        "rebuild" => rule(rl::rebuild),
        "tools_subs" => {
            let x1 = ops::add(&x, &Expr::integer(1));
            tools::subs(
                &[(x.clone(), y.clone()), (y, x), (x1, z)]
                    .into_iter()
                    .collect(),
            )
        }
        "tools_subs_fns" => {
            let x1 = ops::add(&x, &Expr::integer(1));
            let d = [(x.clone(), y.clone()), (y, x), (x1, z)];
            tools::subs_with(&d.into_iter().collect(), expr_fns())
        }
        "rm_id_new" => rl::rm_id(is_zero, call_class()),
        "sort_new" => rl::sort(|e| e.to_string(), call_class()),
        "flatten_new" => rule(|e| rl::flatten_with(e, &call_class())),
        "canon_fns" => tools::canon(vec![rm_zeros(), rule(ints_down)], expr_fns()),
        "sall_fns" => traverse::sall(rule(zero_symbols), expr_fns()),
        "top_down_fns" => traverse::top_down(rule(zero_symbols), expr_fns()),
        "top_down_once_fns" => traverse::top_down_once(rl::subs(x, y), expr_fns()),
        "bottom_up_once_fns" => traverse::bottom_up_once(rule(zero_symbols), expr_fns()),
        "tools_subs_empty" => tools::subs(&PyDict::new()),
        "canon" => tools::canon(
            vec![rm_zeros(), rule(rl::flatten), rule(rl::unpack)],
            basic_fns(),
        ),
        "typed" => {
            let one = Expr::integer(1);
            tools::typed_classes(vec![
                (ClassId::Add, rm_zeros()),
                (ClassId::Mul, rl::rm_id(move |e| *e == one, rl::basic_new())),
            ])
        }
        "sall" => traverse::sall(rule(zero_symbols), basic_fns()),
        "top_down" => traverse::top_down(rule(zero_symbols), basic_fns()),
        "bottom_up" => traverse::bottom_up(rule(zero_symbols), basic_fns()),
        "top_down_once" => traverse::top_down_once(rl::subs(x, y), basic_fns()),
        "bottom_up_once" => traverse::bottom_up_once(rule(rl::flatten), basic_fns()),
        "bottom_up_expr" => {
            traverse::bottom_up(rule(|e| ops::add(e, &Expr::integer(1))), expr_fns())
        }
        "top_down_ints" => traverse::top_down(rule(ints_down), basic_fns()),
        _ => return None,
    })
}

/// `Q.integer(x)`.
fn integer(x: &Expr) -> Expr {
    assumptions::q(ClassId::IntegerPredicate, x)
}

fn expr_brule(op: &str) -> Option<BRule<Expr>> {
    use branch::traverse::{sall, top_down};
    let (p, q) = (symbol("p"), symbol("q"));
    let two = Expr::integer(2);
    let sum = |a: &Expr, b: &Expr| ops::add(a, b);
    let rewrite =
        |a: &Expr, b: &Expr, vars: &[Expr], cond| rewrite::rewriterule(a, b, vars, cond, None);
    Some(match op {
        "b_top_down" => top_down(brule(expr_branch5), basic_fns()),
        "b_top_down_id" => top_down(brule(expr_branch5_id), basic_fns()),
        "b_sall" => sall(brule(expr_branch5), basic_fns()),
        "b_sall_id" => sall(brule(expr_branch5_id), basic_fns()),
        "b_top_down_fns" => top_down(brule(expr_branch5_id), expr_fns()),
        "b_sall_fns" => sall(brule(expr_branch5_id), expr_fns()),
        "b_canon_down" => branch::canon(vec![brule(|e| vec![ints_down(e)])], &basic_fns()),
        "b_canon" => branch::canon(vec![brule(expr_branch5_id)], &basic_fns()),
        "rewrite" => rewrite(
            &sum(&p, &q),
            &ops::pow(&p, &q),
            &[p.clone(), q.clone()],
            None,
        ),
        "rewrite_int" => rewrite(
            &sum(&p, &q),
            &ops::pow(&p, &q),
            &[p.clone(), q.clone()],
            Some(Rc::new(|v: &[Expr]| v[0].is_integer() == Some(true))),
        ),
        "rewrite_assume" | "rewrite_assume_given" => {
            let given = match op {
                "rewrite_assume" => numbers::s::true_(),
                _ => integer(&symbol("z")),
            };
            rewrite::rewriterule(
                &sum(&p, &q),
                &ops::pow(&p, &q),
                &[p.clone(), q.clone()],
                None,
                Some((integer(&p), given)),
            )
        }
        "rewrite_square" => rewrite(
            &ops::pow(&p, &two),
            &ops::pow(&p, &Expr::integer(3)),
            std::slice::from_ref(&p),
            None,
        ),
        "rewrite_free" => {
            let square = |c| ops::pow(&functions::call(c, vec![p.clone()]), &two);
            let sum = sum(&square(ClassId::Sin), &square(ClassId::Cos));
            rewrite(&sum, &Expr::integer(1), std::slice::from_ref(&p), None)
        }
        _ => return None,
    })
}

// `sympy.unify.core` on strings and ints.

#[derive(Clone, Debug, PartialEq)]
enum L {
    Int(Int),
    Str(String),
}

impl std::fmt::Display for L {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            L::Int(i) => write!(f, "{i}"),
            L::Str(s) => f.write_str(s),
        }
    }
}

type T = Term<L>;

fn str_of(v: &Value) -> String {
    match v {
        Value::Str(s) => s.clone(),
        v => panic!("not a str: {v:?}"),
    }
}

/// `dec_term`.
fn term(v: &Value) -> T {
    let list = match v {
        Value::Int(i) => return Term::Leaf(L::Int(i.clone())),
        Value::Str(s) => return Term::Leaf(L::Str(s.clone())),
        Value::List(l) => l,
        v => panic!("not a term: {v:?}"),
    };
    let terms = |v: &Value| match v {
        Value::List(l) => l.iter().map(term).collect::<Vec<T>>(),
        v => panic!("not a list: {v:?}"),
    };
    match str_of(&list[0]).as_str() {
        "v" => match term(&list[1]) {
            Term::Leaf(a) => Term::Variable(a),
            a => panic!("not a name: {a:?}"),
        },
        "cv" => {
            let name = str_of(&list[1]);
            let even = name == "even";
            let valid = Valid::new(move |a: &T| match a {
                Term::Leaf(L::Int(i)) if even => i.is_even(),
                Term::Leaf(L::Int(i)) => *i > Int::from(3),
                _ => false,
            });
            // (one function object for each name)
            thread_local! {
                static MADE: RefCell<Vec<(String, Valid<L>)>> = const { RefCell::new(vec![]) };
            }
            let valid = MADE.with_borrow_mut(|made| {
                if let Some((_, v)) = made.iter().find(|(n, _)| *n == name) {
                    return v.clone();
                }
                made.push((name.clone(), valid.clone()));
                valid
            });
            Term::CondVariable(L::Str(name), valid)
        }
        "c" => {
            let seq = match list[3] {
                Value::Bool(true) => Seq::Tuple,
                _ => Seq::List,
            };
            Term::new_compound(term(&list[1]), seq, terms(&list[2]).into())
        }
        _ => Term::Args(Seq::Tuple, terms(&list[1]).into()),
    }
}

/// `enc_term`.
fn untern(t: &T) -> Value {
    let leaf = |a: &L| match a {
        L::Int(i) => Value::Int(i.clone()),
        L::Str(s) => text(s),
    };
    let list = |a: &[T]| Value::List(a.iter().map(untern).collect());
    match t {
        Term::Leaf(a) => leaf(a),
        Term::Variable(a) => Value::List(vec![text("v"), leaf(a)]),
        Term::CondVariable(a, _) => Value::List(vec![text("cv"), leaf(a)]),
        Term::Compound(c) => Value::List(vec![
            text("c"),
            untern(&c.op),
            list(&c.args),
            Value::Bool(c.seq == Seq::Tuple),
        ]),
        Term::Args(_, a) => Value::List(vec![text("t"), list(a)]),
    }
}

struct Named;

fn op_in(t: &T, names: &[&str]) -> bool {
    matches!(t, Term::Compound(c)
        if matches!(&c.op, Term::Leaf(L::Str(s)) if names.contains(&s.as_str())))
}

impl ucore::Rules<L> for Named {
    fn is_associative(&self, t: &T) -> bool {
        op_in(t, &["Add", "CAdd"])
    }
    fn is_commutative(&self, t: &T) -> bool {
        op_in(t, &["CAdd", "Comm"])
    }
}

fn unify_with(v: &Vector, fns: Rc<dyn ucore::Rules<L>>) -> Value {
    let mut start = Subst::new();
    for pair in &v.args[2..] {
        let Value::List(p) = pair else {
            panic!("not a pair: {pair:?}")
        };
        start.insert(term(&p[0]), term(&p[1]));
    }
    let found = ucore::unify(term(&v.args[0]), term(&v.args[1]), start, fns);
    let dict = |s: Subst<L>| {
        let pairs = s
            .iter()
            .map(|(k, v)| Value::List(vec![untern(k), untern(v)]));
        Value::List(pairs.collect())
    };
    Value::List(found.map(dict).collect())
}

fn items(v: &Value) -> &[Value] {
    match v {
        Value::Tuple(l) | Value::List(l) => l,
        v => panic!("not a sequence: {v:?}"),
    }
}

fn partition(v: &Vector) -> Value {
    let index = |i: &Value| match i {
        Value::Int(i) => i.as_i64().expect("small") as usize,
        v => panic!("not an int: {v:?}"),
    };
    let part: Vec<Vec<usize>> = items(&v.args[1])
        .iter()
        .map(|p| items(p).iter().map(index).collect())
        .collect();
    let parts = ucore::partition(items(&v.args[0]), &part);
    Value::Tuple(parts.into_iter().map(Value::Tuple).collect())
}

// `sympy.unify.usympy`.

/// `tree_of`: a deconstructed object.
fn tree_of(t: &usympy::Term) -> Value {
    match t {
        Term::Leaf(Leaf::Expr(e)) => Value::Expr(e.clone()),
        Term::Variable(Leaf::Expr(e)) => Value::List(vec![text("v"), Value::Expr(e.clone())]),
        Term::Compound(c) => {
            let Term::Leaf(Leaf::Type(op)) = &c.op else {
                panic!("not a class: {:?}", c.op)
            };
            let args = c.args.iter().map(tree_of).collect();
            Value::List(vec![text("c"), text(&op.class_name()), Value::List(args)])
        }
        t => panic!("not from an object: {t:?}"),
    }
}

/// `about`: what the module says of the class of an object.
fn about(e: &Expr) -> Value {
    let t = usympy::deconstruct(e, &[]);
    let all = [
        usympy::is_associative(&t),
        usympy::is_commutative(&t),
        usympy::sympy_associative(e),
        usympy::sympy_commutative(e),
    ];
    Value::List(all.map(Value::Bool).to_vec())
}

fn matchtype(e: &Expr, name: &str) -> Value {
    let is = usympy::mk_matchtype(match name {
        "Add" => "sympy.core.add.Add",
        "Mul" => "sympy.core.mul.Mul",
        "Basic" => "sympy.core.basic.Basic",
        "Expr" => "sympy.core.expr.Expr",
        "Set" => "sympy.sets.sets.Set",
        "MatrixExpr" => "sympy.matrices.expressions.matexpr.MatrixExpr",
        "Symbol" => "sympy.core.symbol.Symbol",
        "AssocOp" => "sympy.core.operations.AssocOp",
        name => panic!("no class {name}"),
    });
    let leaf = || Leaf::Expr(e.clone());
    let terms = [
        Term::Leaf(leaf()),
        usympy::deconstruct(e, &[]),
        Term::Variable(leaf()),
    ];
    Value::List(terms.iter().map(|t| Value::Bool(is(t))).collect())
}

fn unify_objects(v: &Vector, start: &PyDict<Expr, Expr>, variables: &[Expr]) -> Value {
    let found = usympy::unify(&v.expr(0), &v.expr(1), start, variables);
    let dict = |s: PyDict<Expr, Expr>| {
        let pairs = s.iter();
        Value::Dict(
            pairs
                .map(|(k, v)| (Value::Expr(k.clone()), Value::Expr(v.clone())))
                .collect(),
        )
    };
    Value::List(found.map(dict).collect())
}

fn allcombinations(v: &Vector) -> Value {
    let Value::Tuple(a) = &v.args[0] else {
        panic!("not a tuple")
    };
    let Value::Tuple(b) = &v.args[1] else {
        panic!("not a tuple")
    };
    let commutative = v.args[2] == text("commutative");
    let parts = |p: Vec<Vec<Value>>| Value::Tuple(p.into_iter().map(Value::Tuple).collect());
    let all = ucore::allcombinations(a, b, true, commutative);
    Value::List(
        all.map(|(a, b)| Value::Tuple(vec![parts(a), parts(b)]))
            .collect(),
    )
}

fn answer(v: &Vector) -> Value {
    let op = v.op.as_str();
    match op {
        "debug" => return debug(v.int(0).as_i64().expect("small")),
        "unify" => return unify_with(v, Rc::new(Named)),
        "allcombinations" => return allcombinations(v),
        "usympy" => {
            let variables: Vec<Expr> = (2..v.args.len()).map(|i| v.expr(i)).collect();
            return unify_objects(v, &PyDict::new(), &variables);
        }
        "usympy_from" => {
            let Value::Dict(pairs) = &v.args[2] else {
                panic!("not a dict")
            };
            let expr = |v: &Value| match v {
                Value::Expr(e) => e.clone(),
                v => panic!("not an object: {v:?}"),
            };
            let start = pairs.iter().map(|(k, v)| (expr(k), expr(v))).collect();
            return unify_objects(v, &start, &[symbol("a"), symbol("b")]);
        }
        "unify_plain" => return unify_with(v, Rc::new(ucore::NoRules)),
        "partition" => return partition(v),
        "term_str" => return Value::Str(term(&v.args[0]).to_string()),
        "term_unpack" => return untern(&ucore::unpack(term(&v.args[0]))),
        "term_eq" => {
            let same = term(&v.args[0]) == term(&v.args[1]);
            return Value::List(vec![Value::Bool(same), Value::Bool(!same)]);
        }
        "occur_check" => {
            return Value::Bool(ucore::occur_check(&term(&v.args[0]), &term(&v.args[1])));
        }
        // a dict of ints; `assoc(d, k, v)` is a copy with `d[k] = v`
        "util_assoc" => {
            let Value::Dict(d) = &v.args[0] else {
                panic!("not a dict")
            };
            let pair = |(k, v): &(Value, Value)| match (k, v) {
                (Value::Int(k), Value::Int(v)) => (k.clone(), v.clone()),
                p => panic!("not ints: {p:?}"),
            };
            let d: PyDict<Int, Int> = d.iter().map(pair).collect();
            let new = util::assoc(&d, v.int(1).clone(), v.int(2).clone());
            let pairs = new.iter();
            return Value::Dict(
                pairs
                    .map(|(k, v)| (Value::Int(k.clone()), Value::Int(v.clone())))
                    .collect(),
            );
        }
        "deconstruct" => return tree_of(&usympy::deconstruct(&v.expr(0), &[v.expr(1)])),
        "construct" => return Value::Expr(usympy::rebuild(&v.expr(0))),
        "about" => return about(&v.expr(0)),
        "matchtype" => return matchtype(&v.expr(0), &str_of(&v.args[1])),
        "memoize_calls" => return memoize_calls(v.int(0).as_i64().expect("small")),
        "b_debug" => return branch_debug(v.int(0).as_i64().expect("small")),
        "b_onaction" => return onaction(v.int(0).as_i64().expect("small")),
        _ if op.starts_with("treeapply_") && op != "treeapply_rules" => {
            return treeapply(op, &v.args[0]);
        }
        _ => {}
    }
    if let Value::Int(n) = &v.args[0] {
        let n = n.as_i64().expect("small");
        if let Some(r) = int_rule(op) {
            return int(r(&n));
        }
        if let Some(r) = int_brule(op) {
            return Value::List(r(&n).map(int).collect());
        }
    } else {
        if let Some(r) = expr_rule(op) {
            return Value::Expr(r(&v.expr(0)));
        }
        if let Some(r) = expr_brule(op) {
            return Value::List(r(&v.expr(0)).map(Value::Expr).collect());
        }
    }
    v.unknown_op()
}

#[test]
fn strategies_match_sympy() {
    common::run("strategies", answer);
}
