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
use rsympy_core::strategies::util::{basic_fns, expr_fns};
use rsympy_core::strategies::{Rule, core, rl, rule, tools, traverse};
use rsympy_core::unify::core::{self as ucore, Seq, Subst, Term, Valid};
use rsympy_core::unify::{rewrite, usympy};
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
        "v" => Term::Variable(L::Str(str_of(&list[1]))),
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

fn unify(v: &Vector) -> Value {
    let mut start = Subst::new();
    for pair in &v.args[2..] {
        let Value::List(p) = pair else {
            panic!("not a pair: {pair:?}")
        };
        start.insert(term(&p[0]), term(&p[1]));
    }
    let found = ucore::unify(term(&v.args[0]), term(&v.args[1]), start, Rc::new(Named));
    let dict = |s: Subst<L>| {
        let pairs = s
            .iter()
            .map(|(k, v)| Value::List(vec![untern(k), untern(v)]));
        Value::List(pairs.collect())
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
        "unify" => return unify(v),
        "allcombinations" => return allcombinations(v),
        "usympy" => {
            let variables: Vec<Expr> = (2..v.args.len()).map(|i| v.expr(i)).collect();
            let found = usympy::unify(&v.expr(0), &v.expr(1), &PyDict::new(), &variables);
            let dict = |s: PyDict<Expr, Expr>| {
                let pairs = s.iter();
                Value::Dict(
                    pairs
                        .map(|(k, v)| (Value::Expr(k.clone()), Value::Expr(v.clone())))
                        .collect(),
                )
            };
            return Value::List(found.map(dict).collect());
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

#[test]
fn branch_debug_and_onaction_see_each_change() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let to = log.clone();
    let rl = branch::onaction(brule(branch5), move |a, b| to.borrow_mut().push((*a, *b)));
    assert_eq!(rl(&5).collect::<Vec<_>>(), [6, 4]);
    assert_eq!(rl(&0).collect::<Vec<_>>(), [0]);
    assert_eq!(*log.borrow(), [(5, 6), (5, 4)]);
}
