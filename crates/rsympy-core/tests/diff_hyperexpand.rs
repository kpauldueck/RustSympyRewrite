//! `sympy.simplify.hyperexpand` against SymPy (oracle/gen_diff_hyperexpand.py).

use crate::common::{Value, Vector};
use rsympy_core::py::PyDict;
use rsympy_core::simplify::hyperexpand::formula::{
    Formula, FormulaCollection, Match, MeijerFormulaCollection, detect_3113, detect_uppergamma,
    find_instantiations,
};
use rsympy_core::simplify::hyperexpand::functions::{
    Buckets, Counts, GFunction, HyperFunction, mod1,
};
use rsympy_core::simplify::hyperexpand::matrix::Mat;
use rsympy_core::simplify::hyperexpand::operators::{
    HyperParams, Kind, MeijerParams, Operator, reduce_order, reduce_order_meijer,
};
use rsympy_core::simplify::hyperexpand::{hyperexpand, plan, recognize, simplify};
use rsympy_core::{Expr, symbol};

fn items(v: &Value) -> &[Value] {
    match v {
        Value::List(l) | Value::Tuple(l) => l,
        o => panic!("no list: {o:?}"),
    }
}

fn exprs(v: &Value) -> Vec<Expr> {
    items(v)
        .iter()
        .map(|e| match e {
            Value::Expr(e) => e.clone(),
            o => panic!("no expression: {o:?}"),
        })
        .collect()
}

fn hyper(v: &Value) -> HyperFunction {
    let [ap, bq] = items(v) else {
        panic!("(ap, bq)")
    };
    HyperFunction::new(&exprs(ap), &exprs(bq))
}

fn g(v: &Value) -> GFunction {
    let [an, ap, bm, bq] = items(v) else {
        panic!("(an, ap, bm, bq)")
    };
    GFunction::new(&exprs(an), &exprs(ap), &exprs(bm), &exprs(bq))
}

fn list(l: &[Expr]) -> Value {
    Value::List(l.iter().cloned().map(Value::Expr).collect())
}

fn pair(a: Value, b: Value) -> Value {
    Value::Tuple(vec![a, b])
}

fn hyper_value(f: &HyperFunction) -> Value {
    pair(list(&f.ap), list(&f.bq))
}

fn g_value(f: &GFunction) -> Value {
    Value::Tuple([&f.an, &f.ap, &f.bm, &f.bq].map(|l| list(l)).to_vec())
}

fn int(n: usize) -> Value {
    Value::Int((n as i64).into())
}

fn counts(c: Counts) -> Value {
    Value::Tuple(
        c.into_iter()
            .map(|(k, n)| pair(Value::Expr(k), int(n)))
            .collect(),
    )
}

fn buckets(b: Buckets) -> Value {
    Value::List(
        b.into_iter()
            .map(|(k, v)| pair(Value::Expr(k), list(&v)))
            .collect(),
    )
}

/// `e` with a number in the place of its Dummies (the module's `_x`).
fn at_number(e: &Expr) -> Expr {
    replace_dummies(e, |_| Expr::rational(7, 3))
}

/// `e` with Symbols in the place of its Dummies.
fn named(e: &Expr) -> Expr {
    replace_dummies(e, |d| symbol::symbol(d.name().expect("a name")))
}

fn dummies(e: &Expr, out: &mut Vec<Expr>) {
    if e.is_Symbol() && e.class_name() == "Dummy" && !out.contains(e) {
        out.push(e.clone());
    }
    e.args().iter().for_each(|a| dummies(a, out));
}

fn replace_dummies(e: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    let mut found = Vec::new();
    dummies(e, &mut found);
    let repl: PyDict<Expr, Expr> = found.into_iter().map(|d| (d.clone(), f(&d))).collect();
    e.xreplace(&repl)
}

fn named_list(l: &[Expr]) -> Value {
    list(&l.iter().map(named).collect::<Vec<_>>())
}

fn op(o: &Operator) -> Value {
    let one = |e: &Expr| vec![Value::Expr(e.clone())];
    let hyper =
        |p: &HyperParams| vec![list(&p.ap), list(&p.bq), int(p.i), Value::Expr(p.z.clone())];
    let meijer = |p: &MeijerParams| {
        let mut v = [&p.an, &p.ap, &p.bm, &p.bq].map(|l| list(l)).to_vec();
        v.extend([int(p.i), Value::Expr(p.z.clone())]);
        v
    };
    let (name, args) = match &o.kind {
        Kind::Mult(p) => ("MultOperator", one(p)),
        Kind::ShiftA(e) => ("ShiftA", one(e)),
        Kind::ShiftB(e) => ("ShiftB", one(e)),
        Kind::UnShiftA(p) => ("UnShiftA", hyper(p)),
        Kind::UnShiftB(p) => ("UnShiftB", hyper(p)),
        Kind::MeijerShiftA(e) => ("MeijerShiftA", one(e)),
        Kind::MeijerShiftB(e) => ("MeijerShiftB", one(e)),
        Kind::MeijerShiftC(e) => ("MeijerShiftC", one(e)),
        Kind::MeijerShiftD(e) => ("MeijerShiftD", one(e)),
        Kind::MeijerUnShiftA(p) => ("MeijerUnShiftA", meijer(p)),
        Kind::MeijerUnShiftB(p) => ("MeijerUnShiftB", meijer(p)),
        Kind::MeijerUnShiftC(p) => ("MeijerUnShiftC", meijer(p)),
        Kind::MeijerUnShiftD(p) => ("MeijerUnShiftD", meijer(p)),
        Kind::ReduceOrder { a, b, p, .. } => {
            let v = [a.clone(), b.clone(), at_number(p)];
            ("ReduceOrder", v.map(Value::Expr).to_vec())
        }
        Kind::Inverted(_) => panic!("no operator of these functions"),
    };
    pair(Value::Str(name.to_string()), Value::List(args))
}

fn ops(l: &[Operator]) -> Value {
    Value::List(l.iter().map(op).collect())
}

fn or_none<T>(o: Option<T>, f: impl FnOnce(T) -> Value) -> Value {
    o.map_or(Value::None, f)
}

fn formula(f: &Formula) -> Value {
    Value::Tuple(vec![
        Value::List(vec![named_list(&f.func.ap), named_list(&f.func.bq)]),
        named_list(&f.symbols),
        named_list(&f.b.entries),
        named_list(&f.c.entries),
        named_list(&f.m.entries),
    ])
}

fn found(m: Option<Match>) -> Value {
    or_none(m, |(subs, f)| {
        let subs = subs
            .into_iter()
            .map(|(k, v)| pair(Value::Expr(symbol::symbol(k)), Value::Expr(v)))
            .collect();
        pair(Value::List(subs), g_value(&f))
    })
}

fn matrix(v: &Value) -> Mat {
    let rows: Vec<Vec<Expr>> = items(v).iter().map(exprs).collect();
    Mat::new(rows.len(), rows[0].len(), rows.concat())
}

fn meijer_params(v: &Vector) -> MeijerParams {
    MeijerParams {
        an: exprs(&v.args[1]),
        ap: exprs(&v.args[2]),
        bm: exprs(&v.args[3]),
        bq: exprs(&v.args[4]),
        i: index(v, 5),
        z: v.expr(6),
    }
}

fn index(v: &Vector, i: usize) -> usize {
    v.int(i).as_i64().expect("an index") as usize
}

/// The entry of the collection whose function is `key` with names in the
/// place of the Dummies.
fn entry_index(c: &FormulaCollection, key: &HyperFunction) -> usize {
    let same = |f: &HyperFunction| {
        let l = |l: &[Expr]| l.iter().map(named).collect::<Vec<_>>();
        l(&f.ap) == key.ap && l(&f.bq) == key.bq
    };
    let found: Vec<usize> = (0..c.formulae.len())
        .filter(|&i| same(&c.formulae[i].func))
        .collect();
    let [i] = found[..] else {
        panic!("{} formulae for {key:?}", found.len())
    };
    i
}

#[test]
fn vectors() {
    // these need simplify or residue
    crate::common::run_partial("hyperexpand", 0, |v| {
        let a = |i: usize| &v.args[i];
        match v.op.as_str() {
            "mod1" => Value::Expr(mod1(&v.expr(0))),
            "new" => hyper_value(&hyper(a(0))),
            "invariants" => {
                let (gamma, x, y) = hyper(a(0)).build_invariants();
                Value::Tuple(vec![int(gamma), counts(x), counts(y)])
            }
            "suitable" => Value::Bool(hyper(a(0)).is_suitable_origin()),
            "difficulty" => Value::Expr(
                hyper(a(0))
                    .difficulty(&hyper(a(1)))
                    .unwrap_or_else(|| Expr::integer(-1)),
            ),
            "buckets" => Value::Tuple(g(a(0)).compute_buckets().map(buckets).to_vec()),
            "reduce_order" => {
                let (f, l) = reduce_order(&hyper(a(0)));
                pair(hyper_value(&f), ops(&l))
            }
            "reduce_order_meijer" => {
                let (f, l) = reduce_order_meijer(&g(a(0)));
                pair(g_value(&f), ops(&l))
            }
            "plan" => ops(&plan::devise_plan(&hyper(a(0)), &hyper(a(1)), &v.expr(2))),
            "plan_meijer" => ops(&plan::devise_plan_meijer(&g(a(0)), &g(a(1)), &v.expr(2))),
            "ReduceOrder" => or_none(Operator::reduce_order(&v.expr(0), &v.expr(1)), |o| op(&o)),
            "meijer_minus" => or_none(Operator::meijer_minus(&v.expr(0), &v.expr(1)), |o| op(&o)),
            "meijer_plus" => or_none(Operator::meijer_plus(&v.expr(0), &v.expr(1)), |o| op(&o)),
            "shift" => op(&match v.str(0) {
                "ShiftA" => Operator::shift_a(&v.expr(1)),
                _ => Operator::shift_b(&v.expr(1)),
            }),
            "unshift" => {
                let (ap, bq, i, z) = (exprs(a(1)), exprs(a(2)), index(v, 3), v.expr(4));
                op(&match v.str(0) {
                    "A" => Operator::unshift_a(&ap, &bq, i, &z),
                    _ => Operator::unshift_b(&ap, &bq, i, &z),
                })
            }
            "unshift_meijer" => {
                let p = meijer_params(v);
                op(&match v.str(0) {
                    "A" => Operator::meijer_unshift_a(p),
                    "B" => Operator::meijer_unshift_b(p),
                    "C" => Operator::meijer_unshift_c(p),
                    _ => Operator::meijer_unshift_d(p),
                })
            }
            "shifted_sum" => or_none(
                recognize::try_shifted_sum(&hyper(a(0)), &v.expr(1)),
                |(f, l, p)| Value::Tuple(vec![hyper_value(&f), ops(&l), Value::Expr(p)]),
            ),
            "polynomial" => or_none(
                recognize::try_polynomial(&hyper(a(0)), &v.expr(1)),
                Value::Expr,
            ),
            "lerchphi" => {
                let t = symbol::dummy(Some("t"), &[]);
                or_none(
                    recognize::lerchphi_coefficient(&hyper(a(0)), &t),
                    |(n, d)| Value::Expr(named(&(n / d))),
                )
            }
            "candidate" => {
                let c = FormulaCollection::new();
                let l = c.candidates(&hyper(a(0)));
                or_none(l.first(), |f| {
                    Value::List(vec![named_list(&f.func.ap), named_list(&f.func.bq)])
                })
            }
            "lookup" => or_none(FormulaCollection::new().lookup_origin(&hyper(a(0))), |f| {
                formula(&f)
            }),
            "instantiations" => {
                let c = FormulaCollection::new();
                let e = &c.formulae[entry_index(&c, &hyper(a(0)))];
                let all = find_instantiations(&e.symbols, &e.func, &hyper(a(1)));
                let one = |r: PyDict<Expr, Expr>| {
                    let item = |(k, v): (Expr, Expr)| pair(Value::Expr(named(&k)), Value::Expr(v));
                    Value::List(r.into_iter().map(item).collect())
                };
                Value::List(all.into_iter().map(one).collect())
            }
            "formula" => {
                let c = FormulaCollection::new();
                formula(&c.formula(&c.formulae[entry_index(&c, &hyper(a(0)))]))
            }
            "meijer_formula" => {
                let f = &MeijerFormulaCollection::new().formulae()[index(v, 0)];
                Value::Tuple(vec![
                    Value::List(
                        [&f.func.an, &f.func.ap, &f.func.bm, &f.func.bq]
                            .map(|l| named_list(l))
                            .to_vec(),
                    ),
                    named_list(&f.symbols),
                    named_list(&f.b.entries),
                    named_list(&f.c.entries),
                    named_list(&f.m.entries),
                ])
            }
            "uppergamma" => found(detect_uppergamma(&g(a(0)))),
            "3113" => found(detect_3113(&g(a(0)))),
            "simplify" => Value::Expr(simplify(&v.expr(0))),
            "build" => formula(&recognize::build_hypergeometric_formula(&hyper(a(0)))),
            "try_lerchphi" => or_none(recognize::try_lerchphi(&hyper(a(0))), |f| formula(&f)),
            "closed_form" => formula(&Formula::from_closed_form(
                hyper(a(0)),
                &v.expr(1),
                &v.expr(2),
                &exprs(a(3)),
            )),
            "hyperexpand" => {
                let rewrite = match a(2) {
                    Value::None => None,
                    _ => Some(v.str(2)),
                };
                let place = match a(3) {
                    Value::None => None,
                    _ => Some(v.expr(3)),
                };
                let allow_hyper = *a(1) == Value::Bool(true);
                Value::Expr(hyperexpand(
                    &v.expr(0),
                    allow_hyper,
                    rewrite,
                    place.as_ref(),
                ))
            }
            "matmul" => list(&matrix(a(0)).times(&matrix(a(1))).entries),
            "matadd" => list(&matrix(a(0)).scale(&v.expr(2)).plus(&matrix(a(1))).entries),
            _ => v.unknown_op(),
        }
    });
}
