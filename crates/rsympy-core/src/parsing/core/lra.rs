//! The objects of `sympy.logic.algorithms.lra_theory`: `LRASolver`,
//! `LRAVariable` and `Boundary`. The solver that the SAT solver uses is
//! [`crate::logic::lra_theory`]; this one keeps its state in the attributes
//! of the objects, as SymPy does. What `testing_mode` asserts is not
//! checked.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::logic::lra_theory::Tableau;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, binop, order, py_eq, subscript};
use crate::parsing::instance::{Inst, Instance};
use crate::parsing::matobj;
use crate::parsing::pyobj::Obj;
use crate::relational::CmpOp;

use super::small::lra_rational;
use super::{dict, expr, int, required};

const SOLVER: &str = "sympy.logic.algorithms.lra_theory.LRASolver";
const BOUNDARY: &str = "sympy.logic.algorithms.lra_theory.Boundary";
const VARIABLE: &str = "sympy.logic.algorithms.lra_theory.LRAVariable";

pub(super) const CLASSES: &[&str] = &[SOLVER, BOUNDARY, VARIABLE];

fn inst(o: &Obj) -> &Rc<Inst> {
    match o {
        Obj::Inst(i) => i,
        _ => not_ported("an LRASolver with other parts than SymPy gives it"),
    }
}

fn get(o: &Obj, name: &str) -> Obj {
    inst(o).get(name)
}

fn is(o: &Obj, name: &str) -> bool {
    get(o, name).truthy()
}

fn list(o: &Obj) -> Vec<Obj> {
    dispatch::iterate(o)
}

fn holds(op: CmpOp, a: &Obj, b: &Obj) -> bool {
    order(op, a, b).truthy()
}

/// The number an `LRARational` has at this place.
fn part(o: &Obj, i: i64) -> Obj {
    subscript(&get(o, "value"), &int(i))
}

fn infinite(positive: bool) -> Obj {
    let infinity = if positive {
        f64::INFINITY
    } else {
        f64::NEG_INFINITY
    };
    lra_rational(vec![Obj::Float(infinity), int(0)])
}

/// `LRAVariable(var)` with its column.
fn variable(var: &Expr, column: usize) -> Obj {
    let no = Obj::Bool(false);
    Obj::Inst(Instance::new(
        VARIABLE,
        Obj::None,
        vec![
            ("upper", infinite(true)),
            ("upper_from_eq", no.clone()),
            ("upper_from_neg", no.clone()),
            ("lower", infinite(false)),
            ("lower_from_eq", no.clone()),
            ("lower_from_neg", no),
            ("assign", lra_rational(vec![int(0), int(0)])),
            ("var", expr(var.clone())),
            ("col_idx", int(column as i64)),
        ],
    ))
}

/// `Boundary(var, const, upper, equality, strict)`.
fn boundary(var: &Obj, bound: Obj, upper: Obj, equality: bool, strict: bool) -> Obj {
    Obj::Inst(Instance::new(
        BOUNDARY,
        Obj::None,
        vec![
            ("var", var.clone()),
            ("bound", bound),
            ("strict", Obj::Bool(strict)),
            ("upper", if equality { Obj::None } else { upper }),
            ("equality", Obj::Bool(equality)),
        ],
    ))
}

fn negated(b: &Obj) -> Obj {
    boundary(
        &get(b, "var"),
        get(b, "bound"),
        Obj::Bool(!is(b, "upper")),
        is(b, "equality"),
        !is(b, "strict"),
    )
}

/// `self.boundary_to_enc[b]`, times -1 unless it comes from a negation.
fn literal(solver: &Obj, b: Obj, from_neg: bool) -> Obj {
    let b = if from_neg { negated(&b) } else { b };
    let enc = subscript(&get(solver, "boundary_to_enc"), &b);
    if from_neg {
        enc
    } else {
        dispatch::unary("-", &enc)
    }
}

/// The literal against `Boundary.from_upper(var)` or `from_lower`.
fn against(solver: &Obj, var: &Obj, upper: bool) -> Obj {
    let side = if upper { "upper" } else { "lower" };
    let bound = get(var, side);
    let strict = !py_eq(&part(&bound, 1), &int(0));
    let equality = is(var, &format!("{side}_from_eq"));
    let b = boundary(var, part(&bound, 0), Obj::Bool(upper), equality, strict);
    literal(solver, b, is(var, &format!("{side}_from_neg")))
}

/// `LRASolver.from_encoded_cnf(encoded_cnf, testing_mode)`.
fn from_encoded_cnf(cnf: &Obj, testing: bool) -> Obj {
    let Some(cnf) = crate::parsing::objects::to_encoded(cnf) else {
        not_ported("an LRASolver of another object than an EncodedCNF")
    };
    let t = Tableau::new(&cnf, testing);
    let vars: Vec<Obj> = (t.nonbasic.iter().chain(&t.basic).enumerate())
        .map(|(i, v)| variable(v, i))
        .collect();
    let (nonslack, slack) = vars.split_at(t.nonbasic.len());
    let number = |e: &Expr| {
        if e.as_rational().is_none() {
            crate::logic::lra_theory::unhandled("Non-rational numbers are not handled");
        }
        expr(e.clone())
    };
    let columns = vars.len();
    let entries: Vec<Expr> = t.rows.concat();
    entries.iter().for_each(|e| drop(number(e)));
    let a = match t.rows.len() {
        // linear_eq_to_matrix([], symbols)
        0 => Mat::new(MatClass::Dense, 0, columns, vec![]),
        n => Mat::new(MatClass::Dense, n, columns, entries),
    };
    let encoding: Vec<(Obj, Obj)> = (t.encoding.iter())
        .map(|b| {
            let upper = b.upper.clone().map_or(Obj::None, expr);
            let bound = number(&b.bound);
            let equality = b.upper.is_none();
            let b_ = boundary(&vars[b.var], bound, upper, equality, b.strict);
            (int(b.enc), b_)
        })
        .collect();
    let back = encoding.iter().map(|(k, v)| (v.clone(), k.clone()));
    let subs = (t.s_subs.iter())
        .map(|(e, i)| (expr(e.clone()), expr(t.basic[*i].clone())))
        .collect();
    let slack_set: Vec<Obj> = slack.to_vec();
    let solver = Instance::new(
        SOLVER,
        Obj::None,
        vec![
            ("run_checks", Obj::Bool(testing)),
            ("s_subs", dict(subs)),
            ("enc_to_boundary", dict(encoding.clone())),
            ("boundary_to_enc", dict(back.collect())),
            ("A", matobj::wrap(a)),
            ("slack", Obj::list(slack.to_vec())),
            ("nonslack", Obj::list(nonslack.to_vec())),
            ("all_var", Obj::list(vars.clone())),
            ("slack_set", Obj::Set(slack_set.into())),
            ("is_sat", Obj::Bool(true)),
            ("result", Obj::None),
        ],
    );
    let conflicts = (t.conflicts.into_iter())
        .map(|c| Obj::list(c.into_iter().map(int).collect()))
        .collect();
    Obj::tuple(vec![Obj::Inst(solver), Obj::list(conflicts)])
}

fn reset_bounds(solver: &Obj) {
    inst(solver).set("result", Obj::None);
    for v in list(&get(solver, "all_var")) {
        let v = inst(&v);
        v.set("lower", infinite(false));
        v.set("lower_from_eq", Obj::Bool(false));
        v.set("upper", infinite(true));
        v.set("upper_from_eq", Obj::Bool(false));
        // (and never upper_from_neg)
        v.set("lower_from_neg", Obj::Bool(false));
        v.set("assign", lra_rational(vec![int(0), int(0)]));
    }
}

fn assert_lit(solver: &Obj, literal: &Obj) -> Obj {
    let zero = int(0);
    let negated = holds(CmpOp::Lt, literal, &zero);
    let enc = if negated {
        dispatch::unary("-", literal)
    } else {
        literal.clone()
    };
    let encoding = dispatch::method(
        &get(solver, "enc_to_boundary"),
        "get",
        vec![enc, Obj::None],
        vec![],
    );
    if matches!(encoding, Obj::None) {
        return Obj::None;
    }
    let b = encoding;
    let equality = is(&b, "equality");
    if equality && negated {
        return Obj::None; // negated equality is not handled and should only appear in conflict clauses
    }
    let upper = !py_eq(&get(&b, "upper"), &Obj::Bool(negated));
    let delta = match (is(&b, "strict") != negated, upper) {
        (false, _) => 0,
        (true, true) => -1,
        (true, false) => 1,
    };
    let c = lra_rational(vec![get(&b, "bound"), int(delta)]);
    let sym = get(&b, "var");
    let res = if equality {
        let first = assert_bound(solver, &sym, &c, false, true, negated);
        if matches!(first, Obj::None) {
            assert_bound(solver, &sym, &c, true, true, negated)
        } else {
            first
        }
    } else {
        assert_bound(solver, &sym, &c, upper, false, negated)
    };
    let slack = list(&get(solver, "slack_set"));
    let sat =
        is(solver, "is_sat") && !slack.iter().any(|v| py_eq(v, &sym)) && matches!(res, Obj::None);
    inst(solver).set("is_sat", Obj::Bool(sat));
    res
}

/// `self._assert_upper(xi, ci, from_equality, from_neg)` or
/// `self._assert_lower`.
fn assert_bound(
    solver: &Obj,
    xi: &Obj,
    ci: &Obj,
    upper: bool,
    from_equality: bool,
    from_neg: bool,
) -> Obj {
    if is(solver, "result") {
        raise(ErrorKind::AssertionError, "");
    }
    inst(solver).set("result", Obj::None);
    let (side, other) = if upper {
        ("upper", "lower")
    } else {
        ("lower", "upper")
    };
    let (weaker, beyond) = if upper {
        (CmpOp::Ge, CmpOp::Lt)
    } else {
        (CmpOp::Le, CmpOp::Gt)
    };
    if holds(weaker, ci, &get(xi, side)) {
        return Obj::None;
    }
    if holds(beyond, ci, &get(xi, other)) {
        let first = against(solver, xi, !upper);
        let strict = !py_eq(&part(ci, 1), &int(0));
        let b = boundary(xi, part(ci, 0), Obj::Bool(upper), from_equality, strict);
        let conflict = Obj::list(vec![first, literal(solver, b, from_neg)]);
        let result = Obj::tuple(vec![Obj::Bool(false), conflict]);
        inst(solver).set("result", result.clone());
        return result;
    }
    let x = inst(xi);
    x.set(side, ci.clone());
    x.set(&format!("{side}_from_eq"), Obj::Bool(from_equality));
    x.set(&format!("{side}_from_neg"), Obj::Bool(from_neg));
    let moved = if upper { CmpOp::Gt } else { CmpOp::Lt };
    let free = list(&get(solver, "nonslack"));
    if free.iter().any(|v| py_eq(v, xi)) && holds(moved, &get(xi, "assign"), ci) {
        update(solver, xi, ci);
    }
    Obj::None
}

fn at(m: &Obj, i: Obj, j: Obj) -> Obj {
    subscript(m, &Obj::tuple(vec![i, j]))
}

/// `a + b*c`.
fn moved(a: &Obj, b: &Obj, c: &Obj) -> Obj {
    binop(Kind::Add, a, &binop(Kind::Mult, b, c))
}

/// `self._update(xi, v)`.
fn update(solver: &Obj, xi: &Obj, v: &Obj) {
    let column = get(xi, "col_idx");
    let a = get(solver, "A");
    for (j, b) in list(&get(solver, "slack")).iter().enumerate() {
        let aji = at(&a, int(j as i64), column.clone());
        let by = binop(Kind::Sub, v, &get(xi, "assign"));
        inst(b).set("assign", moved(&get(b, "assign"), &by, &aji));
    }
    inst(xi).set("assign", v.clone());
}

/// `self.check()`.
fn check(solver: &Obj) -> Obj {
    let found = || {
        let all = list(&get(solver, "all_var"));
        let values = all.into_iter().map(|v| (v.clone(), get(&v, "assign")));
        Obj::tuple(vec![Obj::Bool(true), dict(values.collect())])
    };
    if is(solver, "is_sat") {
        return found();
    }
    if is(solver, "result") {
        return get(solver, "result");
    }
    let mut m = dispatch::method(&get(solver, "A"), "copy", vec![], vec![]);
    // (each basic variable with its row)
    let mut basic: Vec<(Obj, i64)> = (list(&get(solver, "slack")).into_iter()).zip(0..).collect();
    let mut nonbasic = list(&get(solver, "nonslack"));
    let zero = expr(s::zero());
    let below_lower = |v: &Obj| holds(CmpOp::Lt, &get(v, "assign"), &get(v, "lower"));
    let above_upper = |v: &Obj| holds(CmpOp::Gt, &get(v, "assign"), &get(v, "upper"));
    let column = |v: &Obj| crate::parsing::routes::small(&get(v, "col_idx"), "a column");
    loop {
        let violated = basic
            .iter()
            .filter(|(b, _)| below_lower(b) || above_upper(b));
        let Some((xi, i)) = violated.min_by_key(|(b, _)| column(b)).cloned() else {
            return found();
        };
        for below in [true, false] {
            if !(if below {
                below_lower(&xi)
            } else {
                above_upper(&xi)
            }) {
                continue;
            }
            let entry = |nb: &Obj| at(&m, int(i), get(nb, "col_idx"));
            // whether a larger or a smaller `nb` moves xi towards its bound
            let up = |nb: &Obj| holds(if below { CmpOp::Gt } else { CmpOp::Lt }, &entry(nb), &zero);
            let down =
                |nb: &Obj| holds(if below { CmpOp::Lt } else { CmpOp::Gt }, &entry(nb), &zero);
            let can = |nb: &&Obj| {
                up(nb) && holds(CmpOp::Lt, &get(nb, "assign"), &get(nb, "upper"))
                    || down(nb) && holds(CmpOp::Gt, &get(nb, "assign"), &get(nb, "lower"))
            };
            let candidates: Vec<Obj> = nonbasic.iter().filter(can).cloned().collect();
            if candidates.is_empty() {
                let plus = nonbasic.iter().filter(|nb| up(nb));
                let minus = nonbasic.iter().filter(|nb| down(nb));
                let mut conflict: Vec<Obj> = plus.map(|nb| against(solver, nb, true)).collect();
                conflict.extend(minus.map(|nb| against(solver, nb, false)));
                conflict.push(against(solver, &xi, !below));
                return Obj::tuple(vec![Obj::Bool(false), Obj::list(conflict)]);
            }
            let xj = if below {
                // min(cand, key=str)
                candidates.iter().min_by_key(|v| text(inst(v)))
            } else {
                candidates.iter().min_by_key(|v| column(v))
            };
            let xj = xj.expect("a candidate").clone();
            let v = get(&xi, if below { "lower" } else { "upper" });
            m = pivot_and_update(&m, &mut basic, &mut nonbasic, &xi, &xj, &v);
            break;
        }
    }
}

/// `self._pivot_and_update(M, basic, nonbasic, xi, xj, v)`.
fn pivot_and_update(
    m: &Obj,
    basic: &mut Vec<(Obj, i64)>,
    nonbasic: &mut Vec<Obj>,
    xi: &Obj,
    xj: &Obj,
    v: &Obj,
) -> Obj {
    let place = (basic.iter().position(|(b, _)| py_eq(b, xi))).expect("xi is basic");
    let (i, j) = (basic[place].1, get(xj, "col_idx"));
    let entry = at(m, int(i), j.clone());
    if py_eq(&entry, &int(0)) {
        raise(ErrorKind::AssertionError, "");
    }
    let inverse = binop(Kind::Div, &int(1), &entry);
    let by = binop(Kind::Sub, v, &get(xi, "assign"));
    let theta = binop(Kind::Mult, &by, &inverse);
    inst(xi).set("assign", v.clone());
    inst(xj).set("assign", binop(Kind::Add, &get(xj, "assign"), &theta));
    for (xk, k) in basic.iter().filter(|(b, _)| !py_eq(b, xi)) {
        let akj = at(m, int(*k), j.clone());
        inst(xk).set("assign", moved(&get(xk, "assign"), &theta, &akj));
    }
    // pivot
    basic.remove(place);
    basic.push((xj.clone(), i));
    nonbasic.push(xi.clone());
    nonbasic.retain(|x| !py_eq(x, xj));
    pivot(m, &int(i), &j)
}

/// `LRASolver._pivot(M, i, j)`.
fn pivot(m: &Obj, i: &Obj, j: &Obj) -> Obj {
    let all = || Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)));
    let row = |i: &Obj| Obj::tuple(vec![i.clone(), all()]);
    let entry = at(m, i.clone(), j.clone());
    if py_eq(&entry, &int(0)) {
        raise(
            ErrorKind::ZeroDivisionError,
            "Tried to pivot about zero-valued entry.",
        );
    }
    let a = dispatch::method(m, "copy", vec![], vec![]);
    let pivot = dispatch::unary("-", &subscript(&a, &row(i)));
    matobj::set_item(&a, &row(i), &dispatch::binary("/", &pivot, &entry));
    let rows = matobj::matrix(m).expect("a matrix").rows();
    for r in (0..rows as i64).map(int) {
        if !py_eq(&r, i) {
            let part =
                dispatch::binary("*", &at(&a, r.clone(), j.clone()), &subscript(&a, &row(i)));
            let sum = dispatch::binary("+", &subscript(&a, &row(&r)), &part);
            matobj::set_item(&a, &row(&r), &sum);
        }
    }
    a
}

/// `LRASolver(A, slack, nonslack, enc_to_boundary, s_subs, testing_mode)`.
pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target != SOLVER {
        return Err(args);
    }
    let names = [
        "A",
        "slack_variables",
        "nonslack_variables",
        "enc_to_boundary",
        "s_subs",
        "testing_mode",
    ];
    let [a, slack, nonslack, encoding, subs, testing] = args.bind(names, 6).map(required);
    let bounds = dispatch::iterate(&dispatch::method(&encoding, "values", vec![], vec![]));
    let bounds = bounds.iter().map(|b| get(b, "bound"));
    let rational = |o: Obj| matches!(&o, Obj::Expr(e) if e.as_rational().is_some());
    if !dispatch::iterate(&a)
        .into_iter()
        .chain(bounds)
        .all(rational)
    {
        crate::logic::lra_theory::unhandled("Non-rational numbers are not handled");
    }
    if !list(&slack).is_empty() {
        not_ported("an LRASolver of a tableau");
    }
    let pairs = dispatch::iterate(&dispatch::method(&encoding, "items", vec![], vec![]));
    let back = pairs.iter().map(|p| {
        let p = dispatch::iterate(p);
        (p[1].clone(), p[0].clone())
    });
    let back = dict(back.collect());
    let all = [list(&nonslack), list(&slack)].concat();
    let fields = vec![
        ("run_checks", testing),
        ("s_subs", subs),
        ("enc_to_boundary", encoding),
        ("boundary_to_enc", back),
        ("A", a),
        ("slack", slack),
        ("nonslack", nonslack),
        ("all_var", Obj::list(all)),
        ("slack_set", Obj::set(vec![])),
        ("is_sat", Obj::Bool(true)),
        ("result", Obj::None),
    ];
    Ok(Obj::Inst(Instance::new(SOLVER, Obj::None, fields)))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::Entry(c), "from_encoded_cnf") if c.target == SOLVER => {
            let [cnf, testing] = args.bind(["encoded_cnf", "testing_mode"], 1);
            let testing = testing.is_some_and(|t| t.truthy());
            Ok(from_encoded_cnf(&required(cnf), testing))
        }
        (Obj::Entry(c), "_pivot") if c.target == SOLVER => {
            let [m, i, j] = args.bind(["M", "i", "j"], 3).map(required);
            Ok(pivot(&m, &i, &j))
        }
        (Obj::Inst(i), _) if i.is(SOLVER) => Ok(match name {
            "check" => {
                args.bind::<0>([], 0);
                check(o)
            }
            "reset_bounds" => {
                args.bind::<0>([], 0);
                reset_bounds(o);
                Obj::None
            }
            "assert_lit" => {
                let [enc] = args.bind(["enc_constraint"], 1).map(required);
                assert_lit(o, &enc)
            }
            _ => return Err(args),
        }),
        _ => Err(args),
    }
}

/// `repr` of an `LRAVariable`, which is that of its symbol.
pub(crate) fn repr(i: &Instance) -> Option<String> {
    i.is(VARIABLE).then(|| text(i))
}

fn text(i: &Instance) -> String {
    match i.get("var") {
        Obj::Expr(e) => e.to_string(),
        o => format!("{o:?}"),
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let (Obj::Inst(x), Obj::Inst(y)) = (a, b) else {
        return None;
    };
    let same = |names: &[&str]| names.iter().all(|n| py_eq(&x.get(n), &y.get(n)));
    if x.is(VARIABLE) && y.is(VARIABLE) {
        return Some(same(&["var"]));
    }
    if x.is(BOUNDARY) && y.is(BOUNDARY) {
        return Some(same(&["var", "bound", "strict", "upper", "equality"]));
    }
    None
}
