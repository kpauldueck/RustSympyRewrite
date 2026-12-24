//! Single methods and properties that give or take Python's own objects.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf;
use crate::generated::ClassId as C;
use crate::logic::lra_theory::LraSolver;
use crate::matrices::{Mat, MatClass};
use crate::random;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, py_eq, subscript};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::sympified;
use crate::parsing::{dispatch, matobj};

use super::{dict, expr, int, mpnum, required};

const LRA_SOLVER: &str = "sympy.logic.algorithms.lra_theory.LRASolver";

pub(super) const CLASSES: &[&str] = &[LRA_SOLVER];

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        // (sympify makes a matrix immutable)
        "sympy.core.evalf.N" if args.pos.first().is_some_and(matobj::is_matrix) => {
            let m = dispatch::method(&args.pos.remove(0), "as_immutable", vec![], vec![]);
            Ok(dispatch::method(&m, "evalf", args.pos, args.kw))
        }
        "builtins.hasattr" => match args.pos.as_slice() {
            // the methods that a class defines or inherits
            [Obj::Entry(class), Obj::Str(name)]
                if class.target == "sympy.assumptions.wrapper.AssumptionsWrapper" =>
            {
                match name.strip_prefix("_eval_is_") {
                    Some(fact) if crate::facts::Fact::from_name(fact).is_some() => {
                        Ok(Obj::Bool(true))
                    }
                    _ => Err(args),
                }
            }
            _ => Err(args),
        },
        _ => Err(args),
    }
}

/// `LRASolver.from_encoded_cnf(encoded_cnf, testing_mode)`: the errors, and
/// the solver of constraints that are all true or false.
fn lra_solver(cnf: &Obj, testing: bool) -> Obj {
    let Some(cnf) = crate::parsing::objects::to_encoded(cnf) else {
        not_ported("an LRASolver of another object than an EncodedCNF")
    };
    let (solver, conflicts) = LraSolver::from_encoded_cnf(&cnf, testing);
    if !solver.is_empty() {
        not_ported("LRASolver objects with variables");
    }
    let list = |v: Vec<Obj>| Obj::list(v);
    let solver = Instance::new(
        LRA_SOLVER,
        Obj::None,
        vec![
            ("run_checks", Obj::Bool(testing)),
            ("s_subs", dict(vec![])),
            ("enc_to_boundary", dict(vec![])),
            ("boundary_to_enc", dict(vec![])),
            ("A", matobj::wrap(Mat::new(MatClass::Dense, 0, 0, vec![]))),
            ("slack", list(vec![])),
            ("nonslack", list(vec![])),
            ("all_var", list(vec![])),
            ("slack_set", Obj::Set(vec![].into())),
            ("is_sat", Obj::Bool(true)),
            ("result", Obj::None),
        ],
    );
    let conflicts = (conflicts.into_iter())
        .map(|c| list(c.into_iter().map(|l| int(i64::from(l))).collect()))
        .collect();
    Obj::tuple(vec![Obj::Inst(solver), list(conflicts)])
}

/// `LRASolver._pivot(M, i, j)`.
fn lra_pivot(m: &Obj, i: &Obj, j: &Obj) -> Obj {
    let all = || Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)));
    let row = |i: &Obj| Obj::tuple(vec![i.clone(), all()]);
    let at = |i: &Obj| Obj::tuple(vec![i.clone(), j.clone()]);
    let entry = subscript(m, &at(i));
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
            let part = dispatch::binary("*", &subscript(&a, &at(&r)), &subscript(&a, &row(i)));
            let sum = dispatch::binary("+", &subscript(&a, &row(&r)), &part);
            matobj::set_item(&a, &row(&r), &sum);
        }
    }
    a
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::Entry(c), "from_encoded_cnf") if c.target == LRA_SOLVER => {
            let [cnf, testing] = args.bind(["encoded_cnf", "testing_mode"], 1);
            let testing = testing.is_some_and(|t| t.truthy());
            Ok(lra_solver(&required(cnf), testing))
        }
        (Obj::Entry(c), "_pivot") if c.target == LRA_SOLVER => {
            let [m, i, j] = args.bind(["M", "i", "j"], 3).map(required);
            Ok(lra_pivot(&m, &i, &j))
        }
        (Obj::Inst(i), "check") if i.is(LRA_SOLVER) => {
            args.bind::<0>([], 0);
            if !dispatch::iterate(&i.get("all_var")).is_empty() {
                not_ported("LRASolver objects with variables");
            }
            Ok(Obj::tuple(vec![Obj::Bool(true), dict(vec![])]))
        }
        (Obj::Expr(e), "doit_numerically") if e.is_cls(C::Derivative) => {
            let [z0] = args.bind(["z0"], 1);
            let z0 = required(z0);
            Ok(expr(random::doit_numerically(e, &sympified(Some(z0)))))
        }
        _ => Err(args),
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match (o, name) {
        // mpmath.mpf(self._mpf_), rounded to mpmath's precision
        (Obj::Expr(e), "num") if e.is_cls(C::Float) => {
            let raw = mpnum::from_mpm(evalf::to_mpmath(e, evalf_prec(e), false));
            mpnum::unary(Some(Kind::UAdd), &raw)
        }
        (Obj::Expr(e), "numerator" | "denominator") if e.is_Rational() => {
            Some(int(if name == "numerator" { e.p() } else { e.q() }))
        }
        _ => None,
    }
}

/// `PartComponent.__eq__`.
pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let part = |o: &Obj| match o {
        Obj::Inst(i) if i.is("sympy.utilities.enumerative.PartComponent") => {
            Some(["c", "u", "v"].map(|n| i.find(n)))
        }
        _ => None,
    };
    let (x, y) = (part(a)?, part(b)?);
    Some(x.iter().zip(&y).all(|(x, y)| match (x, y) {
        (Some(x), Some(y)) => py_eq(x, y),
        _ => raise(ErrorKind::AttributeError, "c"),
    }))
}

fn evalf_prec(e: &crate::expr::Expr) -> i64 {
    e.as_float().expect("a Float").1
}
