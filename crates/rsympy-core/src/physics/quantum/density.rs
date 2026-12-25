//! `sympy.physics.quantum.density`: density operators of mixed states.

use super::trace::trace;
use super::{Module, args_cnc, construct, doit, expr, is, items, objs, option, qexpr};
use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::physics::quantum::dagger::dagger;

pub(super) static MODULE: Module = Module {
    name: "density",
    method,
    class_method: |class, name, _, a| {
        if (class, name) != ("Density", "_eval_args") {
            return None;
        }
        let v = qexpr::qsympify_sequence(&items(&a.pos[0]));
        if v.iter()
            .any(|x| !(x.is_cls(C::Tuple) && x.args().len() == 2))
        {
            raise(
                ErrorKind::ValueError,
                "Each argument should be of form [state,prob] or ( state, prob )",
            );
        }
        Some(Obj::tuple(objs(&v)))
    },
    print: |class, name, _, _| {
        ((class, name) == ("Density", "_print_operator_name_latex")).then(|| r"\rho".into())
    },
    function: |name, a| match name {
        "entropy" => Some(entropy(&a.pos[0])),
        "fidelity" => Some(fidelity(&a.pos[0], &a.pos[1])),
        _ => None,
    },
};

fn tuple(v: Vec<Expr>) -> Expr {
    crate::construct::raw(C::Tuple, v)
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "Density" {
        return None;
    }
    let column = |i: usize| tuple(e.args().iter().map(|x| x.arg(i).clone()).collect());
    // self.args[index][i]
    let item = |i: usize| {
        let row = crate::parsing::eval::subscript(&Obj::tuple(objs(e.args())), &a.pos[0]);
        expr(row).arg(i).clone()
    };
    Some(Obj::Expr(match name {
        "states" => column(0),
        "probs" => column(1),
        "get_state" => item(0),
        "get_prob" => item(1),
        "apply_op" => {
            let op = expr(a.pos[0].clone());
            let pair = |x: &Expr| tuple(vec![ops::mul(&op, x.arg(0)), x.arg(1).clone()]);
            let v: Vec<Expr> = e.args().iter().map(pair).collect();
            construct(C::QuantumDensity, &v)
        }
        "doit" => evaluate(e),
        "_generate_outer_prod" => outer(&expr(a.pos[0].clone()), &expr(a.pos[1].clone())),
        "_represent" => {
            return Some(super::represent::represent(&Obj::Expr(evaluate(e)), &a.kw));
        }
        "_eval_trace" => {
            let indices = match option(&a.kw, "indices") {
                Some(o) => tuple(items(o).into_iter().map(expr).collect()),
                None => tuple(vec![]),
            };
            doit(&trace(&evaluate(e), &indices), &vec![])
        }
        "entropy" => return Some(entropy(&Obj::Expr(e.clone()))),
        _ => return None,
    }))
}

/// `Density.doit(e)`: the sum of the outer products.
fn evaluate(e: &Expr) -> Expr {
    let mut terms = vec![];
    for x in e.args() {
        let state = x.arg(0).expand(true, &Hints::default());
        let mut term = |a: &Expr, b: &Expr| terms.push(ops::mul(x.arg(1), &outer(a, b)));
        if state.is_Add() {
            for a in state.args() {
                for b in state.args() {
                    term(a, b);
                }
            }
        } else {
            term(&state, &state);
        }
    }
    add(terms)
}

/// `Density._generate_outer_prod(arg1, arg2)`.
fn outer(a: &Expr, b: &Expr) -> Expr {
    let (c1, nc1) = args_cnc(a);
    let (c2, nc2) = args_cnc(b);
    if nc1.is_empty() || nc2.is_empty() {
        raise(
            ErrorKind::ValueError,
            "Atleast one-pair of Non-commutative instance required for outer product.",
        );
    }
    // We were able to remove some tensor product simplifications that used
    // to be here as those transformations are not automatically applied.
    let op = ops::mul(&mul(nc1), &dagger(&mul(nc2)));
    ops::mul(&ops::mul(&mul(c1), &mul(c2)), &op)
}

/// The density as a matrix, if it is one.
fn represented(o: &Obj) -> Obj {
    match o {
        Obj::Expr(e) if is(e, "density.Density") => super::represent::represent(o, &vec![]),
        o => o.clone(),
    }
}

/// `entropy(density)`.
fn entropy(density: &Obj) -> Obj {
    if let Some(o) = super::packages(
        "density",
        "entropy",
        &super::args(vec![density.clone()], &vec![]),
    ) {
        return o;
    }
    let m = represented(density);
    if super::is_matrix(&m) {
        // expand(-sum(e*log(e) for e in eigvals)), in the order of the dict
        let eigenvals = crate::parsing::dispatch::method(&m, "eigenvals", vec![], vec![]);
        let Obj::Dict(d) = eigenvals else {
            not_ported("eigenvals of this matrix");
        };
        let sum = d
            .borrow()
            .iter()
            .fold(crate::numbers::s::zero(), |sum, (e, _)| {
                let e = expr(e.clone());
                ops::add(&sum, &ops::mul(&e, &crate::functions::log(&e)))
            });
        return Obj::Expr(ops::neg(&sum).expand(true, &Hints::default()));
    }
    raise(
        ErrorKind::ValueError,
        "numpy.ndarray, scipy.sparse or SymPy matrix expected",
    )
}

/// `fidelity(state1, state2)`.
fn fidelity(a: &Obj, b: &Obj) -> Obj {
    let (x, y) = (represented(a), represented(b));
    if !(super::is_matrix(&x) && super::is_matrix(&y)) {
        raise(
            ErrorKind::ValueError,
            "state1 and state2 must be of type Density or Matrix",
        );
    }
    let get = crate::parsing::eval::getattr;
    if !crate::parsing::eval::py_eq(&get(&x, "shape"), &get(&y, "shape"))
        && get(&x, "is_square").truthy()
    {
        raise(
            ErrorKind::ValueError,
            "The dimensions of both args should be equal and the matrix obtained should be a square matrix",
        );
    }
    let half = Obj::Expr(crate::numbers::s::half());
    let root = |m: &Obj| crate::parsing::eval::binop(crate::parsing::ast::Kind::Pow, m, &half);
    let r = root(&x);
    let m = root(&super::obj_mul(&super::obj_mul(&r, &y), &r));
    // Tr(matrix) is its trace
    let v = crate::parsing::eval::call(&get(&m, "trace"), vec![], vec![]);
    Obj::Expr(doit(&expr(v), &vec![]))
}
