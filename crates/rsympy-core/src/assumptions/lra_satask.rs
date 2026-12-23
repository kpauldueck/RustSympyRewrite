//! `sympy.assumptions.lra_satask`: evaluating a proposition about
//! inequalities with a SAT solver and a solver for linear arithmetic.

use super::cnf::{CNF, EncodedCNF, EncodedClause};
use super::satask::{is_matrix, satisfiable, verdict};
use super::{P, arguments, function, is_applied, q, q2};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::algorithms::lra_theory::{allowed, unhandled};
use crate::logic::boolalg::not;
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::PySet;

/// `lra_satask(proposition, assumptions, context)`. Raises `UnhandledInput`
/// for what the solver cannot decide and `ValueError` for inconsistent
/// assumptions.
pub fn lra_satask(proposition: &Expr, assumptions: &Expr, context: &[Expr]) -> Option<bool> {
    let props = CNF::from_prop(proposition);
    let neg_props = CNF::from_prop(&not(proposition));
    let mut factbase = EncodedCNF::from_cnf(&CNF::from_prop(assumptions));
    let mut context_cnf = CNF::new();
    context_cnf.extend(context);
    factbase.add_from_cnf(&context_cnf);
    check_satisfiability(&props, &neg_props, &factbase)
}

/// `pred in WHITE_LIST or pred == Q.ne`: the predicates that can always be
/// handled. (`Q.extended_nonnegative` is not in SymPy's list.)
fn white_listed(p: Option<P>) -> bool {
    allowed(p)
        || matches!(
            p,
            Some(
                P::Positive
                    | P::Negative
                    | P::Zero
                    | P::Nonzero
                    | P::Nonpositive
                    | P::Nonnegative
                    | P::ExtendedPositive
                    | P::ExtendedNegative
                    | P::ExtendedNonpositive
                    | P::ExtendedNonzero
                    | P::NegativeInfinite
                    | P::PositiveInfinite
                    | P::Ne
            )
        )
}

fn check_satisfiability(prop: &CNF, neg_prop: &CNF, factbase: &EncodedCNF) -> Option<bool> {
    let mut sat_true = factbase.copy();
    let mut sat_false = factbase.copy();
    sat_true.add_from_cnf(prop);
    sat_false.add_from_cnf(neg_prop);

    // get_all_pred_and_expr_from_enc_cnf(sat_true)
    let mut all_pred = PySet::new();
    let mut all_exprs = PySet::new();
    for pred in sat_true.encoding.keys().filter(|p| is_applied(p)) {
        all_pred.add(pred.clone());
        for arg in arguments(pred) {
            all_exprs.add(arg.clone());
        }
    }

    for pred in all_pred.iter() {
        if !white_listed(P::of(function(pred))) {
            unhandled(format!("LRASolver: {pred} is an unhandled predicate"));
        }
    }
    for expr in all_exprs.iter() {
        if is_matrix(expr) {
            unhandled(format!("LRASolver: {expr} is of MatrixKind"));
        }
        if expr.is_cls(C::NaN) {
            unhandled("LRASolver: nan");
        }
    }

    // convert old assumptions into predicates and add them to sat_true and
    // sat_false; also check for unhandled predicates
    for assm in extract_pred_from_old_assum(all_exprs.iter()) {
        for sat in [&mut sat_true, &mut sat_false] {
            let n = sat.encoding.len() as i64;
            let enc = *sat.encoding.setdefault_with(assm.clone(), || n + 1);
            sat.data.push(EncodedClause::List(vec![enc]));
        }
    }

    let can_be_true = satisfiable(&preprocess(&sat_true), true);
    let can_be_false = satisfiable(&preprocess(&sat_false), true);
    verdict(can_be_true, can_be_false)
}

/// `_preprocess(enc_cnf)`: the CNF with only `Q.eq`, `Q.gt`, `Q.lt`, `Q.ge`
/// and `Q.le`. `x != 3` becomes `x < 3` or `x > 3`, and a negated `Q.ne` an
/// equality.
fn preprocess(enc_cnf: &EncodedCNF) -> EncodedCNF {
    let enc_cnf = enc_cnf.copy();
    let mut cur_enc = 1;
    let rev_encoding: PyDict<i64, &Expr> =
        enc_cnf.encoding.iter().map(|(k, v)| (*v, k)).collect();

    // (SymPy also gives the literal 0 the entry `{0: False}`, whose key
    // equals the key False. Here both are S.false.)
    let mut new_encoding: PyDict<Expr, i64> = PyDict::new();
    let mut new_data = Vec::new();
    for clause in &enc_cnf.data {
        let mut new_clause = Vec::new();
        for lit in clause.literals() {
            if lit == 0 {
                new_clause.push(lit);
                new_encoding.insert(s::false_(), 0);
                continue;
            }
            let Some(prop) = rev_encoding.get(&lit.abs()) else {
                raise(ErrorKind::KeyError, lit.abs().to_string());
            };
            let negated = lit < 0;
            let mut encode = |prop: Expr| {
                *new_encoding.setdefault_with(prop, || {
                    cur_enc += 1;
                    cur_enc - 1
                })
            };
            let prop = pred_to_binrel(prop);
            if is_applied(&prop) {
                let fun = P::of(function(&prop));
                if matches!(fun, Some(P::Eq | P::Ne)) {
                    let [arg1, arg2] = arguments(&prop) else {
                        raise(ErrorKind::ValueError, "a relation has two arguments");
                    };
                    if (fun == Some(P::Eq)) != negated {
                        new_clause.push(encode(q2(P::Eq, arg1, arg2)));
                    } else {
                        new_clause.push(encode(q2(P::Gt, arg1, arg2)));
                        new_clause.push(encode(q2(P::Lt, arg1, arg2)));
                    }
                    continue;
                }
            }
            let enc = encode(prop);
            new_clause.push(if negated { -enc } else { enc });
        }
        new_data.push(EncodedClause::List(new_clause));
    }
    EncodedCNF::new(new_data, new_encoding)
}

/// `_pred_to_binrel(pred)`: `Q.positive(x)` as `Q.gt(x, 0)`, and so on.
fn pred_to_binrel(pred: &Expr) -> Expr {
    if !is_applied(pred) {
        return pred.clone();
    }
    let rel = match P::of(function(pred)) {
        Some(P::NegativeInfinite | P::PositiveInfinite) => return s::false_(),
        Some(P::Positive | P::ExtendedPositive) => P::Gt,
        Some(P::Negative | P::ExtendedNegative) => P::Lt,
        Some(P::Zero) => P::Eq,
        Some(P::Nonpositive | P::ExtendedNonpositive) => P::Le,
        Some(P::Nonnegative) => P::Ge,
        Some(P::Nonzero | P::ExtendedNonzero) => P::Ne,
        _ => return pred.clone(),
    };
    q2(rel, &arguments(pred)[0], &s::zero())
}

/// `extract_pred_from_old_assum(all_exprs)`: the predicates that the old
/// assumptions of the expressions say hold. Raises `UnhandledInput` if any of
/// those assumptions is unhandled.
pub fn extract_pred_from_old_assum<'a>(all_exprs: impl Iterator<Item = &'a Expr>) -> Vec<Expr> {
    let mut ret = Vec::new();
    for expr in all_exprs {
        if expr.free_symbols().is_empty() {
            continue;
        }
        if expr.is_real() != Some(true) {
            unhandled(format!("LRASolver: {expr} must be real"));
        }
        // test for I times imaginary variable; such expressions are
        // considered real
        if expr.is_Mul() && expr.args().iter().any(|a| a.is_real() != Some(true)) {
            unhandled(format!("LRASolver: {expr} must be real"));
        }
        if expr.is_integer() == Some(true) && expr.is_zero() != Some(true) {
            unhandled(format!("LRASolver: {expr} is an integer"));
        }
        if expr.is_integer() == Some(false) {
            unhandled(format!("LRASolver: {expr} can't be an integer"));
        }
        if expr.is_rational() == Some(false) {
            unhandled(format!("LRASolver: {expr} is irational"));
        }

        let holds = [
            (P::Zero, Expr::is_zero as fn(&Expr) -> Option<bool>),
            (P::Positive, Expr::is_positive),
            (P::Negative, Expr::is_negative),
            (P::Nonzero, Expr::is_nonzero),
            (P::Nonpositive, Expr::is_nonpositive),
            (P::Nonnegative, Expr::is_nonnegative),
        ];
        let first = holds.iter().find(|(_, is)| is(expr) == Some(true));
        ret.extend(first.map(|(p, _)| q(*p, expr)));
    }
    ret
}
