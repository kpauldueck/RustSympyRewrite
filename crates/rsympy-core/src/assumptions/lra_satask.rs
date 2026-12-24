//! `sympy.assumptions.lra_satask`: `ask` for inequalities, with the SAT
//! solver over linear real arithmetic.

use std::collections::HashMap;

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::kind::{Kind, kind};
use crate::logic::dpll2;
use crate::logic::lra_theory::{ALLOWED_PRED, unhandled};
use crate::numbers::s;

use super::cnf::{Cnf, EncodedCnf};
use super::satask::decide;
use super::{arguments, function, inv, is_applied, q, relation};

/// `WHITE_LIST` without `ALLOWED_PRED`.
const WHITE_LIST: [C; 12] = [
    C::PositivePredicate,
    C::NegativePredicate,
    C::ZeroPredicate,
    C::NonZeroPredicate,
    C::NonPositivePredicate,
    C::NonNegativePredicate,
    C::ExtendedPositivePredicate,
    C::ExtendedNegativePredicate,
    C::ExtendedNonPositivePredicate,
    C::ExtendedNonZeroPredicate,
    C::NegativeInfinitePredicate,
    C::PositiveInfinitePredicate,
];

/// `lra_satask(proposition, assumptions, context)`.
pub fn lra_satask_in(proposition: &Expr, assumptions: &Expr, context: &[Expr]) -> Option<bool> {
    let props = Cnf::from_prop(proposition);
    let not_props = Cnf::from_prop(&inv(proposition));
    let mut factbase = EncodedCnf::from_cnf(&Cnf::from_prop(assumptions));
    let mut context_cnf = Cnf::default();
    context_cnf.extend(context);
    factbase.add_from_cnf(&context_cnf);
    check_satisfiability(&props, &not_props, factbase)
}

fn check_satisfiability(prop: &Cnf, not_prop: &Cnf, factbase: EncodedCnf) -> Option<bool> {
    let mut sat_true = factbase.clone();
    let mut sat_false = factbase;
    sat_true.add_from_cnf(prop);
    sat_false.add_from_cnf(not_prop);

    let mut all_exprs: Vec<Expr> = Vec::new();
    for pred in sat_true.symbols.iter().filter(|p| is_applied(p)) {
        let p = function(pred).cls();
        if !WHITE_LIST.contains(&p) && !ALLOWED_PRED.contains(&p) && p != C::UnequalityPredicate {
            unhandled(format!("LRASolver: {pred} is an unhandled predicate"));
        }
        for a in arguments(pred) {
            if !all_exprs.contains(a) {
                all_exprs.push(a.clone());
            }
        }
    }
    for e in &all_exprs {
        if kind(e) == Kind::Matrix(Kind::Number.into()) {
            unhandled(format!("LRASolver: {e} is of MatrixKind"));
        }
        if e.is_cls(C::NaN) {
            unhandled("LRASolver: nan");
        }
    }

    // convert old assumptions into predicates and add them to sat_true and
    // sat_false also check for unhandled predicates
    for assm in old_assumptions(&all_exprs) {
        for sat in [&mut sat_true, &mut sat_false] {
            let e = sat.encode_arg(&super::cnf::Literal {
                lit: assm.clone(),
                is_not: false,
            });
            sat.data.push(vec![e]);
        }
    }
    let can_be = |c: &EncodedCnf| {
        dpll2::solver(&preprocess(c), true).is_some_and(|mut s| s.next_model().is_some())
    };
    decide(can_be(&sat_true), can_be(&sat_false))
}

/// `_preprocess(enc_cnf)`: only binary relations, and no `Q.ne`.
fn preprocess(cnf: &EncodedCnf) -> EncodedCnf {
    struct New {
        cur_enc: i32,
        cnf: EncodedCnf,
    }
    impl New {
        fn encode(&mut self, prop: Expr) -> i32 {
            if let Some(e) = self.cnf.encoding.get(&prop) {
                return *e;
            }
            let e = self.cur_enc;
            self.cur_enc += 1;
            self.cnf.symbols.push(prop.clone());
            self.cnf.encoding.insert(prop, e);
            e
        }
    }
    let rev: HashMap<i32, &Expr> = cnf.encoding.iter().map(|(k, v)| (*v, k)).collect();
    let mut new = New {
        cur_enc: 1,
        cnf: EncodedCnf::default(),
    };
    let mut data: Vec<Vec<i32>> = Vec::with_capacity(cnf.data.len());
    for clause in &cnf.data {
        let mut out: Vec<i32> = Vec::new();
        for lit in clause {
            if *lit == 0 {
                out.push(0);
                // new_encoding[0] = False: 0 and False are the same key
                let f = s::false_();
                if new.cnf.encoding.insert(f.clone(), 0).is_none() {
                    new.cnf.symbols.push(f);
                }
                continue;
            }
            let negated = *lit < 0;
            let sign = lit.signum();
            let prop = pred_to_binrel(rev[&lit.abs()]);
            if is_applied(&prop) {
                let p = function(&prop).cls();
                let is_ne = p == C::UnequalityPredicate;
                if is_ne || negated && p == C::EqualityPredicate {
                    let [a, b] = [prop.arg(1), prop.arg(2)];
                    if is_ne && negated {
                        out.push(new.encode(relation(C::EqualityPredicate, a, b)));
                    } else {
                        for c in [C::StrictGreaterThanPredicate, C::StrictLessThanPredicate] {
                            out.push(new.encode(relation(c, a, b)));
                        }
                    }
                    continue;
                }
            }
            out.push(sign * new.encode(prop));
        }
        data.push(out);
    }
    new.cnf.data = data;
    new.cnf
}

/// `_pred_to_binrel(pred)`.
fn pred_to_binrel(pred: &Expr) -> Expr {
    if !is_applied(pred) {
        return pred.clone();
    }
    let cls = match function(pred).cls() {
        C::PositivePredicate | C::ExtendedPositivePredicate => C::StrictGreaterThanPredicate,
        C::NegativePredicate | C::ExtendedNegativePredicate => C::StrictLessThanPredicate,
        C::ZeroPredicate => C::EqualityPredicate,
        C::NonPositivePredicate | C::ExtendedNonPositivePredicate => C::LessThanPredicate,
        C::NonNegativePredicate => C::GreaterThanPredicate,
        C::NonZeroPredicate | C::ExtendedNonZeroPredicate => C::UnequalityPredicate,
        C::NegativeInfinitePredicate | C::PositiveInfinitePredicate => return s::false_(),
        _ => return pred.clone(),
    };
    relation(cls, pred.arg(1), &s::zero())
}

/// `extract_pred_from_old_assum(all_exprs)`.
pub(crate) fn old_assumptions(all_exprs: &[Expr]) -> Vec<Expr> {
    let yes = Some(true);
    let no = Some(false);
    let mut ret = Vec::new();
    for e in all_exprs {
        if e.free_symbols().is_empty() {
            continue;
        }
        if e.is_real() != yes || e.is_Mul() && e.args().iter().any(|a| a.is_real() != yes) {
            unhandled(format!("LRASolver: {e} must be real"));
        }
        // test for zero is necessary because of this:
        if e.is_integer() == yes && e.is_zero() != yes {
            unhandled(format!("LRASolver: {e} is an integer"));
        }
        if e.is_integer() == no {
            unhandled(format!("LRASolver: {e} can't be an integer"));
        }
        if e.is_rational() == no {
            unhandled(format!("LRASolver: {e} is irational"));
        }
        let p = if e.is_zero() == yes {
            C::ZeroPredicate
        } else if e.is_positive() == yes {
            C::PositivePredicate
        } else if e.is_negative() == yes {
            C::NegativePredicate
        } else if e.is_nonzero() == yes {
            C::NonZeroPredicate
        } else if e.is_nonpositive() == yes {
            C::NonPositivePredicate
        } else if e.is_nonnegative() == yes {
            C::NonNegativePredicate
        } else {
            continue;
        };
        ret.push(q(p, e));
    }
    ret
}
