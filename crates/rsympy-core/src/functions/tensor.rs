//! `sympy.functions.special.tensor_functions`: `KroneckerDelta` and
//! `LeviCivita`.
//!
//! `KroneckerDelta`'s Fermi-level properties read assumptions
//! (`below_fermi`, `above_fermi`) that no rsympy symbol can have, so they
//! are left out.

use crate::compare::{default_sort_key, key_lt};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::factorials::{int, is_true, math_factorial, no, yes};
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, Hints, call};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::relational::unequality;

/// The head of `KroneckerDelta`.
pub struct KroneckerDeltaHead;

impl Head for KroneckerDeltaHead {
    fn class_id(&self) -> C {
        C::KroneckerDelta
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (i, j) = (&args[0], &args[1]);
        let zero = s::zero();
        if let Some(range) = args.get(2) {
            // dinf, dsup = delta_range
            if !matches!(range.cls(), C::Tuple | C::FiniteSet) {
                raise(
                    ErrorKind::TypeError,
                    format!("cannot unpack non-iterable {} object", range.class_name()),
                );
            }
            if range.args().len() != 2 {
                raise(ErrorKind::ValueError, "expected 2 values to unpack");
            }
            let (dinf, dsup) = (range.arg(0), range.arg(1));
            if is_true(&ops::gt(&(dinf - i), &zero))
                || is_true(&ops::gt(&(dinf - j), &zero))
                || is_true(&ops::lt(&(dsup - i), &zero))
                || is_true(&ops::lt(&(dsup - j), &zero))
            {
                return Some(zero);
            }
        }

        let diff = i - j;
        if yes(diff.is_zero()) {
            return Some(s::one());
        } else if no(diff.is_zero()) {
            return Some(zero);
        }

        // to make KroneckerDelta canonical
        // following lines will check if inputs are in order
        // if not, will return KroneckerDelta with correct order
        if key_lt(&default_sort_key(j, None), &default_sort_key(i, None)) {
            let mut args = args.to_vec();
            args.swap(0, 1);
            return Some(call(C::KroneckerDelta, args));
        }
        None
    }

    fn eval_power(&self, e: &Expr, expt: &Expr) -> Option<Expr> {
        if yes(expt.is_positive()) {
            return Some(e.clone());
        }
        if yes(expt.is_negative()) && !expt.is_cls(C::NegativeOne) {
            return Some(ops::reflected::div(&s::one(), e));
        }
        None
    }
}

/// `KroneckerDelta._eval_rewrite_as_Piecewise(*args)`.
pub(crate) fn kronecker_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let [i, j] = args else {
        raise(
            ErrorKind::ValueError,
            "too many values to unpack (expected 2)",
        )
    };
    Some(piecewise(vec![
        (s::zero(), unequality(i, j)),
        (s::one(), s::true_()),
    ]))
}

/// The head of `LeviCivita`.
pub struct LeviCivitaHead;

impl Head for LeviCivitaHead {
    fn class_id(&self) -> C {
        C::LeviCivita
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        if args.iter().all(Expr::is_Integer) {
            return Some(eval_levicivita(args));
        }
        let mut seen = std::collections::HashSet::new();
        // has_dups(args)
        args.iter().any(|a| !seen.insert(a)).then(s::zero)
    }
}

/// `eval_levicivita(*args)`.
pub fn eval_levicivita(args: &[Expr]) -> Expr {
    let mut outer = s::one();
    for i in 0..args.len() {
        let mut inner = s::one();
        for j in i + 1..args.len() {
            inner = inner * (&args[j] - &args[i]);
        }
        outer = outer * (inner / int(math_factorial(&(i as i64).into())));
    }
    outer
}
