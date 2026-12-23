//! `sympy.functions.special.tensor_functions`: `KroneckerDelta` and
//! `LeviCivita`.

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

        if (below(i) && above(j)) || (below(j) && above(i)) {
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

/// `i.assumptions0.get("above_fermi")`: an index of `sympy.physics.secondquant`
/// above the Fermi level.
pub(crate) fn above(i: &Expr) -> bool {
    i.other_assumption("above_fermi") == Some(true)
}

/// `i.assumptions0.get("below_fermi")`.
pub(crate) fn below(i: &Expr) -> bool {
    i.other_assumption("below_fermi") == Some(true)
}

/// The properties of a `KroneckerDelta`.
pub(crate) mod delta {
    use super::{above, below};
    use crate::expr::Expr;

    pub(crate) fn is_above_fermi(e: &Expr) -> bool {
        !below(e.arg(0)) && !below(e.arg(1))
    }

    pub(crate) fn is_below_fermi(e: &Expr) -> bool {
        !above(e.arg(0)) && !above(e.arg(1))
    }

    pub(crate) fn indices_contain_equal_information(e: &Expr) -> bool {
        let (i, j) = (e.arg(0), e.arg(1));
        below(i) && below(j) || above(i) && above(j) || is_below_fermi(e) && is_above_fermi(e)
    }

    /// `_get_preferred_index`
    fn preferred(e: &Expr) -> usize {
        if !is_above_fermi(e) {
            usize::from(!below(e.arg(0)))
        } else if !is_below_fermi(e) {
            usize::from(!above(e.arg(0)))
        } else {
            0
        }
    }

    pub(crate) fn preferred_index(e: &Expr) -> &Expr {
        e.arg(preferred(e))
    }

    pub(crate) fn killable_index(e: &Expr) -> &Expr {
        e.arg(1 - preferred(e))
    }

    /// `is_only_above_fermi` (`above`) and `is_only_below_fermi`: `a or b or
    /// False`, where a missing assumption is `None`.
    pub(crate) fn is_only(e: &Expr, side: fn(&Expr) -> bool) -> bool {
        side(e.arg(0)) || side(e.arg(1))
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
