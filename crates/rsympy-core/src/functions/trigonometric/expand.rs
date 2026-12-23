//! `_eval_expand_trig` of `sin`, `cos`, `tan` and `cot`. (The methods look
//! at no hint, not even `deep`.)

use super::*;
use crate::basic::{SubsArgs, subs};
use crate::expand::expand_mul;
use crate::functions::chebyshev::{chebyshevt, chebyshevu};
use crate::functions::re as real_part;
use crate::logic::boolalg::combinations;

/// `Add.as_two_terms()`.
fn add_as_two_terms(arg: &Expr) -> (Expr, Expr) {
    let tail = crate::add::new_rawargs(arg, arg.args()[1..].to_vec());
    (arg.arg(0).clone(), tail)
}

/// `sin(arg, evaluate=False)._eval_expand_trig()`.
fn sin_trig(arg: &Expr) -> Expr {
    if arg.is_Add() {
        // TODO: Do this more efficiently for more than two terms
        let (x, y) = add_as_two_terms(arg);
        let (sx, sy, cx, cy) = (sin_trig(&x), sin_trig(&y), cos_trig(&x), cos_trig(&y));
        return sx * cy + sy * cx;
    } else if arg.is_Mul() {
        let (n, x) = arg.as_coeff_Mul(true);
        if n.is_Integer() {
            // canonicalization
            // See https://mathworld.wolfram.com/Multiple-AngleFormulas.html
            let minus_one = s::negative_one();
            if yes(n.is_odd()) {
                return minus_one.pow(&((&n - 1) / 2)) * chebyshevt(&n, &sin(&x));
            }
            let v = minus_one.pow(&(&n / 2 - 1)) * cos(&x) * chebyshevu(&(&n - 1), &sin(&x));
            return expand_mul(&v, false);
        }
    }
    sin(arg)
}

/// `cos(arg, evaluate=False)._eval_expand_trig()`.
fn cos_trig(arg: &Expr) -> Expr {
    if arg.is_Add() {
        // TODO: Do this more efficiently for more than two terms
        let (x, y) = add_as_two_terms(arg);
        let (sx, sy, cx, cy) = (sin_trig(&x), sin_trig(&y), cos_trig(&x), cos_trig(&y));
        return cx * cy - sx * sy;
    } else if arg.is_Mul() {
        let (coeff, terms) = arg.as_coeff_Mul(true);
        if coeff.is_Integer() {
            return chebyshevt(&coeff, &cos(&terms));
        }
    }
    cos(arg)
}

/// `e._eval_expand_trig()` for a `cos`.
pub(super) fn cos_expand_trig_at(e: &Expr) -> Expr {
    cos_trig(e.arg(0))
}

/// `sin._eval_expand_trig(**hints)`.
pub(super) fn sin_expand_trig(e: &Expr, _h: &Hints) -> Expr {
    sin_trig(e.arg(0))
}

/// `cos._eval_expand_trig(**hints)`.
pub(super) fn cos_expand_trig(e: &Expr, _h: &Hints) -> Expr {
    cos_trig(e.arg(0))
}

/// `symmetric_poly(i, Y)`.
fn symmetric_poly(i: usize, y: &[Expr]) -> Expr {
    if i == 0 {
        return s::one();
    }
    let terms = combinations(y.len(), i)
        .into_iter()
        .map(|c| crate::mul::mul(c.into_iter().map(|k| y[k].clone()).collect()))
        .collect();
    crate::add::add(terms)
}

/// `(p[0]/p[1]).subs(list(zip(Y, TX)))` for the sums `p[parity(i)] +=
/// symmetric_poly(i, Y)*(-1)**((k(i) % 4)//2)`, over `terms` of
/// `(i, parity(i), k(i))`.
fn quotient_of_sums(tx: Vec<Expr>, terms: impl Iterator<Item = (usize, usize, usize)>) -> Expr {
    let y: Vec<Expr> = (0..tx.len())
        .map(|i| crate::symbol::symbol(&format!("Y{i}")))
        .collect();
    let mut p = [s::zero(), s::zero()];
    for (i, parity, k) in terms {
        let sign = int(if (k % 4) / 2 == 1 { -1 } else { 1 });
        p[parity] = &p[parity] + symmetric_poly(i, &y) * sign;
    }
    let pairs = y.into_iter().zip(tx).collect();
    subs(&(&p[0] / &p[1]), SubsArgs::Sequence(pairs), false)
}

/// `(P, z)` for `P = ((a + b)**coeff).expand()` when `arg` is `coeff*terms`
/// with an Integer `coeff > 1`: `a + b` is `1 + I*z` (`tan`) or `z + I`
/// (`cot`); and `terms`.
fn multiple_angle(arg: &Expr, is_tan: bool) -> Option<(Expr, Expr, Expr)> {
    let (coeff, terms) = arg.as_coeff_Mul(true);
    if !(coeff.is_Integer() && coeff.p() > rsympy_num::Int::ONE) {
        return None;
    }
    let i = s::imaginary_unit();
    let z = crate::symbol::symbol_with("dummy", &[(Fact::Real, true)]);
    let base = if is_tan { s::one() + i * &z } else { &z + i };
    let p = base.pow(&coeff).expand(true, &Hints::default());
    Some((p, z, terms))
}

/// `tan(arg, evaluate=False)._eval_expand_trig()`.
fn tan_trig(arg: &Expr) -> Expr {
    if arg.is_Add() {
        let n = arg.args().len();
        let tx = arg.args().iter().map(tan_trig).collect();
        return quotient_of_sums(tx, (0..=n).map(|i| (i, 1 - i % 2, i)));
    } else if arg.is_Mul()
        && let Some((p, z, terms)) = multiple_angle(arg, true)
    {
        return (im(&p) / real_part(&p)).subs(&z, &tan(&terms));
    }
    tan(arg)
}

/// `tan._eval_expand_trig(**hints)`.
pub(super) fn tan_expand_trig(e: &Expr, _h: &Hints) -> Expr {
    tan_trig(e.arg(0))
}

/// `cot(arg, evaluate=False)._eval_expand_trig()`.
fn cot_trig(arg: &Expr) -> Expr {
    if arg.is_Add() {
        let n = arg.args().len();
        let cx = arg.args().iter().map(cot_trig).collect();
        return quotient_of_sums(cx, (0..=n).rev().map(|i| (i, (n - i) % 2, n - i)));
    } else if arg.is_Mul()
        && let Some((p, z, terms)) = multiple_angle(arg, false)
    {
        return (real_part(&p) / im(&p)).subs(&z, &cot(&terms));
    }
    cot(arg) // XXX sec and csc return 1/cos and 1/sin
}

/// `cot._eval_expand_trig(**hints)`.
pub(super) fn cot_expand_trig(e: &Expr, _h: &Hints) -> Expr {
    cot_trig(e.arg(0))
}
