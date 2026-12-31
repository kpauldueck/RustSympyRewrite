//! `sympy.core.exprtools.factor_nc`.

use crate::add::add;
use crate::basic::{SubsArgs, subs};
use crate::expand::expand_power_exp;
use crate::expr::Expr;
use crate::exprtools::mask_nc;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::{keep_coeff, mul, mul_with};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::{factor, gcd};
use crate::powsimp::{Combine, powsimp};
use crate::symbol::dummy;

/// The commutative and the noncommutative factors of a term.
type Term = (Vec<Expr>, Vec<Expr>);

/// Which end of the noncommutative factors [`take_common`] looks at.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    Front,
    Back,
}

impl End {
    /// Item `i` counted from this end.
    fn get(self, v: &[Expr], i: usize) -> &Expr {
        match self {
            End::Front => &v[i],
            End::Back => &v[v.len() - 1 - i],
        }
    }

    /// `v` without its `n` items at this end, and these.
    fn split(self, v: &[Expr], n: usize) -> (Vec<Expr>, Vec<Expr>) {
        let (front, back) = match self {
            End::Front => v.split_at(n),
            End::Back => v.split_at(v.len() - n),
        };
        match self {
            End::Front => (back.to_vec(), front.to_vec()),
            End::Back => (front.to_vec(), back.to_vec()),
        }
    }
}

/// `n` as a product: `Mul._from_args(n)`.
fn raw_product(n: &[Expr]) -> Expr {
    match n {
        [] => s::one(),
        [one] => one.clone(),
        n => mul_with(n.to_vec(), false),
    }
}

/// Takes a common commutative factor out of `terms`: `(c, g, hit)`.
fn take_commutative(terms: &mut [Term]) -> (Expr, Expr, bool) {
    let mut c = s::one();
    for (i, (cc, _)) in terms.iter().enumerate() {
        c = if i == 0 {
            raw_product(cc)
        } else if cc.is_empty() {
            s::one()
        } else {
            gcd(&c, &raw_product(cc))
        };
    }
    let mut g = s::one();
    if c.is_cls(C::One) {
        return (c, g, false);
    }
    (c, g) = c.as_coeff_Mul(false);
    for (cc, _) in terms {
        if !g.is_cls(C::One) {
            *cc = ops::div(&raw_product(cc), &g).mul_args();
        }
        match cc.first_mut() {
            Some(first) => *first = ops::div(first, &c),
            None => *cc = vec![ops::div(&s::one(), &c)],
        }
    }
    (c, g, true)
}

/// Takes the common noncommutative factors at one end of all `terms`, or a
/// common power of the first factor there.
fn take_common(terms: &mut [Term], end: End) -> Option<Expr> {
    let mut common = terms[0].1.len();
    for (_, nc) in &terms[1..] {
        let first = &terms[0].1;
        common = (0..common.min(nc.len()))
            .find(|&i| end.get(first, i) != end.get(nc, i))
            .unwrap_or(common.min(nc.len()));
    }
    if common > 0 {
        let taken = end.split(&terms[0].1, common).1;
        for (_, nc) in terms {
            *nc = end.split(nc, common).0;
        }
        return Some(mul(taken));
    }
    // is there a power that can be extracted?
    if terms.iter().any(|(_, nc)| nc.is_empty()) {
        return None;
    }
    let (b, mut e) = end.get(&terms[0].1, 0).as_base_exp();
    for (_, nc) in terms.iter() {
        let (bt, et) = end.get(nc, 0).as_base_exp();
        if !(e.is_Integer() && et.is_Integer() && bt == b) {
            return None;
        }
        if et.p() < e.p() {
            e = et;
        }
    }
    let inverse = ops::pow(&b, &ops::neg(&e));
    for (_, nc) in terms {
        match end {
            End::Front => nc[0] = ops::mul(&inverse, &nc[0]),
            End::Back => {
                let last = nc.len() - 1;
                nc[last] = ops::mul(&nc[last], &inverse);
            }
        }
    }
    Some(ops::pow(&b, &e))
}

/// `variations(items, len(items))`, one at a time: calls `f` with each
/// ordering until it gives something.
fn first_ordering<T>(
    items: &[Expr],
    chosen: &mut Vec<usize>,
    f: &mut dyn FnMut(Vec<Expr>) -> Option<T>,
) -> Option<T> {
    if chosen.len() == items.len() {
        return f(chosen.iter().map(|&i| items[i].clone()).collect());
    }
    for i in 0..items.len() {
        if !chosen.contains(&i) {
            chosen.push(i);
            let found = first_ordering(items, chosen, f);
            chosen.pop();
            if found.is_some() {
                return found;
            }
        }
    }
    None
}

/// Expand with the minimal set of hints necessary to check the result.
fn pemexpand(e: &Expr) -> Expr {
    e.expand(
        true,
        &Hints::flags(&[
            ("mul", true),
            ("power_exp", true),
            ("power_base", false),
            ("basic", false),
            ("multinomial", true),
            ("log", false),
        ]),
    )
}

/// `factor_nc(expr)` for an Add.
pub(crate) fn factor_nc_add(e: &Expr) -> Expr {
    let e = e.func(e.args().iter().map(|a| expand_power_exp(a, true)).collect());
    let (expr, rep, mut nc_symbols) = mask_nc(&e, None);
    if !rep.is_empty() {
        return subs(&factor(&expr), SubsArgs::Unordered(rep), false);
    }

    let mut terms: Vec<Term> = expr.add_args().iter().map(|a| a.args_cnc(true)).collect();
    let (c, g, commutative) = take_commutative(&mut terms);
    let left = take_common(&mut terms, End::Front);
    let right = take_common(&mut terms, End::Back);
    let mid = if commutative || left.is_some() || right.is_some() {
        let product = |(cc, nc): &Term| ops::mul(&mul(cc.clone()), &mul(nc.clone()));
        add(terms.iter().map(product).collect())
    } else {
        expr.clone()
    };
    let l = left.unwrap_or_else(s::one);
    let r = right.unwrap_or_else(s::one);

    // sort the symbols so the Dummys would appear in the same
    // order as the original symbols, otherwise you may introduce
    // a factor of -1, e.g. A**2 - B**2) -- {A:y, B:x} --> y**2 - x**2
    // and the former factors into two terms, (A - B)*(A + B) while the
    // latter factors into 3 terms, (-1)*(x - y)*(x + y)
    crate::compare::sorted_default(&mut nc_symbols);
    let hide: Vec<(Expr, Expr)> = nc_symbols
        .into_iter()
        .map(|n| (n, dummy(None, &[])))
        .collect();
    let show: Vec<(Expr, Expr)> = hide.iter().rev().cloned().map(|(n, d)| (d, n)).collect();
    let (masked, back, _) = mask_nc(&subs(&mid, SubsArgs::Sequence(hide), false), None);
    let new_mid = powsimp(&factor(&masked), Combine::All);
    let new_mid = subs(&new_mid, SubsArgs::Unordered(back), false);
    let new_mid = subs(&new_mid, SubsArgs::Sequence(show), false);

    let outside = ops::mul(&g, &l);
    if new_mid.is_Pow() {
        return keep_coeff(
            &c,
            &ops::mul(&ops::mul(&outside, &new_mid), &r),
            true,
            false,
        );
    }
    if new_mid.is_Mul() {
        // XXX TODO there should be a way to inspect what order the terms
        // must be in and just select the plausible ordering without
        // checking permutations
        let (mut cfac, mut ncfac) = (Vec::new(), Vec::new());
        for f in new_mid.args() {
            if f.is_commutative() == Some(true) {
                cfac.push(f.clone());
                continue;
            }
            let (b, e) = f.as_base_exp();
            if e.is_Integer() {
                let n = e.p().as_i64().unwrap_or(0).max(0);
                ncfac.extend((0..n).map(|_| b.clone()));
            } else {
                ncfac.push(f.clone());
            }
        }
        let pre_mid = ops::mul(&ops::mul(&g, &mul(cfac)), &l);
        let target = pemexpand(&ops::div(&expr, &c));
        let found = first_ordering(&ncfac, &mut Vec::new(), &mut |order| {
            let ok = ops::mul(&ops::mul(&pre_mid, &mul(order)), &r);
            (pemexpand(&ok) == target).then_some(ok)
        });
        if let Some(ok) = found {
            return keep_coeff(&c, &ok, true, false);
        }
    }
    // mid was an Add that didn't factor successfully
    keep_coeff(&c, &ops::mul(&ops::mul(&outside, &mid), &r), true, false)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::exprtools::factor_nc;
    use crate::testing::parse;

    pub(crate) fn a_common_power_is_taken_out() {
        let n = "Symbol('n', commutative=False)";
        let m = "Symbol('m', commutative=False)";
        let e = parse(&format!(
            "Add(Mul(Pow({n}, Integer(2)), {m}), Pow({n}, Integer(3)))"
        ));
        let mut terms: Vec<Term> = e.args().iter().map(|a| a.args_cnc(true)).collect();
        let l = take_common(&mut terms, End::Front).expect("a power");
        assert_eq!(l, parse(&format!("Pow({n}, Integer(2))")));
        assert_eq!(factor_nc(&parse(n)), parse(n));
    }
}
