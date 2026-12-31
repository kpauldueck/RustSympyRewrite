//! `powsimp` and `powdenest`, ported from `sympy/simplify/powsimp.py`.
//!
//! | Rust | Python |
//! |---|---|
//! | [`powsimp_with`] | `powsimp(expr, deep, combine, force, measure)` |
//! | [`powsimp`] | `powsimp(expr, combine=..)` |
//! | [`powdenest_with`] | `powdenest(eq, force, polar)` |
//! | [`powdenest`] | `powdenest(eq)` |
//! | `denest_pow` | `_denest_pow` |

use rsympy_num::InOrder;
use std::sync::LazyLock;

use rsympy_num::Int;

use crate::basic::SubsArgs;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_log;
use crate::expr::Expr;
use crate::exprtools::py_lt;
use crate::functions::call;
use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
use crate::generated::ClassId as C;
use crate::mul::{keep_coeff, rational_multiplicity};
use crate::numbers::{equal_valued, s};
use crate::ops;
use crate::power::{pow, pow_with};
use crate::py::PyDict;
use crate::simplify::logcombine;
use crate::simptools::{coeff_isneg, count_ops};

/// `_y`: `Dummy('y')`, made once when SymPy imports powsimp. Its index only
/// has to differ from every other Dummy's.
static Y: LazyLock<Expr> =
    LazyLock::new(|| crate::symbol::dummy_with_index("y", i64::MAX as u64, &[]));

/// The `combine` argument of `powsimp`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Combine {
    #[default]
    All,
    Base,
    Exp,
}

/// The `measure` argument of `powsimp`: how complex a base is. Its argument
/// is the pair `(b, q)` of a base and the denominator of its exponent.
pub type Measure<'a> = &'a dyn Fn(&Expr, &Expr) -> i64;

/// The keyword arguments of `powsimp`; `measure: None` is `count_ops`.
#[derive(Clone, Copy, Default)]
pub struct PowsimpOptions<'a> {
    pub deep: bool,
    pub combine: Combine,
    pub force: bool,
    pub measure: Option<Measure<'a>>,
}

impl PowsimpOptions<'_> {
    /// `recurse(.., combine=combine)`.
    fn combine(self, combine: Combine) -> Self {
        Self { combine, ..self }
    }

    fn shallow(self) -> Self {
        Self {
            deep: false,
            ..self
        }
    }
}

/// `isinstance(e, exp)`: also true for a Pow with the base E.
fn is_exp(e: &Expr) -> bool {
    e.is_cls(C::Exp) || (e.is_cls(C::Pow) && e.arg(0).is_cls(C::Exp1))
}

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

/// `powdenest(eq, polar=True)`.
pub fn powdenest_polar(eq: &Expr) -> Expr {
    use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
    let (eq, rep) = polarify(eq, true, false);
    unpolarify_subs(&powdenest(&unpolarify(&eq, true)), rep.unwrap_or_default())
}

/// `powdenest(eq)`.
pub fn powdenest(eq: &Expr) -> Expr {
    let new = powsimp(eq, Combine::All);
    let filter = |m: &Expr| m.is_Pow() || is_exp(m);
    crate::basic::xreplace_with(
        &new,
        &crate::basic::Transform {
            transform: &denest_pow,
            filter: &filter,
        },
    )
}

/// `powdenest(eq, force=force, polar=polar)`. With `force`, symbols whose
/// sign is unknown count as positive; with `polar`, the simplification is
/// done on the Riemann surface of the logarithm.
pub fn powdenest_with(eq: &Expr, force: bool, polar: bool) -> Expr {
    if force {
        let mut reps = Vec::new();
        for p in eq.atoms_where(|e| e.is_Pow() || is_exp(e)) {
            // (the base of an exp is E)
            if p.is_Pow()
                && (p.arg(0).is_Pow() || is_exp(p.arg(0)))
                && let (ok, dp) = denest_forced(p.arg(0), p.arg(1).clone())
                && ok != Some(false)
            {
                reps.push((p, dp));
            }
        }
        // (the answers for all orders of the set that SymPy iterates)
        let mut answers = subs_in_all_orders(eq, &reps).into_iter().map(|eq| {
            let (eq, reps) = crate::simplify::posify(&eq);
            powdenest_with(&eq, false, polar).xreplace(&reps)
        });
        let first = answers.next().expect("one order at least");
        if !answers.all(|a| a == first) {
            not_ported("powdenest(force=True): the order of a set of powers");
        }
        return first;
    }
    if polar {
        let (eq, rep) = polarify(eq, true, false);
        let new = powdenest(&unpolarify(&eq, true));
        return unpolarify_subs(&new, rep.unwrap_or_default());
    }
    powdenest(eq)
}

/// The different values of `eq.subs(reps)` for pairs that SymPy collects from
/// a set, whose order is that of the hash seed.
fn subs_in_all_orders(eq: &Expr, reps: &[(Expr, Expr)]) -> Vec<Expr> {
    if reps.len() > 5 {
        not_ported("powdenest(force=True): the order of a large set of powers");
    }
    let mut orders: Vec<Vec<(Expr, Expr)>> = vec![vec![]];
    for rep in reps {
        let longer = |v: &Vec<(Expr, Expr)>, i: usize| {
            let mut v = v.clone();
            v.insert(i, rep.clone());
            v
        };
        orders = orders
            .iter()
            .flat_map(|v| (0..=v.len()).map(|i| longer(v, i)).collect::<Vec<_>>())
            .collect();
    }
    let mut out: Vec<Expr> = Vec::new();
    for reps in orders {
        let new = crate::basic::subs(eq, SubsArgs::Sequence(reps), false);
        if !out.contains(&new) {
            out.push(new);
        }
    }
    out
}

/// `_denest(b, e)` in `powdenest`: whether the innermost base is positive,
/// and that base with the product of all exponents.
fn denest_forced(b: &Expr, e: Expr) -> (Option<bool>, Expr) {
    let base = match b.cls() {
        C::Pow => b.arg(0).clone(),
        C::Exp => s::exp1(),
        _ => return (b.is_positive(), pow_with(b, &e, false)),
    };
    denest_forced(&base, ops::mul(exponent_of(b), &e))
}

/// `powsimp(expr, combine=combine)`.
pub fn powsimp(expr: &Expr, combine: Combine) -> Expr {
    powsimp_with(expr, PowsimpOptions::default().combine(combine))
}

/// `powsimp(expr, deep=True, combine='exp')`.
pub fn powsimp_deep_exp(expr: &Expr) -> Expr {
    let options = PowsimpOptions {
        deep: true,
        combine: Combine::Exp,
        ..Default::default()
    };
    powsimp_with(expr, options)
}

/// `powsimp(expr, deep, combine, force, measure)`: combines powers with
/// similar bases and exponents.
pub fn powsimp_with(expr: &Expr, options: PowsimpOptions<'_>) -> Expr {
    if expr.is_Atom() {
        return expr.clone();
    }
    if expr.is_cls(C::ExpPolar) && (expr.arg(0).is_cls(C::Zero) || expr.arg(0).is_cls(C::One)) {
        return expr.clone();
    }
    // (its bases differ, and none is the inverse or the negative of another)
    if (options.combine == Combine::Exp || expr.is_Pow()) && crate::expand::is_monomial(expr) {
        return expr.clone();
    }
    let y = &*Y;
    let mut expr = expr.clone();
    if options.deep || expr.is_Add() || expr.is_Mul() && !expr.args().contains(y) {
        let args = expr.args().iter();
        expr = expr.func(args.map(|w| powsimp_with(w, options)).collect());
    }
    if expr.is_Pow() {
        return ops::div(&powsimp_with(&ops::mul(&expr, y), options.shallow()), y);
    }
    if !expr.is_Mul() {
        return expr;
    }
    match options.combine {
        Combine::All | Combine::Exp => combine_exponents(&expr, options),
        Combine::Base => combine_bases(&expr, options),
    }
}

/// `d[k] += v` for a dict that may not have the key.
fn add_to(d: &mut PyDict<Expr, Expr>, k: Expr, v: &Expr) {
    let new = match d.get(&k) {
        Some(old) => ops::add(old, v),
        None => v.clone(),
    };
    d.insert(k, new);
}

/// The part of `powsimp` for a Mul with `combine='all'` or `'exp'`.
fn combine_exponents(expr: &Expr, options: PowsimpOptions<'_>) -> Expr {
    // Collect base/exp data, while maintaining order in the
    // non-commutative parts of the product
    let mut lists: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut nc_part: Vec<Expr> = Vec::new();
    let mut coeff = s::one();
    for term in expr.args() {
        if term.is_Rational() {
            coeff = ops::mul(&coeff, term);
            continue;
        }
        let term = if term.is_Pow() {
            denest_pow(term)
        } else {
            term.clone()
        };
        if yes(term.is_commutative()) {
            let (mut b, mut e) = term.as_base_exp();
            if options.deep {
                b = powsimp_with(&b, options);
                e = powsimp_with(&e, options);
            }
            if b.is_Pow() || is_exp(&b) {
                // don't let smthg like sqrt(x**a) split into x**a, 1/2
                // or else it will be joined as x**(a/2) later
                b = ops::pow(&b, &e);
                e = s::one();
            }
            lists.setdefault_with(b, Vec::new).push(e);
        } else {
            // This is the logic that combines exponents for equal,
            // but non-commutative bases: A**x*A**y == A**(x+y).
            if let Some(last) = nc_part.last_mut() {
                let (b1, e1) = last.as_base_exp();
                let (b2, e2) = term.as_base_exp();
                if b1 == b2 && yes(e1.is_commutative()) && yes(e2.is_commutative()) {
                    *last = pow(&b1, &crate::add::add(vec![e1, e2]));
                    continue;
                }
            }
            nc_part.push(term);
        }
    }

    // add up exponents of common bases
    let mut c_powers: PyDict<Expr, Expr> = PyDict::new();
    for b in lists.keys() {
        c_powers.insert(b.clone(), s::zero());
    }
    for (b, mut e) in ordered_items(&lists) {
        // allow 2**x/4 -> 2**(x - 2); don't do this when b and e are
        // Numbers since autoevaluation will undo it
        if b.truthy()
            && b.is_Rational()
            && !e.iter().all(|ei| ei.is_Number())
            && !coeff.is_cls(C::One)
            && !b.is_cls(C::One)
            && !b.is_cls(C::NegativeOne)
        {
            let m = rational_multiplicity(&rational_abs(&b), &rational_abs(&coeff));
            if !m.is_zero() {
                let m = Expr::integer(m);
                coeff = ops::div(&coeff, &ops::pow(&b, &m));
                e.push(m);
            }
        }
        c_powers.insert(b, crate::add::add(e));
    }
    if !coeff.is_cls(C::One) {
        add_to(&mut c_powers, coeff, &s::one());
    }

    let items = |d: &PyDict<Expr, Expr>| -> Vec<(Expr, Expr)> {
        d.iter().map(|(b, e)| (b.clone(), e.clone())).collect()
    };

    // check for base and inverted base pairs
    let mut skip: Vec<Expr> = Vec::new(); // skip if we already saw them
    for (b, e) in items(&c_powers) {
        if skip.contains(&b) {
            continue;
        }
        if yes(b.is_positive()) || yes(b.is_polar()) {
            let binv = ops::div(&s::one(), &b);
            // Special case for float 1
            if b.is_Float() && equal_valued(&b, &s::one()) {
                c_powers.insert(b, s::one());
                continue;
            }
            if b != binv && c_powers.contains_key(&binv) {
                if b.as_numer_denom().0.is_cls(C::One) {
                    c_powers.remove(&b);
                    add_to(&mut c_powers, binv, &ops::neg(&e));
                } else {
                    let e = c_powers.remove(&binv).expect("just seen");
                    skip.push(binv);
                    add_to(&mut c_powers, b, &ops::neg(&e));
                }
            }
        }
    }

    // check for base and negated base pairs
    for (b, e) in items(&c_powers) {
        if !(b.is_Symbol() || b.is_Add()) {
            continue;
        }
        let nb = ops::neg(&b);
        if c_powers.contains_key(&nb)
            && c_powers.contains_key(&b)
            && (b.is_positive().is_some() || yes(e.is_integer()))
        {
            let mut e = e;
            if yes(e.is_integer()) || yes(b.is_negative()) {
                let v = c_powers.remove(&b).expect("just seen");
                add_to(&mut c_powers, nb, &v);
            } else {
                // (-b).is_positive so use its e
                e = c_powers.remove(&nb).expect("just seen");
                add_to(&mut c_powers, b, &e);
            }
            add_to(&mut c_powers, s::negative_one(), &e);
        }
    }

    // filter c_powers and convert to a list
    let mut c_powers = items(&c_powers);
    c_powers.retain(|(_, e)| e.truthy());
    let c_powers = join_radicals(c_powers, options.measure);

    // rebuild the expression
    let newexpr = expr.func(c_powers.iter().map(|(b, e)| pow(b, e)).collect());
    if options.combine == Combine::Exp {
        return expr.func(vec![newexpr, expr.func(nc_part)]);
    }
    let base = options.combine(Combine::Base);
    ops::mul(
        &powsimp_with(&expr.func(nc_part), base),
        &powsimp_with(&newexpr, base),
    )
}

/// `ordered(iter(c_powers.items()))`: each item sorts like the tuple of its
/// base and its list of exponents.
fn ordered_items(d: &PyDict<Expr, Vec<Expr>>) -> Vec<(Expr, Vec<Expr>)> {
    let tuple = |args: Vec<Expr>| crate::construct::raw(C::Tuple, args);
    crate::compare::ordered(
        d.iter()
            .map(|(b, e)| tuple(vec![b.clone(), tuple(e.clone())]))
            .collect(),
    )
    .iter()
    .map(|t| (t.arg(0).clone(), t.arg(1).args().to_vec()))
    .collect()
}

fn rational_abs(r: &Expr) -> Expr {
    if r.p().is_negative() {
        ops::neg(r)
    } else {
        r.clone()
    }
}

/// `(b**s, c.q)`: a base whose exponent has the denominator `c.q`.
type Key = (Expr, Expr);

/// `bkey(b, e)`: `(b**s, c.q), c.p` where `e -> c*s`.
fn bkey(b: &Expr, e: &Expr) -> (Key, Expr) {
    let (p, q) = (
        |e: &Expr| Expr::integer(e.p()),
        |e: &Expr| Expr::integer(e.q()),
    );
    if e.is_Integer() {
        ((b.clone(), s::one()), e.clone())
    } else if e.is_Rational() {
        ((b.clone(), q(e)), p(e))
    } else {
        let (c, m) = e.as_coeff_Mul(true);
        if c.is_cls(C::One) {
            ((ops::pow(b, e), s::one()), s::one())
        } else if yes(m.is_integer()) {
            ((b.clone(), q(&c)), ops::mul(&m, &p(&c)))
        } else {
            ((ops::pow(b, &m), q(&c)), p(&c))
        }
    }
}

/// `bkey(b)`, with the exponent from `as_base_exp()`.
fn bkey_of(b: &Expr) -> (Key, Expr) {
    let (b, e) = b.as_base_exp();
    bkey(&b, &e)
}

/// `ratq(x)`: the denominator of the exponent of `x` as it appears in the
/// key.
fn ratq(x: &Expr) -> Int {
    bkey_of(x).0.1.p()
}

/// `common_b[k] += v` where a missing key is a KeyError.
fn update_count(common_b: &mut PyDict<Key, Expr>, k: &Key, f: impl FnOnce(&Expr) -> Expr) {
    match common_b.get_mut(k) {
        Some(v) => *v = f(v),
        None => raise(ErrorKind::KeyError, format!("({}, {})", k.0, k.1)),
    }
}

/// `update(b)`: Decide what to do with base, b. If its exponent is now an
/// integer multiple of the Rational denominator, then remove it and put the
/// factors of its base in the common_b dictionary or update the existing
/// bases if necessary. If it has been zeroed out, simply remove the base.
fn update(b: &Key, common_b: &mut PyDict<Key, Expr>, bases: &mut Vec<Key>) {
    let Some(count) = common_b.get(b) else {
        raise(ErrorKind::KeyError, format!("({}, {})", b.0, b.1));
    };
    let newe = ops::floordiv(count, &b.1);
    let r = ops::rem(count, &b.1);
    if r.truthy() {
        return;
    }
    common_b.remove(b);
    if newe.truthy() {
        for m in ops::pow(&b.0, &newe).mul_args() {
            let (b, e) = bkey_of(&m);
            let old = common_b.setdefault_with(b.clone(), s::zero);
            *old = ops::add(old, &e);
            if !b.1.is_cls(C::One) {
                bases.push(b);
            }
        }
    }
}

/// Checks for Mul bases of Rational powers that can be combined with
/// separated bases, e.g. `x*sqrt(x*y)*sqrt(x*sqrt(x*y))` ->
/// `(x*sqrt(x*y))**(3/2)`.
fn join_radicals(c_powers: Vec<(Expr, Expr)>, measure: Option<Measure<'_>>) -> Vec<(Expr, Expr)> {
    // assemble a dictionary of the factors having a Rational power
    let mut common_b: PyDict<Key, Expr> = PyDict::new();
    let mut done: Vec<(Expr, Expr)> = Vec::new();
    let mut bases: Vec<Key> = Vec::new();
    for (b, e) in &c_powers {
        let (b, e) = bkey(b, e);
        let new = match common_b.get(&b) {
            Some(old) => ops::add(old, &e),
            None => e,
        };
        common_b.insert(b.clone(), new);
        if !b.1.is_cls(C::One) && b.0.is_Mul() {
            bases.push(b);
        }
    }
    if bases.len() > 1 {
        // this makes tie-breaking canonical
        let tuple = |k: &Key| crate::construct::raw(C::Tuple, vec![k.0.clone(), k.1.clone()]);
        let key = |t: &Expr| crate::compare::default_sort_key(t, None);
        bases = crate::compare::ordered_with(bases.iter().map(tuple).collect(), &[&key], false)
            .iter()
            .map(|t| (t.arg(0).clone(), t.arg(1).clone()))
            .collect();
        // handle longest first
        let measure = measure.unwrap_or(&|b, q| count_ops(b) + count_ops(q));
        bases.in_order_by_key(|k| std::cmp::Reverse(measure(&k.0, &k.1)));
    }
    // (`update` can append to the list that is being iterated)
    let mut index = 0;
    while index < bases.len() {
        let base = bases[index].clone();
        index += 1;
        if !common_b.contains_key(&base) {
            // it may have been removed already
            continue;
        }
        let (mut b, exponent) = base.clone();
        let mut last = false; // True when no factor of base is a radical
        let mut qlcm = Int::ONE; // the lcm of the radical denominators
        loop {
            let bstart = b.clone();
            let qstart = qlcm.clone();

            let mut bb: Vec<Key> = Vec::new(); // list of factors
            let mut ee: Vec<(Expr, Expr)> = Vec::new(); // (factor's expo. and it's current value in common_b)
            for bi in b.mul_args() {
                let (bib, bie) = bkey_of(&bi);
                match common_b.get(&bib) {
                    Some(count) if !py_lt(count, &bie) => ee.push((bie, count.clone())),
                    _ => {
                        ee.clear(); // failed
                        bb.clear();
                        break;
                    }
                }
                bb.push(bib);
            }
            if !ee.is_empty() {
                // find the number of integral extractions possible
                // e.g. [(1, 2), (2, 2)] -> min(2/1, 2/2) -> 1
                let mut min1 = Some(ops::floordiv(&ee[0].1, &ee[0].0));
                for (bie, count) in &ee[1..] {
                    let rat = ops::floordiv(count, bie);
                    if py_lt(&rat, &s::one()) {
                        min1 = None;
                        break;
                    }
                    // min(min1, rat)
                    if min1.as_ref().is_some_and(|m| py_lt(&rat, m)) {
                        min1 = Some(rat);
                    }
                }
                if let Some(min1) = min1 {
                    // update base factor counts
                    // e.g. if ee = [(2, 5), (3, 6)] then min1 = 2
                    // and the new base counts will be 5-2*2 and 6-2*3
                    for (key, (bie, _)) in bb.iter().zip(&ee) {
                        update_count(&mut common_b, key, |v| ops::sub(v, &ops::mul(&min1, bie)));
                        update(key, &mut common_b, &mut bases);
                    }
                    // update the count of the base
                    // e.g. x**2*y*sqrt(x*sqrt(y)) the count of x*sqrt(y)
                    // will increase by 4 to give bkey (x*sqrt(y), 2, 5)
                    let more =
                        ops::mul(&ops::mul(&min1, &Expr::integer(qstart.clone())), &exponent);
                    update_count(&mut common_b, &base, |v| ops::add(v, &more));
                }
            }
            if last // no more radicals in base
                || common_b.len() == 1 // nothing left to join with
                // no rad's in common_b
                || common_b.keys().all(|k| k.1.is_cls(C::One))
            {
                break;
            }
            // see what we can exponentiate base by to remove any radicals
            // so we know what to search for
            // e.g. if base were x**(1/2)*y**(1/3) then we should
            // exponentiate by 6 and look for powers of x and y in the ratio
            // of 2 to 3
            qlcm = bstart
                .mul_args()
                .iter()
                .fold(Int::ONE, |acc, bi| acc.lcm(&ratq(bi)));
            if qlcm.is_one() {
                break; // we are done
            }
            b = ops::pow(&bstart, &Expr::integer(qlcm.clone()));
            qlcm = &qlcm * &qstart;
            if b.mul_args().iter().all(|bi| ratq(bi).is_one()) {
                last = true; // we are going to be done after this next pass
            }
        }
        // this base no longer can find anything to join with and
        // since it was longer than any other we are done with it
        let Some(count) = common_b.remove(&base) else {
            raise(ErrorKind::KeyError, format!("({}, {})", base.0, base.1));
        };
        let (b, q) = base;
        done.push((b, ops::mul(&count, &Expr::rational(1, q.p()))));
    }

    // update c_powers and get ready to continue with powsimp
    // there may be terms still in common_b that were bases that were
    // identified as needing processing, so remove those, too
    for ((b, q), e) in common_b.iter() {
        let radical = !q.is_cls(C::One);
        let b = if (b.is_Pow() || is_exp(b)) && radical && !exponent_of(b).is_Rational() {
            let (b, be) = b.as_base_exp();
            ops::pow(&b, &ops::div(&be, q))
        } else {
            // root(b, q)
            pow(b, &ops::div(&s::one(), q))
        };
        done.push((b, e.clone()));
    }
    let check = done.len();
    let c_powers: PyDict<Expr, Expr> = done.into_iter().collect();
    if c_powers.len() != check {
        raise(ErrorKind::AssertionError, "");
    }
    c_powers.into_iter().collect()
}

/// `b.exp` of a Pow or an exp.
fn exponent_of(b: &Expr) -> &Expr {
    b.arg(b.args().len() - 1)
}

/// `_terms(e)`: the number of terms of this expression when multiplied out,
/// assuming no joining of terms.
fn terms(e: &Expr) -> usize {
    if e.is_Add() {
        e.args().iter().map(terms).sum()
    } else if e.is_Mul() {
        e.args().iter().map(terms).product()
    } else {
        1
    }
}

/// The part of `powsimp` for a Mul with `combine='base'`.
fn combine_bases(expr: &Expr, options: PowsimpOptions<'_>) -> Expr {
    // Build c_powers and nc_part.  These must both be lists not
    // dicts because exp's are not combined.
    let mut c_powers: Vec<(Expr, Expr)> = Vec::new();
    let mut nc_part: Vec<Expr> = Vec::new();
    for term in expr.args() {
        if yes(term.is_commutative()) {
            c_powers.push(term.as_base_exp());
        } else {
            nc_part.push(term.clone());
        }
    }

    // Pull out numerical coefficients from exponent if assumptions allow
    // e.g., 2**(2*x) => 4**x
    for (b, e) in &mut c_powers {
        let (n, d) = b.as_numer_denom();
        let nonnegative = yes(n.is_nonnegative()) && yes(d.is_nonnegative());
        if !(nonnegative || yes(e.is_integer()) || options.force || yes(b.is_polar())) {
            continue;
        }
        let (exp_c, exp_t) = e.as_coeff_Mul(true);
        if !exp_c.is_cls(C::One) && !exp_t.is_cls(C::One) {
            *b = pow(b, &exp_c);
            *e = exp_t;
        }
    }

    // Combine bases whenever they have the same exponent and
    // assumptions allow
    // first gather the potential bases under the common exponent
    let mut c_exp: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for (mut b, mut e) in c_powers {
        if options.deep {
            e = powsimp_with(&e, options);
        }
        if e.is_Add() && (yes(b.is_positive()) || yes(e.is_integer())) {
            e = crate::exprtools::factor_terms(&e, false, false, false, true);
            if coeff_isneg(&e) {
                e = ops::neg(&e);
                b = ops::div(&s::one(), &b);
            }
        }
        c_exp.setdefault_with(e, Vec::new).push(b);
    }

    // Merge back in the results of the above to form a new product
    let mut c_powers: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for (e, bases) in c_exp.iter() {
        // calculate the new base for e
        let new_base = if let [base] = bases.as_slice() {
            base.clone()
        } else if yes(e.is_integer()) || options.force {
            expr.func(bases.clone())
        } else {
            // see which ones can be joined
            let mut unk: Vec<Expr> = Vec::new();
            let mut nonneg: Vec<Expr> = Vec::new();
            let mut neg: Vec<Expr> = Vec::new();
            for bi in bases {
                if yes(bi.is_negative()) {
                    neg.push(bi.clone());
                } else if yes(bi.is_nonnegative()) || yes(bi.is_polar()) {
                    // polar can be treated like non-negative
                    nonneg.push(bi.clone());
                } else {
                    unk.push(bi.clone());
                }
            }
            if unk.len() == 1 && neg.is_empty() || neg.len() == 1 && unk.is_empty() {
                // a single neg or a single unk can join the rest
                nonneg.append(&mut unk);
                nonneg.append(&mut neg);
            } else if !neg.is_empty() {
                // their negative signs cancel in groups of 2*q if we know
                // that e = p/q else we have to treat them as unknown
                let israt = e.is_Rational() || {
                    let (p, d) = e.as_numer_denom();
                    yes(p.is_integer()) && yes(d.is_integer())
                };
                if israt {
                    neg = neg.iter().map(ops::neg).collect();
                    unk.extend(vec![s::negative_one(); neg.len()]);
                } else {
                    unk.append(&mut neg);
                }
            }

            // these shouldn't be joined
            for b in unk {
                c_powers.setdefault_with(b, Vec::new).push(e.clone());
            }
            // here is a new joined base
            nonneg.append(&mut neg);
            let new_base = expr.func(nonneg);
            // if there are positive parts they will just get separated
            // again unless some change is made
            let expanded = crate::expand::expand_mul(&new_base, false);
            if expanded.add_args().len() < terms(&new_base) {
                crate::exprtools::factor_terms(&expanded, false, false, false, true)
            } else {
                new_base
            }
        };
        c_powers.setdefault_with(new_base, Vec::new).push(e.clone());
    }

    // break out the powers from c_powers now
    let mut c_part: Vec<Expr> = Vec::new();
    for (b, e) in c_powers.iter() {
        c_part.extend(e.iter().map(|ei| pow(b, ei)));
    }
    c_part.append(&mut nc_part);

    // we're done
    expr.func(c_part)
}

/// `_denest_pow(eq)`: denests powers.
fn denest_pow(eq: &Expr) -> Expr {
    let mut eq = eq.clone();
    let (mut b, mut e) = eq.as_base_exp();
    if (b.is_Pow() || is_exp(&b) && !e.is_cls(C::One))
        && let Some(new) = crate::power::eval_power_of(&b, &e)
    {
        eq = new;
        (b, e) = eq.as_base_exp();
    }

    // denest exp with log terms in exponent
    if b.is_cls(C::Exp1) && e.is_Mul() {
        let has_log = |ei: &&Expr| ei.add_args().iter().any(|ai| ai.is_cls(C::Log));
        let (logs, other): (Vec<&Expr>, Vec<&Expr>) = e.args().iter().partition(has_log);
        let product = |v: Vec<&Expr>| crate::mul::mul(v.into_iter().cloned().collect());
        let logs = logcombine(&product(logs), false);
        return pow(&call(C::Exp, vec![logs]), &product(other));
    }

    let (_, be) = b.as_base_exp();
    let proper_fraction = b.is_Rational() && !b.q().is_one();
    if be.is_cls(C::One) && !(b.is_Mul() || proper_fraction || yes(b.is_positive())) {
        return eq;
    }

    // denest eq which is either pos**e or Pow**e or Mul**e or
    // Mul(b1**e1, b2**e2)

    // handle polar numbers specially
    let mut polars: Vec<(Expr, Expr)> = Vec::new();
    let mut nonpolars: Vec<Expr> = Vec::new();
    for bb in b.mul_args() {
        if yes(bb.is_polar()) {
            polars.push(bb.as_base_exp());
        } else {
            nonpolars.push(bb);
        }
    }
    if !polars.is_empty() {
        let rest = |nonpolars| powdenest(&ops::pow(&crate::mul::mul(nonpolars), &e));
        if let [(pb, pe)] = polars.as_slice()
            && !pb.is_Mul()
        {
            return ops::mul(&pow(pb, &ops::mul(pe, &e)), &rest(nonpolars));
        }
        let joined = polars
            .iter()
            .map(|(bb, ee)| powdenest(&ops::pow(bb, &ops::mul(ee, &e))))
            .collect();
        return ops::mul(&crate::mul::mul(joined), &rest(nonpolars));
    }

    if let Some(n) = b.as_int() {
        // use log to see if there is a power here: expand_log(log(b)) is
        // c*log(base) for a perfect power (only positive integers get here)
        if let Some((base, c)) =
            crate::ctx::with_nt(|nt| rsympy_ntheory::perfect_power(nt, n)).filter(|_| *n > Int::ONE)
        {
            let c = Expr::integer(Int::from(c));
            return pow(&Expr::integer(base), &ops::mul(&e, &c));
        }
    }

    // if b is not a Mul or any factor is an atom then there is nothing to do
    if !b.is_Mul() || b.args().iter().any(Expr::is_Atom) {
        return eq;
    }

    // let log handle the case of the base of the argument being a Mul, e.g.
    // sqrt(x**(2*i)*y**(6*i)) -> x**i*y**(3**i) if x and y are positive; we
    // will take the log, expand it, and then factor out the common powers that
    // now appear as coefficient.
    let mut glogb = expand_log(&call(C::Log, vec![b.clone()]), true, false, false);
    if glogb.is_Add() {
        let args = glogb.args();
        let mut g = args[0].clone();
        for a in &args[1..] {
            g = nc_gcd(&g, a);
        }
        if !g.is_cls(C::One) {
            let (cg, rg) = g.as_coeff_Mul(false);
            let sum = crate::add::add(args.iter().map(|a| ops::div(a, &g)).collect());
            glogb = keep_coeff(&cg, &ops::mul(&rg, &sum), true, false);
        }
    }

    // now put the log back together again
    if glogb.is_cls(C::Log) || !glogb.is_Mul() {
        let Some(first) = glogb.args().first() else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        if first.is_Pow() || is_exp(first) {
            let glogb = denest_pow(first);
            let (base, exp) = match glogb.cls() {
                C::Pow => (glogb.arg(0).clone(), glogb.arg(1).clone()),
                C::Exp => (s::exp1(), glogb.arg(0).clone()),
                _ => raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'exp'", glogb.class_name()),
                ),
            };
            if ops::lt(&ops::abs(&exp), &s::one()).is_cls(C::BooleanTrue) {
                return pow(&base, &ops::mul(&exp, &e));
            }
        }
        return eq;
    }

    // the log(b) was a Mul so join any adds with logcombine
    let (adds, other): (Vec<&Expr>, Vec<&Expr>) = glogb.args().iter().partition(|a| a.is_Add());
    let product = |v: Vec<&Expr>| crate::mul::mul(v.into_iter().cloned().collect());
    let combined = logcombine(&product(adds), false);
    pow(
        &call(C::Exp, vec![combined]),
        &ops::mul(&e, &product(other)),
    )
}

/// `nc_gcd(aa, bb)` in `_denest_pow`: the common factors of two terms.
fn nc_gcd(aa: &Expr, bb: &Expr) -> Expr {
    let ((ca, ra), (cb, rb)) = (aa.as_coeff_Mul(false), bb.as_coeff_Mul(false));
    let c = crate::exprtools::polys_gcd(&ca, &cb).as_numer_denom().0;
    // args_cnc(cset=True)[0]
    let cset = |x: &Expr| {
        let c = x.args_cnc(true).0;
        if (1..c.len()).any(|i| c[..i].contains(&c[i])) {
            raise(ErrorKind::ValueError, "repeated commutative arguments");
        }
        c
    };
    let (a, b) = (cset(&ra), cset(&rb));
    let common = a.into_iter().filter(|x| b.contains(x)).collect();
    keep_coeff(&c, &crate::mul::mul(common), true, false)
}
