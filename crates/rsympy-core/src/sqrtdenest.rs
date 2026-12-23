//! `sympy.simplify.sqrtdenest`: denests square roots that contain other
//! square roots.
//!
//! | Rust | Python |
//! |---|---|
//! | [`sqrtdenest`] | `sqrtdenest(expr, max_iter)` |
//! | [`is_sqrt`], [`sqrt_depth`], [`is_algebraic`] | the same |
//! | [`subsets`] | `_subsets` |
//! | [`sqrt_match`] | `_sqrt_match` |
//! | [`sqrtdenest_rec`] | `_sqrtdenest_rec` |
//! | [`sqrt_symbolic_denest`] | `_sqrt_symbolic_denest` |
//! | [`sqrt_numeric_denest`] | `_sqrt_numeric_denest` |
//! | [`sqrt_biquadratic_denest`] | the same |
//! | `sqrtdenest0`, `sqrtdenest1`, `denester`, `sqrt_ratcomb` | `_sqrtdenest0`, ... |

use crate::add::add;
use crate::compare::{SortKey, default_sort_key, key_lt, sorted_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, mexpand};
use crate::expr::Expr;
use crate::exprtools::{py_le, py_lt};
use crate::facts::Fact;
use crate::functions::{Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::radsimp::{rad_rationalize, radsimp, split_surds, sqrt};
use crate::simptools::count_ops;

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

fn square(e: &Expr) -> Expr {
    ops::pow(e, &int(2))
}

/// `radsimp(e)`.
fn radsimp_default(e: &Expr) -> Expr {
    radsimp(e, true, 4)
}

/// `root(e, 4)`.
fn fourth_root(e: &Expr) -> Expr {
    crate::functions::misc::root(e, &int(4), &s::zero(), None)
}

/// `is_sqrt(expr)`: whether `expr` is a power with the exponent 1/2 or -1/2.
pub fn is_sqrt(expr: &Expr) -> bool {
    expr.is_Pow() && expr.arg(1).is_Rational() && ops::abs(expr.arg(1)).is_cls(C::Half)
}

/// `sqrt_depth(p)`: the maximum depth of any square root argument of `p`.
pub fn sqrt_depth(p: &Expr) -> i64 {
    if p.is_cls(C::ImaginaryUnit) {
        1
    } else if p.is_Atom() {
        0
    } else if p.is_Add() || p.is_Mul() {
        let depths = p.args().iter().map(sqrt_depth);
        depths.max().unwrap_or_else(|| {
            raise(ErrorKind::ValueError, "max() iterable argument is empty");
        })
    } else if is_sqrt(p) {
        sqrt_depth(p.arg(0)) + 1
    } else {
        0
    }
}

/// `is_algebraic(p)`: whether `p` is made of only Rationals or square roots
/// of Rationals and algebraic operations.
pub fn is_algebraic(p: &Expr) -> bool {
    if p.is_Rational() {
        true
    } else if p.is_Atom() {
        false
    } else if is_sqrt(p) || p.is_Pow() && p.arg(1).is_Integer() {
        is_algebraic(p.arg(0))
    } else if p.is_Add() || p.is_Mul() {
        p.args().iter().all(is_algebraic)
    } else {
        false
    }
}

/// `_subsets(n)`: all subsets of `(0, 1, ..., n-1)` except the empty set, as
/// lists of flags, so that the case of the fourth root is treated last.
pub fn subsets(n: usize) -> Vec<Vec<bool>> {
    if n == 0 {
        // _subsets(n - 1) never ends
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    // (bit i of the number is item i)
    (1..1_u64 << n)
        .map(|bits| (0..n).map(|i| bits >> i & 1 == 1).collect())
        .collect()
}

/// `sqrtdenest(expr, max_iter)`: denests the square roots in `expr` that
/// contain other square roots if possible. SymPy's default for `max_iter`
/// is 3.
pub fn sqrtdenest(expr: &Expr, max_iter: usize) -> Expr {
    let mut expr = expand_mul(expr, true);
    for _ in 0..max_iter {
        let z = sqrtdenest0(&expr);
        if expr == z {
            return expr;
        }
        expr = z;
    }
    expr
}

/// `[a, b, r]`, what [`sqrt_match`] finds.
#[derive(Clone, Debug)]
pub struct SqrtMatch {
    pub a: Expr,
    pub b: Expr,
    pub r: Expr,
}

/// `_sqrt_match(p)`: `[a, b, r]` for `p.match(a + b*sqrt(r))` where, in
/// addition to matching, `sqrt(r)` also has then maximal `sqrt_depth` among
/// addends of `p`; `None` for SymPy's `[]`.
pub fn sqrt_match(p: &Expr) -> Option<SqrtMatch> {
    let p = mexpand(p);
    if p.is_Number() {
        let (b, r) = (s::zero(), s::zero());
        return Some(SqrtMatch { a: p, b, r });
    }
    if !p.is_Add() {
        let (b, r) = p.as_coeff_Mul(false);
        return is_sqrt(&r).then(|| SqrtMatch {
            a: s::zero(),
            b,
            r: square(&r),
        });
    }

    let mut pargs = p.args().to_vec();
    sorted_default(&mut pargs);
    let positive_square = |x: &Expr| {
        let sq = square(x);
        sq.is_Rational() && yes(sq.is_positive())
    };
    if pargs.iter().all(positive_square) {
        let (r, b, a) = split_surds(&p);
        return Some(SqrtMatch { a, b, r });
    }
    // to make the process canonical, the argument is included in the tuple
    // so when the max is selected, it will be the largest arg having a
    // given depth
    let key = |i: usize, x: &Expr| -> SortKey {
        let item = vec![int(sqrt_depth(x)), x.clone(), int(i as i64)];
        default_sort_key(&crate::construct::raw(C::Tuple, item), None)
    };
    let mut largest = 0;
    let mut largest_key = key(0, &pargs[0]);
    for (i, x) in pargs.iter().enumerate().skip(1) {
        let k = key(i, x);
        if key_lt(&largest_key, &k) {
            (largest, largest_key) = (i, k);
        }
    }
    // select r
    let mut r = pargs.remove(largest);
    let depth = sqrt_depth(&r);
    if depth == 0 {
        return None;
    }
    let mut b = s::one();
    if r.is_Mul() {
        let args = r.args().iter().cloned();
        let (bv, rv): (Vec<Expr>, Vec<Expr>) = args.partition(|x| sqrt_depth(x) < depth);
        b = crate::mul::from_args(bv, None);
        r = crate::mul::from_args(rv, None);
    }
    // collect terms containing r
    let mut a1 = Vec::new();
    let mut b1 = vec![b];
    for x in pargs {
        if sqrt_depth(&x) < depth {
            a1.push(x);
        } else if x == r {
            b1.push(s::one());
        } else if let Some(i) = x.args().iter().position(|xi| x.is_Mul() && *xi == r) {
            let mut args = x.args().to_vec();
            args.remove(i);
            b1.push(mul(args));
        } else {
            a1.push(x);
        }
    }
    Some(SqrtMatch {
        a: add(a1),
        b: add(b1),
        r: square(&r),
    })
}

/// `SqrtdenestStopIteration`: [`sqrtdenest_rec`] found no denesting.
#[derive(Debug)]
pub struct StopDenesting;

/// `_sqrtdenest0(expr)`: `expr` after denesting its arguments.
fn sqrtdenest0(expr: &Expr) -> Expr {
    if is_sqrt(expr) {
        let (n, d) = expr.as_numer_denom();
        if !d.is_cls(C::One) {
            return ops::div(&sqrtdenest0(&n), &sqrtdenest0(&d));
        }
        // n is a square root
        if !n.is_Pow() {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'base'", n.class_name()),
            );
        }
        if !n.arg(0).is_Add() {
            return sqrtdenest1(expr, true);
        }
        let mut args = n.arg(0).args().to_vec();
        sorted_default(&mut args);
        if args.len() > 2
            && args.iter().all(|x| square(x).is_Integer())
            && let Ok(z) = sqrtdenest_rec(&n)
        {
            return z;
        }
        let base = add(args.iter().map(sqrtdenest0).collect());
        return sqrtdenest1(&sqrt(&mexpand(&base)), true);
    }

    if expr.is_Add() {
        let (cs, args): (Vec<Expr>, Vec<Expr>) =
            expr.args().iter().map(|a| a.as_coeff_Mul(false)).unzip();
        if cs.iter().all(Expr::is_Rational) && args.iter().all(is_sqrt) {
            return sqrt_ratcomb(cs, args);
        }
    }

    if expr.is_a(Tag::Expr) && !expr.args().is_empty() {
        return expr.func(expr.args().iter().map(sqrtdenest0).collect());
    }
    expr.clone()
}

/// `a*sqrt(g), b`, the larger first, for `split_surds(expr)`.
fn ordered_surds(expr: &Expr) -> (Expr, Expr) {
    let (g, a, b) = split_surds(expr);
    let a = ops::mul(&a, &sqrt(&g));
    if py_lt(&a, &b) { (b, a) } else { (a, b) }
}

/// `x/sqrt(2) + num/(den*sqrt(2))`.
fn half_sum(x: &Expr, num: &Expr, den: &Expr) -> Expr {
    let r2 = sqrt(&int(2));
    ops::add(&ops::div(x, &r2), &ops::div(num, &ops::mul(den, &r2)))
}

/// `_sqrtdenest_rec(expr)`: denests the square root of three or more surds.
///
/// Algorithm: the radicand is in the extension `Q_m =
/// Q(sqrt(r_1),..,sqrt(r_k))`; split it as `a + b*sqrt(r_k)`, where `a` and
/// `b` are on `Q_(m-1) = Q(sqrt(r_1),..,sqrt(r_(k-1)))`; then `a**2 -
/// b**2*r_k` is on `Q_(m-1)`; denest `sqrt(a**2 - b**2*r_k)` and so on.
pub fn sqrtdenest_rec(expr: &Expr) -> Result<Expr, StopDenesting> {
    if !expr.is_Pow() {
        return Ok(sqrtdenest(expr, 3));
    }
    let base = expr.arg(0);
    if py_lt(base, &s::zero()) {
        let z = sqrtdenest_rec(&sqrt(&ops::neg(base)))?;
        return Ok(ops::mul(&sqrt(&s::negative_one()), &z));
    }
    let (a, b) = ordered_surds(base);
    let c2 = mexpand(&ops::sub(&square(&a), &square(&b)));
    let c = if c2.args().len() > 2 {
        let (a1, b1) = ordered_surds(&c2);
        let c2_1 = mexpand(&ops::sub(&square(&a1), &square(&b1)));
        let c_1 = sqrtdenest_rec(&sqrt(&c2_1))?;
        let d_1 = sqrtdenest_rec(&sqrt(&ops::add(&a1, &c_1)))?;
        let (num, den) = rad_rationalize(&b1, &d_1);
        mexpand(&half_sum(&d_1, &num, &den))
    } else {
        sqrtdenest1(&sqrt(&c2), true)
    };

    if sqrt_depth(&c) > 1 {
        return Err(StopDenesting);
    }
    let ac = ops::add(&a, &c);
    if ac.args().len() >= expr.args().len() && count_ops(&ac) >= count_ops(base) {
        return Err(StopDenesting);
    }
    let d = sqrtdenest(&sqrt(&ac), 3);
    if sqrt_depth(&d) > 1 {
        return Err(StopDenesting);
    }
    let (num, den) = rad_rationalize(&b, &d);
    Ok(mexpand(&radsimp_default(&half_sum(&d, &num, &den))))
}

/// `_sqrtdenest1(expr, denester)`: `expr` after denesting with simpler
/// methods or, that failing, using the denester.
fn sqrtdenest1(expr: &Expr, use_denester: bool) -> Expr {
    if !is_sqrt(expr) || expr.arg(0).is_Atom() {
        return expr.clone();
    }
    let Some(SqrtMatch { a, b, r }) = sqrt_match(expr.arg(0)) else {
        return expr.clone();
    };

    // try a quick numeric denesting
    let d2 = mexpand(&ops::sub(&square(&a), &ops::mul(&square(&b), &r)));
    if d2.is_Rational() {
        if yes(d2.is_positive()) {
            if let Some(z) = sqrt_numeric_denest(&a, &b, &r, &d2) {
                return z;
            }
        } else {
            // fourth root case
            // sqrtdenest(sqrt(3 + 2*sqrt(3))) =
            // sqrt(2)*3**(1/4)/2 + sqrt(2)*3**(3/4)/2
            let dr2 = mexpand(&ops::mul(&ops::neg(&d2), &r));
            if sqrt(&dr2).is_Rational()
                && let Some(z) = sqrt_numeric_denest(&mexpand(&ops::mul(&b, &r)), &a, &r, &dr2)
            {
                return ops::div(&z, &fourth_root(&r));
            }
        }
    } else if let Some(z) = sqrt_symbolic_denest(&a, &b, &r) {
        return z;
    }

    if !use_denester || !is_algebraic(expr) {
        return expr.clone();
    }

    if let Some(res) = sqrt_biquadratic_denest(expr, &a, &b, &r, &d2)
        && res.truthy()
    {
        return res;
    }

    // now call to the denester
    let mut state = Denester {
        first: Some(FirstCall { a, b, r, d2 }),
        failed: false,
        max_depth_level: sqrt_depth(expr),
    };
    let found = state.denest(&[radsimp_default(&square(expr))], 0);
    if state.failed {
        return expr.clone();
    }
    match found {
        Some((z, _)) if sqrt_depth(&z) != sqrt_depth(expr) || count_ops(&z) <= count_ops(expr) => z,
        _ => expr.clone(),
    }
}

/// `_sqrt_symbolic_denest(a, b, r)`: the denested `sqrt(a + b*sqrt(r))`.
///
/// If `r = ra + rb*sqrt(rr)`, try replacing `sqrt(rr)` in `a` with `(y**2 -
/// ra)/rb`, and if the result is a quadratic, `ca*y**2 + cb*y + cc`, and
/// `(cb + b)**2 - 4*ca*cc` is 0, then `sqrt(a + b*sqrt(r))` can be rewritten
/// as `sqrt(ca*(sqrt(r) + (cb + b)/(2*ca))**2)`.
pub fn sqrt_symbolic_denest(a: &Expr, b: &Expr, r: &Expr) -> Option<Expr> {
    let SqrtMatch {
        a: ra,
        b: rb,
        r: rr,
    } = sqrt_match(r)?;
    if !rb.truthy() {
        return None;
    }
    let y = crate::symbol::dummy(Some("y"), &[(Fact::Positive, true)]);
    let new = ops::div(&ops::sub(&square(&y), &ra), &rb);
    let newa = a.subs(&sqrt(&rr), &new);
    if !newa.free_symbols().contains(&y) {
        // Poly(newa, y) has the degree 0
        return None;
    }
    let [mut ca, mut cb, cc] = quadratic_coeffs(&newa, &y)?;
    let four_ac = ops::mul(&ops::mul(&int(4), &ca), &cc);
    if !equals_zero(&mexpand(&ops::sub(&square(&ops::add(&cb, b)), &four_ac))) {
        return None;
    }
    if !(is_monomial(&ca) && is_monomial(&cb)) {
        // (the domain of the Poly decides the form of the coefficients)
        [ca, cb, _] = crate::polyhooks::poly_all_coeffs(&newa, &y)?
            .try_into()
            .ok()?;
    }
    let cb = ops::add(&cb, b);
    let sum = ops::add(&sqrt(r), &ops::div(&cb, &ops::mul(&int(2), &ca)));
    let z = sqrt(&ops::mul(&ca, &square(&sum)));
    if z.is_number() {
        let (content, primitive) = z.as_content_primitive(false, true);
        return Some(mexpand(&crate::mul::from_args(
            vec![content, primitive],
            None,
        )));
    }
    Some(z)
}

/// The coefficients of `e` as a quadratic polynomial in `y`, highest power
/// first, equal to the ones of `Poly(e, y)` but not always in the same form.
/// `None` when `e` has another degree or is no polynomial.
fn quadratic_coeffs(e: &Expr, y: &Expr) -> Option<[Expr; 3]> {
    if !yes(e.is_commutative()) {
        return None;
    }
    let mut coeffs: [Vec<Expr>; 3] = Default::default();
    for term in e.expand(true, &Hints::default()).add_args() {
        let mut degree = 0;
        let mut factors = Vec::new();
        for factor in term.mul_args() {
            if factor == *y {
                degree += 1;
            } else if factor.is_Pow() && factor.arg(0) == y {
                // (a negative or symbolic power is no polynomial)
                let n = factor.arg(1).as_int()?;
                degree += usize::try_from(n.as_i64()?).ok()?;
            } else if factor.free_symbols().contains(y) {
                return None;
            } else {
                factors.push(factor);
            }
        }
        if degree > 2 {
            return None;
        }
        coeffs[2 - degree].push(mul(factors));
    }
    let coeffs = coeffs.map(add);
    (!coeffs[0].is_cls(C::Zero)).then_some(coeffs)
}

/// Whether `e` is a Rational times positive powers of symbols and function
/// values: such a coefficient has the same form in every domain of `Poly`.
fn is_monomial(e: &Expr) -> bool {
    e.mul_args().iter().all(|factor| {
        let base = match factor.args() {
            [b, n] if factor.is_Pow() && n.is_Integer() && yes(n.is_positive()) => b,
            _ => factor,
        };
        base.is_Rational() || base.is_Symbol() || base.is_Function()
    })
}

/// Whether `e.equals(0)` is True, for an expanded `e`. SymPy would have to
/// simplify a nonzero `e` to 0 to say so; one value that is clearly not 0,
/// at some integers for the free symbols, rules that out.
fn equals_zero(e: &Expr) -> bool {
    if e.is_Atom() {
        return e.is_cls(C::Zero);
    }
    let free = e.free_symbols();
    let small = Expr::rational(1, 1_000_000_000);
    for start in 0..3 {
        let point = |(i, x): (usize, &Expr)| (x.clone(), int(start * 7 + 2 + 3 * i as i64));
        let args = free.iter().enumerate().map(point).collect();
        let value = crate::basic::subs(e, crate::basic::SubsArgs::Sequence(args), false);
        let size = crate::evalf::evalf(&ops::abs(&value), 30);
        if size.is_Number() && size.is_finite() == Some(true) && py_lt(&small, &size) {
            return false;
        }
    }
    not_ported("sqrtdenest: Expr.equals(0) (needs simplify)")
}

/// `_sqrt_numeric_denest(a, b, r, d2)`: denests `sqrt(a + b*sqrt(r))` with
/// `d2 = a**2 - b**2*r > 0`.
pub fn sqrt_numeric_denest(a: &Expr, b: &Expr, r: &Expr, d2: &Expr) -> Option<Expr> {
    let d = sqrt(d2);
    let sum = ops::add(a, &d);
    // sqrt_depth(res) <= sqrt_depth(s) + 1
    // sqrt_depth(expr) = sqrt_depth(r) + 2
    // there is denesting if sqrt_depth(s) + 1 < sqrt_depth(r) + 2
    // if s**2 is Number there is a fourth root
    if sqrt_depth(&sum) > sqrt_depth(r) && !square(&sum).is_Rational() {
        return None;
    }
    let mut s1 = call(C::Sign, vec![sum]);
    let mut s2 = call(C::Sign, vec![b.clone()]);
    if s1.is_cls(C::NegativeOne) && s2.is_cls(C::NegativeOne) {
        (s1, s2) = (s::one(), s::one());
    }
    let plus = ops::mul(&s1, &sqrt(&ops::add(a, &d)));
    let minus = ops::mul(&s2, &sqrt(&ops::sub(a, &d)));
    let res = ops::mul(&ops::add(&plus, &minus), &sqrt(&int(2)));
    Some(ops::div(&res, &int(2)).expand(true, &Hints::default()))
}

/// `sqrt_biquadratic_denest(expr, a, b, r, d2)`: denests `expr = sqrt(a +
/// b*sqrt(r))` where `a, b, r` are linear combinations of square roots of
/// positive rationals on the rationals (SQRR) and `r > 0`, `b != 0`, `d2 =
/// a**2 - b**2*r > 0`.
///
/// It searches for a solution `A` of type SQRR of the biquadratic equation
/// `4*A**4 - 4*a*A**2 + b**2*r = 0`, which are `sqrt(a/2 +/- sqd/2)` with
/// `sqd = sqrt(a**2 - b**2*r)`. Then with `B = b/2*A`, `expr**2 = (A +
/// B*sqrt(r))**2`.
pub fn sqrt_biquadratic_denest(
    expr: &Expr,
    a: &Expr,
    b: &Expr,
    r: &Expr,
    d2: &Expr,
) -> Option<Expr> {
    let zero = s::zero();
    if py_le(r, &zero) || py_lt(d2, &zero) || !b.truthy() || sqrt_depth(expr.arg(0)) < 2 {
        return None;
    }
    for y in [a, b, r].into_iter().flat_map(|x| x.args()) {
        let y2 = square(y);
        if !y2.is_Integer() || !yes(y2.is_positive()) {
            return None;
        }
    }
    let sqd = mexpand(&sqrtdenest(&sqrt(&radsimp_default(d2)), 3));
    if sqrt_depth(&sqd) > 1 {
        return None;
    }
    let two = int(2);
    let (half_a, half_sqd) = (ops::div(a, &two), ops::div(&sqd, &two));
    // look for a solution A with depth 1
    for x in [ops::add(&half_a, &half_sqd), ops::sub(&half_a, &half_sqd)] {
        let big_a = sqrtdenest(&sqrt(&x), 3);
        if sqrt_depth(&big_a) > 1 {
            continue;
        }
        let (bn, bd) = rad_rationalize(b, &mexpand(&ops::mul(&two, &big_a)));
        let big_b = ops::div(&bn, &bd);
        let mut z = ops::add(&big_a, &ops::mul(&big_b, &sqrt(r)));
        if py_lt(&z, &zero) {
            z = ops::neg(&z);
        }
        return Some(mexpand(&z));
    }
    None
}

/// `av0` before the first pass through [`Denester::denest`] uses it up.
struct FirstCall {
    a: Expr,
    b: Expr,
    r: Expr,
    d2: Expr,
}

/// The state that the calls of `_denester` share.
struct Denester {
    /// `av0`; `None` after `av0[0] = None`.
    first: Option<FirstCall>,
    /// `av0[1] is None`: the denesting failed for good.
    failed: bool,
    max_depth_level: i64,
}

impl Denester {
    fn fail<T>(&mut self) -> Option<T> {
        self.failed = true;
        None
    }

    /// `_denester(nested, av0, h, max_depth_level)`: denests a list of
    /// expressions that contain nested square roots. `None` is SymPy's
    /// `(None, None)`.
    ///
    /// It is assumed that all of the elements of `nested` share the same
    /// bottom-level radicand. When evaluating all of the arguments in
    /// parallel, the bottom-level radicand only needs to be denested once:
    /// calling this with x arguments results in a recursive invocation with
    /// x+1 arguments.
    fn denest(&mut self, nested: &[Expr], h: i64) -> Option<(Expr, Vec<bool>)> {
        if h > self.max_depth_level || self.failed {
            return None;
        }
        let last = nested.last().expect("an argument");
        // the radicand from the previous invocation
        let unchanged = || Some((sqrt(last), vec![false; nested.len()]));
        let selected = |f: &[bool]| {
            let chosen = nested.iter().zip(f).filter(|(_, f)| **f);
            mul(chosen.map(|(n, _)| n.clone()).collect())
        };

        let (values, r, nested2);
        if let Some(FirstCall { a, b, r: r0, d2 }) = self.first.take() {
            nested2 = vec![d2, r0.clone()];
            values = vec![(a, b)];
            r = r0;
        } else if nested.iter().all(Expr::is_Number) {
            // no arguments are nested
            for f in subsets(nested.len()) {
                // test subset 'f' of nested
                let mut p = mexpand(&selected(&f));
                if f.iter().filter(|fi| **fi).count() > 1 && f[f.len() - 1] {
                    p = ops::neg(&p);
                }
                let sqp = sqrt(&p);
                if sqp.is_Rational() {
                    return Some((sqp, f)); // got a perfect square so return its square root.
                }
            }
            return unchanged();
        } else {
            let found: Vec<SqrtMatch> = nested.iter().filter_map(sqrt_match).collect();
            let mut common: Option<Expr> = None;
            for v in &found {
                // Since if b=0, r is not defined
                if v.r.truthy() {
                    match &common {
                        Some(r) if *r != v.r => return self.fail(),
                        Some(_) => {}
                        None => common = Some(v.r.clone()),
                    }
                }
            }
            let Some(common) = common else {
                return unchanged();
            };
            r = common;
            values = found.into_iter().map(|v| (v.a, v.b)).collect();
            nested2 = values
                .iter()
                .map(|(a, b)| {
                    let br = mexpand(&ops::mul(&r, &square(b)));
                    ops::sub(&mexpand(&square(a)), &br)
                })
                .chain([r.clone()])
                .collect();
        }

        let (d, f) = self.denest(&nested2, h + 1)?;
        let flag = |i: usize| {
            f.get(i)
                .copied()
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
        };
        let n = nested.len();
        if !(0..n).any(flag) {
            let (a, b) = values.last().expect("a value");
            let z = sqrt(&ops::add(a, &mexpand(&ops::mul(b, &d))));
            return Some((z, f));
        }
        let Some(SqrtMatch { mut a, mut b, .. }) = sqrt_match(&selected(&f[..n])) else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        let first = f.iter().position(|fi| *fi);
        if first.is_some_and(|i| i + 1 < n) && flag(n - 1) {
            a = ops::neg(&a);
            b = ops::neg(&b);
        }
        let r2 = sqrt(&int(2));
        if !flag(n) {
            // Solution denests with square roots
            let vad = mexpand(&ops::add(&a, &d));
            if py_le(&vad, &s::zero()) {
                return unchanged();
            }
            let depth = sqrt_depth(&r) + 1;
            if !(sqrt_depth(&vad) <= depth || square(&vad).is_Number()) {
                return self.fail();
            }
            let sqvad = sqrtdenest1(&sqrt(&vad), false);
            if sqrt_depth(&sqvad) > depth {
                return self.fail();
            }
            let sqvad1 = radsimp_default(&ops::div(&s::one(), &sqvad));
            let second = ops::mul(&ops::mul(&b, &sqrt(&r)), &sqvad1);
            let res = ops::add(&ops::div(&sqvad, &r2), &ops::div(&second, &r2));
            Some((mexpand(&res), f))
        } else {
            // Solution requires a fourth root
            let s2 = ops::add(&mexpand(&ops::mul(&b, &r)), &d);
            if py_le(&s2, &s::zero()) {
                return unchanged();
            }
            let fr = fourth_root(&mexpand(&r));
            let sq = sqrt(&s2);
            let first = ops::div(&sq, &ops::mul(&r2, &fr));
            let second = ops::div(&ops::mul(&a, &fr), &ops::mul(&r2, &sq));
            Some((mexpand(&ops::add(&first, &second)), f))
        }
    }
}

/// `_sqrt_ratcomb(cs, args)`: denests the rational combination `sum(c*arg)`
/// of radicals.
fn sqrt_ratcomb(mut cs: Vec<Expr>, mut args: Vec<Expr>) -> Expr {
    // check if there exists a pair of sqrt that can be denested
    let find = |a: &[Expr]| {
        for i in 0..a.len() {
            for j in i + 1..a.len() {
                let p = sqrt(&mexpand(&ops::mul(a[i].arg(0), a[j].arg(0))));
                let z = sqrtdenest(&p, 3);
                if z != p {
                    return Some((z, i, j));
                }
            }
        }
        None
    };
    while let Some((z, i1, i2)) = find(&args) {
        let c2 = cs.remove(i2);
        args.remove(i2);
        // replace a2 by s/a1
        let c = ops::div(&ops::mul(&c2, &z), args[i1].arg(0));
        cs[i1] = ops::add(&cs[i1], &radsimp_default(&c));
    }
    add(cs.iter().zip(&args).map(|(c, a)| ops::mul(c, a)).collect())
}
