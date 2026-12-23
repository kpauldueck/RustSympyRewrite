//! `sympy/simplify/radsimp.py`: `radsimp`, `rad_rationalize`,
//! `collect_const` and its relatives, `split_surds`. (`collect` is in
//! [`crate::simptools`], `fraction` in [`crate::exprtools`].)

use std::sync::LazyLock;

use rsympy_num::Int;

use crate::add::{add, unevaluated_add};
use crate::basic::Pattern;
use crate::compare::{ordered, ordered_pairs, sorted_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors, denom, fraction, numer};
use crate::functions::misc::sqrt as sqrt_with;
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_where;
use crate::mul::{keep_coeff, mul, unevaluated_mul};
use crate::numbers::s;
use crate::ops;
use crate::powsimp::{Combine, powdenest_force, powsimp};
use crate::simplify::signsimp;
use crate::simptools::{collect, count_ops};
use crate::sqrtdenest::sqrtdenest;

pub(crate) fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

/// `_mexpand(expr)`.
pub(crate) fn mexpand(e: &Expr) -> Expr {
    expand_mul(&expand_multinomial(e, true), true)
}

/// `1/e`.
pub(crate) fn inverse(e: &Expr) -> Expr {
    ops::div(&s::one(), e)
}

/// `e**2`.
pub(crate) fn square(e: &Expr) -> Expr {
    ops::pow(e, &Expr::integer(2))
}

/// Whether two numbers are certainly different: SymPy's `a.equals(b)` is
/// then not True. `None` when 60 digits do not tell them apart.
pub(crate) fn surely_different(a: &Expr, b: &Expr) -> bool {
    let d = crate::evalf::evalf(&ops::sub(a, b), 60);
    let small = |x: &Expr| {
        x.is_zero() == Some(true)
            || crate::exprtools::py_lt(&ops::abs(x), &Expr::rational(1, 10_i64.pow(18)))
    };
    let (re, im) = d.as_real_imag();
    (re.is_Number() && !small(&re)) || (im.is_Number() && !small(&im))
}

/// `e.equals(0)` as a condition.
pub(crate) fn equals_zero(e: &Expr) -> bool {
    if e.is_Rational() {
        return e.is_zero() == Some(true);
    }
    if e.is_number() {
        if surely_different(e, &s::zero()) {
            return false;
        }
        return crate::rounding::expr_equals(e, &s::zero()) == Some(true);
    }
    // An expression that is not 0 at a point is not identically 0, so
    // `equals` can answer False or None there, never True.
    let mut at = e.clone();
    for (i, x) in e.free_symbols().iter().enumerate() {
        at = at.subs(x, &Expr::rational(17 + 6 * i as i64, 13));
    }
    if at.is_number() && surely_different(&at, &s::zero()) {
        return false;
    }
    crate::rounding::expr_equals(e, &s::zero()) == Some(true)
}

/// `rcollect(expr, *vars)`: recursively collect sums in an expression.
pub fn rcollect(e: &Expr, vars: &[Expr]) -> Expr {
    let patterns: Vec<Pattern> = vars.iter().cloned().map(Pattern::Expr).collect();
    if e.is_Atom() || !crate::basic::has(e, &patterns) {
        return e.clone();
    }
    let new = e.func(e.args().iter().map(|a| rcollect(a, vars)).collect());
    if new.is_Add() {
        return collect(&new, vars, None, false);
    }
    new
}

/// `m.is_Pow and m.exp.is_Rational and m.exp.q == 2 or m is S.ImaginaryUnit`.
fn is_radical(m: &Expr) -> bool {
    m.is_cls(C::ImaginaryUnit)
        || (m.is_Pow() && m.arg(1).is_Rational() && m.arg(1).q() == Int::from(2))
}

/// `collect_sqrt(expr, evaluate=True)`.
pub fn collect_sqrt(e: &Expr) -> Expr {
    let (coeff, _, d) = collect_radicals(e);
    ops::mul(&coeff, &d)
}

/// `(coeff, expr, d)` of `collect_sqrt`.
fn collect_radicals(e: &Expr) -> (Expr, Expr, Expr) {
    // this step will help to standardize any complex arguments
    // of sqrts
    let (coeff, e) = e.as_content_primitive(false, true);
    let mut vars = Vec::new();
    for a in e.add_args() {
        for m in a.args_cnc(true).0 {
            if m.is_number() && is_radical(&m) && !vars.contains(&m) {
                vars.push(m);
            }
        }
    }
    // we only want radicals, so exclude Number handling; in this case
    // d will be evaluated
    let d = collect_const(&e, &vars, false);
    (coeff, e, d)
}

/// `collect_sqrt(expr, evaluate=False)`: the terms, and how many of them
/// have a radical.
pub fn collect_sqrt_terms(e: &Expr) -> (Vec<Expr>, i64) {
    let (coeff, e, d) = collect_radicals(e);
    let hit = e != d;
    let mut nrad = 0;
    // make the evaluated args canonical
    let mut args = ordered(d.add_args());
    for m in &mut args {
        if m.args_cnc(true).0.iter().any(is_radical) {
            nrad += 1;
        }
        *m = ops::mul(m, &coeff);
    }
    if !(hit || nrad != 0) {
        args = vec![add(args)];
    }
    (args, nrad)
}

/// `collect_abs(expr)`: `|x|*|y|` as `|x*y|`.
pub fn collect_abs(e: &Expr) -> Expr {
    let e = replace_where(e, &Expr::is_Mul, &abs_product);
    replace_where(&e, &Expr::is_Pow, &abs_product)
}

/// The local `_abs(mul)` of `collect_abs`.
fn abs_product(m: &Expr) -> Expr {
    let (c, nc) = m.args_cnc(true);
    let (mut a, mut o) = (Vec::new(), Vec::new());
    for i in c {
        if i.is_cls(C::Abs) {
            a.push(i.arg(0).clone());
        } else if i.is_Pow() && i.arg(0).is_cls(C::Abs) && i.arg(1).is_real() == Some(true) {
            a.push(ops::pow(i.arg(0).arg(0), i.arg(1)));
        } else {
            o.push(i);
        }
    }
    let falling = |i: &Expr| i.is_Pow() && i.arg(1).is_negative() == Some(true);
    if a.len() < 2 && !a.iter().any(falling) {
        return m.clone();
    }
    let absarg = mul(a);
    let mut abs = ops::abs(&absarg);
    let has = crate::basic::has(&abs, &[Pattern::Class(C::Abs)]);
    if !has {
        let mut args = vec![abs];
        args.extend(o);
        args.extend(nc);
        return mul(args);
    }
    if !abs.is_cls(C::Abs) {
        // reevaluate and make it unevaluated
        abs = crate::construct::raw(C::Abs, vec![absarg]);
    }
    let mut args = vec![abs];
    args.extend(o);
    crate::compare::sort_args(&mut args);
    let commutative = nc.is_empty();
    args.extend(nc); // nc always go last
    crate::mul::from_args(args, Some(Some(commutative)))
}

/// `collect_const(expr, *vars, Numbers=numbers)`.
pub fn collect_const(e: &Expr, vars: &[Expr], numbers: bool) -> Expr {
    if !e.is_Add() {
        return e.clone();
    }
    let recurse = vars.is_empty();
    let mut vars = vars.to_vec();
    if recurse {
        for a in e.args() {
            for m in a.mul_args() {
                if m.is_number() && !vars.contains(&m) {
                    vars.push(m);
                }
            }
        }
    }
    if !numbers {
        vars.retain(|v| !v.is_Number());
    }
    let mut vars = ordered(vars);
    let mut e = e.clone();
    let mut i = 0;
    while i < vars.len() {
        let v = vars[i].clone();
        i += 1;
        // terms[v] and terms[S.One] (one list if v is 1)
        let mut own: Vec<Expr> = Vec::new();
        let mut rest: Vec<Expr> = Vec::new();
        let fv = Factors::from_expr(&v);
        for m in e.add_args() {
            let f = Factors::from_expr(&m);
            let (q, r) = f.div(&fv);
            // only accept this as a true factor if
            // it didn't change an exponent from an Integer
            // to a non-Integer, e.g. 2/sqrt(2) -> sqrt(2)
            // -- we aren't looking for this sort of change
            let integer = |x: &Exponent| match x {
                Exponent::Expr(x) => x.is_Integer(),
                Exponent::Int(_) => raise(
                    ErrorKind::AttributeError,
                    "'int' object has no attribute 'is_Integer'",
                ),
            };
            let changed = |(k, now): (&Expr, &Exponent)| {
                f.factors
                    .get(k)
                    .is_some_and(|was| integer(was) && !integer(now))
            };
            if r.is_one() && !q.factors.iter().any(changed) {
                own.push(q.as_expr());
            } else {
                rest.push(m);
            }
        }
        let mut args = Vec::new();
        let (mut hit, mut uneval) = (false, false);
        if v.is_cls(C::One) {
            // (every term went to terms[S.One])
            continue;
        }
        let mut keys = Vec::new();
        if !own.is_empty() {
            keys.push(v.clone());
        }
        if !rest.is_empty() {
            keys.push(s::one());
        }
        for k in ordered(keys) {
            if k.is_cls(C::One) {
                args.append(&mut rest);
                continue;
            }
            let v = if own.len() > 1 {
                let v = add(std::mem::take(&mut own));
                hit = true;
                if recurse && v != e {
                    vars.push(v.clone());
                }
                v
            } else {
                own.remove(0)
            };
            // be careful not to let uneval become True unless
            // it must be because it's going to be more expensive
            // to rebuild the expression as an unevaluated one
            if numbers && k.is_Number() && v.is_Add() {
                args.push(keep_coeff(&k, &v, true, true));
                uneval = true;
            } else {
                args.push(ops::mul(&k, &v));
            }
        }
        if hit {
            e = if uneval {
                unevaluated_add(args)
            } else {
                add(args)
            };
            if !e.is_Add() {
                break;
            }
        }
    }
    e
}

/// `expr.normal()`.
pub fn normal(e: &Expr) -> Expr {
    let (n, d) = e.as_numer_denom();
    if d.is_cls(C::One) {
        n
    } else if d.is_Number() {
        unevaluated_mul(vec![n, inverse(&d)])
    } else {
        ops::div(&n, &d)
    }
}

/// The multipliers of `radsimp`'s `_num` for 2, 3 and 4 radicals.
static MULTIPLIERS: LazyLock<[Expr; 3]> = LazyLock::new(|| {
    [
        "sqrt(A)*a - sqrt(B)*b",
        "(sqrt(A)*a + sqrt(B)*b - sqrt(C)*c)*(2*sqrt(A)*sqrt(B)*a*b - A*a**2 - B*b**2 + C*c**2)",
        "(sqrt(A)*a + sqrt(B)*b - sqrt(C)*c - sqrt(D)*d)*(2*sqrt(A)*sqrt(B)*a*b \
         - A*a**2 - B*b**2 - 2*sqrt(C)*sqrt(D)*c*d + C*c**2 + \
         D*d**2)*(-8*sqrt(A)*sqrt(B)*sqrt(C)*sqrt(D)*a*b*c*d + A**2*a**4 - \
         2*A*B*a**2*b**2 - 2*A*C*a**2*c**2 - 2*A*D*a**2*d**2 + B**2*b**4 - \
         2*B*C*b**2*c**2 - 2*B*D*b**2*d**2 + C**2*c**4 - 2*C*D*c**2*d**2 + \
         D**2*d**4)",
    ]
    .map(|text| crate::sympify::sympify_str(text, true))
});

/// The multiplier that will simplify the expression described
/// by rterms `[(sqrt arg, coeff), ... ]`.
fn multiplier(rterms: &[(Expr, Expr)]) -> Expr {
    if let [(x, _)] = rterms {
        return sqrt(x);
    }
    let template = &MULTIPLIERS[rterms.len() - 2];
    let mut rule = crate::py::PyDict::new();
    for ((x, y), (big, small)) in
        rterms
            .iter()
            .zip([("A", "a"), ("B", "b"), ("C", "c"), ("D", "d")])
    {
        rule.insert(crate::symbol::symbol(big), x.clone());
        rule.insert(crate::symbol::symbol(small), y.clone());
    }
    template.xreplace(&rule)
}

/// `radsimp(expr, symbolic=symbolic, max_terms=max_terms)`: rationalizes
/// the denominator by removing square roots.
pub fn radsimp(e: &Expr, symbolic: bool, max_terms: i64) -> Expr {
    if !e.is_a(Tag::Expr) {
        let args = e.args().iter();
        return e.func(args.map(|a| radsimp(a, symbolic, max_terms)).collect());
    }
    let r = Radsimp {
        symbolic,
        max_terms,
    };
    let (coeff, e) = e.as_coeff_Add(false);
    let e = normal(&e);
    let old = fraction(&e, false);
    let (mut n, mut d) = fraction(&r.handle(&e), false);
    if old != (n.clone(), d.clone()) {
        if !d.is_Atom() {
            let was = (n.clone(), d.clone());
            n = signsimp(&n, Some(false));
            d = signsimp(&d, Some(false));
            let u = Factors::from_expr(&unevaluated_mul(vec![n, inverse(&d)]));
            let powers = u.factors.iter().map(|(k, v)| ops::pow(k, &v.to_expr()));
            let u = unevaluated_mul(powers.collect());
            (n, d) = fraction(&u, false);
            if old == (n.clone(), d.clone()) {
                (n, d) = was;
            }
        }
        n = expand_mul(&n, true);
        if d.is_Number() || d.is_Add() {
            let u = unevaluated_mul(vec![n.clone(), inverse(&d)]);
            let (n2, d2) = fraction(&crate::exprtools::gcd_terms(&u, false, true, true), false);
            if d2.is_Number() || count_ops(&d2) <= count_ops(&d) {
                n = signsimp(&n2, None);
                d = signsimp(&d2, None);
                if n.is_Mul() && n.arg(0).is_Number() {
                    n = n.func(n.args().to_vec());
                }
            }
        }
    }
    ops::add(&coeff, &unevaluated_mul(vec![n, inverse(&d)]))
}

struct Radsimp {
    symbolic: bool,
    max_terms: i64,
}

impl Radsimp {
    fn ispow2(&self, d: &Expr, log2: bool) -> bool {
        if !d.is_Pow() {
            return false;
        }
        let e = d.arg(1);
        let two = Expr::integer(2);
        if (e.is_Rational() && e.q() == Int::from(2)) || (self.symbolic && denom(e) == two) {
            return true;
        }
        if log2 {
            let q = if e.is_Rational() {
                Expr::integer(e.q())
            } else {
                Some(denom(e))
                    .filter(|d| self.symbolic && d.is_Integer())
                    .unwrap_or_else(s::one)
            };
            // q != 1 and log(q, 2).is_Integer
            let q = q.p();
            return q > Int::from(1) && q.trailing_zeros() == Some(q.bit_length() - 1);
        }
        false
    }

    /// Handle first reduces to the case
    /// `expr = 1/d`, where d is an add, or d is `base**p/2`.
    /// We do this by recursively calling handle on each piece.
    fn handle(&self, e: &Expr) -> Expr {
        if e.is_Atom() {
            return e.clone();
        }
        let each = |e: &Expr| e.func(e.args().iter().map(|a| self.handle(a)).collect());
        if !e.is_a(Tag::Expr) {
            return each(e);
        }
        let (mut n, mut d) = fraction(e, false);
        if d.is_Atom() && n.is_Atom() {
            return e.clone();
        } else if !n.is_Atom() {
            n = each(&n);
            return unevaluated_mul(vec![n, self.handle(&inverse(&d))]);
        } else if !n.is_cls(C::One) {
            return unevaluated_mul(vec![n, self.handle(&inverse(&d))]);
        } else if d.is_Mul() {
            let parts = d.args().iter().map(|d| self.handle(&inverse(d)));
            return unevaluated_mul(parts.collect());
        }

        // By this step, expr is 1/d, and d is not a mul.
        if !self.symbolic && !d.free_symbols().is_empty() {
            return e.clone();
        }

        if self.ispow2(&d, false) {
            let d2 = ops::pow(&sqrtdenest(&sqrt(d.arg(0)), 3), &numer(d.arg(1)));
            if d2 != d {
                return self.handle(&inverse(&d2));
            }
        } else if d.is_Pow()
            && (d.arg(1).is_integer() == Some(true) || d.arg(0).is_positive() == Some(true))
        {
            // (1/d**i) = (1/d)**i
            return ops::pow(&self.handle(&inverse(d.arg(0))), d.arg(1));
        }

        if !(d.is_Add() || self.ispow2(&d, false)) {
            return inverse(&each(&d));
        }

        // handle 1/d treating d as an Add (though it may not be)

        // flatten it and collect radicals after checking for special
        // conditions
        d = mexpand(&d);

        // did it change?
        if d.is_Atom() {
            return inverse(&d);
        }

        // is it a number that might be handled easily?
        if d.is_number() && may_be_rational(&d) {
            not_ported("radsimp: nsimplify of a denominator that may be rational");
        }

        loop {
            // collect similar terms
            let mut collected: crate::py::PyDict<Vec<Expr>, Vec<Expr>> = crate::py::PyDict::new();
            for m in d.add_args() {
                // d might have become non-Add
                let (mut p2, mut other) = (Vec::new(), Vec::new());
                for i in m.mul_args() {
                    if self.ispow2(&i, true) {
                        let (b, e) = (i.arg(0), i.arg(1));
                        p2.push(if e.is_cls(C::Half) {
                            b.clone()
                        } else {
                            ops::pow(b, &ops::mul(&Expr::integer(2), e))
                        });
                    } else if i.is_cls(C::ImaginaryUnit) {
                        p2.push(s::negative_one());
                    } else {
                        other.push(i);
                    }
                }
                let key = ordered(p2);
                match collected.get_mut(&key) {
                    Some(v) => v.push(mul(other)),
                    None => {
                        collected.insert(key, vec![mul(other)]);
                    }
                }
            }
            let rterms: Vec<(Expr, Expr)> = ordered_pairs(collected.into_iter().collect())
                .into_iter()
                .map(|(i, j)| (mul(i), add(j)))
                .collect();
            let nrad = rterms.len() as i64 - i64::from(rterms[0].0.is_cls(C::One));
            if nrad < 1 {
                break;
            } else if nrad > self.max_terms {
                // there may have been invalid operations leading to this point
                // so don't keep changes, e.g. this expression is troublesome
                // in collecting terms so as not to raise the issue of 2834:
                // r = sqrt(sqrt(5) + 5)
                // eq = 1/(sqrt(5)*r + 2*sqrt(5)*sqrt(-sqrt(5) + 5) + 5*r)
                return e.clone();
            }
            if rterms.len() > 4 {
                // in general, only 4 terms can be removed with repeated squaring
                // but other considerations can guide selection of radical terms
                // so that radicals are removed
                let plain = |(x, y): &(Expr, Expr)| x.is_Integer() && square(y).is_Rational();
                if !rterms.iter().all(plain) {
                    // is there anything else that might be attempted?
                    return e.clone();
                }
                let terms = rterms.iter().map(|(x, y)| ops::mul(&sqrt(x), y));
                let (nd, new) =
                    rad_rationalize(&s::one(), &crate::add::from_args(terms.collect(), None));
                d = new;
                n = ops::mul(&n, &nd);
                break;
            }

            let num = powsimp(&multiplier(&rterms), Combine::All);
            n = ops::mul(&n, &num);
            d = ops::mul(&d, &num);
            d = mexpand(&d);
            d = if self.symbolic {
                powdenest_force(&d)
            } else {
                crate::powsimp::powdenest(&d)
            };
            let bad = [s::zero(), s::nan(), s::complex_infinity()].map(Pattern::Expr);
            if crate::basic::has(&d, &bad) {
                return e.clone();
            }
            if d.is_Atom() {
                break;
            }
        }
        unevaluated_mul(vec![n, inverse(&d)])
    }
}

/// Whether a number could be a rational of moderate size, which
/// `nsimplify` would then find. (An irrational value has no convergent
/// with a denominator below 10**40 that is as close as 10**-90.)
fn may_be_rational(d: &Expr) -> bool {
    let v = crate::evalf::evalf(d, 110);
    if !v.is_Float() {
        // a complex value is no Number; a Rational one is rare
        let (_, im) = v.as_real_imag();
        return !(im.is_Float() && !im.is_zero().unwrap_or(false));
    }
    let (m, _) = v.as_float().expect("a Float");
    let Ok((p, q)) = rsympy_mpf::to_rational(m) else {
        return true;
    };
    let x = Expr::rational(p, q);
    let ten = |n: u64| Int::from(10).pow(n);
    let near = crate::number_methods::limit_denominator(&x, &ten(40));
    let gap = ops::abs(&ops::sub(&x, &near));
    crate::exprtools::py_lt(&gap, &Expr::rational(Int::from(1), ten(90)))
}

/// `rad_rationalize(num, den)`: rationalizes `num/den` by removing square
/// roots in the denominator; both are sums of terms whose squares are
/// positive rationals.
pub fn rad_rationalize(num: &Expr, den: &Expr) -> (Expr, Expr) {
    if !den.is_Add() {
        return (num.clone(), den.clone());
    }
    let (g, a, b) = split_surds(den);
    let a = ops::mul(&a, &sqrt(&g));
    let num = mexpand(&ops::mul(&ops::sub(&a, &b), num));
    let den = mexpand(&ops::sub(&square(&a), &square(&b)));
    rad_rationalize(&num, &den)
}

/// `split_surds(expr)`: splits an expression with terms whose squares are
/// positive rationals into a sum of terms whose surds squared have gcd
/// equal to g and a sum of terms with surds squared prime with g.
pub fn split_surds(e: &Expr) -> (Expr, Expr, Expr) {
    let mut args = e.args().to_vec();
    sorted_default(&mut args);
    let coeff_muls: Vec<(Expr, Expr)> = args.iter().map(|x| x.as_coeff_Mul(false)).collect();
    let powers = coeff_muls.iter().filter(|x| x.1.is_Pow());
    let mut surds: Vec<Expr> = powers.map(|x| square(&x.1)).collect();
    sorted_default(&mut surds);
    let (g, b1, b2) = split_gcd(&surds);
    let mut g2 = g.clone();
    if b2.is_empty() && b1.len() >= 2 {
        let b1n = b1.iter().map(|x| ops::div(x, &g));
        let b1n: Vec<Expr> = b1n.filter(|x| *x != s::one()).collect();
        // only a common factor has been factored; split again
        g2 = ops::mul(&g, &split_gcd(&b1n).0);
    }
    let (mut a1v, mut a2v) = (Vec::new(), Vec::new());
    for (c, x) in coeff_muls {
        if x.is_Pow() && x.arg(1) == &s::half() && b1.contains(x.arg(0)) {
            a1v.push(ops::mul(&c, &sqrt(&ops::div(x.arg(0), &g2))));
        } else {
            a2v.push(ops::mul(&c, &x));
        }
    }
    (g2, add(a1v), add(a2v))
}

/// `_split_gcd(*a)`: `(g, b1, b2)`, where g is the gcd of b1 and the
/// elements of b2 are prime with g.
pub fn split_gcd(a: &[Expr]) -> (Expr, Vec<Expr>, Vec<Expr>) {
    let Some(first) = a.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let mut g = first.clone();
    let (mut b1, mut b2) = (vec![g.clone()], Vec::new());
    for x in &a[1..] {
        if !(g.is_Rational() && x.is_Rational()) {
            not_ported("split_surds: the polys gcd of symbolic surds");
        }
        let g1 = crate::number_methods::polys_gcd(&g, x);
        if g1 == s::one() {
            b2.push(x.clone());
        } else {
            g = g1;
            b1.push(x.clone());
        }
    }
    (g, b1, b2)
}
