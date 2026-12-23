//! What the integration engine asks of SymPy packages that are ported
//! elsewhere (polys, limits, solvers, simplify), in one place: the cases it
//! can decide exactly by itself, and a `not_ported` with the SymPy name for
//! the rest. Replace a body here by the real call when its package lands.

use rsympy_num::Rational;

use crate::add::add;
use crate::basic::Pattern;
use crate::basic::has;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::decompose_power_int;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::{Obj, dispatch};
use crate::polyhooks::call_by_name;
use crate::py::PyDict;
use crate::univariate;

/// `limit(e, z, z0, dir)`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    // the pole of c/z at 0: S.Infinity*sign(c)
    if z0.is_zero() == Some(true) && dir == "+" {
        let c = ops::mul(e, z);
        if c.is_Rational() && c.truthy() {
            return ops::mul(&s::infinity(), &c);
        }
    }
    crate::limit::limit(e, z, z0, dir).doit(&Hints::flags(&[("deep", false)]))
}

/// `solve(f, x, check=check)` for one linear equation, or `a/x + c`.
pub fn solve(f: &Expr, x: &Expr, check: bool) -> Vec<Expr> {
    // a rational multiple of a product of positive powers of symbols
    let monomial = |t: &Expr| {
        t.mul_args().iter().all(|f| {
            let (base, exp) = f.as_base_exp();
            f.is_Rational()
                || base.is_Symbol()
                    && base.is_commutative() == Some(true)
                    && exp.is_Rational()
                    && exp.is_positive() == Some(true)
        })
    };
    let linear = || {
        let p = as_poly(f, x)?;
        let ([(1, a)] | [(1, a), (0, _)]) = p.terms.as_slice() else {
            return None;
        };
        let b = p.coeff(0);
        let known = if b.is_Add() {
            a.is_Rational() && b.args().iter().all(monomial)
        } else {
            a.is_Rational() || monomial(a) && monomial(&b)
        };
        known.then(|| expand_mul(&ops::neg(&ops::div(&b, a)), true))
    };
    let reciprocal = || {
        let (p, q) = match f.add_args().as_slice() {
            [p, q] => (p.clone(), q.clone()),
            _ => return None,
        };
        let has_x = |e: &Expr| crate::basic::has_free(e, &[Pattern::Expr(x.clone())]);
        let (p, c) = if has_x(&p) { (p, q) } else { (q, p) };
        let a = ops::mul(&p, x);
        (a.is_Rational() && a.truthy() && !has_x(&c) && monomial(&c))
            .then(|| ops::neg(&ops::div(&a, &c)))
    };
    let Some(sol) = linear().or_else(reciprocal) else {
        not_ported("solve")
    };
    // check_assumptions(sol, **symbol.assumptions0)
    let kept = !check
        || x.assumptions_kb()
            .items(false)
            .into_iter()
            .all(|(fact, v)| sol.is(fact).is_none_or(|w| Some(w) == v));
    if kept { vec![sol] } else { Vec::new() }
}

/// `e.factor()`.
pub fn factor(e: &Expr) -> Expr {
    if e.is_cls(C::Integral) {
        return super::engine::eval_factor(e);
    }
    if e.is_Atom() || e.is_a(Tag::AppliedUndef) {
        return e.clone();
    }
    crate::polys::polytools::factor(e)
}

/// `simplify(e, **kwargs)`.
pub fn simplify(e: &Expr) -> Expr {
    crate::polyhooks::simplify(e)
}

// ---------------------------------------------------------------------------
// polynomials in one variable

/// `Poly(f, x)`: its nonzero terms by falling degree. The coefficients are
/// what the domain's `to_sympy` gives.
pub struct PolyIn {
    x: Expr,
    pub terms: Vec<(i64, Expr)>,
    /// The precision of a real domain.
    float: Option<i64>,
}

/// Whether `c` survives the trip through the coefficient domain unchanged
/// but for the canonical form of its terms, which `add` and `mul` restore:
/// a sum of rational multiples of products of positive powers, or one
/// product.
fn plain_coeff(c: &Expr) -> bool {
    // (sums in exponents are taken apart and put together again)
    let sum_in_exponent = |e: &Expr| match e.cls() {
        C::Pow => !e.arg(1).atoms_where(Expr::is_Add).is_empty(),
        C::Exp => !e.arg(0).atoms_where(Expr::is_Add).is_empty(),
        _ => false,
    };
    if c.preorder()
        .iter()
        .any(|e| sum_in_exponent(e) || e.is_cls(C::Piecewise) || e.is_a(Tag::Relational))
    {
        return false;
    }
    let terms = c.add_args();
    let one = terms.len() == 1;
    terms.iter().all(|t| {
        t.mul_args().iter().all(|f| {
            if f.is_Number() {
                return f.is_Rational();
            }
            !f.is_Add()
                && !f.as_base_exp().0.is_Add()
                && (one || !decompose_power_int(f).1.is_negative())
        })
    })
}

/// `f.as_poly(x)`, `None` if it is not a polynomial in `x`.
pub fn as_poly(f: &Expr, x: &Expr) -> Option<PolyIn> {
    if f.is_commutative() == Some(false) {
        return None;
    }
    let mut f = f.expand(true, &Hints::default());
    // _is_expandable_pow
    let pow = |e: &Expr| {
        e.is_Pow()
            && e.arg(1).is_Integer()
            && e.arg(1).is_positive() == Some(true)
            && e.arg(0).is_Add()
    };
    while f
        .add_args()
        .iter()
        .any(|i| pow(i) || i.is_Mul() && i.args().iter().any(pow))
    {
        f = expand_multinomial(&f, true);
    }
    while f
        .add_args()
        .iter()
        .any(|i| i.is_Mul() && i.args().iter().any(Expr::is_Add))
    {
        f = expand_mul(&f, true);
    }

    let xs = [Pattern::Expr(x.clone())];
    let mut poly: PyDict<i64, Expr> = PyDict::new();
    for term in f.add_args() {
        let mut coeff = Vec::new();
        let mut monom = 0;
        for factor in term.mul_args() {
            if factor.is_Number() {
                coeff.push(factor);
                continue;
            }
            let (base, exp) = decompose_power_int(&factor);
            if base == *x && !exp.is_negative() {
                monom = exp
                    .as_i64()
                    .filter(|&n| n < 1 << 20)
                    .unwrap_or_else(|| not_ported("Poly of this degree"));
            } else if !crate::basic::has_free(&factor, &xs) {
                coeff.push(factor);
            } else {
                return None; // PolynomialError
            }
        }
        let c = mul(coeff);
        let slot = poly.setdefault_with(monom, s::zero);
        *slot = ops::add(slot, &c);
    }
    let mut terms: Vec<(i64, Expr)> = poly.iter().map(|(n, c)| (*n, c.clone())).collect();
    terms.sort_by_key(|(n, _)| -n);

    // construct_domain
    let mut float = None;
    if terms.iter().any(|(_, c)| c.has_cls(C::Float)) {
        // RealField(prec=max(precisions))
        let mut prec = 53;
        for (_, c) in &terms {
            match c.as_float() {
                Some((_, p)) => prec = prec.max(p),
                None if c.is_Rational() => {}
                None => not_ported("Poly over a real or complex composite domain"),
            }
        }
        for (_, c) in &mut terms {
            *c = crate::numbers::float_of_number(c, prec);
        }
        float = Some(prec);
    } else {
        for (_, c) in &terms {
            if c.preorder().iter().any(crate::basic::is_illegal) {
                not_ported("Poly with an infinite coefficient");
            }
            if !c.is_Rational() && !plain_coeff(c) {
                not_ported("Poly with coefficients of this kind");
            }
            if !c.is_Rational() && crate::simplify::signsimp(c, None) != *c {
                not_ported("Poly over the expression domain");
            }
        }
    }
    terms.retain(|(_, c)| c.is_zero() != Some(true) || !c.is_Number());
    Some(PolyIn {
        x: x.clone(),
        terms,
        float,
    })
}

impl PolyIn {
    /// `p.degree()`, -1 for 0 (`-oo` in SymPy).
    pub fn degree(&self) -> i64 {
        self.terms.first().map_or(-1, |t| t.0)
    }

    /// `p.nth(n)`.
    pub fn coeff(&self, n: i64) -> Expr {
        self.terms
            .iter()
            .find(|t| t.0 == n)
            .map_or_else(s::zero, |t| t.1.clone())
    }

    /// `p.LC()`.
    pub fn lc(&self) -> Expr {
        self.coeff(self.degree())
    }

    /// `p.integrate().as_expr()`.
    pub fn integrate(&self) -> Expr {
        add(self
            .terms
            .iter()
            .map(|(n, c)| {
                let c = if self.float.is_some() {
                    ops::div(c, &Expr::integer(n + 1))
                } else {
                    let d = Expr::rational(1, n + 1);
                    add(c
                        .add_args()
                        .into_iter()
                        .map(|t| {
                            let mut f = t.mul_args();
                            f.push(d.clone());
                            mul(f)
                        })
                        .collect())
                };
                mul(vec![c, crate::power::pow(&self.x, &Expr::integer(n + 1))])
            })
            .collect())
    }

    fn rational(&self) -> Option<Vec<Rational>> {
        let mut out = vec![Rational::from(0); (self.degree() + 1) as usize];
        for (n, c) in &self.terms {
            out[*n as usize] = c.is_Rational().then(|| c.as_rational())??;
        }
        Some(out)
    }
}

/// `roots(f, x)`: the roots with their multiplicity. Raises
/// `PolynomialError` where `f` is no polynomial in `x`.
pub fn roots(f: &Expr, x: &Expr) -> Vec<(Expr, usize)> {
    let Some(p) = as_poly(f, x) else {
        raise(
            ErrorKind::PolynomialError,
            format!("{f} is no polynomial in {x}"),
        );
    };
    if p.degree() == 1 {
        let (a, b) = (p.lc(), p.coeff(0));
        if !b.is_Add() && !a.is_Add() {
            // (a number, or one term: the factor form of itself)
            return vec![(ops::neg(&ops::div(&b, &a)), 1)];
        }
        not_ported("roots of a linear polynomial with sums as coefficients");
    }
    let Some(c) = p.rational() else {
        not_ported("roots");
    };
    split_rational(c)
        .unwrap_or_else(|| not_ported("roots of a polynomial that does not split over QQ"))
        .into_iter()
        .map(|(r, m)| (Expr::from_rational(&r), m))
        .collect()
}

/// The roots of the polynomial with the coefficients `c` (constant term
/// first) if all of them are rational and easy to find.
fn split_rational(c: Vec<Rational>) -> Option<Vec<(Rational, usize)>> {
    let (found, rest) = divide_rational_roots(c)?;
    (rest.len() <= 1).then_some(found)
}

/// The rational roots of `c`, if they are easy to find, and what is left
/// after dividing by them.
#[allow(clippy::type_complexity)]
fn divide_rational_roots(mut c: Vec<Rational>) -> Option<(Vec<(Rational, usize)>, Vec<Rational>)> {
    let mut found: Vec<(Rational, usize)> = Vec::new();
    let push = |r: Rational, found: &mut Vec<(Rational, usize)>| match found
        .iter_mut()
        .find(|(q, _)| *q == r)
    {
        Some((_, m)) => *m += 1,
        None => found.push((r, 1)),
    };
    while c.len() > 1 && c[0].is_zero() {
        c.remove(0);
        push(Rational::from(0), &mut found);
    }
    while c.len() > 1 {
        // integer coefficients
        let l = c.iter().fold(rsympy_num::Int::ONE, |l, r| l.lcm(r.denom()));
        let ints: Vec<i64> = c
            .iter()
            .map(|r| (r.numer() * &l.div_exact(r.denom())).as_i64())
            .collect::<Option<_>>()?;
        let (p0, q0) = (ints[0].unsigned_abs(), ints[ints.len() - 1].unsigned_abs());
        if p0 > 10_000 || q0 > 10_000 {
            return None;
        }
        let divisors = |n: u64| (1..=n).filter(move |d| n.is_multiple_of(*d));
        let root = divisors(q0).flat_map(|q| {
            divisors(p0).flat_map(move |p| {
                [p as i64, -(p as i64)]
                    .map(|p| Rational::new(p.into(), (q as i64).into()).expect("a divisor"))
            })
        });
        let zero = |r: &Rational| value_at(&c, r).is_zero();
        let Some(r) = root.into_iter().find(zero) else {
            break;
        };
        // divide by x - r
        let mut q = vec![Rational::from(0); c.len() - 1];
        let mut carry = Rational::from(0);
        for i in (0..q.len()).rev() {
            carry = &c[i + 1] + &(&carry * &r);
            q[i] = carry.clone();
        }
        c = q;
        push(r, &mut found);
    }
    Some((found, c))
}

fn value_at(c: &[Rational], r: &Rational) -> Rational {
    c.iter()
        .rev()
        .fold(Rational::from(0), |acc, v| &(&acc * r) + v)
}

// ---------------------------------------------------------------------------
// singularities

/// The points of `solveset(self.cancel().as_numer_denom()[1], x, domain)`
/// and of `solveset(log's argument, x, domain)` for every log in `e`, that
/// lie strictly between `a` and `b` (`a < b`): the only ones
/// `Expr._eval_interval` looks at.
pub fn singularities_between(e: &Expr, x: &Expr, a: &Expr, b: &Expr) -> Vec<Expr> {
    let mut zero_of = vec![e.as_numer_denom().1];
    zero_of.push(e.expand(true, &Hints::default()).as_numer_denom().1);
    zero_of.extend(
        e.atoms_where(|l| l.is_cls(C::Log))
            .into_iter()
            .map(|l| l.arg(0).clone()),
    );
    for f in zero_of {
        if !never_zero(&f, x, a, b) {
            not_ported("solveset for the singularities of an antiderivative");
        }
    }
    vec![]
}

/// Whether `f` is certain to have no zero for `a < x < b`.
fn never_zero(f: &Expr, x: &Expr, a: &Expr, b: &Expr) -> bool {
    if !has(f, &[Pattern::Expr(x.clone())]) {
        return true; // solveset gives no points to look at
    }
    match f.cls() {
        C::Exp => return true,
        C::Mul => return f.args().iter().all(|g| never_zero(g, x, a, b)),
        C::Pow => return f.arg(0).is_cls(C::Exp1) || never_zero(f.arg(0), x, a, b),
        _ => {}
    }
    let fact = if a.is_extended_nonnegative() == Some(true) {
        crate::Fact::Positive
    } else if b.is_extended_nonpositive() == Some(true) {
        crate::Fact::Negative
    } else {
        crate::Fact::Real
    };
    let d = crate::symbol::dummy(None, &[(fact, true)]);
    if f.subs(x, &d).is_zero() == Some(false) {
        return true;
    }
    if f.has_cls(C::Float) {
        return false;
    }
    let Some(p) = univariate::coeffs(f, x) else {
        return false;
    };
    let side = |e: &Expr| -> Option<Option<Rational>> {
        if e.is_Rational() {
            Some(e.as_rational())
        } else {
            e.is_infinite().filter(|i| *i).map(|_| None)
        }
    };
    match (side(a), side(b)) {
        (Some(a), Some(b)) => univariate::no_root_between(&p, a.as_ref(), b.as_ref()),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// inequalities

/// `solve_rational_inequalities` for one relational `p <cls> 0` in a
/// polynomial with rational coefficients: the set of its solutions.
fn solve_poly_relation(p: &[Rational], cls: C) -> Expr {
    let cannot = || -> ! { not_ported("real_roots of a polynomial with irrational roots") };
    let (mut roots, rest) = divide_rational_roots(p.to_vec()).unwrap_or_else(|| cannot());
    if rest.len() > 1 && !univariate::no_root_between(&rest, None, None) {
        cannot();
    }
    roots.sort_by(|a, b| (&a.0 - &b.0).signum().cmp(&0));
    let one = Rational::from(1);
    let (mut lo, mut parts) = (None::<&Rational>, Vec::new());
    let holds = |sign: i32| match cls {
        C::Equality => sign == 0,
        C::Unequality => sign != 0,
        C::StrictGreaterThan => sign > 0,
        C::GreaterThan => sign >= 0,
        C::StrictLessThan => sign < 0,
        C::LessThan => sign <= 0,
        _ => not_ported("an inequality of this kind"),
    };
    let point =
        |r: Option<&Rational>, infinity: fn() -> Expr| r.map_or_else(infinity, Expr::from_rational);
    for i in 0..=roots.len() {
        let hi = roots.get(i).map(|r| &r.0);
        let inside = match (lo, hi) {
            (None, None) => Rational::from(0),
            (Some(a), None) => a + &one,
            (None, Some(b)) => b - &one,
            (Some(a), Some(b)) => (a + b).div(&Rational::from(2)).expect("two is not zero"),
        };
        if holds(value_at(p, &inside).signum()) {
            let (a, b) = (point(lo, s::negative_infinity), point(hi, s::infinity));
            let at_root = holds(0);
            parts.push(crate::sets::interval_with(
                &a,
                &b,
                !at_root || lo.is_none(),
                !at_root || hi.is_none(),
            ));
        }
        if let Some(r) = hi
            && holds(0)
        {
            parts.push(crate::sets::finite_set(vec![Expr::from_rational(r)]));
        }
        lo = hi;
    }
    crate::sets::intersection(vec![crate::sets::reals(), crate::sets::union(parts)])
}

/// `r.func(r.lhs - r.rhs, 0)` as a polynomial in `v` with rational
/// coefficients.
fn relation_coeffs(r: &Expr, v: &Expr) -> Option<Vec<Rational>> {
    univariate::coeffs(&ops::sub(r.arg(0), r.arg(1)), v)
        .filter(|p| !p.is_empty() && !r.has_cls(C::Float))
}

/// `reduce_inequalities(relationals, v)`, for relationals in `v` alone; the
/// fallback `And(*[_solve_inequality(...)])` is for the errors it raises.
pub fn reduce_inequalities(rels: &[Expr], v: &Expr) -> Expr {
    let gen_ = if v.is_extended_real().is_none() {
        crate::symbol::dummy(v.name(), &[(crate::Fact::ExtendedReal, true)])
    } else {
        v.clone()
    };
    if v.is_extended_real() == Some(false) {
        not_ported("reduce_inequalities with a symbol that is not real");
    }
    let mut sol = crate::sets::reals();
    for r in rels {
        // i.func(i.lhs - i.rhs, 0) can evaluate, by the sign of v
        let rule: PyDict<Expr, Expr> = [(v.clone(), gen_.clone())].into_iter().collect();
        let r = r.xreplace(&rule);
        let r = crate::relational::new_rel(r.cls(), &ops::sub(r.arg(0), r.arg(1)), &s::zero());
        if r.is_cls(C::BooleanTrue) {
            continue;
        }
        if r.is_cls(C::BooleanFalse) {
            return r;
        }
        let Some(p) = relation_coeffs(&r, &gen_) else {
            not_ported("reduce_inequalities for other than polynomial inequalities");
        };
        sol = crate::sets::intersection(vec![sol, solve_poly_relation(&p, r.cls())]);
    }
    let rel = crate::sets::as_relational(&sol, std::slice::from_ref(&gen_));
    let back: PyDict<Expr, Expr> = [(gen_, v.clone())].into_iter().collect();
    rel.xreplace(&back)
}

/// `_solve_inequality(ie, s)`: the inequality with `s` alone on the left,
/// or an And or Or of such.
pub fn solve_inequality(ie: &Expr, sym: &Expr) -> Expr {
    let free = |e: &Expr| e.free_symbols().contains(sym);
    if !free(ie) {
        return ie.clone();
    }
    let ie = if ie.arg(1) == sym {
        crate::relational::reversed(ie)
    } else {
        ie.clone()
    };
    if ie.arg(0) == sym && !free(ie.arg(1)) {
        return ie;
    }

    // True or False if ie evaluates when substituting s with i, else None
    // (unevaluated, or nan for an error in evaluating)
    let classify = |ie: &Expr, i: &Expr| -> Option<bool> {
        let v = crate::error::catch_kind(ErrorKind::TypeError, || ie.subs(sym, i))?;
        match v.cls() {
            C::BooleanTrue => Some(true),
            C::BooleanFalse => Some(false),
            _ => None,
        }
    };
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let expr = ops::sub(ie.arg(0), ie.arg(1));
    let p = as_poly(&expr, sym).unwrap_or_else(|| not_ported("solve_univariate_inequality"));
    if p.float.is_some() || p.terms.is_empty() {
        not_ported("_solve_inequality over this domain");
    }
    if p.degree() > 1 {
        let Some(c) = relation_coeffs(&ie, sym) else {
            not_ported("solve_univariate_inequality");
        };
        let sol = solve_poly_relation(&c, ie.cls());
        let mut rv = crate::sets::as_relational(&sol, std::slice::from_ref(sym));
        // remove restrictions wrt +/-oo that may have been
        // applied when using sets to simplify the relationship
        let okoo = classify(&ie, &oo) == Some(true);
        if okoo && classify(&rv, &oo) == Some(false) {
            rv = rv.subs(&ops::lt(sym, &oo), &s::true_());
        }
        let oknoo = classify(&ie, &noo) == Some(true);
        if oknoo && classify(&rv, &noo) == Some(false) {
            rv = rv.subs(&ops::lt(&noo, sym), &s::true_());
            rv = rv.subs(&ops::gt(sym, &noo), &s::true_());
        }
        if rv.is_cls(C::BooleanTrue) {
            rv = if okoo {
                ops::le(sym, &oo)
            } else {
                ops::lt(sym, &oo)
            };
            if !oknoo {
                rv = crate::logic::boolalg::and(vec![ops::lt(&noo, sym), rv]);
            }
        }
        return rv;
    }
    if p.degree() == 0 {
        return crate::relational::new_rel(ie.cls(), &p.coeff(0), &s::zero());
    }

    // Do a safe inversion of e, moving non-s terms
    // to the rhs and dividing by a nonzero factor if
    // the relational is Eq/Ne; for other relationals
    // the sign must also be positive or negative
    if ie
        .preorder()
        .iter()
        .any(|d| d.is_Pow() && free(d) && d.arg(1).is_negative() != Some(false))
    {
        not_ported("_solve_inequality with denominators");
    }
    let mut rhs = ops::neg(&p.coeff(0));
    let e = ops::mul(&p.coeff(1), sym);
    let ef = crate::exprtools::factor_terms(&e, false, false, false, true);
    let (mut a, mut e) = ef.as_independent(&[Pattern::Expr(sym.clone())], Some(false));
    let eq = matches!(ie.cls(), C::Equality | C::Unequality);
    if a.is_zero() != Some(false) || a.is_negative().is_none() && a.is_positive().is_none() && !eq {
        e = ef;
        a = s::one();
    }
    rhs = ops::div(&rhs, &a);
    let cls = if a.is_positive() == Some(true) {
        ie.cls()
    } else {
        // ie.reversed.func
        match ie.cls() {
            C::StrictLessThan => C::StrictGreaterThan,
            C::LessThan => C::GreaterThan,
            C::StrictGreaterThan => C::StrictLessThan,
            C::GreaterThan => C::LessThan,
            c => c,
        }
    };
    let rv = crate::relational::new_rel(cls, &e, &rhs);

    // return conditions under which the value is
    // valid, too.
    let mut conds = Vec::new();
    for i in [&noo, &oo] {
        if classify(&rv, i) == Some(true) && classify(&ie, i) != Some(true) {
            conds.push(if i == &oo {
                ops::lt(sym, i)
            } else {
                ops::lt(i, sym)
            });
        }
    }
    conds.push(rv);
    crate::logic::boolalg::and(conds)
}

// ---------------------------------------------------------------------------
// sibling integration methods, with the options the engine passes

/// `risch_integrate(f, x, separate_integral=True, conds=conds)`: the
/// elementary part and the `NonElementaryIntegral` that is left (0 if none).
/// `NotImplementedError` where the algorithm gives up.
pub fn risch_integrate_separate(f: &Expr, x: &Expr, conds: &str) -> (Expr, Expr) {
    let kw = vec![
        ("separate_integral", Obj::Bool(true)),
        ("conds", Obj::str(conds)),
    ];
    // (by its name, so that it works from when it has a route)
    let r = call_by_name("sympy.integrals.risch.risch_integrate", &[f, x], kw);
    match dispatch::iterate(&r).as_slice() {
        [h, i] => (sympify_expr(h), sympify_expr(i)),
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    }
}

/// `risch_integrate(f, x, conds=conds)`.
pub fn risch_integrate(f: &Expr, x: &Expr, conds: &str) -> Expr {
    if conds != "piecewise" {
        not_ported("risch_integrate with conds");
    }
    super::risch::risch_integrate(f, x)
}

/// `NonElementaryIntegral(f, x)`.
pub fn non_elementary_integral(f: &Expr, x: &Expr) -> Expr {
    let name = "sympy.integrals.risch.NonElementaryIntegral";
    sympify_expr(&call_by_name(name, &[f, x], vec![]))
}

/// `heurisch_wrapper(f, x, hints=[])` for `conds` "piecewise", else
/// `heurisch(f, x, hints=[])`. (The empty list is not the default `None`:
/// with it the algorithm tries `li`, `erf`, `erfi`, ... as well.)
pub fn heurisch_with_hints(f: &Expr, x: &Expr, conds: &str) -> Option<Expr> {
    let name = match conds {
        "piecewise" => "sympy.integrals.heurisch.heurisch_wrapper",
        _ => "sympy.integrals.heurisch.heurisch",
    };
    match call_by_name(name, &[f, x], vec![("hints", Obj::list(vec![]))]) {
        Obj::None => None,
        o => Some(sympify_expr(&o)),
    }
}

/// `simplify.fu.sincos_to_sum(expr)`.
pub fn sincos_to_sum(e: &Expr) -> Expr {
    if !e.has_cls(C::Sin) && !e.has_cls(C::Cos) {
        return e.clone();
    }
    crate::fu::sincos_to_sum(e)
}

/// `list(singularities(f, x))`.
pub fn singularities(f: &Expr, x: &Expr) -> Vec<Expr> {
    crate::sets::iter::list(&crate::calculus::singularities::singularities(f, x, None))
}
