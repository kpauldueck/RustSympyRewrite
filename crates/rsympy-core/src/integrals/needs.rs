//! What the integration engine asks of SymPy packages that are ported
//! elsewhere (polys, limits, solvers, simplify), in one place: the cases it
//! can decide exactly by itself, and a `not_ported` with the SymPy name for
//! the rest. Replace a body here by the real call when its package lands.

use rsympy_num::Rational;

use crate::add::add;
use crate::basic::has;
use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::decompose_power_int;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::univariate;

/// `limit(e, z, z0, dir)`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    crate::limit::limit(e, z, z0, dir).doit(&Hints::flags(&[("deep", false)]))
}

/// `solve(f, x)`.
pub fn solve(f: &Expr, x: &Expr) -> Vec<Expr> {
    // one linear equation whose solution is a number or a single term
    if let Some(p) = as_poly(f, x)
        && let [(1, a)] | [(1, a), (0, _)] = p.terms.as_slice()
    {
        let b = p.coeff(0);
        if a.is_Rational() && (b.is_Rational() || !b.is_Add() && b.is_a(Tag::Expr)) {
            return vec![ops::neg(&ops::div(&b, a))];
        }
    }
    not_ported("solve")
}

/// `e.factor()`.
pub fn factor(e: &Expr) -> Expr {
    if e.is_cls(C::Integral) {
        return super::engine::eval_factor(e);
    }
    if e.is_Atom() || e.is_a(Tag::AppliedUndef) {
        return e.clone();
    }
    not_ported("factor")
}

/// `simplify(e, **kwargs)`.
pub fn simplify(_e: &Expr) -> Expr {
    not_ported("simplify")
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
        .any(|e| sum_in_exponent(e) || e.is_cls(C::Piecewise) || e.is_a(Tag::Boolean))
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
            !f.is_Add() && !f.as_base_exp().0.is_Add()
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
fn split_rational(mut c: Vec<Rational>) -> Option<Vec<(Rational, usize)>> {
    let mut found: Vec<(Rational, usize)> = Vec::new();
    let push = |r: Rational, found: &mut Vec<(Rational, usize)>| {
        match found.iter_mut().find(|(q, _)| *q == r) {
            Some((_, m)) => *m += 1,
            None => found.push((r, 1)),
        }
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
        let r = root.into_iter().find(|r| {
            c.iter()
                .rev()
                .fold(Rational::from(0), |acc, v| &(&acc * r) + v)
                .is_zero()
        })?;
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
    Some(found)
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
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let open = |a: &Expr, b: &Expr| crate::sets::interval_with(a, b, true, true);
    let mut sol = crate::sets::reals();
    for r in rels {
        // i.func(i.lhs - i.rhs, 0) can evaluate, by the sign of v
        let r = {
            let rule: PyDict<Expr, Expr> = [(v.clone(), gen_.clone())].into_iter().collect();
            let r = r.xreplace(&rule);
            crate::relational::new_rel(r.cls(), &ops::sub(r.arg(0), r.arg(1)), &s::zero())
        };
        if r.is_cls(C::BooleanTrue) {
            continue;
        }
        if r.is_cls(C::BooleanFalse) {
            return r;
        }
        let Some(p) = univariate::coeffs(&ops::sub(r.arg(0), r.arg(1)), &gen_)
            .filter(|p| p.len() == 2 && !r.has_cls(C::Float))
        else {
            not_ported("reduce_inequalities for more than linear inequalities");
        };
        let root = Expr::from_rational(&-&p[0].div(&p[1]).expect("a leading coefficient"));
        let up = p[1].signum() > 0;
        let part = match r.cls() {
            C::Equality => crate::sets::finite_set(vec![root]),
            C::Unequality => crate::sets::union(vec![open(&noo, &root), open(&root, &oo)]),
            C::StrictGreaterThan | C::GreaterThan | C::StrictLessThan | C::LessThan => {
                let strict = matches!(r.cls(), C::StrictGreaterThan | C::StrictLessThan);
                let gt = matches!(r.cls(), C::StrictGreaterThan | C::GreaterThan);
                if gt == up {
                    crate::sets::interval_with(&root, &oo, strict, true)
                } else {
                    crate::sets::interval_with(&noo, &root, true, strict)
                }
            }
            _ => not_ported("reduce_inequalities for this condition"),
        };
        sol = crate::sets::intersection(vec![sol, part]);
    }
    let rel = crate::sets::as_relational(&sol, std::slice::from_ref(&gen_));
    let back: PyDict<Expr, Expr> = [(gen_, v.clone())].into_iter().collect();
    rel.xreplace(&back)
}

// ---------------------------------------------------------------------------
// sibling integration methods, with the options the engine passes

/// `risch_integrate(f, x, separate_integral=True, conds=conds)`: the
/// elementary part and the `NonElementaryIntegral` that is left (0 if none).
/// `NotImplementedError` where the algorithm gives up.
pub fn risch_integrate_separate(_f: &Expr, _x: &Expr, _conds: &str) -> (Expr, Expr) {
    not_ported("risch_integrate(separate_integral=True)")
}

/// `risch_integrate(f, x, conds=conds)`.
pub fn risch_integrate(f: &Expr, x: &Expr, conds: &str) -> Expr {
    if conds != "piecewise" {
        not_ported("risch_integrate with conds");
    }
    super::risch::risch_integrate(f, x)
}

/// `NonElementaryIntegral(f, x)`.
pub fn non_elementary_integral(_f: &Expr, _x: &Expr) -> Expr {
    not_ported("NonElementaryIntegral")
}

/// `heurisch_wrapper(f, x, hints=[])` for `conds` "piecewise", else
/// `heurisch(f, x, hints=[])`. (The empty list is not the default `None`:
/// with it the algorithm tries `li`, `erf`, `erfi`, ... as well.)
pub fn heurisch_with_hints(_f: &Expr, _x: &Expr, _conds: &str) -> Option<Expr> {
    not_ported("heurisch(hints=[])")
}

/// `simplify.fu.sincos_to_sum(expr)`.
pub fn sincos_to_sum(e: &Expr) -> Expr {
    if !e.has_cls(C::Sin) && !e.has_cls(C::Cos) {
        return e.clone();
    }
    not_ported("sincos_to_sum")
}

/// `list(singularities(f, x))`.
pub fn singularities(_f: &Expr, _x: &Expr) -> Vec<Expr> {
    not_ported("singularities")
}
