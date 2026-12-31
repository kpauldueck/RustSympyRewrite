//! `compute_fps` and the algorithms behind it: the formula of the `k`-th
//! coefficient of a power series.
//!
//! [`rational_algorithm`] works on a partial fraction decomposition of a
//! derivative; [`hyper_algorithm`] finds a simple differential equation of
//! the function, turns it into a recurrence for the coefficients and solves
//! that.

use rsympy_num::Int;

use super::{new, patterns, terms_before_overlap};
use crate::add::add as new_add;
use crate::basic::{Pattern, SubsArgs, atoms, has, subs};
use crate::compare::as_ordered_terms;
use crate::derivative;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, UndefData};
use crate::exprtools::{py_gt, py_lt};
use crate::functions::factorials::{binomial, factorial, rf};
use crate::functions::piecewise::piecewise;
use crate::functions::{self, Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul as new_mul;
use crate::numbers::{self, s};
use crate::ops;
use crate::polyhooks;
use crate::powsimp::{Combine, powsimp};
use crate::py::PyDict;
use crate::series::outside::limit_at_zero;
use crate::series::protocol::leadterm;
use crate::series::sequences::{self, Limits, range_index, sequence};
use crate::simptools::collect;
use crate::symbol;

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn one() -> Expr {
    s::one()
}

fn deps(e: &Expr) -> [Pattern; 1] {
    [Pattern::Expr(e.clone())]
}

/// `f.diff(x, i)`.
fn nth_diff(f: &Expr, x: &Expr, i: i64) -> Expr {
    derivative::diff(f, &[x.clone(), int(i)])
}

/// `e.expand()`.
fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// `e.free_symbols.difference(others)`.
fn other_symbols(e: &Expr, others: &[&Expr]) -> Vec<Expr> {
    let mut free = e.free_symbols();
    free.retain(|v| !others.contains(&v));
    free
}

/// `rational_algorithm(f, x, k, order, full)`: the formula of the
/// coefficients of a function with a rational derivative, the terms outside
/// of it, and how many derivatives that took.
pub fn rational_algorithm(
    f: &Expr,
    x: &Expr,
    k: &Expr,
    order: i64,
    full: bool,
) -> Option<(Expr, Expr, i64)> {
    let mut diff = f.clone();
    let mut ds = Vec::new(); // list of diff
    for i in 0..=order {
        if i > 0 {
            diff = diff.diff(x);
        }
        if diff.is_rational_function(std::slice::from_ref(x)) != Some(true) {
            ds.push(diff.clone());
            continue;
        }
        let (mut coeff, mut sep) = (s::zero(), s::zero());
        let mut terms = polyhooks::apart_with(&diff, Some(x), full);
        if has(&terms, &[Pattern::Class(C::RootSum)]) {
            terms = terms.doit(&Hints::default());
        }
        for t in terms.add_args() {
            match geometric_coefficient(&t, x, k) {
                Some(ak) => coeff = ops::add(&coeff, &ak),
                None => sep = ops::add(&sep, &t),
            }
        }
        // Hacky, better way?
        if coeff.is_zero() == Some(true)
            || coeff.has(x)
            || [s::complex_infinity(), s::infinity(), s::nan()]
                .iter()
                .any(|v| coeff.has(v))
        {
            return None;
        }
        for j in 0..i {
            coeff = ops::div(&coeff, &ops::add(&ops::add(k, &int(j)), &one()));
            sep = polyhooks::integrate(&sep, x);
            // constant of integration
            let d = ds.pop().expect("one for each derivative");
            sep = ops::add(&sep, &limit_at_zero(&ops::sub(&d, &sep), x));
        }
        return Some((coeff.subs(k, &ops::sub(k, &int(i))), sep, i));
    }
    None
}

/// The coefficient of `x**k` in the partial fraction `t`, or `None` if it
/// has no `x` in the denominator or a pole at 0.
fn geometric_coefficient(t: &Expr, x: &Expr, k: &Expr) -> Option<Expr> {
    let (mut num, mut den) = t.as_numer_denom();
    if !den.has(x) {
        return None;
    }
    if den.is_Mul() {
        // m*(n*x - a)**j -> (n*x - a)**j
        let (m, rest) = den.as_independent(&deps(x), None);
        den = rest;
        num = ops::div(&num, &m);
    }
    // (n*x - a)**j -> (x - b)
    let (den, j) = den.as_base_exp();
    let (mut a, xterm) = den.as_coeff_add_deps(&deps(x));
    // term -> m/x**n
    if !a.truthy() {
        return None;
    }
    let xc = xterm
        .first()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
        .coeff(x, 1, false);
    a = ops::div(&a, &ops::neg(&xc));
    num = ops::div(&num, &ops::pow(&xc, &j));
    let jk = ops::add(&j, k);
    let choose = binomial(&ops::sub(&jk, &one()), k).rewrite("factorial");
    let ak = ops::mul(&ops::pow(&s::negative_one(), &j), &num);
    Some(ops::div(&ops::mul(&ak, &choose), &ops::pow(&a, &jk)))
}

/// `rational_independent(terms, x)`: the terms added up into groups that no
/// rational function relates.
pub fn rational_independent(terms: &[Expr], x: &Expr) -> Vec<Expr> {
    let Some((first, rest)) = terms.split_first() else {
        return vec![];
    };
    let dependent = |t: &Expr| t.as_independent(&deps(x), None).1;
    let mut ind = vec![first.clone()];
    for t in rest {
        let n = dependent(t);
        let related = ind.iter().position(|term| {
            polyhooks::cancel(&ops::div(&n, &dependent(term)))
                .is_rational_function(std::slice::from_ref(x))
                == Some(true)
        });
        match related {
            Some(i) => ind[i] = ops::add(&ind[i], t),
            None => ind.push(t.clone()),
        }
    }
    ind
}

/// The unknown function `g` of the equations.
#[derive(Clone)]
pub struct Unknown(pub std::sync::Arc<UndefData>);

impl Unknown {
    /// `g(arg)`.
    pub fn at(&self, arg: &Expr) -> Expr {
        functions::call_undefined(&self.0, vec![arg.clone()])
    }

    /// `Derivative(g(x), x, i)`.
    fn derivative(&self, x: &Expr, i: i64) -> Expr {
        derivative::derivative(&self.at(x), &[x.clone(), int(i)])
    }
}

/// `dict(zip(syms, solution))` for the solution of `linsolve(eqs, syms)`.
fn linsolve(eqs: &[Expr], syms: &[Expr]) -> Vec<(Expr, Expr)> {
    let solution = polyhooks::linsolve(eqs, syms);
    let values = solution.iter().flat_map(|s| s.args().to_vec());
    syms.iter().cloned().zip(values).collect()
}

/// `e.subs(dict)`.
fn subs_all(e: &Expr, pairs: Vec<(Expr, Expr)>) -> Expr {
    subs(e, SubsArgs::Unordered(pairs), false)
}

/// `DE.factor().as_coeff_mul(Derivative)[1][0]`, collected by the first
/// derivative.
fn primitive_equation(de: &Expr, first: &Expr) -> Expr {
    let (_, rest) = polyhooks::factor(de).as_coeff_mul_deps(&[Pattern::Class(C::Derivative)]);
    collect(first_of(&rest), std::slice::from_ref(first), None, false)
}

fn first_of(v: &[Expr]) -> &Expr {
    v.first()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `simpleDE(f, x, g, order)`: differential equations of `f` of the orders 1
/// to `order` with coefficients rational in `x`, one at a time.
pub struct SimpleDE {
    f: Expr,
    x: Expr,
    g: Unknown,
    order: i64,
    /// `a0, a1, ...`, the unknown coefficients.
    a: Vec<Expr>,
    k: i64,
    found: bool,
}

/// See [`SimpleDE`].
pub fn simple_de(f: &Expr, x: &Expr, g: &Unknown, order: i64) -> SimpleDE {
    let a = (0..order)
        .map(|i| symbol::symbol(&format!("a{i}")))
        .collect();
    SimpleDE {
        f: f.clone(),
        x: x.clone(),
        g: g.clone(),
        order,
        a,
        k: 0,
        found: false,
    }
}

impl SimpleDE {
    /// `f.diff(x, k) + a0*f + a1*f.diff(x) + ...`
    fn equation(&self, f: &Expr) -> Expr {
        let lower = (0..self.k)
            .zip(&self.a)
            .map(|(i, a)| ops::mul(a, &nth_diff(f, &self.x, i)));
        ops::add(&nth_diff(f, &self.x, self.k), &new_add(lower.collect()))
    }
}

impl Iterator for SimpleDE {
    /// The equation (`... = 0`) and its order.
    type Item = (Expr, i64);

    fn next(&mut self) -> Option<(Expr, i64)> {
        while self.k < self.order {
            self.k += 1;
            let k = self.k as usize;
            let g = self.g.at(&self.x);
            let (eq, mut de) = (self.equation(&self.f), self.equation(&g));
            let terms = as_ordered_terms(&expand(&eq), None);
            let ind = rational_independent(&terms, &self.x);
            if self.found || ind.len() == k {
                let sol = linsolve(&ind, &self.a[..k]);
                if !sol.is_empty() {
                    self.found = true;
                    de = subs_all(&de, sol);
                }
                de = de.as_numer_denom().0;
                let first = derivative::derivative(&g, &[]);
                return Some((primitive_equation(&de, &first), self.k));
            }
        }
        None
    }
}

/// `DE.atoms(Function).pop()`: the unknown function in an equation.
fn unknown_in(de: &Expr) -> Expr {
    match atoms(de, &[Pattern::Tag(Tag::Function)]).as_slice() {
        [g] => g.clone(),
        [] => raise(ErrorKind::KeyError, "pop from an empty set"),
        _ => not_ported("an equation with several functions: SymPy takes any"),
    }
}

/// `d.derivative_count`, or 0 for the function itself.
fn order_of(d: &Expr) -> Expr {
    if d.is_Derivative() {
        derivative::derivative_count(d)
    } else {
        s::zero()
    }
}

/// `exp_re(DE, r, k)`: the recurrence for the coefficients times factorials,
/// of an equation with constant coefficients.
pub fn exp_re(de: &Expr, r: &Unknown, k: &Expr) -> Expr {
    let g = unknown_in(de);
    let mut re = s::zero();
    let mut mini: Option<Expr> = None;
    for t in de.add_args() {
        let (coeff, d) = t.as_independent(&deps(&g), None);
        let j = order_of(&d);
        re = ops::add(&re, &ops::mul(&coeff, &r.at(&ops::add(k, &j))));
        if mini.as_ref().is_none_or(|m| py_lt(&j, m)) {
            mini = Some(j);
        }
    }
    match mini {
        Some(m) if m.truthy() => re.subs(k, &ops::sub(k, &m)),
        _ => re,
    }
}

/// `hyper_re(DE, r, k)`: the recurrence for the coefficients.
pub fn hyper_re(de: &Expr, r: &Unknown, k: &Expr) -> Expr {
    let g = unknown_in(de);
    let x = match atoms(&g, &[Pattern::Tag(Tag::Symbol)]).as_slice() {
        [x] => x.clone(),
        [] => raise(ErrorKind::KeyError, "pop from an empty set"),
        _ => not_ported("a function of several symbols: SymPy takes any"),
    };
    let mut re = s::zero();
    let mut mini: Option<Expr> = None;
    for t in expand(de).add_args() {
        let (coeff, d) = t.as_independent(&deps(&g), None);
        let (c, v) = coeff.as_independent(&deps(&x), None);
        let l = v.as_coeff_exponent(&x).1;
        let j = order_of(&d);
        let rising = rf(&ops::sub(&ops::add(k, &one()), &l), &j);
        let at = ops::sub(&ops::add(k, &j), &l);
        let term = ops::mul(&ops::mul(&c, &rising), &r.at(&at));
        re = ops::add(&re, &term);
        let shift = ops::sub(&j, &l);
        if mini.as_ref().is_none_or(|m| py_lt(&shift, m)) {
            mini = Some(shift);
        }
    }
    let mini = mini.expect("an Add has terms");
    let re = re.subs(k, &ops::sub(k, &mini));
    collect(&re, &[r.at(&ops::add(k, &wild_m()))], None, false)
}

/// `Wild('m')`.
fn wild_m() -> Expr {
    symbol::wild_with("m", vec![], vec![], &[])
}

// ---------------------------------------------------------------------------
// hypergeometric recurrences

/// `Q(k)*a(k + m) = P(k)*a(k)`, a recurrence for the coefficients of `f`.
#[derive(Clone)]
struct Recurrence {
    f: Expr,
    p: Expr,
    q: Expr,
    m: Expr,
}

/// The coefficients at the indices `m*k + i`: `(formula, m*k + i)`.
type Solutions = Vec<(Expr, Expr)>;

impl Recurrence {
    /// `P` and `Q` at another `k`.
    fn replace_k(&mut self, k: &Expr, new_k: &Expr) {
        self.p = self.p.subs(k, new_k);
        self.q = self.q.subs(k, new_k);
    }

    /// `_transformation_a`: for `f*x**(-shift)`.
    fn shift(&mut self, x: &Expr, k: &Expr, shift: &Expr) {
        self.f = ops::mul(&self.f, &ops::pow(x, &ops::neg(shift)));
        self.replace_k(k, &ops::add(k, shift));
    }

    /// `_transformation_c`: for `f` at `x**scale`.
    fn scale(&mut self, x: &Expr, k: &Expr, scale: &Expr) {
        self.f = self.f.subs(x, &ops::pow(x, scale));
        self.replace_k(k, &ops::div(k, scale));
        self.m = ops::mul(&self.m, scale);
    }

    /// `_transformation_e`: for the derivative of `f`.
    fn differentiate(&mut self, x: &Expr, k: &Expr) {
        self.f = self.f.diff(x);
        let next = ops::add(k, &one());
        self.replace_k(k, &next);
        let p = ops::add(&ops::add(k, &self.m), &one());
        self.p = ops::mul(&self.p, &p);
        self.q = ops::mul(&self.q, &next);
    }
}

/// `f.diff(x, i).limit(x, 0) / factorial(i)`.
fn taylor_coefficient(f: &Expr, x: &Expr, i: &Int) -> Expr {
    let Some(i) = i.as_i64() else {
        not_ported("a Taylor coefficient of a very high order")
    };
    let value = limit_at_zero(&nth_diff(f, x, i), x);
    ops::div(&value, &factorial(&int(i)))
}

/// `range(start, stop)` of exact integers.
fn range(start: Int, stop: &Int) -> impl Iterator<Item = Int> {
    let stop = stop.clone();
    std::iter::successors(Some(start), |i| Some(i + &Int::ONE)).take_while(move |i| *i < stop)
}

/// `_compute_formula(f, x, P, Q, k, m, k_max)`.
fn compute_formula(re: &Recurrence, x: &Expr, k: &Expr, k_max: &Expr) -> Solutions {
    let mut sol = Vec::new();
    let from = range_index(&ops::add(k_max, &one()));
    let to = range_index(&ops::add(&ops::add(k_max, &re.m), &one()));
    for i in range(from, &to) {
        if i.is_negative() {
            continue;
        }
        let r = taylor_coefficient(&re.f, x, &i);
        if r.is_zero() == Some(true) {
            continue;
        }
        let kterm = ops::add(&ops::mul(&re.m, k), &Expr::integer(i));
        let mut res = r;
        let (p, q) = (re.p.subs(k, &kterm), re.q.subs(k, &kterm));
        let inverse = ops::div(&one(), k);
        let leading = |p: &Expr| leadterm(&p.subs(k, &inverse), k, None, &s::zero()).0;
        let (c1, c2) = (leading(&p), leading(&q));
        let ratio = ops::div(&ops::neg(&c1), &c2);
        res = ops::mul(&res, &ops::pow(&ratio, k));
        let rising = |p: &Expr| {
            let factors = polyhooks::roots(p, k)
                .iter()
                .map(|(r, mul)| ops::pow(&rf(&ops::neg(r), k), mul))
                .collect();
            new_mul(factors)
        };
        res = ops::mul(&res, &rising(&p));
        res = ops::div(&res, &rising(&q));
        sol.push((res, kterm));
    }
    sol
}

/// `Min(*roots)` or `Max(*roots)`, 0 without any.
fn extreme_root(cls: C, p: &Expr, k: &Expr) -> Expr {
    let roots: Vec<Expr> = polyhooks::roots(p, k).keys().cloned().collect();
    if roots.is_empty() {
        s::zero()
    } else {
        call(cls, roots)
    }
}

/// `Rational(a, b)`; a float counts as the fraction that it is.
fn rational(a: &Expr, b: &Expr) -> Expr {
    let exact = |e: &Expr| {
        if e.is_Float() {
            crate::numbers::float_to_rational(e)
        } else {
            e.clone()
        }
    };
    let (a, b) = (&exact(a), &exact(b));
    if !a.is_Rational() || !b.is_Rational() {
        raise(ErrorKind::TypeError, "invalid input");
    }
    ops::div(a, b)
}

/// `_rsolve_hypergeometric(f, x, P, Q, k, m)`: the solutions, the terms
/// outside of them, and the highest power of `x` among those.
fn solve_recurrence(mut re: Recurrence, x: &Expr, k: &Expr) -> Option<(Solutions, Expr, Expr)> {
    // transformation - c
    let mut scale = Int::ONE;
    let (proots, qroots) = (polyhooks::roots(&re.p, k), polyhooks::roots(&re.q, k));
    for r in proots.keys().chain(qroots.keys()) {
        if r.is_rational() == Some(true) {
            let denominator = r.as_numer_denom().1;
            let Some(q) = denominator.as_int() else {
                not_ported("lcm of the denominators of roots that are no Rationals")
            };
            scale = scale.lcm(q);
        }
    }
    let scale = Expr::integer(scale);
    re.scale(x, k, &scale);

    // transformation - a
    let shift = ops::add(&extreme_root(C::Min, &re.q, k), &re.m);
    re.shift(x, k, &shift);

    let l = limit_at_zero(&ops::mul(x, &re.f), x);
    // Ideally should only be l != 0
    if !l.is_cls(C::Limit) && !numbers::py_eq(&l, &s::zero()) {
        return None;
    }

    let k_max = extreme_root(C::Max, &re.q, k);
    let (mut ind, mut mp) = (s::zero(), s::negative_infinity());
    let to = range_index(&ops::add(&ops::add(&k_max, &re.m), &one()));
    for i in range(Int::ZERO, &to) {
        let r = taylor_coefficient(&re.f, x, &i);
        let i = Expr::integer(i);
        if r.is_finite() == Some(false) {
            let old_f = re.f.clone();
            re.shift(x, k, &i);
            re.differentiate(x, k);
            let Some((sol, ind, mp)) = solve_recurrence(re, x, k) else {
                raise(
                    ErrorKind::TypeError,
                    "cannot unpack non-iterable NoneType object",
                )
            };
            let sol = sol.into_iter().map(|(res, cond)| {
                // _apply_integrate, _apply_shift
                let next = ops::add(&cond, &one());
                let step = cond.as_coeff_Add(false).1.coeff(k, 1, false);
                (ops::div(&res, &ops::mul(&next, &step)), ops::add(&next, &i))
            });
            let sol = sol.collect();
            let ind = polyhooks::integrate(&ind, x);
            // constant of integration
            let ind = ops::add(&ind, &limit_at_zero(&ops::sub(&old_f, &ind), x));
            return Some((sol, ind, ops::add(&mp, &one())));
        }
        if r.truthy() {
            let power = ops::add(&i, &shift);
            ind = ops::add(&ind, &ops::mul(&r, &ops::pow(x, &power)));
            let pow_x = rational(&power, &scale);
            if py_gt(&pow_x, &mp) {
                mp = pow_x; // maximum power of x
            }
        }
    }
    let ind = ind.subs(x, &ops::pow(x, &ops::div(&one(), &scale)));

    let sol = compute_formula(&re, x, k, &k_max)
        .into_iter()
        .map(|(res, cond)| (res, ops::div(&ops::add(&cond, &shift), &scale)))
        .collect();
    Some((sol, ind, mp))
}

/// The formula of the coefficients, the terms outside of it, and the first
/// index: what the algorithms return.
pub type Formula = (Expr, Expr, Expr);

/// `frac(j)`.
fn frac(j: &Expr) -> Expr {
    if !j.is_Rational() {
        not_ported("frac of an expression that is no Rational");
    }
    ops::sub(j, &call(C::Floor, vec![j.clone()]))
}

/// `rsolve_hypergeometric(f, x, P, Q, k, m)`: solves
/// `Q(k)*a(k + m) - P(k)*a(k) = 0` for the coefficients of `f`.
pub fn rsolve_hypergeometric(
    f: &Expr,
    x: &Expr,
    p: &Expr,
    q: &Expr,
    k: &Expr,
    m: &Expr,
) -> Option<Formula> {
    let re = Recurrence {
        f: f.clone(),
        p: p.clone(),
        q: q.clone(),
        m: m.clone(),
    };
    let (solutions, mut ind, mp) = solve_recurrence(re, x, k)?;

    let mut by_condition: PyDict<Expr, Expr> = PyDict::new();
    for (mut res, cond) in solutions {
        let (mut j, mk) = cond.as_coeff_Add(false);
        let c = mk.coeff(k, 1, false);
        if j.is_integer() == Some(false) {
            res = ops::mul(&res, &ops::pow(x, &frac(&j)));
            j = call(C::Floor, vec![j]);
        }
        res = res.subs(k, &ops::div(&ops::sub(k, &j), &c));
        let cond = crate::relational::new_rel_args(
            C::Equality,
            &[ops::rem(k, &c), ops::rem(&j, &c)],
            None,
        );
        // Group together formula for same conditions
        let sum = by_condition.get(&cond).cloned().unwrap_or_else(s::zero);
        by_condition.insert(cond, ops::add(&sum, &res));
    }
    let mut pieces: Vec<(Expr, Expr)> = by_condition
        .iter()
        .map(|(cond, res)| (res.clone(), cond.clone()))
        .collect();
    pieces.push((s::zero(), s::true_()));
    let sol = piecewise(pieces);

    let mut first = if mp.is_cls(C::NegativeInfinity) {
        s::zero()
    } else if mp.is_integer() == Some(false) {
        call(C::Ceiling, vec![mp])
    } else {
        ops::add(&mp, &one())
    };
    // save all the terms of form 1/x**k in ind
    if py_lt(&first, &s::zero()) {
        let formula = ops::mul(&sol, &ops::pow(x, k));
        let limits = Limits::Full(k.clone(), first, s::negative_one());
        let terms = sequences::terms(&sequence(&formula, limits));
        let sum = terms.iter().fold(s::zero(), |sum, t| ops::add(&sum, t));
        ind = ops::add(&ind, &sum);
        first = s::zero();
    }
    Some((sol, ind, first))
}

/// `_solve_hyper_RE(f, x, RE, g, k)`: a recurrence of two terms.
fn solve_hyper_re(f: &Expr, x: &Expr, re: &Expr, k: &Expr) -> Option<Formula> {
    if re.add_args().len() != 2 {
        return None;
    }
    let gs = atoms(re, &[Pattern::Tag(Tag::Function)]);
    let [g0, g1] = gs.as_slice() else {
        raise(ErrorKind::ValueError, "not two values to unpack")
    };
    let (p, q) = (re.coeff(g0, 1, false), re.coeff(g1, 1, false));
    let m = ops::sub(g1.arg(0), g0.arg(0));
    if py_lt(&m, &s::zero()) {
        rsolve_hypergeometric(f, x, &q, &p, k, &ops::abs(&m))
    } else {
        rsolve_hypergeometric(f, x, &p, &q, k, &m)
    }
}

/// `{g(0): f(0), g(1): f'(0), ...}` for the initial conditions of `rsolve`;
/// `with_factorials` divides by `i!`.
fn initial_values(
    f: &Expr,
    x: &Expr,
    re: &Expr,
    (g, k): (&Unknown, &Expr),
    with_factorials: bool,
) -> Vec<(Expr, Expr)> {
    let mut f = f.clone();
    let mut init = Vec::new();
    for i in 0..re.add_args().len() as i64 {
        if i > 0 {
            f = f.diff(x);
        }
        let mut value = limit_at_zero(&f, x);
        if with_factorials {
            value = ops::div(&value, &factorial(&int(i)));
        }
        init.push((g.at(k).subs(k, &int(i)), value));
    }
    init
}

/// `_solve_explike_DE(f, x, DE, g, k)`: an equation with constant
/// coefficients.
fn solve_explike_de(f: &Expr, x: &Expr, de: &Expr, g: &Unknown, k: &Expr) -> Option<Formula> {
    let gx = [Pattern::Undef(g.0.clone())];
    for t in de.add_args() {
        if !t.as_independent(&gx, None).0.free_symbols().is_empty() {
            return None;
        }
    }
    let re = exp_re(de, g, k);
    let init = initial_values(f, x, &re, (g, k), false);
    let sol = polyhooks::rsolve(&re, &g.at(k), &init).filter(Expr::truthy)?;
    Some((ops::div(&sol, &factorial(k)), s::zero(), s::zero()))
}

/// `_solve_simple(f, x, DE, g, k)`: the recurrence given to `rsolve`.
fn solve_simple(f: &Expr, x: &Expr, de: &Expr, g: &Unknown, k: &Expr) -> Option<Formula> {
    let re = hyper_re(de, g, k);
    let init = initial_values(f, x, &re, (g, k), true);
    let sol = polyhooks::rsolve(&re, &g.at(k), &init).filter(Expr::truthy)?;
    Some((sol, s::zero(), s::zero()))
}

/// `_transform_explike_DE(DE, g, x, order, syms)`: the free coefficients
/// chosen so that the equation has constant ones.
fn transform_explike_de(de: &Expr, g: &Unknown, x: &Expr, order: i64, syms: &[Expr]) -> Expr {
    let mut eq = Vec::new();
    let highest = de.coeff(&g.derivative(x, order), 1, false);
    for i in 0..order {
        let coeff = de.coeff(&g.derivative(x, i), 1, false);
        let coeff = expand(&ops::div(&coeff, &highest));
        eq.extend(collect(&coeff, std::slice::from_ref(x), None, false).add_args());
    }
    if !eq.iter().any(|e| e.has(x)) {
        eq.retain(|e| has(e, &[Pattern::Tag(Tag::Symbol)]));
    }
    if !eq.is_empty() {
        let sol = linsolve(&eq, syms);
        if !sol.is_empty() {
            let first = derivative::derivative(&g.at(x), &[]);
            return primitive_equation(&subs_all(de, sol), &first);
        }
    }
    de.clone()
}

/// `_transform_DE_RE(DE, g, k, order, syms)`: the recurrence, with the free
/// coefficients chosen so that it has two terms.
fn transform_de_re(de: &Expr, g: &Unknown, k: &Expr, order: i64, syms: &[Expr]) -> Expr {
    let mut re = hyper_re(de, g, k);
    let at = |i: i64| g.at(&ops::add(k, &int(i)));
    let eq: Vec<Expr> = (1..order).map(|i| re.coeff(&at(i), 1, false)).collect();
    let sol = linsolve(&eq, syms);
    if !sol.is_empty() {
        re = polyhooks::factor(&subs_all(&re, sol)).as_numer_denom().0;
        re = collect(&re, &[g.at(&ops::add(k, &wild_m()))], None, false);
        let (_, rest) = re.as_coeff_mul_deps(&[Pattern::Undef(g.0.clone())]);
        re = first_of(&rest).clone();
        // smallest order should be g(k)
        for i in 1..order {
            if re.coeff(&at(i), 1, false).truthy() {
                re = re.subs(k, &ops::sub(k, &int(i)));
                break;
            }
        }
    }
    re
}

/// `solve_de(f, x, DE, order, g, k)`: the coefficients from an equation.
pub fn solve_de(
    f: &Expr,
    x: &Expr,
    de: &Expr,
    order: i64,
    g: &Unknown,
    k: &Expr,
) -> Option<Formula> {
    let mut syms = other_symbols(de, &[x]);
    // (a set in SymPy; the order only changes how a solution with free
    // parameters is written)
    crate::compare::sorted_default(&mut syms);
    let re = if syms.is_empty() {
        hyper_re(de, g, k)
    } else {
        transform_de_re(de, g, k, order, &syms)
    };
    if other_symbols(&re, &[k]).is_empty()
        && let Some(sol) = solve_hyper_re(f, x, &re, k)
    {
        return Some(sol);
    }
    let de = if syms.is_empty() {
        de.clone()
    } else {
        transform_explike_de(de, g, x, order, &syms)
    };
    if other_symbols(&de, &[x]).is_empty() {
        return solve_explike_de(f, x, &de, g, k);
    }
    None
}

/// `hyper_algorithm(f, x, k, order)`.
pub fn hyper_algorithm(f: &Expr, x: &Expr, k: &Expr, order: i64) -> Option<Formula> {
    let g = Unknown(functions::application::undefined_function("g", &[], None));
    let mut des = Vec::new(); // list of DE's
    for (de, i) in simple_de(f, x, &g, order) {
        if let Some(sol) = solve_de(f, x, &de, i, &g, k) {
            return Some(sol);
        }
        if other_symbols(&de, &[x]).is_empty() {
            des.push(de);
        }
    }
    // If nothing works, try plain rsolve
    des.iter().find_map(|de| solve_simple(f, x, de, &g, k))
}

// ---------------------------------------------------------------------------
// compute_fps

/// The options of [`compute_fps`] and [`fps`].
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Whether to use [`hyper_algorithm`].
    pub hyper: bool,
    /// The highest derivative to look at.
    pub order: i64,
    /// Whether to use [`rational_algorithm`].
    pub rational: bool,
    /// `apart(full=True)`.
    pub full: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            hyper: true,
            order: 4,
            rational: true,
            full: false,
        }
    }
}

/// `powsimp(e)`.
fn combined(e: &Expr) -> Expr {
    powsimp(e, Combine::All)
}

/// `_compute_fps(f, x, x0, dir, ...)`: `(ak, xk, ind)`.
fn compute(f: &Expr, x: &Expr, x0: &Expr, dir: &Expr, o: Options) -> Option<[Expr; 3]> {
    let zero = s::zero();
    let down = numbers::py_eq(dir, &s::negative_one());
    if matches!(x0.cls(), C::Infinity | C::NegativeInfinity) {
        let dir = if x0.is_cls(C::Infinity) {
            one()
        } else {
            s::negative_one()
        };
        let inverse = ops::div(&one(), x);
        let [ak, xk, ind] = compute(&f.subs(x, &inverse), x, &zero, &dir, o)?;
        return Some([ak, xk.subs(x, &inverse), ind.subs(x, &inverse)]);
    }
    if x0.truthy() || down {
        let minus_x = ops::neg(x);
        let (rep, rep2, rep2b) = if down {
            (ops::add(&minus_x, x0), minus_x, x0.clone())
        } else {
            (ops::add(x, x0), x.clone(), ops::neg(x0))
        };
        let [ak, xk, ind] = compute(&f.subs(x, &rep), x, &zero, &one(), o)?;
        let back = ops::add(&rep2, &rep2b);
        return Some([ak, xk.subs(x, &back), ind.subs(x, &back)]);
    }

    let from = |f: &Expr, k: &Expr, start: &Expr| {
        sequence(f, Limits::Full(k.clone(), start.clone(), s::infinity()))
    };
    if f.is_polynomial(std::slice::from_ref(x)) == Some(true) {
        let k = symbol::dummy(Some("k"), &[]);
        let coefficient = call(C::Coeff, vec![f.clone(), x.clone(), k.clone()]);
        let ak = from(&coefficient, &k, &one());
        let xk = from(&ops::pow(x, &k), &k, &zero);
        return Some([ak, xk, f.coeff(x, 0, false)]);
    }

    // Break instances of Add: this allows application of different
    // algorithms on different terms increasing the range of admissible
    // functions.
    if f.is_Add() {
        let mut ak = sequence(&zero, Limits::Bounds(zero.clone(), s::infinity()));
        let (mut ind, mut xk) = (zero.clone(), None);
        for t in f.args() {
            let Some([bk, powers, jnd]) = compute(t, x, &zero, &one(), o) else {
                ind = ops::add(&ind, t);
                continue;
            };
            let xk = xk.get_or_insert(powers);
            let save = terms_before_overlap(&bk, &ak, xk);
            ak = ops::add(&ak, &bk);
            ind = ops::add(&ind, &ops::add(&jnd, &save));
        }
        return xk.map(|xk| [ak, xk, ind]);
    }

    // The symbolic term - symb, if present, is being separated from the
    // function. Otherwise symb is being set to S.One
    let syms = patterns(&other_symbols(f, &[x]));
    let (f, symb) = expand(f).as_independent(&syms, None);

    // from here on it's x0=0 and dir=1 handling
    let k = symbol::dummy(Some("k"), &[]);
    let mut result = None;
    if o.rational {
        result = rational_algorithm(&f, x, &k, o.order, o.full).map(|(a, b, i)| (a, b, int(i)));
    }
    if result.is_none() && o.hyper {
        result = hyper_algorithm(&f, x, &k, o.order);
    }
    let (coefficient, ind, first) = result?;

    let symb = if symb.is_zero() == Some(true) {
        one()
    } else {
        combined(&symb)
    };
    let ak = from(&coefficient, &k, &first);
    let powers = combined(&ops::mul(&ops::pow(x, &k), &symb));
    let xk = from(&powers, &k, &zero);
    Some([ak, xk, combined(&ops::mul(&ind, &symb))])
}

/// `compute_fps(f, x, x0, dir, ...)`: the sequences of the coefficients and
/// of the powers, and the terms outside of them. `dir` is 1 or -1.
pub fn compute_fps(f: &Expr, x: &Expr, x0: &Expr, dir: &Expr, o: Options) -> Option<[Expr; 3]> {
    if !f.has(x) {
        return None;
    }
    if ![one(), s::negative_one()]
        .iter()
        .any(|d| numbers::py_eq(d, dir))
    {
        raise(ErrorKind::ValueError, "Dir must be '+' or '-'");
    }
    compute(f, x, x0, dir, o)
}

/// `fps(f, x, x0, dir, ...)`: the formal power series of `f`, or `f` itself
/// if none was found.
pub fn fps(f: &Expr, x: Option<&Expr>, x0: &Expr, dir: &Expr, o: Options) -> Expr {
    let x = match x {
        Some(x) => x.clone(),
        None => {
            let mut free = f.free_symbols();
            match free.len() {
                0 => return f.clone(),
                1 => free.remove(0),
                _ => raise(
                    ErrorKind::NotImplementedError,
                    "multivariate formal power series",
                ),
            }
        }
    };
    match compute_fps(f, &x, x0, dir, o) {
        Some(parts) => new(f.clone(), &x, x0, dir, parts),
        None => f.clone(),
    }
}
