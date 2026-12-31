//! `sympy.simplify.gammasimp`.
//!
//! [`gammasimp_`] is `_gammasimp(expr, as_comb)`, which `combsimp` calls
//! with `as_comb=True`.

use rsympy_num::HashSet;
use std::cell::RefCell;

use crate::add::add;
use crate::basic::{Pattern, atoms};
use crate::binding::as_dummy;
use crate::compare::{default_sort_key, key_lt, ordered, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_func;
use crate::expr::Expr;
use crate::functions::gamma::gamma;
use crate::functions::misc::sqrt;
use crate::functions::{Head, Hints, call, sin};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceOptions, ReplaceQuery, ReplaceValue, count, replace};
use crate::mul::mul;
use crate::numbers::{number_lt, s};
use crate::ops;
use crate::polys::polytools::{cancel, factor};
use crate::py::PyDict;

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn is_gamma(e: &Expr) -> bool {
    e.is_cls(C::Gamma)
}

/// `int(n)` of an Integer that counts something.
fn int(n: &Expr) -> i64 {
    match n.p().as_i64() {
        Some(i) if i.unsigned_abs() < 1 << 31 => i,
        _ => not_ported("gammasimp with an integer this large"),
    }
}

/// `gammasimp(expr)`.
pub fn gammasimp(expr: &Expr) -> Expr {
    let expr = crate::rewrite::rewrite(expr, &[], "gamma", true, &Hints::default());

    // compute_ST will be looking for Functions and we don't want
    // it looking for non-gamma functions: issue 22606
    // so we mask free, non-gamma functions
    let functions = |e: &Expr| atoms(e, &[Pattern::Tag(Tag::Function)]);
    let (gammas, mut f): (Vec<Expr>, Vec<Expr>) = functions(&expr).into_iter().partition(is_gamma);
    if gammas.is_empty() {
        return expr; // avoid side effects like factoring
    }
    if f.is_empty() {
        return gammasimp_(&expr, false);
    }
    // keep only those without bound symbols
    let free: HashSet<Expr> = functions(&as_dummy(&expr)).into_iter().collect();
    f.retain(|e| free.contains(e));
    if f.is_empty() {
        return gammasimp_(&expr, false);
    }
    let (mut to_dummy, mut from_dummy) = (PyDict::new(), PyDict::new());
    for fi in ordered(f) {
        let dum = crate::symbol::dummy(None, &[]);
        let simp = fi.func(fi.args().iter().map(|a| gammasimp_(a, false)).collect());
        to_dummy.insert(fi, dum.clone());
        from_dummy.insert(dum, simp);
    }
    gammasimp_(&expr.xreplace(&to_dummy), false).xreplace(&from_dummy)
}

/// `_rf(a, b)`.
fn rf(a: &Expr, b: &Expr) -> Expr {
    call(C::Rf, vec![a.clone(), b.clone()])
}

/// `gamma(n)` as `_rf(1, (n - 1).expand())`.
fn gamma_to_rf(args: &[Expr]) -> Expr {
    rf(&s::one(), &(&args[0] - 1).expand(true, &Hints::default()))
}

/// `_rf(a, b)` as `gamma(a + b)/gamma(a)`.
fn rf_to_gamma(args: &[Expr]) -> Expr {
    gamma(&(&args[0] + &args[1])) / gamma(&args[0])
}

/// `expr.replace(cls, value)`.
fn replace_class(expr: &Expr, cls: C, value: &dyn Fn(&[Expr]) -> Expr) -> Expr {
    let value = |args: &[Expr]| Some(value(args));
    replace(
        expr,
        &ReplaceQuery::Type(Pattern::Class(cls)),
        &ReplaceValue::Args(&value),
        ReplaceOptions::default(),
    )
    .0
}

/// `_gammasimp(expr, as_comb)`.
pub fn gammasimp_(expr: &Expr, as_comb: bool) -> Expr {
    let expr = replace_class(expr, C::Gamma, &gamma_to_rf);
    let expr = if as_comb {
        replace_class(&expr, C::Rf, &|args| gamma(&(&args[1] + 1)))
    } else {
        replace_class(&expr, C::Rf, &rf_to_gamma)
    };

    let was = factor(&expr);
    // (for some reason we cannot use Basic.replace in this case)
    let mut expr = rule_gamma(&was, 0, as_comb);
    if expr != was {
        expr = factor(&expr);
    }
    replace_class(&expr, C::Gamma, &|args| {
        let g = gamma(&args[0]);
        if args[0].is_Rational() {
            expand_func(&g, true)
        } else {
            g
        }
    })
}

/// `gamma_rat(x)`: helper to simplify ratios of gammas.
fn gamma_rat(x: Expr) -> Expr {
    let gammas = |e: &Expr| count(e, &ReplaceQuery::Type(Pattern::Class(C::Gamma)));
    let xx = replace_class(&x, C::Gamma, &|args| {
        replace_class(&gamma_to_rf(args), C::Rf, &rf_to_gamma)
    });
    if gammas(&xx) < gammas(&x) { xx } else { x }
}

/// `gamma_factor(x)`: whether there is a gamma factor in shallow args.
fn gamma_factor(x: &Expr) -> bool {
    if is_gamma(x) {
        return true;
    }
    if x.is_Add() || x.is_Mul() {
        return x.args().iter().any(gamma_factor);
    }
    if x.is_Pow() && (yes(x.arg(1).is_integer()) || yes(x.arg(0).is_positive())) {
        return gamma_factor(x.arg(0));
    }
    false
}

/// `rule_gamma(expr, level)`: simplify products of gamma functions
/// further.
fn rule_gamma(expr: &Expr, mut level: u8, as_comb: bool) -> Expr {
    if expr.is_Atom() {
        return expr.clone();
    }
    let mut expr = expr.clone();

    // recursion step
    if level == 0 {
        let args = expr.args().iter();
        expr = expr.func(args.map(|x| rule_gamma(x, level + 1, as_comb)).collect());
        level += 1;
    }

    if !expr.is_Mul() {
        return expr;
    }

    // non-commutative step
    if level == 1 {
        let (args, nc) = expr.args_cnc(true);
        if args.is_empty() {
            return expr;
        }
        if !nc.is_empty() {
            return rule_gamma(&crate::mul::from_args(args, None), level + 1, as_comb)
                * crate::mul::from_args(nc, None);
        }
        level += 1;
    }

    // pure gamma handling, not factor absorption
    if level == 2 {
        let (t, f): (Vec<Expr>, Vec<Expr>) = expr.args().iter().cloned().partition(gamma_factor);
        let gamma_ind = mul(f);
        let (mut nd, mut dd) = mul(t).as_numer_denom();
        for ipass in 0..2 {
            let mut args = ordered(nd.mul_args());
            for arg in &mut args {
                if arg.is_Add() {
                    let terms = arg.args().iter();
                    let terms = terms.map(|a| rule_gamma(&gamma_rat(a / &dd), level + 1, as_comb));
                    let ni;
                    (ni, dd) = add(terms.collect()).as_numer_denom();
                    *arg = ni;
                    if !dd.has_cls(C::Gamma) {
                        break;
                    }
                }
            }
            nd = mul(args);
            if ipass == 0 && !gamma_factor(&nd) {
                break;
            }
            (nd, dd) = (dd, nd); // now process in reversed order
        }
        expr = gamma_ind * &nd / &dd;
        if !(expr.is_Mul() && (gamma_factor(&dd) || gamma_factor(&nd))) {
            return expr;
        }
        level += 1;
    }

    // iteration until constant
    if level == 3 {
        loop {
            let was = expr;
            expr = rule_gamma(&was, 4, as_comb);
            if expr == was {
                return expr;
            }
        }
    }

    // [numerator, denominator]
    let mut gammas: [Vec<Expr>; 2] = [vec![], vec![]];
    let mut others: [Vec<Expr>; 2] = [vec![], vec![]];
    let mut explicate = |p: Expr, side: usize| {
        if p.is_cls(C::One) {
            return;
        }
        let (b, e) = p.as_base_exp();
        if e.is_Integer() {
            // [..]*e
            let n = int(&e).max(0) as usize;
            if is_gamma(&b) {
                gammas[side].extend(rsympy_num::limit::repeated(b.arg(0).clone(), n));
            } else {
                others[side].extend(rsympy_num::limit::repeated(b, n));
            }
        } else {
            others[side].push(p);
        }
    };
    let mut newargs = ordered(expr.args().to_vec());
    while let Some(arg) = newargs.pop() {
        let (n, d) = arg.as_numer_denom();
        explicate(n, 0);
        explicate(d, 1);
    }

    // =========== level 2 work: pure gamma manipulation =========
    if !as_comb {
        for (side, g) in gammas.iter_mut().enumerate() {
            reflection(g, &mut others, side);
        }
        for side in 0..2 {
            duplication(&mut gammas, &mut others, side);
        }
        for (g, o) in gammas.iter_mut().zip(&mut others) {
            mult_thm(g, o);
        }
    }

    // =========== level >= 2 work: factor absorption =========
    // (level is 4 here)
    absorb(&mut gammas, &mut others);

    // =========== rebuild expr ==================================
    let gamma_product = |g: &[Expr]| mul(g.iter().map(gamma).collect());
    let [numer_others, denom_others] = others;
    gamma_product(&gammas[0]) / gamma_product(&gammas[1]) * mul(numer_others) / mul(denom_others)
}

/// Try to reduce the number of gamma factors by applying the reflection
/// formula `gamma(x)*gamma(1-x) = pi/sin(pi*x)`. The factors of the gammas'
/// side are `others[side]`.
fn reflection(gammas: &mut Vec<Expr>, others: &mut [Vec<Expr>; 2], side: usize) {
    let mut new = Vec::new();
    while let Some(g1) = gammas.pop() {
        if yes(g1.is_integer()) {
            new.push(g1);
            continue;
        }
        let found = gammas.iter().enumerate().find_map(|(i, g2)| {
            let n = &g1 + g2 - 1;
            n.is_Integer().then(|| (i, int(&n)))
        });
        let Some((i, n)) = found else {
            new.push(g1);
            continue;
        };
        others[side].push(s::pi());
        others[1 - side].push(sin(&(s::pi() * &g1)));
        gammas.remove(i);
        if n > 0 {
            others[side].extend((0..n).map(|k| reflected_sub(1, &g1) + k));
        } else if n < 0 {
            others[1 - side].extend((0..-n).map(|k| -&g1 - k));
        }
    }
    *gammas = new;
}

/// `n - e` for a Python int `n`.
fn reflected_sub(n: i64, e: &Expr) -> Expr {
    ops::reflected::sub(&Expr::integer(n), e)
}

/// `n*e` for a Python int `n`.
fn reflected_mul(n: i64, e: &Expr) -> Expr {
    ops::reflected::mul(&Expr::integer(n), e)
}

/// Removes the first item equal to `x` (`list.remove`).
fn remove(l: &mut Vec<Expr>, x: &Expr) {
    let i = l.iter().position(|e| e == x).expect("x is in the list");
    l.remove(i);
}

/// Try to reduce the number of gammas by using the duplication theorem to
/// cancel an upper and lower: `gamma(2*s)/gamma(s) =
/// 2**(2*s + 1)/(4*sqrt(pi))*gamma(s + 1/2)`. Although this could be done
/// with higher argument ratios like `gamma(3*x)/gamma(x)`, this would not
/// reduce the number of gammas as in this case.
fn duplication(gammas: &mut [Vec<Expr>; 2], others: &mut [Vec<Expr>; 2], side: usize) {
    let other = 1 - side;
    loop {
        let found = gammas[side].iter().find_map(|x| {
            gammas[other].iter().find_map(|y| {
                let n = x - reflected_mul(2, y);
                n.is_Integer().then(|| (x.clone(), y.clone(), int(&n)))
            })
        });
        let Some((x, y, n)) = found else {
            return;
        };
        remove(&mut gammas[side], &x);
        remove(&mut gammas[other], &y);
        if n > 0 {
            others[side].extend((0..n).map(|k| reflected_mul(2, &y) + k));
        } else if n < 0 {
            others[other].extend((0..-n).map(|k| reflected_mul(2, &y) - 1 - k));
        }
        gammas[side].push(&y + s::half());
        others[side].push(ops::pow(&Expr::integer(2), &(reflected_mul(2, &y) - 1)));
        others[other].push(sqrt(&s::pi(), None));
    }
}

/// `_run(coeffs)`: finds runs in coeffs such that the difference in terms
/// (mod 1) of t1, t2, ..., tn is 1/n; returns n and the terms, which are
/// taken out of `coeffs`.
fn run(coeffs: &mut Vec<Expr>) -> Option<(i64, Vec<Expr>)> {
    let mut u: Vec<Expr> = Vec::new();
    for c in coeffs.iter() {
        if !u.contains(c) {
            u.push(c.clone());
        }
    }
    for i in 0..u.len() {
        let dj: Vec<(Expr, usize)> = (i + 1..u.len())
            .map(|j| (ops::rem(&(&u[j] - &u[i]), &s::one()), j))
            .collect();
        for (one, _) in &dj {
            if !one.is_Rational() {
                raise(
                    ErrorKind::AttributeError,
                    "'Float' object has no attribute 'p'",
                );
            }
            if one.p() != 1 || one.q() == 1 {
                continue;
            }
            let n = one.q().as_i64().unwrap_or(i64::MAX);
            if n - 1 > dj.len() as i64 {
                continue; // (`get` cannot get empty)
            }
            let mut got = vec![i];
            let mut get: Vec<Expr> = (1..n).map(Expr::integer).collect();
            for (d, j) in &dj {
                let m = reflected_mul(n, d);
                if let Some(at) = get.iter().position(|g| m.is_Integer() && *g == m) {
                    get.remove(at);
                    got.push(*j);
                    if get.is_empty() {
                        break;
                    }
                }
            }
            if !get.is_empty() {
                continue;
            }
            let got: Vec<Expr> = got.into_iter().map(|j| u[j].clone()).collect();
            for c in &got {
                remove(coeffs, c);
            }
            return Some((n, got));
        }
    }
    None
}

/// `_mult_thm(gammas, numer, denom)`: try to reduce the number of gamma
/// factors by applying the multiplication theorem (used when n gammas with
/// args differing by 1/n mod 1 are encountered).
fn mult_thm(gammas: &mut Vec<Expr>, numer: &mut Vec<Expr>) {
    // pull off and analyze the leading coefficient from each gamma arg
    // looking for runs in those Rationals

    // expr -> coeff + resid -> rats[resid] = coeff
    let mut rats: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for g in gammas.iter() {
        let (c, resid) = g.as_coeff_Add(false);
        rats.setdefault_with(resid, Vec::new).push(c);
    }

    // look for runs in Rationals for each resid
    let mut keys: Vec<_> = rats
        .into_iter()
        .map(|(resid, coeffs)| (default_sort_key(&resid, None), resid, coeffs))
        .collect();
    py_sort_by(&mut keys, |a, b| key_lt(&a.0, &b.0));
    let mut out = Vec::new();
    for (_, resid, mut coeffs) in keys {
        py_sort_by(&mut coeffs, number_lt);
        let mut new = Vec::new();
        while let Some((n, terms)) = run(&mut coeffs) {
            // process the sequence that was found:
            // 1) convert all the gamma functions to have the right
            //    argument (could be off by an integer)
            // 2) append the factors corresponding to the theorem
            // 3) append the new gamma function
            let ui = &terms[0];

            // (1)
            for u in &terms[1..] {
                let con = &resid + u - 1;
                // (int() rounds towards zero)
                let r = (u - ui).as_rational().expect("a difference of Rationals");
                let (turns, _) = r.numer().div_rem_trunc(r.denom()).expect("a denominator");
                let turns = int(&Expr::integer(turns));
                numer.extend((0..turns).map(|k| &con - k));
            }

            let con = reflected_mul(n, &(&resid + ui)); // for (2) and (3)

            // (2)
            numer.push(
                ops::pow(&reflected_mul(2, &s::pi()), &(Expr::integer(n - 1) / 2))
                    * ops::pow(&Expr::integer(n), &(s::half() - &con)),
            );
            // (3)
            new.push(con);
        }

        // restore resid to coeffs
        out.extend(coeffs.iter().map(|c| &resid + c));
        out.extend(new);
    }
    // rebuild the gamma arguments
    *gammas = out;
}

/// `compute_ST(expr)`: its free symbols and its functional components.
type Invariants = (HashSet<Expr>, HashSet<Expr>);

/// The `inv` dict of the absorption step.
struct Absorber {
    /// To avoid expensive calls: for every factor or gamma function
    /// argument
    ///   - the set of free symbols S
    ///   - the set of functional components T
    ///
    /// We will only try to absorb if T1==T2 and (S1 intersect S2 !=
    /// emptyset or S1 == S2 == emptyset)
    inv: RefCell<PyDict<Expr, Invariants>>,
}

impl Absorber {
    fn compute_st(&self, e: &Expr) -> Invariants {
        if let Some(st) = self.inv.borrow().get(e) {
            return st.clone();
        }
        let mut t: HashSet<Expr> = atoms(e, &[Pattern::Tag(Tag::Function)])
            .into_iter()
            .collect();
        t.extend(
            atoms(e, &[Pattern::Class(C::Pow)])
                .iter()
                .map(|p| p.arg(1).clone()),
        );
        (e.free_symbols().into_iter().collect(), t)
    }

    fn update_st(&self, e: &Expr) {
        let st = self.compute_st(e);
        self.inv.borrow_mut().insert(e.clone(), st);
    }

    fn find_fuzzy(&self, l: &[Expr], x: &Expr) -> Option<Expr> {
        if l.is_empty() {
            return None;
        }
        let (s1, t1) = self.compute_st(x);
        l.iter()
            .find(|y| {
                let (s2, t2) = self.inv.borrow().get(*y).expect("updated").clone();
                if t1 != t2 || s1.is_disjoint(&s2) && !(s1.is_empty() && s2.is_empty()) {
                    return false;
                }
                // (`a == 0 and (b > 0 or c > 0)`, with the slow part last)
                !(s1.is_empty() && s2.is_empty()) && cancel(&(x / *y)).free_symbols().is_empty()
            })
            .cloned()
    }
}

/// Try to absorb factors into the gammas: `x*gamma(x) -> gamma(x + 1)` and
/// `gamma(x)/(x - 1) -> gamma(x - 1)`.
fn absorb(gammas: &mut [Vec<Expr>; 2], others: &mut [Vec<Expr>; 2]) {
    let st = Absorber {
        inv: RefCell::new(PyDict::new()),
    };
    for e in gammas.iter().chain(others.iter()).flatten() {
        st.update_st(e);
    }
    for (side, gammas) in gammas.iter_mut().enumerate() {
        let (numer, denom) = (side, 1 - side);
        let mut new = Vec::new();
        while let Some(mut g) = gammas.pop() {
            let mut cont = true;
            while cont {
                cont = false;
                if let Some(y) = st.find_fuzzy(&others[numer], &g) {
                    remove(&mut others[numer], &y);
                    if y != g {
                        let q = &y / &g;
                        st.update_st(&q);
                        others[numer].push(q);
                    }
                    g = g + 1;
                    cont = true;
                }
                let g1 = &g - 1;
                if let Some(y) = st.find_fuzzy(&others[denom], &g1) {
                    remove(&mut others[denom], &y);
                    if y != g1 {
                        let q = &g1 / &y;
                        st.update_st(&q);
                        others[numer].push(q);
                    }
                    g = g1;
                    cont = true;
                }
            }
            new.push(g);
        }
        *gammas = new;
    }
}

// ---------------------------------------------------------------------------
// _rf

/// The head of `_rf`, the rising factorial `gammasimp` works with.
pub struct RfHead;

impl Head for RfHead {
    fn class_id(&self) -> C {
        C::Rf
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (a, b) = (&args[0], &args[1]);
        if b.is_Integer() {
            let n = int(b);
            return Some(match n {
                0 => s::one(),
                1.. => mul((0..n).map(|i| a + i).collect()),
                _ => ops::reflected::div(&s::one(), &mul((1..=-n).map(|i| a - i).collect())),
            });
        }
        if b.is_Add() {
            let (c, b_) = b.as_coeff_Add(false);
            if c.is_Integer() {
                if yes(c.is_positive()) {
                    return Some(rf(a, &b_) * rf(&(a + &b_), &c));
                } else if yes(c.is_negative()) {
                    return Some(rf(a, &b_) / rf(&(a + &b_ + &c), &-&c));
                }
            }
        }
        if a.is_Add() {
            let (c, a_) = a.as_coeff_Add(false);
            if c.is_Integer() {
                if yes(c.is_positive()) {
                    return Some(rf(&a_, b) * rf(&(&a_ + b), &c) / rf(&a_, &c));
                } else if yes(c.is_negative()) {
                    let m = -&c;
                    return Some(rf(&a_, b) * rf(&(&a_ + &c), &m) / rf(&(&a_ + b + &c), &m));
                }
            }
        }
        None
    }
}
