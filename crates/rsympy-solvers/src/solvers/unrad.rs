//! `unrad`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::ErrorKind::{AttributeError, IndexError, NotImplementedError};
use rsympy_core::basic::has;
use rsympy_core::compare::ordered;
use rsympy_core::error::{catch_kind, raise};
use rsympy_core::exprtools::factor_terms;
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::ops;
use rsympy_core::parsing::{STANDARD_TRANSFORMATIONS, parse_expr};
use rsympy_core::powsimp::powdenest;
use rsympy_core::py::PyDict;
use rsympy_core::symbol::{dummy, symbol};
use rsympy_core::{ClassId as C, Expr, Fact, Tag, add, mul};
use rsympy_num::Int;

use super::single::{no_method, poly};
use super::{Flags, Sol, add_unique, intersects, patterns, unique, vsolve};
use crate::exprs::mexpand;
use crate::need_solve as need;
use crate::need_solve::solvers::{Poly, PolyArgs};

/// `[p, e]`: the new variable and the equation that defines it.
type Cov = Option<(Expr, Expr)>;

/// The `**flags` of `unrad`, for its recursive calls.
#[derive(Clone, Default)]
pub struct UnradFlags {
    pub(crate) cov: Cov,
    n: Option<usize>,
    rpt: usize,
    /// `_reverse`
    pub(crate) reverse: bool,
    /// The symbols that `_take`, of the outermost call, reads.
    take: Option<Rc<RefCell<Vec<Expr>>>>,
}

/// `_Q(pow)`: leading Rational of denominator of Pow's exponent.
fn exponent_q(pow: &Expr) -> Int {
    let c = pow.as_base_exp().1.as_coeff_Mul(false).0;
    if c.is_Rational() {
        c.q().clone()
    } else {
        Int::ONE
    }
}

/// `_take(d)`: whether the coefficient of any factor's exponent's
/// denominator is not 1, for a factor with any of `syms`.
fn take(d: &Expr, syms: &RefCell<Vec<Expr>>) -> bool {
    d.mul_args().iter().any(|pow| {
        pow.is_Pow() && !exponent_q(pow).is_one() && intersects(&pow.free_symbols(), &syms.borrow())
    })
}

/// `_rads_bases_lcm(poly)` of the generators of a Poly.
struct Rads {
    rads: Vec<Expr>,
    bases: Vec<Expr>,
    lcm: Int,
}

fn rads_bases_lcm(gens: &[Expr]) -> Rads {
    // if all the bases are the same or all the radicals are in one
    // term, `lcm` will be the lcm of the denominators of the
    // exponents of the radicals
    let mut out = Rads {
        rads: vec![],
        bases: vec![],
        lcm: Int::ONE,
    };
    for g in gens {
        let q = exponent_q(g);
        if !q.is_one() {
            add_unique(&mut out.rads, g.clone());
            out.lcm = out.lcm.lcm(&q);
            let base = if g.is_Pow() {
                g.arg(0).clone()
            } else if is_exp(g) {
                g.as_base_exp().0
            } else {
                raise(
                    AttributeError,
                    format!("'{}' object has no attribute 'base'", g.class_name()),
                )
            };
            add_unique(&mut out.bases, base);
        }
    }
    out
}

/// `a == b` for sets.
fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// `e.as_poly()` with the attribute that is read of it.
fn as_poly_gens(e: &Expr) -> Vec<Expr> {
    match Poly::as_poly(e, &[], PolyArgs::default()) {
        Some(p) => p.gens(),
        None => raise(AttributeError, "'NoneType' object has no attribute 'gens'"),
    }
}

/// `sqrtdenest.sqrt_depth(p)`
fn sqrt_depth(p: &Expr) -> usize {
    if p.is_cls(C::ImaginaryUnit) {
        1
    } else if p.is_Atom() {
        0
    } else if p.is_Add() || p.is_Mul() {
        p.args().iter().map(sqrt_depth).max().unwrap_or(0)
    } else if p.is_Pow() && p.arg(1).is_Rational() && ops::abs(p.arg(1)).is_cls(C::Half) {
        // is_sqrt(p)
        sqrt_depth(p.arg(0)) + 1
    } else {
        0
    }
}

/// `_canonical(eq, cov)`
fn canonical(mut eq: Expr, mut cov: Cov) -> (Expr, Cov) {
    if let Some((p, e)) = &cov {
        // change symbol to vanilla so no solutions are eliminated
        let rep: Sol = [(p.clone(), dummy(p.name(), &[]))].into_iter().collect();
        eq = eq.xreplace(&rep);
        cov = Some((p.xreplace(&rep), e.xreplace(&rep)));
    }

    // remove constants and powers of factors since these don't change
    // the location of the root; XXX should factor or factor_terms be used?
    eq = factor_terms(
        &mexpand(&eq.as_numer_denom().0, true),
        false,
        true,
        false,
        true,
    );
    if eq.is_Mul() {
        let mut args = Vec::new();
        for f in eq.args() {
            if f.is_number() {
                continue;
            }
            args.push(if f.is_Pow() { f.arg(0) } else { f }.clone());
        }
        eq = mul::mul(args); // leave as Mul for more efficient solving
    }

    // make the sign canonical
    let mut margs = eq.mul_args().to_vec();
    let mut changed = false;
    for m in margs.iter_mut() {
        if m.could_extract_minus_sign() {
            *m = -&*m;
            changed = true;
        }
    }
    if changed {
        eq = mul::mul_with(margs, false);
    }
    (eq, cov)
}

/// The flags of the nested `_vsolve` calls.
fn uflags() -> Flags {
    Flags {
        check: Some(false),
        simplify: Some(false),
        ..Flags::default()
    }
}

/// `_vsolve(e, x, **uflags)[0]`
fn vsolve_first(e: &Expr, x: &Expr) -> Expr {
    match vsolve(e, x, &uflags()).into_iter().next() {
        Some(v) => v,
        None => raise(IndexError, "list index out of range"),
    }
}

/// `_cov(p, e)`
fn set_cov(cov: &mut Cov, p: Expr, e: Expr) {
    let e = match cov {
        Some((oldp, olde)) => {
            // XXX - uncovered
            let degree = poly(&e, std::slice::from_ref(&p), PolyArgs::default()).degree(Some(&p));
            if !matches!(degree, Some(1 | 2)) {
                no_method("");
            }
            olde.subs(oldp, &vsolve_first(&e, &p))
        }
        None => e,
    };
    *cov = Some((p, e));
}

/// `a**2 + b**2 + 2*a*b`
fn norm2(a: &Expr, b: &Expr) -> Expr {
    let two = Expr::integer(2);
    ops::pow(a, &two) + ops::pow(b, &two) + two * a * b
}

/// `unrad(eq, *syms, **flags)`: removes radicals with symbolic arguments
/// and returns `(eq, cov)`, or None if there are none to remove. Raises
/// `NotImplementedError` if they cannot be removed. All free symbols count
/// if `syms` is empty.
pub fn unrad(eq: &Expr, syms: &[Expr], mut flags: UnradFlags) -> Option<(Expr, Cov)> {
    let mut eq = eq.clone();
    if eq.is_cls(C::Equality) {
        eq = eq.arg(0) - eq.arg(1); // XXX legacy Eq as Eqn support
    } else if !eq.is_a(Tag::Expr) {
        return None;
    }

    let mut cov = flags.cov.clone();
    let nwas = flags.n;
    let mut rpt = flags.rpt;

    // preconditioning
    eq = powdenest(&factor_terms(&eq, true, true, false, true));
    eq = eq.as_numer_denom().0;
    eq = mexpand(&eq, true);
    if eq.is_number() {
        return None;
    }

    // see if there are radicals in symbols of interest
    let mut syms = if syms.is_empty() {
        eq.free_symbols()
    } else {
        unique(syms.iter().cloned())
    };
    // _take uses the `syms` of the call that defined it
    let outermost = flags.take.is_none();
    let take_syms = flags
        .take
        .get_or_insert_with(|| Rc::new(RefCell::new(syms.clone())))
        .clone();
    let mut gens = as_poly_gens(&eq);
    gens.retain(|g| take(g, &take_syms));
    if gens.is_empty() {
        return None;
    }

    // recast poly in terms of eigen-gens
    // (None is) not a polynomial e.g. 1 + sqrt(x)*exp(sqrt(x)) with gen sqrt(x)
    let p = Poly::as_poly(&eq, &gens, PolyArgs::default())?;

    // - an exponent has a symbol of interest (don't handle)
    let pats = patterns(&syms);
    if gens.iter().any(|g| has(g.arg(1), &pats)) {
        return None;
    }

    let Rads { rads, bases, lcm } = rads_bases_lcm(&p.gens());

    let covsym = dummy(Some("p"), &[(Fact::Nonnegative, true)]);

    // only keep in syms symbols that actually appear in radicals;
    // and update gens
    let free: Vec<Expr> = rads.iter().flat_map(|r| r.free_symbols()).collect();
    syms.retain(|s| free.contains(s));
    if outermost {
        *take_syms.borrow_mut() = syms.clone();
    }
    // get terms together that have common generators
    let mut others = Vec::new();
    let mut grouped: PyDict<Vec<usize>, Vec<Expr>> = PyDict::new();
    let whole = p.as_expr();
    for t in whole.add_args() {
        let mut key = Vec::new();
        if take(&t, &take_syms) {
            let common = as_poly_gens(&t);
            key.extend((0..rads.len()).filter(|i| common.contains(&rads[*i])));
        }
        if key.is_empty() {
            others.push(t);
        } else {
            grouped.setdefault_with(key, Vec::new).push(t);
        }
    }
    let others = add::add(others);
    let rterms = grouped.into_iter().map(|(_, terms)| add::add(terms));

    // the output will depend on the order terms are processed, so
    // make it canonical quickly
    let mut rterms = ordered(rterms.collect());
    rterms.reverse();

    let mut ok = false; // we don't have a solution yet
    let depth = sqrt_depth(&eq);
    let power_of_2 = lcm.is_positive() && lcm.trailing_zeros() == Some(lcm.bit_length() - 1);
    let n = Expr::integer(lcm.clone());

    if rterms.len() == 1 && !(rterms[0].is_Add() && lcm > 2) {
        eq = ops::pow(&rterms[0], &n) - ops::pow(&-&others, &n);
        ok = true;
    } else {
        if rterms.len() == 1 && rterms[0].is_Add() {
            rterms = rterms[0].args().to_vec();
        }
        if let [b] = bases.as_slice() {
            let x = ordered(if syms.len() > 1 {
                b.free_symbols()
            } else {
                syms.clone()
            });
            let Some(x) = x.first() else {
                raise(IndexError, "list index out of range")
            };
            let c = ops::pow(&covsym, &n) - b;
            let done = catch_kind(NotImplementedError, || {
                let inv = vsolve(&c, x, &uflags());
                let Some(inv) = inv.first() else {
                    no_method("")
                };
                let eq = p.as_expr().subs(b, &ops::pow(&covsym, &n)).subs(x, inv);
                let mut cov = cov.clone();
                set_cov(&mut cov, covsym.clone(), c.clone());
                canonical(eq, cov)
            });
            if done.is_some() {
                return done;
            }
        }

        if rterms.len() == 2 {
            if !others.truthy() {
                eq = ops::pow(&rterms[0], &n) - ops::pow(&-&rterms[1], &n);
                ok = true;
            } else if !power_of_2 {
                // the lcm-is-power-of-two case is handled below
                eq = change_variable(&rterms, &others, &syms, &covsym, flags.reverse, &mut cov);
                ok = true;
            }
        } else if rterms.len() == 3
            && let Some(new) = three_terms(&mut rterms, &others)
        {
            eq = new;
            ok = true;
        }
        // handle power-of-2 cases
        if !ok && power_of_2 && (!others.truthy() && rterms.len() == 4 || rterms.len() < 4) {
            let new = match rterms.as_slice() {
                // (r0+r1)**2 - (r2+r3)**2
                [r0, r1, r2, r3] => Some(norm2(r0, r1) - norm2(r2, r3)),
                // (r1+r2)**2 - (r0+others)**2
                [r0, r1, r2] => Some(norm2(r1, r2) - norm2(r0, &others)),
                // r0**2 - (r1+others)**2
                [r0, r1] => Some(ops::pow(r0, &Expr::integer(2)) - norm2(r1, &others)),
                _ => None,
            };
            if let Some(new) = new {
                eq = new;
                ok = true;
            }
        }
    }

    let new_depth = if ok { sqrt_depth(&eq) } else { depth };
    rpt += 1; // XXX how many repeats with others unchanging is enough?
    if !ok || nwas == Some(rterms.len()) && new_depth == depth && rpt > 3 {
        no_method("Cannot remove all radicals");
    }

    flags.cov = cov.clone();
    flags.n = Some(rterms.len());
    flags.rpt = rpt;
    if let Some(neq) = unrad(&eq, &syms, flags) {
        (eq, cov) = neq;
    }
    Some(canonical(eq, cov))
}

/// Two terms with radicals and another: the change of variable that removes
/// one of them. Updates `cov` and returns the new equation.
fn change_variable(
    rterms: &[Expr],
    others: &Expr,
    syms: &[Expr],
    covsym: &Expr,
    reverse: bool,
    cov: &mut Cov,
) -> Expr {
    let mut r = [rterms[0].clone(), rterms[1].clone()];
    if reverse {
        r.reverse();
    }
    let info = [&r[0], &r[1]].map(|r| rads_bases_lcm(&as_poly_gens(r)));
    for reverse in [false, true] {
        let (one, other) = if reverse { (1, 0) } else { (0, 1) };
        let (r0, r1, i1) = (&r[one], &r[other], &info[other]);
        let rads1 = mul::mul(i1.rads.clone());
        let lcm1 = Expr::integer(i1.lcm.clone());
        let c = ops::pow(covsym, &lcm1) - ops::pow(&rads1, &lcm1);
        for x in syms {
            let done = catch_kind(NotImplementedError, || {
                let sol = vsolve(&c, x, &uflags());
                let Some(sol) = sol.first() else {
                    no_method("")
                };
                let neweq = r0.subs(x, sol) + covsym * r1 / &rads1 + others;
                let mut cov = cov.clone();
                let tmp = unrad(&neweq, std::slice::from_ref(covsym), UnradFlags::default());
                let eq = match tmp {
                    Some((eq, Some((newp, newc)))) => {
                        let e = c.subs(covsym, &vsolve_first(&newc, covsym));
                        set_cov(&mut cov, newp, e);
                        eq
                    }
                    Some((eq, None)) => {
                        set_cov(&mut cov, covsym.clone(), c.clone());
                        eq
                    }
                    None => {
                        set_cov(&mut cov, covsym.clone(), c.clone());
                        neweq
                    }
                };
                (eq, cov)
            });
            match done {
                Some((eq, new)) => {
                    *cov = new;
                    return eq;
                }
                None if reverse => no_method("no successful change of variable found"),
                None => {}
            }
        }
    }
    // (there are symbols of interest in the radicals)
    no_method("Cannot remove all radicals")
}

/// Two cube roots and another with order less than 5 (so an analytical
/// solution can be found) or a base that matches one of the cube root
/// bases. The terms may be reordered.
fn three_terms(rterms: &mut Vec<Expr>, others: &Expr) -> Option<Expr> {
    let mut info: Vec<Rads> = rterms
        .iter()
        .map(|i| rads_bases_lcm(&as_poly_gens(i)))
        .collect();
    for i in 0..2 {
        if info[i].lcm != 3 {
            let (last, term) = (info.remove(i), rterms.remove(i));
            info.push(last);
            rterms.push(term);
            break;
        }
    }
    if info[0].lcm != 3 || info[1].lcm != 3 {
        return None;
    }
    if !same_set(&info[1].bases, &info[2].bases) {
        info.swap(0, 1);
        rterms.swap(0, 1);
    }
    let three = Expr::integer(3);
    if same_set(&info[1].bases, &info[2].bases) {
        return Some(
            ops::pow(&rterms[0], &three) + ops::pow(&(&rterms[1] + &rterms[2] + others), &three),
        );
    } else if info[2].lcm >= 5 {
        return None;
    }
    // a*root(A, 3) + b*root(B, 3) + others = c
    let t = |i: usize| {
        let b = mul::mul(info[i].rads.clone());
        (
            need::cancel(&(&rterms[i] / b)),
            mul::mul(info[i].bases.clone()),
        )
    };
    let (aa, big_aa) = t(0);
    let (bb, big_bb) = t(1);
    // zz represents the unraded expression into which the
    // specifics for this case are substituted
    // (SymPy's has Dummies, which only matters where it is printed)
    let zz = parse_expr(TWO_CUBE_ROOTS, &STANDARD_TRANSFORMATIONS, true);
    let values = [
        ("a", aa),
        ("A", big_aa),
        ("b", bb),
        ("B", big_bb),
        ("c", -&rterms[2]),
        ("d", others.clone()),
    ];
    let reps: Sol = values
        .into_iter()
        .map(|(name, v)| (symbol(name), v))
        .collect();
    Some(zz.xreplace(&reps))
}

/// `zz` in `unrad`, copied from SymPy by a script.
const TWO_CUBE_ROOTS: &str = "\
    (c - d)*(A**3*a**9 + 3*A**2*B*a**6*b**3 - 3*A**2*a**6*c**3 + 9*A**2*a**6*c**2*d - \
    9*A**2*a**6*c*d**2 + 3*A**2*a**6*d**3 + 3*A*B**2*a**3*b**6 + 21*A*B*a**3*b**3*c**3 - \
    63*A*B*a**3*b**3*c**2*d + 63*A*B*a**3*b**3*c*d**2 - 21*A*B*a**3*b**3*d**3 + \
    3*A*a**3*c**6 - 18*A*a**3*c**5*d + 45*A*a**3*c**4*d**2 - 60*A*a**3*c**3*d**3 + \
    45*A*a**3*c**2*d**4 - 18*A*a**3*c*d**5 + 3*A*a**3*d**6 + B**3*b**9 - 3*B**2*b**6*c**3 + \
    9*B**2*b**6*c**2*d - 9*B**2*b**6*c*d**2 + 3*B**2*b**6*d**3 + 3*B*b**3*c**6 - \
    18*B*b**3*c**5*d + 45*B*b**3*c**4*d**2 - 60*B*b**3*c**3*d**3 + 45*B*b**3*c**2*d**4 - \
    18*B*b**3*c*d**5 + 3*B*b**3*d**6 - c**9 + 9*c**8*d - 36*c**7*d**2 + 84*c**6*d**3 - \
    126*c**5*d**4 + 126*c**4*d**5 - 84*c**3*d**6 + 36*c**2*d**7 - 9*c*d**8 + d**9)";
