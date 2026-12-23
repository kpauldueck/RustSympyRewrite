//! Pieces of `sympy.core` that need packages above core (simplify, polys,
//! `solve` itself), so they cannot live in `rsympy-core` yet:
//! `Expr.is_constant`, `Expr.equals`, `Expr._random`, `nfloat`,
//! `check_assumptions` and `_mexpand`.

use rsympy_core::basic::{Pattern, SubsArgs, Transform, has, subs, xreplace_with};
use rsympy_core::compare::{SortKey, default_sort_key, key_lt, py_sort_by};
use rsympy_core::error::{catch, catch_any, catch_kind, not_ported, reraise};
use rsympy_core::evalf::{EvalfOptions, evalf, evalf_with, pure_complex};
use rsympy_core::expand::{expand_mul, expand_multinomial};
use rsympy_core::exprtools::factor_terms;
use rsympy_core::nsimplify::{NsimplifyOptions, nsimplify};
use rsympy_core::numbers::{as_mpf_val, float_new, s};
use rsympy_core::numerically::{Rect, random_complex_number};
use rsympy_core::ops;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::Args;
use rsympy_core::py::PyDict;
use rsympy_core::{ClassId as C, ErrorKind, Expr, Fact, Tag};

use crate::need_solve as need;
use crate::need_solve::solvers as polys;
use crate::solvers::{Flags, Solution, Syms, denoms, solve};

/// `_mexpand(expr, recursive=recursive)`: `expand_mul(expand_multinomial())`,
/// until nothing changes if `recursive`.
pub(crate) fn mexpand(expr: &Expr, recursive: bool) -> Expr {
    let mut expr = expr.clone();
    loop {
        let was = expr.clone();
        expr = expand_mul(&expand_multinomial(&was, true), true);
        if !recursive || was == expr {
            return expr;
        }
    }
}

/// `check_assumptions(expr, **symb.assumptions0)`.
pub(crate) fn check_assumptions_of(expr: &Expr, symb: &Expr) -> Option<bool> {
    // (Basic.assumptions0 is {}, only a Symbol's says more)
    match symb.symbol_data() {
        Some(d) => check_assumptions(expr, &d.assumptions0.items(false)),
        None => Some(true),
    }
}

/// `check_assumptions(expr, **assume)`.
pub(crate) fn check_assumptions(expr: &Expr, assume: &[(Fact, Option<bool>)]) -> Option<bool> {
    let mut known = Some(true);
    for (k, v) in assume {
        if v.is_none() {
            continue;
        }
        let e = expr.is(*k);
        if e.is_none() {
            known = None;
        } else if *v != e {
            return Some(false);
        }
    }
    known
}

/// `default_sort_key(items)` for a tuple of expressions.
pub(crate) fn sort_key_tuple(items: &[&Expr]) -> SortKey {
    let keys = items.iter().map(|e| default_sort_key(e, None)).collect();
    container_key("tuple", keys)
}

/// `default_sort_key(d)` for a dict of expressions.
pub(crate) fn sort_key_dict(d: &PyDict<Expr, Expr>) -> SortKey {
    let mut keys: Vec<SortKey> = d.iter().map(|(k, v)| sort_key_tuple(&[k, v])).collect();
    py_sort_by(&mut keys, key_lt);
    container_key("dict", keys)
}

fn container_key(class: &str, keys: Vec<SortKey>) -> SortKey {
    let cls = SortKey::Tuple(vec![
        SortKey::Int(10),
        SortKey::Int(0),
        SortKey::Str(class.to_string()),
    ]);
    let args = SortKey::Tuple(vec![SortKey::Int(keys.len() as i64), SortKey::Tuple(keys)]);
    let one = s::one();
    SortKey::Tuple(vec![
        cls,
        args,
        default_sort_key(&one, None),
        SortKey::Num(one),
    ])
}

/// The answer of `Expr.is_constant`; with `failing_number=True` SymPy may
/// return a number instead of False.
#[derive(Clone, Debug)]
pub(crate) enum Constant {
    Known(Option<bool>),
    /// The number (or None) that was computed twice.
    Failing(Option<Expr>),
}

/// `e.is_constant(*wrt, simplify=simplify)`.
pub fn is_constant(e: &Expr, wrt: &[Expr], simplify: bool) -> Option<bool> {
    match is_constant_with(e, wrt, simplify, false) {
        Constant::Known(b) => b,
        Constant::Failing(_) => unreachable!("failing_number is False"),
    }
}

/// `kind is NumberKind` for a free symbol.
fn is_number_kind(sym: &Expr) -> bool {
    if !sym.is_Symbol() {
        not_ported("Expr.is_constant: the kind of something that is no Symbol");
    }
    sym.is_commutative() == Some(true)
}

/// `Pow.is_constant`.
fn pow_is_constant(pow: &Expr, wrt: &[Expr], simplify: bool) -> Option<bool> {
    let expr = if simplify {
        need::simplify(pow)
    } else {
        pow.clone()
    };
    let (b, e) = expr.as_base_exp();
    let zero = s::zero();
    if equals(&b, &zero) == Some(true) {
        // recalculate with assumptions in case it's unevaluated
        let new = b.pow(&e);
        if new != expr {
            return is_constant(&new, &[], true);
        }
    }
    let econ = is_constant(&e, wrt, true);
    match is_constant(&b, wrt, true) {
        Some(true) => {
            if econ == Some(true) {
                return Some(true);
            }
            if equals(&b, &zero) == Some(false) {
                return Some(false);
            }
        }
        Some(false) => {}
        None => return None,
    }
    equals(&e, &zero)
}

/// `e.is_constant(*wrt, simplify=simplify, failing_number=failing_number)`.
fn is_constant_with(e: &Expr, wrt: &[Expr], simplify: bool, failing_number: bool) -> Constant {
    let known = |b: bool| Constant::Known(Some(b));
    if e.is_Pow() {
        return Constant::Known(pow_is_constant(e, wrt, simplify));
    }
    if e.is_number() {
        return known(true);
    }
    let free = e.free_symbols();
    if free.is_empty() {
        return known(true); // assume f(1) is some constant
    }
    // if we are only interested in some symbols and they are not in the
    // free symbols then this expression is constant wrt those symbols
    if !wrt.is_empty() && !wrt.iter().any(|w| free.contains(w)) {
        return known(true);
    }
    let wrt = if wrt.is_empty() { &free } else { wrt };

    // simplify unless this has already been done
    let expr = if simplify {
        need::simplify(e)
    } else {
        e.clone()
    };

    // is_zero should be a quick assumptions check
    if expr.is_zero() == Some(true) {
        return known(true);
    }

    // Don't attempt substitution or differentiation with non-number symbols
    let wrt_number: Vec<&Expr> = wrt.iter().filter(|w| is_number_kind(w)).collect();

    // try numerical evaluation to see if we get two different values
    let mut failing = None;
    if wrt_number.len() == free.len() && free.iter().all(|f| wrt_number.contains(&f)) {
        // try 0 (for a) and 1 (for b)
        let at = |value: Expr, range: [i64; 4]| {
            catch_kind(ErrorKind::ZeroDivisionError, || {
                let pairs = free.iter().map(|f| (f.clone(), value.clone())).collect();
                let r = subs(&expr, SubsArgs::Sequence(pairs), true);
                if r.is_cls(C::NaN) {
                    // evaluation may succeed when substitution fails
                    return random_number(&expr, range);
                }
                Some(r)
            })
            .flatten()
            .filter(|r| !r.is_cls(C::NaN))
        };
        if let Some(a) = at(s::zero(), [0; 4]) {
            if let Some(b) = at(s::one(), [1, 0, 1, 0])
                && equals(&b, &a) == Some(false)
            {
                return known(false);
            }
            // try random real
            if let Some(b) = random_number(&expr, [-1, 0, 1, 0])
                && !b.is_cls(C::NaN)
                && equals(&b, &a) == Some(false)
            {
                return known(false);
            }
            // try random complex
            if let Some(b) = random_number(&expr, [-1, -1, 1, 1])
                && !b.is_cls(C::NaN)
            {
                if equals(&b, &a) == Some(false) {
                    return known(false);
                }
                failing = Some(if a.is_number() { a } else { b });
            }
        }
    }

    // now we will test each wrt symbol (or all free symbols) to see if the
    // expression depends on them or not using differentiation.
    for w in wrt_number {
        let mut deriv = expr.diff(w);
        if simplify {
            deriv = need::simplify(&deriv);
        }
        if deriv != s::zero() {
            if pure_complex(&deriv, true).is_none() && failing_number {
                return Constant::Failing(failing);
            }
            return known(false);
        }
    }
    let dens = denoms(e, None);
    let any_zero = rsympy_core::assume::fuzzy_or(dens.iter().map(|d| d.is_zero()));
    Constant::Known(rsympy_core::assume::fuzzy_not(any_zero))
}

/// `e._random(None, re_min, im_min, re_max, im_max)`: `e` evaluated with
/// random numbers for its free symbols.
fn random_number(e: &Expr, [re_min, im_min, re_max, im_max]: [i64; 4]) -> Option<Expr> {
    let rect = Rect {
        a: Expr::integer(re_min),
        b: Expr::integer(im_min),
        c: Expr::integer(re_max),
        d: Expr::integer(im_max),
    };
    let rational = NsimplifyOptions {
        rational: Some(true),
        ..NsimplifyOptions::default()
    };
    let free = e.free_symbols();
    let bound = !free.is_empty();
    let reps: Vec<(Expr, Expr)> = free
        .into_iter()
        .map(|x| (x, nsimplify(&random_complex_number(&rect), &rational)))
        .collect();
    let options = EvalfOptions {
        subs: bound.then_some(reps),
        ..EvalfOptions::default()
    };
    let at = |n: i64| evalf_with(e, n, &options);
    let mut prec = 1;
    // (`hasattr(nmag, '_prec')`: a Float)
    let precision = |x: &Expr| x.as_float().map(|(_, p)| p);
    let first = catch_any(&[ErrorKind::ValueError, ErrorKind::TypeError], || {
        ops::abs(&at(2))
    });
    let first = match first {
        Ok(v) => v,
        // an out of range value resulted in evalf problems
        Err(_) if bound => return None,
        Err(e) => reraise(e),
    };
    let mut nmag = precision(&first)?;
    if nmag == 1 {
        // increase the precision up to the default maximum
        // precision to see if we can get any significance
        for p in giant_steps(2, 333) {
            prec = p;
            let Some(n) = precision(&ops::abs(&at(p))) else {
                not_ported("Expr._random: a value without a precision");
            };
            nmag = n;
            if nmag != 1 {
                break;
            }
        }
    }
    if nmag != 1 {
        return Some(at(prec.max(15)));
    }
    // never got any significance
    None
}

/// mpmath's `giant_steps(start, target)`.
fn giant_steps(start: i64, target: i64) -> Vec<i64> {
    let mut l = vec![target];
    while l[l.len() - 1] > start * 2 {
        l.push(l[l.len() - 1] / 2 + 2);
    }
    l.reverse();
    l
}

/// `self.equals(other)` for two `Expr`s.
pub fn equals(this: &Expr, other: &Expr) -> Option<bool> {
    let (t, f) = (Some(true), Some(false));
    if !other.is_a(Tag::Expr) {
        return f;
    }
    if this == other {
        return t;
    }

    // they aren't the same so see if we can make the difference 0;
    let diff = factor_terms(
        &need::simplify(&ops::sub(this, other)),
        true,
        false,
        false,
        true,
    );
    if !diff.truthy() {
        return t;
    }
    if !has(&diff, &[Pattern::Class(C::Add), Pattern::Class(C::Mod)]) {
        // if there is no expanding to be done after simplifying
        // then this can't be a zero
        return f;
    }
    let factors = diff.as_coeff_mul().1;
    if factors.len() > 1 {
        // avoid infinity recursion
        let fac_zero: Vec<Option<bool>> =
            factors.iter().map(|fac| equals(fac, &s::zero())).collect();
        if !fac_zero.contains(&None) {
            // every part can be decided
            return Some(fac_zero.contains(&t));
        }
    }

    let constant = is_constant_with(&diff, &[], false, true);
    if matches!(constant, Constant::Known(Some(false))) {
        return f;
    }
    let is_none = matches!(constant, Constant::Known(None) | Constant::Failing(None));
    if !diff.is_number() && is_none {
        // e.g. unless the right simplification is done, a symbolic
        // zero is possible
        return None;
    }
    if matches!(constant, Constant::Known(Some(true))) {
        // this gives a number whether there are free symbols or not
        if let Some(ndiff) = random_number(&diff, [-1, -1, 1, 1])
            && ndiff.truthy()
            && ndiff.is_comparable()
        {
            return f;
        }
    }

    if diff.is_number()
        && let Some(answer) = prove_zero(&diff)
    {
        return Some(answer);
    }

    // diff has not simplified to zero; constant is either None, True
    // or the number with significance (is_comparable) that was randomly
    // calculated twice as the same value.
    if let Constant::Failing(Some(c)) = constant
        && c != s::zero()
    {
        return f;
    }
    None
}

/// The part of `Expr.equals` that proves a number to be zero or not.
fn prove_zero(diff: &Expr) -> Option<bool> {
    // try to prove via self-consistency
    let mut surds: Vec<Expr> = rsympy_core::basic::atoms(diff, &[Pattern::Class(C::Pow)])
        .into_iter()
        .filter(|p| p.arg(0).is_Integer())
        .collect();
    // it seems to work better to try big ones first
    py_sort_by(&mut surds, |a, b| a.arg(0).p() > b.arg(0).p());
    for surd in &surds {
        let r = catch_kind(ErrorKind::NotImplementedError, || {
            // simplify is False here -- this expression has already
            // been identified as being hard to identify as zero
            let flags = Flags {
                simplify: Some(false),
                ..Flags::default()
            };
            let sol = solve(diff.clone().into(), Syms::Seq(vec![surd.clone()]), flags);
            let Solution::List(sol) = sol else {
                not_ported("Expr.equals: this form of solution");
            };
            if sol.is_empty() {
                return None;
            }
            if sol.contains(surd) {
                // the self-consistent result is present
                return Some(true);
            }
            if sol.iter().all(Expr::is_Integer) {
                // perfect powers are removed at instantiation
                // so surd s cannot be an integer
                return Some(false);
            }
            if sol.iter().all(|i| i.is_algebraic() == Some(false)) {
                // a surd is algebraic
                return Some(false);
            }
            if sol.iter().any(|si| surds.contains(si)) {
                // it wasn't equal to s but it is in surds
                // and different surds are not equal
                return Some(false);
            }
            let zero = s::zero();
            if sol.iter().any(|si| {
                let d = ops::sub(surd, si);
                need::nsimplify(&d) == zero && need::simplify(&d) == zero
            }) {
                return Some(true);
            }
            if surd.is_real() == Some(true)
                && sol.iter().any(|si| {
                    polys::nsimplify_constants(si, std::slice::from_ref(surd)) == *surd
                        && need::simplify(si) == *surd
                })
            {
                return Some(true);
            }
            None
        });
        if let Some(Some(answer)) = r {
            return Some(answer);
        }
    }

    // try to prove with minimal_polynomial
    match catch(|| polys::minimal_polynomial(diff)) {
        Ok(Some(mp)) => Some(mp.is_Symbol()),
        // NotAlgebraic
        Ok(None) => None,
        Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => None,
        Err(e) => reraise(e),
    }
}

/// `nfloat(expr, n=n, exponent=exponent)` for an expression.
pub(crate) fn nfloat(rv: &Expr, n: i64, exponent: bool) -> Expr {
    if let C::Tuple | C::FiniteSet | C::ExprCondPair = rv.cls() {
        return rv.func(rv.args().iter().map(|a| nfloat(a, n, exponent)).collect());
    }
    if rv.is_Number() {
        return to_float(rv, n);
    }
    if rv.is_number() {
        // evalf doesn't always set the precision
        let r = evalf(rv, n);
        return if r.is_Number() {
            to_float(&evalf(&r, n), n)
        } else {
            r
        };
    }
    if rv.is_Atom() {
        return rv.clone();
    }
    if rv.is_Relational() {
        return rv.func(rv.args().iter().map(|a| nfloat(a, n, exponent)).collect());
    }
    if !rv.is_a(Tag::Expr) && !rv.is_a(Tag::BooleanFunction) {
        not_ported(format!("nfloat of a {}", rv.class_name()));
    }

    // (no RootOf to replace: rsympy has none yet)
    let mut reps: Vec<(Expr, Expr)> = Vec::new();
    let mut r = rv.clone();
    if !exponent {
        for p in rsympy_core::basic::atoms(rv, &[Pattern::Class(C::Pow)]) {
            let d = rsympy_core::symbol::dummy(None, &[]);
            let masked = p.arg(0).pow(&d);
            reps.push((p, masked));
        }
        r = r.xreplace(&reps.iter().cloned().collect());
    }
    r = evalf_with(&r, n, &EvalfOptions::default());
    if !exponent {
        let back = reps
            .iter()
            .map(|(p, d)| (d.arg(1).clone(), p.arg(1).clone()))
            .collect();
        r = r.xreplace(&back);
    } else {
        // Pow._eval_evalf special cases Integer exponents so if
        // exponent is suppose to be handled we have to do so here
        r = xreplace_with(
            &r,
            &Transform {
                transform: &|x: &Expr| x.arg(0).pow(&to_float(x.arg(1), n)),
                filter: &|x: &Expr| x.is_Pow() && x.arg(1).is_Integer(),
            },
        );
    }
    xreplace_with(
        &r,
        &Transform {
            transform: &|x: &Expr| {
                x.func(x.args().iter().map(|a| nfloat(a, n, exponent)).collect())
            },
            filter: &|x: &Expr| x.is_a(Tag::Function) && !x.is_a(Tag::AppliedUndef),
        },
    )
}

/// `Float(x, n)` for a Number `x`.
fn to_float(x: &Expr, n: i64) -> Expr {
    let prec = rsympy_mpf::dps_to_prec(n);
    if matches!(
        x.cls(),
        C::NaN | C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    ) {
        return x.clone();
    }
    float_new(as_mpf_val(x, prec), prec, false)
}

/// What the core asks for by name: `Expr.equals` and `Expr.is_constant`.
pub(crate) fn route(name: &str, args: Args) -> Result<Obj, Args> {
    let e: Vec<Expr> = args
        .pos
        .iter()
        .map_while(|o| o.as_expr().cloned())
        .collect();
    if e.len() != args.pos.len() {
        return Err(args);
    }
    let fuzzy = |b: Option<bool>| b.map_or(Obj::None, Obj::Bool);
    Ok(match (name, e.as_slice()) {
        ("equals", [e, other]) => fuzzy(equals(e, other)),
        ("is_constant", [e, wrt @ ..]) => {
            let quick = args.kw.iter().any(|(k, v)| k == "simplify" && !v.truthy());
            fuzzy(is_constant(e, wrt, !quick))
        }
        _ => return Err(args),
    })
}
