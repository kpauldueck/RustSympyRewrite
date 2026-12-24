//! `sympy.functions.special.hyper`: `hyper`, `meijerg`, `appellf1` and
//! the `HyperRep` classes.
//!
//! Not ported: the series methods, `hyperexpand` (what expanding with
//! `func` and simplifying call) and `limit`.

mod series;

use std::collections::HashMap;

use super::*;
use crate::error::{catch, not_ported, reraise};
use crate::evalf::eval_evalf;
use crate::functions::factorials::{factorial, is_true};
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, cos, exp, log, mod_, re, sin};
use crate::generated::ALL_CLASSES;
use crate::ops;
use crate::symbol::dummy;
use rsympy_num::Int;

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    static REPS: std::sync::LazyLock<Vec<HyperRepHead>> =
        std::sync::LazyLock::new(|| ALL_CLASSES.iter().map(|&c| HyperRepHead(c)).collect());
    Some(match cls {
        C::Hyper => &HyperHead,
        C::Meijerg => &MeijergHead,
        C::Appellf1 => &Appellf1Head,
        C::HyperRepPower1
        | C::HyperRepPower2
        | C::HyperRepLog1
        | C::HyperRepAtanh
        | C::HyperRepAsin1
        | C::HyperRepAsin2
        | C::HyperRepSqrts1
        | C::HyperRepSqrts2
        | C::HyperRepLog2
        | C::HyperRepCosasin
        | C::HyperRepSinasin => &REPS[cls as usize],
        _ => return None,
    })
}

/// `TupleArg(*args)`.
pub(crate) fn tuple_arg(args: Vec<Expr>) -> Expr {
    crate::construct::raw(C::TupleArg, args)
}

/// The items of a parameter list as `Tuple(*v)` and `ordered(v)` iterate it.
fn listed(v: &Expr) -> Vec<Expr> {
    match v.cls() {
        C::Tuple | C::TupleArg | C::FiniteSet => v.args().to_vec(),
        _ if v.is_a(Tag::Expr) && !v.is_cls(C::Indexed) && !v.is_cls(C::IndexedBase) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", v.class_name()),
        ),
        _ => not_ported(format!("the items of a {}", v.class_name())),
    }
}

/// `_prep_tuple(v)`.
fn prep_tuple(v: &[Expr]) -> Expr {
    tuple_arg(v.iter().map(unpol).collect())
}

/// `hyper(ap, bq, z)`.
pub fn hyper(ap: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    call(
        C::Hyper,
        vec![tuple(ap.to_vec()), tuple(bq.to_vec()), z.clone()],
    )
}

/// `meijerg(an, aother, bm, bother, z)`.
pub fn meijerg(an: &[Expr], ap: &[Expr], bm: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    let t = |v: &[Expr]| tuple(v.to_vec());
    call(C::Meijerg, vec![t(an), t(ap), t(bm), t(bq), z.clone()])
}

/// `appellf1(a, b1, b2, c, x, y)`.
fn appellf1(args: [Expr; 6]) -> Expr {
    call(C::Appellf1, args.to_vec())
}

fn sum(terms: &[Expr]) -> Expr {
    terms.iter().fold(s::zero(), |acc, t| acc + t)
}

/// `TupleParametersBase._eval_derivative(s)`: the parameters are
/// differentiated by `fdiff((1, i))`.
fn eval_derivative_tuple(
    e: &Expr,
    sym: &Expr,
    diffargs: &[Expr],
    by_parameter: impl Fn(usize) -> Expr,
    fdiff3: impl Fn() -> Expr,
) -> Expr {
    let r = catch(|| {
        let mut res = s::zero();
        if e.arg(0).has(sym) || e.arg(1).has(sym) {
            for (i, p) in diffargs.iter().enumerate() {
                let m = p.diff(sym);
                if m.truthy() {
                    res = res + by_parameter(i) * m;
                }
            }
        }
        res + fdiff3() * e.arg(2).diff(sym)
    });
    match r {
        Ok(v) => v,
        Err(err)
            if err.kind.is_subclass_of(ErrorKind::ArgumentIndexError)
                || err.kind.is_subclass_of(ErrorKind::NotImplementedError)
                    && err.kind != ErrorKind::NotPortedYet =>
        {
            crate::derivative::derivative(e, std::slice::from_ref(sym))
        }
        Err(err) => reraise(err),
    }
}

/// `x._to_mpmath(prec)` for every item of a tuple argument.
fn tuple_to_mpmath(t: &Expr, prec: i64) -> Option<Vec<N>> {
    t.args().iter().map(|x| to_n(x, prec)).collect()
}

// ---------------------------------------------------------------------------
// hyper

/// The head of `hyper`.
pub struct HyperHead;

/// `Counter(Tuple(*args))`, as counts in the order of first appearance.
fn counter(args: &[Expr]) -> (Vec<Expr>, HashMap<Expr, usize>) {
    let mut order = Vec::new();
    let mut counts: HashMap<Expr, usize> = HashMap::new();
    for a in args {
        *counts.entry(a.clone()).or_insert_with(|| {
            order.push(a.clone());
            0
        }) += 1;
    }
    (order, counts)
}

/// The rest of `hyper.__new__` for parameters in the order `ordered` gives
/// them.
pub(crate) fn hyper_ordered(ap: &[Expr], bq: &[Expr], z: &Expr, evaluate: Option<bool>) -> Expr {
    let args = vec![prep_tuple(ap), prep_tuple(bq), z.clone()];
    crate::functions::application::function_new(&HyperHead, args, evaluate)
}

impl Head for HyperHead {
    fn class_id(&self) -> C {
        C::Hyper
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::hyper_nseries;
        leading_term = series::hyper_leading_term;
    }

    /// `hyper.__new__(ap, bq, z, evaluate=...)`.
    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        let [ap, bq, z] = &args[..] else {
            raise(
                ErrorKind::TypeError,
                format!(
                    "hyper.__new__() takes 4 positional arguments but {} were given",
                    args.len() + 1
                ),
            )
        };
        let (mut ap, mut bq) = (listed(ap), listed(bq));
        if evaluate.unwrap_or_else(crate::ctx::evaluate) {
            // use Counter to cancel parameters
            let ((oa, ca), (ob, cb)) = (counter(&ap), counter(&bq));
            let keep = |order: Vec<Expr>, c: &HashMap<Expr, usize>, d: &HashMap<Expr, usize>| {
                let left: Vec<(Expr, usize)> = order
                    .into_iter()
                    .filter_map(|k| {
                        let n = c[&k] - c[&k].min(d.get(&k).copied().unwrap_or(0));
                        (n > 0).then_some((k, n))
                    })
                    .collect();
                let sorted = crate::compare::ordered(left.iter().map(|(k, _)| k.clone()).collect());
                let count = |k: &Expr| left.iter().find(|(l, _)| l == k).map_or(0, |(_, n)| *n);
                sorted
                    .into_iter()
                    .flat_map(|k| {
                        let n = count(&k);
                        std::iter::repeat_n(k, n)
                    })
                    .collect::<Vec<_>>()
            };
            ap = keep(oa, &ca, &cb);
            bq = keep(ob, &cb, &ca);
        } else {
            ap = crate::compare::ordered(ap);
            bq = crate::compare::ordered(bq);
        }
        hyper_ordered(&ap, &bq, z, evaluate)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (ap, bq, z) = (args[0].args(), args[1].args(), &args[2]);
        if ap.len() <= bq.len()
            || ap.len() == bq.len() + 1 && is_true(&ops::le(&ops::abs(z), &s::one()))
        {
            let nz = unpol(z);
            if !py_eq(z, &nz) {
                return Some(hyper(ap, bq, &nz));
            }
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 3 {
            argument_index_error(e, argindex);
        }
        let (ap, bq) = (e.arg(0).args(), e.arg(1).args());
        let up = |v: &[Expr]| v.iter().map(|a| a + 1).collect::<Vec<_>>();
        let fac = crate::mul::mul(ap.to_vec()) / crate::mul::mul(bq.to_vec());
        fac * hyper(&up(ap), &up(bq), e.arg(2))
    }

    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        let diffargs = [e.arg(0).args(), e.arg(1).args()].concat();
        // self.fdiff((1, i)): ArgumentIndexError
        let by_parameter = |_| argument_index_error(e, 1);
        let fdiff3 = || self.fdiff(e, 3);
        Some(eval_derivative_tuple(
            e,
            sym,
            &diffargs,
            by_parameter,
            fdiff3,
        ))
    }

    /// `Function._eval_evalf(prec)` with `mpmath.hyper`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let ap = tuple_to_mpmath(e.arg(0), prec + 5)?;
        let bq = tuple_to_mpmath(e.arg(1), prec + 5)?;
        let z = to_n(e.arg(2), prec + 5)?;
        let v = mp::workprec(prec, || rsympy_mpf::special::hyper(&ap, &bq, &z));
        Some(from_mpmath(
            &v.unwrap_or_else(|e| crate::error::raise_ctx(e)),
            prec,
        ))
    }
}

/// `hyper._eval_expand_func`.
fn hyper_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (ap, bq) = (e.arg(0).args(), e.arg(1).args());
    if let ([a, b], [c]) = (ap, bq)
        && py_eq(e.arg(2), &s::one())
    {
        return gamma(c) * gamma(&(c - a - b)) / gamma(&(c - a)) / gamma(&(c - b));
    }
    not_ported("hyper._eval_expand_func: hyperexpand")
}

/// `hyper._eval_rewrite_as_Sum`.
fn hyper_rewrite_sum(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (ap, bq, z) = (args[0].args(), args[1].args(), &args[2]);
    let n = dummy(Some("n"), &[(crate::facts::Fact::Integer, true)]);
    let prod = |v: &[Expr]| crate::mul::mul(v.iter().map(|a| rf(a, &n)).collect());
    let coeff = prod(ap) / prod(bq);
    let term = coeff * pow(z, &n) / factorial(&n);
    Some(piecewise(vec![
        (
            sum_over(&term, &n, &s::zero(), &s::infinity()),
            convergence_statement(e),
        ),
        (e.clone(), s::true_()),
    ]))
}

/// `hyper.eta`: `sum(self.ap) - sum(self.bq)`.
pub fn eta(e: &Expr) -> Expr {
    sum(e.arg(0).args()) - sum(e.arg(1).args())
}

/// `hyper.radius_of_convergence`.
pub fn radius_of_convergence(e: &Expr) -> Expr {
    let (ap, bq) = (e.arg(0).args(), e.arg(1).args());
    let nonpositive = |a: &Expr| is_true(&ops::le(a, &s::zero()));
    if ap
        .iter()
        .chain(bq)
        .any(|a| yes(a.is_integer()) && nonpositive(a))
    {
        let ints = |v: &[Expr]| {
            v.iter()
                .filter(|a| a.is_Integer() && nonpositive(a))
                .cloned()
                .collect::<Vec<_>>()
        };
        let (mut aints, bints) = (ints(ap), ints(bq));
        if aints.len() < bints.len() {
            return s::zero();
        }
        let mut popped = false;
        for b in bints {
            let mut cancelled = false;
            while let Some(a) = aints.pop() {
                if ops::ge(&a, &b).truthy() {
                    cancelled = true;
                    break;
                }
                popped = true;
            }
            if !cancelled {
                return s::zero();
            }
        }
        if !aints.is_empty() || popped {
            // There are still non-positive numerator parameters.
            // This is a polynomial.
            return s::infinity();
        }
    }
    if ap.len() == bq.len() + 1 {
        s::one()
    } else if ap.len() <= bq.len() {
        s::infinity()
    } else {
        s::zero()
    }
}

/// `hyper.convergence_statement` (Python's `False` and `True` as the
/// SymPy booleans).
pub fn convergence_statement(e: &Expr) -> Expr {
    use crate::logic::boolalg::{and, or};
    let r = radius_of_convergence(e);
    if r.is_cls(C::Zero) {
        return s::false_();
    }
    if r.is_cls(C::Infinity) {
        return s::true_();
    }
    let (eta, z) = (eta(e), e.arg(2));
    let one = s::one();
    let (re_e, abs_z) = (re(&eta), ops::abs(z));
    let c1 = and(vec![ops::lt(&re_e, &s::zero()), ops::le(&abs_z, &one)]);
    let c2 = and(vec![
        ops::ge(&re_e, &s::zero()),
        ops::lt(&re_e, &one),
        ops::le(&abs_z, &one),
        crate::relational::unequality(z, &one),
    ]);
    let c3 = and(vec![ops::ge(&re_e, &one), ops::lt(&abs_z, &one)]);
    or(vec![c1, c2, c3])
}

// ---------------------------------------------------------------------------
// meijerg

/// The head of `meijerg`.
pub struct MeijergHead;

/// The four parameter lists: `an`, `aother`, `bm`, `bother`.
#[derive(Clone)]
pub(crate) struct Params(pub [Vec<Expr>; 4]);

/// The parameters of a `meijerg` instance.
pub(crate) fn params(e: &Expr) -> Params {
    let part = |i: usize, j: usize| e.arg(i).arg(j).args().to_vec();
    Params([part(0, 0), part(0, 1), part(1, 0), part(1, 1)])
}

impl Params {
    fn at(&self, z: &Expr) -> Expr {
        let [an, ap, bm, bq] = &self.0;
        meijerg(an, ap, bm, bq, z)
    }

    /// `self.ap`, `self.bq`.
    pub(crate) fn all(&self) -> (Vec<Expr>, Vec<Expr>) {
        let [an, ap, bm, bq] = &self.0;
        ([an.as_slice(), ap].concat(), [bm.as_slice(), bq].concat())
    }
}

/// The rest of `meijerg.__new__` for parameters in the order `ordered`
/// gives them.
pub(crate) fn meijerg_ordered(parts: [Vec<Expr>; 4], z: &Expr, evaluate: Option<bool>) -> Expr {
    let [an, ap, bm, bq] = parts;
    let arg0 = tuple_arg(vec![prep_tuple(&an), prep_tuple(&ap)]);
    let arg1 = tuple_arg(vec![prep_tuple(&bm), prep_tuple(&bq)]);
    let infinite = [s::infinity(), s::complex_infinity(), s::negative_infinity()];
    if infinite.iter().any(|x| arg0.has(x) || arg1.has(x)) {
        raise(
            ErrorKind::ValueError,
            "G-function parameters must be finite",
        );
    }
    for a in arg0.arg(0).args() {
        for b in arg1.arg(0).args() {
            let d = a - b;
            if d.is_Integer() && d.p().is_positive() {
                raise(
                    ErrorKind::ValueError,
                    "no parameter a1, ..., an may differ from any b1, ..., bm by a \
                         positive integer",
                );
            }
        }
    }
    // TODO should we check convergence conditions?
    crate::functions::application::function_new(&MeijergHead, vec![arg0, arg1, z.clone()], evaluate)
}

impl Head for MeijergHead {
    fn class_id(&self) -> C {
        C::Meijerg
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::meijerg_leading_term;
    }

    /// `meijerg.__new__(*args)`: `an, ap, bm, bq, z` or
    /// `(an, ap), (bm, bq), z`.
    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        let (a, b, z) = match &args[..] {
            [an, ap, bm, bq, z] => (vec![an, ap], vec![bm, bq], z),
            [a, b, z] => (a.args().iter().collect(), b.args().iter().collect(), z),
            _ => raise(
                ErrorKind::TypeError,
                "args must be either as, as', bs, bs', z or as, bs, z",
            ),
        };
        let tr = |p: Vec<&Expr>| {
            let [first, second] = p[..] else {
                raise(ErrorKind::TypeError, "wrong argument")
            };
            let part = |t: &Expr| crate::compare::ordered(listed(t));
            [part(first), part(second)]
        };
        let ([an, ap], [bm, bq]) = (tr(a), tr(b));
        meijerg_ordered([an, ap, bm, bq], z, evaluate)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 3 {
            // self._diff_wrt_parameter(argindex[1])
            raise(ErrorKind::TypeError, "'int' object is not subscriptable");
        }
        let p = params(e);
        let z = e.arg(2);
        if let Some(a0) = p.0[0].first() {
            let mut q = p.clone();
            q.0[0][0] = a0 - 1;
            return s::one() / z * ((a0 - 1) * e + q.at(z));
        }
        if let Some(b0) = p.0[2].first() {
            let mut q = p.clone();
            q.0[2][0] = b0 + 1;
            return s::one() / z * (b0 * e - q.at(z));
        }
        s::zero()
    }

    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        let (ap, bq) = params(e).all();
        let diffargs = [ap, bq].concat();
        let by_parameter = |i| diff_wrt_parameter(e, i);
        let fdiff3 = || self.fdiff(e, 3);
        Some(eval_derivative_tuple(
            e,
            sym,
            &diffargs,
            by_parameter,
            fdiff3,
        ))
    }

    /// `meijerg._eval_evalf(prec)`: `mpmath.meijerg` takes the branch
    /// through its keyword `r`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let z = e.arg(2);
        let mut znum = eval_evalf(z, prec).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'has'",
            )
        });
        let is_polar =
            |e: &Expr| crate::basic::has(e, &[crate::basic::Pattern::Class(C::ExpPolar)]);
        let mut branch = s::zero();
        if is_polar(&znum) {
            let (coeff, polar) =
                znum.as_coeff_mul_deps(&[crate::basic::Pattern::Class(C::ExpPolar)]);
            let [b] = &polar[..] else { return None };
            branch = b.arg(0) / i();
            znum = coeff;
        }
        let n = crate::functions::ceiling(&ops::abs(&(&branch / pi()))) + 1;
        znum = pow(&znum, &(s::one() / &n)) * exp(&(i() * branch / &n));

        // Convert all args to mpf or mpc
        let z = to_n(&znum, prec)?;
        let r = to_n(&(s::one() / &n), prec)?;
        let lists: Option<Vec<Vec<N>>> = (0..2)
            .flat_map(|k| (0..2).map(move |j| (k, j)))
            .map(|(k, j)| tuple_to_mpmath(e.arg(k).arg(j), prec))
            .collect();
        let l = lists?;
        let v = mp::workprec(prec, || {
            rsympy_mpf::special::meijerg(&l[0], &l[1], &l[2], &l[3], &z, &r)
        });
        Some(from_mpmath(
            &v.unwrap_or_else(|e| crate::error::raise_ctx(e)),
            prec,
        ))
    }
}

/// `not Mod((x - y).simplify(), 1)`.
fn differ_by_integer(x: &Expr, y: &Expr) -> bool {
    let d = x - y;
    let simple = d.is_Number()
        || d.is_a(Tag::Symbol)
        || d.add_args().iter().all(|t| {
            let (_, r) = t.as_coeff_mul();
            r.iter().all(|f| f.is_a(Tag::Symbol)) && r.len() <= 1
        });
    if !simple {
        not_ported("meijerg: simplify");
    }
    !mod_(&d, &s::one()).truthy()
}

/// `meijerg._diff_wrt_parameter(idx)`.
fn diff_wrt_parameter(e: &Expr, mut idx: usize) -> Expr {
    // Differentiation wrt a parameter can only be done in very special
    // cases. In particular, if we want to differentiate with respect to
    // `a`, all other gamma factors have to reduce to rational functions.
    //
    // Let MT denote mellin transform. Suppose T(-s) is the gamma factor
    // appearing in the definition of G. Then
    //
    //   MT(log(z)G(z)) = d/ds T(s) = d/da T(s) + ...
    //
    // Thus d/da G(z) = log(z)G(z) - ...
    // The ... can be evaluated as a G function under the above conditions,
    // the formula being most easily derived by using
    let z = e.arg(2);
    let p = params(e);
    let [mut an, mut ap, mut bm, mut bq] = p.0.clone();
    // idx picks the parameter to leave out
    for list in [&mut an, &mut ap, &mut bm, &mut bq] {
        if idx < list.len() {
            list.remove(idx);
            break;
        }
        idx -= list.len();
    }

    let pair_up = |l1: &mut Vec<Expr>, l2: &mut Vec<Expr>| {
        let mut pairs = Vec::new();
        while let Some(x) = l1.pop() {
            let Some(i) = l2.iter().position(|y| differ_by_integer(&x, y)) else {
                raise(
                    ErrorKind::NotImplementedError,
                    "Derivative not expressible as G-function?",
                )
            };
            pairs.push((x, l2.remove(i)));
        }
        pairs
    };
    let pairs1 = pair_up(&mut an, &mut bq);
    let pairs2 = pair_up(&mut ap, &mut bm);

    // Now build the result.
    let mut res = log(z) * e;
    // the lists the two new parameters of a term are appended to
    for (pairs, low, up) in [(pairs1, 3, 0), (pairs2, 2, 1)] {
        for (a, b) in pairs {
            let (from, to) = if low == 3 { (&b, &a) } else { (&a, &b) };
            let mut sign = 1;
            let mut n = to - from;
            let mut base = from;
            if ops::lt(&n, &s::zero()).truthy() {
                sign = -1;
                n = from - to;
                base = to;
            }
            for k in 0..small_int(&n) {
                let mut q = p.clone();
                q.0[up].push(base + k + 1);
                q.0[low].push(base + k);
                res = res - int(sign) * q.at(z);
            }
        }
    }
    res
}

/// `meijerg.get_period()`.
pub fn get_period(e: &Expr) -> Expr {
    // This follows from slater's theorem.
    let compute = |l: &[Expr]| -> Option<Int> {
        // first check that no two differ by an integer
        for (i, b) in l.iter().enumerate() {
            if !b.is_Rational() {
                return None;
            }
            if l[i + 1..].iter().any(|c| differ_by_integer(b, c)) {
                return None;
            }
        }
        Some(l.iter().fold(Int::ONE, |acc, x| acc.lcm(&x.q())))
    };
    let p = params(e);
    let (beta, alpha) = (compute(&p.0[2]), compute(&p.0[0]));
    let (ap, bq) = p.all();
    let two_pi = int(2) * pi();
    let times = |x: Option<Int>| x.map_or_else(|| &two_pi * s::infinity(), |x| &two_pi * int(x));
    match ap.len().cmp(&bq.len()) {
        std::cmp::Ordering::Equal => match (alpha, beta) {
            (Some(a), Some(b)) => times(Some(a.lcm(&b))),
            _ => s::infinity(),
        },
        std::cmp::Ordering::Less => times(beta),
        std::cmp::Ordering::Greater => times(alpha),
    }
}

/// `meijerg._eval_expand_func` (`hyperexpand`).
fn meijerg_expand_func(_e: &Expr, _h: &Hints) -> Expr {
    not_ported("meijerg._eval_expand_func: hyperexpand")
}

/// `meijerg.integrand(s)`.
pub fn integrand(e: &Expr, v: &Expr) -> Expr {
    let p = params(e);
    let prod = |l: &[Expr], f: &dyn Fn(&Expr) -> Expr| {
        crate::mul::mul(l.iter().map(|x| gamma(&f(x))).collect())
    };
    let [an, aother, bm, bother] = &p.0;
    pow(e.arg(2), v) * prod(bm, &|b| b - v) * prod(an, &|a| s::one() - a + v)
        / prod(bother, &|b| s::one() - b + v)
        / prod(aother, &|a| a - v)
}

/// `meijerg.nu`: `sum(self.bq) - sum(self.ap)`.
pub fn nu(e: &Expr) -> Expr {
    let (ap, bq) = params(e).all();
    sum(&bq) - sum(&ap)
}

/// `meijerg.delta`.
pub fn delta(e: &Expr) -> Expr {
    let p = params(e);
    let (ap, bq) = p.all();
    let len = |n: usize| int(n as i64);
    len(p.0[2].len() + p.0[0].len()) - len(ap.len() + bq.len()) / 2
}

// ---------------------------------------------------------------------------
// HyperRep

/// The head of a `HyperRep` class.
pub struct HyperRepHead(C);

impl Head for HyperRepHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (last, first) = args.split_last()?;
        let mut newargs: Vec<Expr> = first.iter().map(unpol).collect();
        newargs.push(last.clone());
        (args.iter().zip(&newargs).any(|(a, b)| !py_eq(a, b))).then(|| call(self.0, newargs))
    }
}

/// Which `HyperRep` formula: `_expr_small(*args, x)`,
/// `_expr_small_minus(*args, x)`, `_expr_big(*args, x, n)` or
/// `_expr_big_minus(*args, x, n)`.
#[derive(Clone, Copy)]
enum Rep<'a> {
    Small,
    SmallMinus,
    Big(&'a Expr),
    BigMinus(&'a Expr),
}

fn fun(cls: C, x: &Expr) -> Expr {
    call(cls, vec![x.clone()])
}

/// `cls._expr_<rep>`: `a` is the parameter (of the classes that have one).
fn hyper_rep(cls: C, rep: Rep<'_>, a: &Expr, z: &Expr) -> Expr {
    use Rep::*;
    let one = s::one();
    let half = s::half();
    let ipi = || pi() * i();
    let rt = sqrt(z);
    let even = |n: &Expr| yes(n.is_even());
    match cls {
        C::HyperRepPower1 => match rep {
            Small => pow(&(one - z), a),
            SmallMinus => pow(&(one + z), a),
            Big(_) if yes(a.is_integer()) => hyper_rep(cls, Small, a, z),
            BigMinus(_) if yes(a.is_integer()) => hyper_rep(cls, SmallMinus, a, z),
            Big(n) => pow(&(z - 1), a) * exp(&((int(2) * n - 1) * pi() * i() * a)),
            BigMinus(n) => pow(&(one + z), a) * exp(&(int(2) * n * pi() * i() * a)),
        },
        C::HyperRepPower2 => {
            let scale = pow(&int(2), &(int(2) * a - 1));
            let e = one.clone() - int(2) * a;
            match rep {
                Small => scale * pow(&(&one + sqrt(&(&one - z))), &e),
                SmallMinus => scale * pow(&(&one + sqrt(&(&one + z))), &e),
                Big(n) => {
                    let (sgn, n) = if yes(n.is_odd()) {
                        (1, n - 1)
                    } else {
                        (-1, n.clone())
                    };
                    scale
                        * pow(&(one + int(sgn) * i() * sqrt(&(z - 1))), &e)
                        * exp(&(int(-2) * n * pi() * i() * a))
                }
                BigMinus(n) => {
                    let sgn = if yes(n.is_odd()) { -1 } else { 1 };
                    int(sgn)
                        * scale
                        * pow(&(sqrt(&(one + z)) + int(sgn)), &e)
                        * exp(&(int(-2) * pi() * i() * a * n))
                }
            }
        }
        C::HyperRepLog1 => match rep {
            Small => log(&(one - z)),
            SmallMinus => log(&(one + z)),
            Big(n) => log(&(z - 1)) + (int(2) * n - 1) * pi() * i(),
            BigMinus(n) => log(&(one + z)) + int(2) * n * pi() * i(),
        },
        C::HyperRepAtanh => match rep {
            Small => fun(C::Atanh, &rt) / rt,
            SmallMinus => fun(C::Atan, &rt) / rt,
            Big(n) => {
                let shift = i() * pi() / 2;
                let f = fun(C::Acoth, &rt);
                (if even(n) { f + shift } else { f - shift }) / rt
            }
            BigMinus(n) if even(n) => fun(C::Atan, &rt) / rt,
            BigMinus(_) => (fun(C::Atan, &rt) - pi()) / rt,
        },
        C::HyperRepAsin1 => match rep {
            Small => fun(C::Asin, &rt) / rt,
            SmallMinus => fun(C::Asinh, &rt) / rt,
            Big(n) => minus_one(n) * ((half - n) * pi() / &rt + i() * fun(C::Acosh, &rt) / &rt),
            BigMinus(n) => minus_one(n) * (fun(C::Asinh, &rt) / &rt + n * pi() * i() / &rt),
        },
        C::HyperRepAsin2 => {
            hyper_rep(C::HyperRepAsin1, rep, a, z) / hyper_rep(C::HyperRepPower1, rep, &half, z)
        }
        C::HyperRepSqrts1 => {
            let two_a = int(2) * a;
            let ti = || int(2) * ipi();
            match rep {
                Small => (pow(&(&one - &rt), &two_a) + pow(&(&one + &rt), &two_a)) / 2,
                SmallMinus => pow(&(one + z), a) * cos(&(int(2) * a * fun(C::Atan, &rt))),
                Big(n) => {
                    let (p, m) = (pow(&(&rt + 1), &two_a), pow(&(&rt - 1), &two_a));
                    if even(n) {
                        (p * exp(&(ti() * n * a)) + m * exp(&(ti() * (n - 1) * a))) / 2
                    } else {
                        let n = n - 1;
                        (m * exp(&(ti() * a * (&n + 1))) + p * exp(&(ti() * a * &n))) / 2
                    }
                }
                BigMinus(n) => {
                    let w = int(2) * a * fun(C::Atan, &rt);
                    let w = if even(n) { w } else { w - int(2) * pi() * a };
                    pow(&(one + z), a) * exp(&(ti() * n * a)) * cos(&w)
                }
            }
        }
        C::HyperRepSqrts2 => {
            let two_a = int(2) * a;
            let ti = || int(2) * ipi();
            match rep {
                Small => &rt * (pow(&(&one - &rt), &two_a) - pow(&(&one + &rt), &two_a)) / 2,
                SmallMinus => &rt * pow(&(one + z), a) * sin(&(int(2) * a * fun(C::Atan, &rt))),
                Big(n) => {
                    let (p, m) = (pow(&(&rt + 1), &two_a), pow(&(&rt - 1), &two_a));
                    let half_rt = &rt / 2;
                    if even(n) {
                        half_rt * (m * exp(&(ti() * a * (n - 1))) - p * exp(&(ti() * a * n)))
                    } else {
                        let n = n - 1;
                        half_rt * (m * exp(&(ti() * a * (&n + 1))) - p * exp(&(ti() * a * &n)))
                    }
                }
                BigMinus(n) => {
                    let w = int(2) * a * fun(C::Atan, &rt);
                    let w = if even(n) { w } else { w - int(2) * pi() * a };
                    pow(&(one + z), a) * exp(&(ti() * n * a)) * &rt * sin(&w)
                }
            }
        }
        C::HyperRepLog2 => match rep {
            Small => log(&(half + sqrt(&(one - z)) / 2)),
            SmallMinus => log(&(half + sqrt(&(one + z)) / 2)),
            Big(n) => {
                let head = (n - &half) * pi() * i() + log(&(&rt / 2));
                let tail = i() * fun(C::Asin, &(one / &rt));
                if even(n) { head + tail } else { head - tail }
            }
            BigMinus(n) => {
                let r = sqrt(&(one + z)) / 2;
                ipi() * n + log(&if even(n) { half + r } else { r - half })
            }
        },
        C::HyperRepCosasin => {
            let two_a = int(2) * a;
            match rep {
                Small => cos(&(two_a * fun(C::Asin, &rt))),
                SmallMinus => fun(C::Cosh, &(two_a * fun(C::Asinh, &rt))),
                Big(n) => fun(
                    C::Cosh,
                    &(two_a * fun(C::Acosh, &rt) + a * pi() * i() * (int(2) * n - 1)),
                ),
                BigMinus(n) => fun(
                    C::Cosh,
                    &(two_a * fun(C::Asinh, &rt) + int(2) * a * pi() * i() * n),
                ),
            }
        }
        _ => {
            // HyperRep_sinasin
            let two_a = int(2) * a;
            match rep {
                Small => &rt / sqrt(&(one - z)) * sin(&(two_a * fun(C::Asin, &rt))),
                SmallMinus => -&rt / sqrt(&(one + z)) * fun(C::Sinh, &(two_a * fun(C::Asinh, &rt))),
                Big(n) => {
                    s::negative_one() / sqrt(&(&one - &one / z))
                        * fun(
                            C::Sinh,
                            &(two_a * fun(C::Acosh, &rt) + a * pi() * i() * (int(2) * n - 1)),
                        )
                }
                BigMinus(n) => {
                    s::negative_one() / sqrt(&(&one + &one / z))
                        * fun(
                            C::Sinh,
                            &(two_a * fun(C::Asinh, &rt) + int(2) * a * pi() * i() * n),
                        )
                }
            }
        }
    }
}

fn minus_one(n: &Expr) -> Expr {
    crate::functions::factorials::minus_one_to(n)
}

/// `self.args[-1].extract_branch_factor(allow_half=True)`, with the
/// parameter before it.
fn rep_parts(e: &Expr) -> (Expr, Expr, Expr) {
    let (last, first) = e.args().split_last().expect("arguments");
    let (x, n) = last.extract_branch_factor_with(true);
    (first.first().cloned().unwrap_or_else(s::zero), x, n)
}

/// `HyperRep._eval_rewrite_as_nonrep`.
fn rep_rewrite_nonrep(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let cls = e.cls();
    let (a, x, n) = rep_parts(e);
    let (small, big) = if n.is_Integer() {
        (
            hyper_rep(cls, Rep::Small, &a, &x),
            hyper_rep(cls, Rep::Big(&n), &a, &x),
        )
    } else {
        let n = n - s::half();
        (
            hyper_rep(cls, Rep::SmallMinus, &a, &x),
            hyper_rep(cls, Rep::BigMinus(&n), &a, &x),
        )
    };
    if py_eq(&big, &small) {
        return Some(small);
    }
    Some(piecewise(vec![
        (big, ops::gt(&ops::abs(&x), &s::one())),
        (small, s::true_()),
    ]))
}

/// `HyperRep._eval_rewrite_as_nonrepsmall`.
fn rep_rewrite_nonrepsmall(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (a, x, n) = rep_parts(e);
    let rep = if n.is_Integer() {
        Rep::Small
    } else {
        Rep::SmallMinus
    };
    Some(hyper_rep(e.cls(), rep, &a, &x))
}

// ---------------------------------------------------------------------------
// appellf1

/// The head of `appellf1`.
pub struct Appellf1Head;

impl Head for Appellf1Head {
    fn class_id(&self) -> C {
        C::Appellf1
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let [a, b1, b2, c, x, y] = args else {
            unreachable!("six arguments")
        };
        let key = |e: &Expr| crate::compare::default_sort_key(e, None);
        let greater = |p: &Expr, q: &Expr| crate::compare::key_lt(&key(q), &key(p));
        let build = |v: [&Expr; 6]| Some(appellf1(v.map(Expr::clone)));
        if greater(b1, b2) {
            return build([a, b2, b1, c, y, x]);
        } else if py_eq(b1, b2) && greater(x, y) {
            return build([a, b1, b2, c, y, x]);
        }
        (x.is_cls(C::Zero) && y.is_cls(C::Zero)).then(s::one)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let [a, b1, b2, c, x, y] = e.args() else {
            unreachable!("six arguments")
        };
        let up = |b1: Expr, b2: Expr| appellf1([a + 1, b1, b2, c + 1, x.clone(), y.clone()]);
        match argindex {
            5 => a * b1 / c * up(b1 + 1, b2.clone()),
            6 => a * b2 / c * up(b1.clone(), b2 + 1),
            1..=4 => crate::derivative::derivative(e, std::slice::from_ref(e.arg(argindex - 1))),
            _ => argument_index_error(e, argindex),
        }
    }
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("hyper", "Sum", hyper_rewrite_sum),
    ("HyperRep", "nonrep", rep_rewrite_nonrep),
    ("HyperRep", "nonrepsmall", rep_rewrite_nonrepsmall),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("hyper", "func", hyper_expand_func),
    ("meijerg", "func", meijerg_expand_func),
];
