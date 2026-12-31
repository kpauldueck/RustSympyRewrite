//! `mpmath/functions/hypergeometric.py`: `hypercomb`, `hyper` with the
//! strategies for each `pFq`, `hyperu`, `meijerg` and `appellf1`.
//!
//! Not ported: the paths that need the summation of Euler and Maclaurin near
//! `|z| = 1` for `p = q + 1 > 2`, or quadrature for divergent series.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use crate::ctx::{self, CtxError, HypsumOpts, Value, prec, set_prec, workprec};
use crate::hyper::HypParam;
use crate::pynum::*;

/// The keyword arguments these functions read and pass on.
#[derive(Clone, Debug, Default)]
pub struct Kw {
    pub force_series: bool,
    pub maxprec: Option<i64>,
    pub maxterms: Option<i64>,
    pub zeroprec: Option<i64>,
    pub infprec: Option<i64>,
    pub hmag: Option<i64>,
    pub eliminate_all: bool,
}

/// The keyword argument `force_series=True` alone.
pub fn force_series() -> Kw {
    Kw {
        force_series: true,
        ..Kw::default()
    }
}

/// One term of [`hypercomb`]: the product of `w**c`, `gamma(alpha)`,
/// `1/gamma(beta)` and `hyper(a, b, z)`.
#[derive(Clone, Debug)]
pub struct Term {
    pub w: Vec<N>,
    pub c: Vec<N>,
    pub alpha: Vec<N>,
    pub beta: Vec<N>,
    pub a: Vec<N>,
    pub b: Vec<N>,
    pub z: N,
}

/// `[a, b, ...]` of Python numbers.
#[macro_export]
macro_rules! ns {
    ($($x:expr),* $(,)?) => { vec![$($crate::pynum::N::from($x)),*] };
}

/// A [`Term`] from its seven parts, in mpmath's order.
#[macro_export]
macro_rules! term {
    ([$($w:expr),*], [$($c:expr),*], [$($g:expr),*], [$($h:expr),*],
     [$($a:expr),*], [$($b:expr),*], $z:expr) => {
        $crate::ctx_hyper::Term {
            w: ns![$($w),*], c: ns![$($c),*], alpha: ns![$($g),*], beta: ns![$($h),*],
            a: ns![$($a),*], b: ns![$($b),*], z: $crate::pynum::N::from($z),
        }
    };
}

/// `_check_need_perturb(ctx, terms, prec, discard_known_zeros)` for
/// `discard_known_zeros=True`.
fn check_need_perturb(terms: &[Term]) -> (bool, bool, i64, Vec<usize>) {
    let (mut perturb, mut recompute) = (false, false);
    let mut extraprec = 0;
    let mut discard = vec![];
    for (term_index, t) in terms.iter().enumerate() {
        let mut have_singular_nongamma_weight = false;
        // Avoid division by zero in leading factors (TODO: also check for near
        // division by zero?)
        for (w, c) in t.w.iter().zip(&t.c) {
            if !w.truthy() && c.conv().re() <= 0 && c.truthy() {
                perturb = true;
                recompute = true;
                have_singular_nongamma_weight = true;
            }
        }
        let mut pole_count = [0; 3];
        // Check for gamma and series poles and near-poles
        for (data_index, data) in [&t.alpha, &t.beta, &t.b].into_iter().enumerate() {
            for x in data {
                let (n, d) = nint_distance(x);
                // Poles
                if n.is_positive() {
                    continue;
                }
                if d == ninf() {
                    // OK if we have a polynomial
                    if data_index == 2 && t.a.iter().any(|u| isnpint(u) && *u >= N::I(n.clone())) {
                        continue;
                    }
                    pole_count[data_index] += 1;
                } else if d < -4 {
                    extraprec -= d.small();
                    recompute = true;
                }
            }
        }
        if pole_count[1] > pole_count[0] + pole_count[2] && !have_singular_nongamma_weight {
            discard.push(term_index);
        } else if pole_count.iter().sum::<i32>() != 0 {
            perturb = true;
            recompute = true;
        }
    }
    (perturb, recompute, extraprec, discard)
}

/// `ctx.hypercomb(function, params, **kwargs)`.
pub fn hypercomb(function: &dyn Fn(&[N]) -> Vec<Term>, params: &[N], kw: &Kw) -> N {
    let orig = prec();
    workprec(orig, || hypercomb_(function, params, kw, orig)).pos()
}

fn hypercomb_(function: &dyn Fn(&[N]) -> Vec<Term>, orig_params: &[N], kw: &Kw, orig: i64) -> N {
    let maxprec = kw
        .maxprec
        .unwrap_or_else(|| ctx::default_hyper_maxprec(orig));
    let mut kw = kw.clone();
    kw.maxprec = Some(maxprec);
    let kw = &kw;
    let mut perturbed_reference_value: Option<N> = None;
    let mut hextra = 0;
    loop {
        set_prec(prec() + 10);
        if prec() > maxprec {
            value_error(format!(
                "hypercomb() failed to converge to the requested {orig} bits of accuracy"
            ));
        }
        let orig2 = prec();
        let mut params = orig_params.to_vec();
        let mut terms = function(&params);
        let (perturb, recompute, extraprec, discard) = check_need_perturb(&terms);
        set_prec(prec() + extraprec);
        if perturb {
            let hmag = kw.hmag.unwrap_or(orig + 10 + hextra);
            let mut h = ldexp(&one(), -hmag);
            set_prec(orig2 + 10 + hmag + 10);
            for (k, p) in params.iter_mut().enumerate() {
                *p = &*p + &h;
                // Heuristically ensure that the perturbations
                // are "independent" so that two perturbations
                // don't accidentally cancel each other out
                // in a subtraction.
                h = &h + &h / (k as i64 + 1);
            }
        }
        if recompute {
            terms = function(&params);
        }
        let mut i = 0;
        terms.retain(|_| {
            i += 1;
            !discard.contains(&(i - 1))
        });
        if terms.is_empty() {
            return zero();
        }
        let evaluated: Vec<N> = terms
            .iter()
            .map(|t| {
                // Always hyper first
                let mut f = vec![hyper(&t.a, &t.b, &t.z, kw)];
                f.extend(t.alpha.iter().map(gamma));
                f.extend(t.beta.iter().map(rgamma));
                f.extend(t.w.iter().zip(&t.c).map(|(w, c)| power(w, c)));
                fprod(&f)
            })
            .collect();
        if terms.len() == 1 && !perturb {
            return evaluated[0].clone();
        }
        let sumvalue = fsum(&evaluated);
        let mut mags = evaluated.iter().map(mag);
        let first = mags.next().expect("a term");
        let max_magnitude = mags.fold(first, py_max);
        let sum_magnitude = mag(&sumvalue);
        let cancellation = &max_magnitude - &sum_magnitude;
        let precision_ok = cancellation < prec() - orig;
        let zero_ok = kw.zeroprec.is_some_and(|z| &max_magnitude - prec() < -z);
        let inf_ok = kw.infprec.is_some_and(|i| max_magnitude > i);
        if (precision_ok && !perturb) || isnan(&cancellation) {
            return sumvalue;
        } else if precision_ok {
            match &perturbed_reference_value {
                None => {
                    hextra += 20;
                    perturbed_reference_value = Some(sumvalue);
                    continue;
                }
                Some(r) if mag(&(&sumvalue - r)) <= mag(&sumvalue) - orig => return sumvalue,
                _ if zero_ok => return zero(),
                _ if inf_ok => return inf(),
                _ if kw.hmag.is_some() => return sumvalue,
                _ => {
                    hextra *= 2;
                    perturbed_reference_value = Some(sumvalue);
                }
            }
        } else {
            let a = py_max(cancellation, N::from(orig.div_euclid(2)));
            let b = N::from(extraprec.max(orig));
            let increment = if b < a { b } else { a };
            set_prec(prec() + increment.small());
        }
    }
}

/// A parameter with its type letter.
type P = (N, char);

/// `ctx.hypsum(p, q, types, coeffs, z, **kwargs)`.
fn hypsum(p: usize, ps: &[&P], z: &N, kw: &Kw) -> N {
    let coeffs: Vec<HypParam> = ps.iter().map(|(x, t)| x.hyp_param(*t)).collect();
    let opts = HypsumOpts {
        accurate_small: true,
        maxprec: kw.maxprec,
        maxterms: kw.maxterms,
        zeroprec: kw.zeroprec,
    };
    N::V(ok(ctx::hypsum(p, &coeffs, &z.value(), &opts)))
}

/// `ctx.hyper(a_s, b_s, z, **kwargs)`.
pub fn hyper(a_s: &[N], b_s: &[N], z: &N, kw: &Kw) -> N {
    let z = &z.conv();
    let mut a_s: Vec<P> = a_s.iter().map(convert_param).collect();
    let mut b_s: Vec<P> = b_s.iter().map(convert_param).collect();
    // Reduce degree by eliminating common parameters
    let mut i = 0;
    while i < b_s.len() && !a_s.is_empty() {
        let b = &b_s[i];
        let same = |x: &P, y: &P| x.0 == y.0 && x.1 == y.1;
        let pos = a_s.iter().position(|a| same(a, b));
        match pos {
            Some(k) if kw.eliminate_all || !isnpint(&b.0) => {
                a_s.remove(k);
                let r = b_s.iter().position(|x| same(x, &b_s[i])).expect("b in b_s");
                b_s.remove(r);
            }
            _ => i += 1,
        }
    }
    let (p, q) = (a_s.len(), b_s.len());
    match (p, q) {
        (0, 0) => return exp(z),
        (0, 1) => return hyp0f1_(&b_s[0], z, kw),
        (1, 0) => {
            // _hyp1f0
            let (a, z) = (a_s[0].0.conv(), z);
            return wrapped(|| (1 - z).pow(-&a));
        }
        (1, 1) => return hyp1f1_(&a_s[0], &b_s[0], z, kw),
        (1, 2) => return hyp1f2_(&a_s[0], &b_s, z, kw),
        (2, 0) => return hyp2f0_(&a_s, z, kw),
        (2, 1) => return hyp2f1_(&a_s, &b_s[0], z, kw),
        (2, 2) => return hyp2f2_(&a_s, &b_s, z, kw),
        (2, 3) => return hyp2f3_(&a_s, &b_s, z, kw),
        _ => {}
    }
    if p == q + 1 {
        return hypq1fq(&a_s, &b_s, z, kw);
    } else if p > q + 1 && !kw.force_series {
        return hyp_borel(&a_s, &b_s, z, kw);
    }
    let all: Vec<&P> = a_s.iter().chain(&b_s).collect();
    hypsum(p, &all, z, kw)
}

macro_rules! fixed_orders {
    ($($name:ident [$($a:ident)*] [$($b:ident)*];)*) => {$(
        #[doc = concat!("`ctx.", stringify!($name), "(...)`.")]
        pub fn $name($($a: impl Into<N>,)* $($b: impl Into<N>,)* z: &N) -> N {
            hyper(&[$($a.into()),*], &[$($b.into()),*], z, &Kw::default())
        }
    )*};
}
fixed_orders! {
    hyp0f1 [] [b];
    hyp1f1 [a] [b];
    hyp1f2 [a1] [b1 b2];
    hyp2f1 [a b] [c];
    hyp2f2 [a1 a2] [b1 b2];
    hyp2f3 [a1 a2] [b1 b2 b3];
    hyp2f0 [a b] [];
    hyp3f2 [a1 a2 a3] [b1 b2];
}

/// The half of a `try: ... except ctx.NoConvergence: pass` that computes
/// with other precisions: `f` at the current one, which is restored.
fn try_series(f: impl FnOnce() -> N) -> Option<N> {
    let orig = prec();
    unless_no_convergence(|| workprec(orig, f))
}

/// What `ctx.mag(z) // 2` raises for an infinite `z`.
fn inf_floordiv() -> CtxError {
    CtxError::Type("unsupported operand type(s) for //: 'mpf' and 'int'".into())
}

fn hyp0f1_(b_s: &P, z: &N, kw: &Kw) -> N {
    let b = &b_s.0;
    let magz = if z.truthy() { mag(z) } else { N::from(0) };
    if magz >= 8 && !kw.force_series {
        if isinf(&magz) {
            raise(inf_floordiv());
        }
        let magz = magz.small();
        // http://functions.wolfram.com/HypergeometricFunctions/
        // Hypergeometric0F1/06/02/03/0004/
        // TODO: handle the all-real case more efficiently!
        // TODO: figure out how much precision is needed (exponential growth)
        let v = try_series(|| {
            set_prec(prec() + 12 + magz.div_euclid(2));
            let h = |_: &[N]| {
                let w = sqrt(&-z);
                let jw = j() * &w;
                let u = 1 / (4 * &jw);
                let c = N::from((1, 2)) - b;
                let e = exp(&(2 * &jw));
                vec![
                    term!(
                        [-&jw, &e],
                        [&c, -1],
                        [],
                        [],
                        [b - N::from((1, 2)), N::from((3, 2)) - b],
                        [],
                        -&u
                    ),
                    term!(
                        [&jw, &e],
                        [&c, 1],
                        [],
                        [],
                        [b - N::from((1, 2)), N::from((3, 2)) - b],
                        [],
                        &u
                    ),
                ]
            };
            let v = hypercomb(&h, &[], &force_series());
            gamma(b) / (2 * sqrt(&pi())) * v
        });
        if let Some(mut v) = v {
            if b.is_real() && z.is_real() {
                v = v.re();
            }
            return v.pos();
        }
    }
    hypsum(0, &[b_s], z, kw)
}

fn hyp1f1_(a_s: &P, b_s: &P, z: &N, kw: &Kw) -> N {
    let (a, b) = (&a_s.0, &b_s.0);
    if !z.truthy() {
        return one() + z;
    }
    let magz = mag(z);
    if magz >= 7 && !(isint(a) && a.conv().re() <= 0) {
        if isinf(z) {
            if sign(a) == sign(b) && sign(b) == sign(z) && sign(z) == 1 {
                return inf();
            }
            return nan() * z;
        }
        let magz = magz.small();
        let v = try_series(|| {
            set_prec(prec() + magz);
            let sector = z.im() < 0;
            let h = |ab: &[N]| {
                let (a, b) = (&ab[0], &ab[1]);
                let e = if sector {
                    expjpi(&fneg(a, EXACT))
                } else {
                    expjpi(a)
                };
                let rz = 1 / z;
                vec![
                    term!([&e, z], [1, -a], [b], [b - a], [a, 1 + a - b], [], -&rz),
                    term!([exp(z), z], [1, a - b], [b], [a], [b - a, 1 - a], [], &rz),
                ]
            };
            let v = hypercomb(&h, &[a.clone(), b.clone()], &force_series());
            let v = if a.is_real() && b.is_real() && z.is_real() {
                v.re()
            } else {
                v
            };
            v.pos()
        });
        if let Some(v) = v {
            return v;
        }
    }
    hypsum(1, &[a_s, b_s], z, kw)
}

/// `_hyp2f1_gosper(ctx, a, b, c, z, **kwargs)`: Gosper's recurrence.
fn hyp2f1_gosper(a: &N, b: &N, c: &N, z: &N, kw: &Kw) -> N {
    let orig = prec();
    let maxprec = kw.maxprec.unwrap_or(100 * orig);
    let mut extra = 10;
    loop {
        set_prec(orig + extra);
        let z = &z.conv();
        let (mut d, mut e, mut f) = (mpf_int(0), mpf_int(1), mpf_int(0));
        let mut k = 0i64;
        // Common subexpression elimination, unfortunately making
        // things a bit unreadable. The formula is quite messy to begin
        // with, though...
        let half = N::from((1, 2));
        let abz = a * b * z;
        let ch = c * &half;
        let c1h = (c + 1) * &half;
        let nz = 1 - z;
        let g = z / &nz;
        let abg = a * b * &g;
        let cba = c - b - a;
        let z2 = z - 2;
        let tol = -prec() - 10;
        let mut maxmag = ninf();
        let f1 = loop {
            let kn = N::from(k);
            let kch = &kn + &ch;
            let kakbz = (&kn + a) * (&kn + b) * z / (N::from(4 * (k + 1)) * &kch * (&kn + &c1h));
            let d1 = &kakbz * (&e - (&kn + &cba) * &d * &g);
            let e1 = &kakbz * (&d * &abg + (&kn + c) * &e);
            let ft = &d * (&kn * (&cba * z + &kn * &z2 - c) - &abz) / (2 * &kch * &nz);
            let f1 = &f + &e - ft;
            maxmag = py_max(maxmag, mag(&f1));
            if mag(&(&f1 - &f)) < tol {
                break f1;
            }
            (d, e, f) = (d1, e1, f1);
            k += 1;
        };
        let cancellation = maxmag - mag(&f1);
        if cancellation < extra {
            return f1;
        }
        extra += cancellation.small();
        if extra > maxprec {
            no_convergence("");
        }
    }
}

fn hyp2f1_(a_s: &[P], c_: &P, z: &N, kw: &Kw) -> N {
    let (a, b, c) = (&a_s[0].0, &a_s[1].0, &c_.0);
    let poly = |a: &N| isint(a) && *a <= 0;
    let cancels = |a: &N| isint(a) && c <= a && *a <= 0;
    if *z == 1 {
        // TODO: the following logic can be simplified
        let convergent = (c - a - b).conv().re() > 0;
        let finite = poly(a) || poly(b);
        let zerodiv = poly(c) && !(cancels(a) || cancels(b));
        // Gauss's theorem gives the value if convergent
        if (convergent || finite) && !zerodiv {
            return gammaprod(&[c.clone(), c - a - b], &[c - a, c - b], true);
        }
        // Otherwise, there is a pole and we take the
        // sign to be that when approaching from below
        // XXX: this evaluation is not necessarily correct in all cases
        return hyp2f1(a, b, c, &(1 - eps() * 2)) * inf();
    }
    // Equal to 1 (first term), unless there is a subsequent
    // division by zero
    if !z.truthy() {
        // Division by zero but power of z is higher than
        // first order so cancels
        if c.truthy() || *a == 0 || *b == 0 {
            return 1 + z;
        }
        // Indeterminate
        return nan();
    }
    // Hit zero denominator unless numerator goes to 0 first
    if poly(c) && !(cancels(a) || cancels(b)) {
        // Pole in series
        return inf();
    }
    let absz = z.abs();
    // Fast case: standard series converges rapidly,
    // possibly in finitely many terms
    if absz <= 0.8 || (poly(a) && *a >= -1000) || (poly(b) && *b >= -1000) {
        return hypsum(2, &[&a_s[0], &a_s[1], c_], z, kw);
    }
    let v = workprec(prec(), || {
        set_prec(prec() + 10);
        // Use 1/z transformation
        if absz >= 1.3 {
            let h = |ab: &[N]| {
                let (a, b) = (&ab[0], &ab[1]);
                let one = N::from((1, 1));
                let t = &one - c;
                let ab = a - b;
                let rz = 1 / z;
                vec![
                    term!(
                        [-z],
                        [-a],
                        [c, -&ab],
                        [b, c - a],
                        [a, &t + a],
                        [&one + &ab],
                        &rz
                    ),
                    term!(
                        [-z],
                        [-b],
                        [c, &ab],
                        [a, c - b],
                        [b, &t + b],
                        [&one - &ab],
                        &rz
                    ),
                ]
            };
            hypercomb(&h, &[a.clone(), b.clone()], kw)
        }
        // Use 1-z transformation
        else if (1 - z).abs() <= 0.75 {
            let h = |ab: &[N]| {
                let (a, b) = (&ab[0], &ab[1]);
                let t = c - a - b;
                let ca = c - a;
                let cb = c - b;
                let rz = 1 - z;
                vec![
                    term!([], [], [c, &t], [&ca, &cb], [a, b], [1 - &t], &rz),
                    term!(
                        [&rz],
                        [&t],
                        [c, a + b - c],
                        [a, b],
                        [&ca, &cb],
                        [1 + &t],
                        &rz
                    ),
                ]
            };
            hypercomb(&h, &[a.clone(), b.clone()], kw)
        }
        // Use z/(z-1) transformation
        else if (z / (z - 1)).abs() <= 0.75 {
            hyp2f1(a, c - b, c, &(z / (z - 1))) / (1 - z).pow(a)
        }
        // Remaining part of unit circle
        else {
            hyp2f1_gosper(a, b, c, z, kw)
        }
    });
    v.pos()
}

/// `ctx.gammaprod(a, b, _infsign)`.
pub fn gammaprod(a: &[N], b: &[N], infsign: bool) -> N {
    let v = |x: &[N]| x.iter().map(N::value).collect::<Vec<_>>();
    let (a, b) = (v(a), v(b));
    let poles = |x: &[Value]| x.iter().filter(|x| ctx::isnpint(x)).count();
    if infsign && poles(&a) > poles(&b) {
        // Get correct sign of infinity for x+h, h -> 0 from above
        let shift = |x: &[Value]| {
            let (p, r): (Vec<&Value>, Vec<&Value>) = x.iter().partition(|x| ctx::isnpint(x));
            let mut out: Vec<N> = p
                .into_iter()
                .map(|x| {
                    let x = N::from(x);
                    if x.truthy() {
                        &x * (1 + eps())
                    } else {
                        &x + eps()
                    }
                })
                .collect();
            out.extend(r.into_iter().map(N::from));
            out
        };
        return sign(&gammaprod(&shift(&a), &shift(&b), false)) * inf();
    }
    N::V(ok(crate::ctx_gamma::gammaprod(&a, &b)))
}

/// `ctx.beta(x, y)`.
pub fn beta(x: &N, y: &N) -> N {
    let (mut x, mut y) = (x.conv(), y.conv());
    if isinf(&y) {
        (x, y) = (y, x);
    }
    if isinf(&x) {
        if x == inf() && !y.im().truthy() {
            if y == ninf() {
                return nan();
            }
            if y > 0 {
                return zero();
            }
            if isint(&y) {
                return nan();
            }
            if y < 0 {
                return sign(&gamma(&y)) * inf();
            }
        }
        return nan();
    }
    let xy = fadd(&x, &y, 2 * prec());
    gammaprod(&[x, y], &[xy], false)
}

/// `hypsum(p, q, types, a_s + b_s, z)`.
fn hypsum_all(a_s: &[P], b_s: &[P], z: &N, kw: &Kw) -> N {
    let all: Vec<&P> = a_s.iter().chain(b_s).collect();
    hypsum(a_s.len(), &all, z, kw)
}

fn values(ps: &[P]) -> Vec<N> {
    ps.iter().map(|p| p.0.clone()).collect()
}

/// `nsum(term, [0, inf], method='r+s', strict=True)`; `term` is called with
/// 0, 1, 2, ... once each, at the precision of the extrapolation.
fn nsum(term: &mut dyn FnMut(i64) -> N) -> N {
    let orig = prec();
    let tol = eps() / 1024;
    let maxterms = ctx::dps() * 10;
    workprec((orig + 10) * 4, || {
        extrapolation(term, &tol, maxterms)
            .unwrap_or_else(|| no_convergence("nsum: failed to converge"))
    })
    .pos()
}

/// `adaptive_extrapolation`; None if it does not converge.
fn extrapolation(term: &mut dyn FnMut(i64) -> N, tol: &N, maxterms: i64) -> Option<N> {
    let (mut try_richardson, mut try_shanks) = (true, true);
    let mut last_richardson_value = N::from(0);
    let mut table: Vec<Vec<N>> = vec![];
    let mut partial: Vec<N> = vec![];
    let (mut index, mut step) = (0, 0);
    while index < maxterms {
        // Get new batch of terms
        step += 10;
        for k in index..index + step {
            let t = term(k);
            partial.push(partial.last().map_or_else(|| t.pos(), |s| s + &t));
        }
        index += step;
        let n = partial.len();
        if (&partial[n - 1] - &partial[n - 2]).abs() <= *tol {
            return partial.pop();
        }
        if try_richardson {
            let (value, maxc) = richardson(&partial);
            if (&value - &last_richardson_value).abs() <= *tol {
                return Some(value);
            }
            last_richardson_value = value;
            // Unreliable due to cancellation
            try_richardson = !(eps() * maxc > *tol);
        }
        if try_shanks {
            shanks(&partial, &mut table);
            let [.., est2, maxc, est1] = table.last()?.as_slice() else {
                return None; // (there are ten terms at least)
            };
            if (est1 - est2).abs() <= *tol {
                return Some(est1.clone());
            }
            try_shanks = !(eps() * maxc.abs() > *tol);
        }
    }
    None
}

/// `richardson(seq)`: the limit, and the largest weight.
fn richardson(seq: &[N]) -> (N, N) {
    let sign = |i: usize| {
        let d = &seq[seq.len() - i] - &seq[seq.len() - i - 1];
        if d.truthy() { &d / d.abs() } else { d }
    };
    let alternates = !(sign(1) == sign(2));
    let seq: Vec<&N> = seq.iter().step_by(if alternates { 2 } else { 1 }).collect();
    let n = seq.len() / 2 - 1;
    let whole = |i: usize| N::from(i as i64);
    let power = |i: usize| N::I(rsympy_num::Int::from(i as i64).pow(n as u64)).conv();
    let top = if n % 2 == 1 { -power(n) } else { power(n) };
    let factorial = (1..=n as i64).fold(N::from(1), |f, k| f * k);
    let mut c = top / factorial;
    let mut maxc = N::from(1);
    let mut s = N::from(0);
    for k in 0..=n {
        s = s + &c * seq[n + k];
        let size = c.abs();
        if size > maxc {
            maxc = size;
        }
        // (`ctx.mpf(i)**N` rounds once, as the whole number does)
        c = c * ((whole(k) - whole(n)) * power(k + n + 1));
        c = c / (whole(k + 1) * power(k + n));
    }
    (s, maxc)
}

/// `shanks(seq, table, randomized=True)`: the rows for the new items.
fn shanks(seq: &[N], table: &mut Vec<Vec<N>>) {
    let stop = (seq.len() - 1) / 2 * 2;
    for i in table.len()..stop {
        let mut row: Vec<N> = Vec::with_capacity(i + 1);
        for j in 0..=i {
            let (a, b) = match j {
                0 => (N::from(0), &seq[i + 1] - &seq[i]),
                1 => (seq[i].clone(), &row[0] - &table[i - 1][0]),
                _ => (
                    table[i - 1][j - 2].clone(),
                    &row[j - 1] - &table[i - 1][j - 1],
                ),
            };
            if !b.truthy() {
                not_ported("mpmath.shanks: a random number for a zero denominator");
            }
            row.push(a + one() / b);
        }
        table.push(row);
    }
}

fn hypq1fq(a_t: &[P], b_t: &[P], z: &N, kw: &Kw) -> N {
    let (p, q) = (a_t.len(), b_t.len());
    let (a_s, b_s) = (values(a_t), values(b_t));
    let absz = z.abs();
    let ispoly = a_s.iter().any(|a| isint(a) && *a <= 0);
    // Direct summation
    if absz < 1 || ispoly {
        if absz > 1.1 || ispoly {
            return hypsum_all(a_t, b_t, z, kw);
        }
        if let Some(v) = unless_no_convergence(|| hypsum_all(a_t, b_t, z, kw)) {
            return v;
        }
    }
    // Use expansion at |z-1| -> 0.
    // Reference: Wolfgang Buhring, "Generalized Hypergeometric Functions at
    //   Unit Argument", Proc. Amer. Math. Soc., Vol. 114, No. 1 (Jan. 1992),
    //   pp.145-153
    if *z == 1 {
        let s = (py_sum(&b_s) - py_sum(&a_s)).conv().re();
        if s <= 0 {
            return hyper(&a_s, &b_s, &N::from(0.9), kw) * inf();
        }
    }
    if (p, q) == (3, 2) && (z - 1).abs() < 0.05 {
        // "Using alternate summation (experimental)"
        let [a1, a2, a3] = [&a_s[0], &a_s[1], &a_s[2]];
        let [b1, b2] = [&b_s[0], &b_s[1]];
        let (r1, r2) = (b2 - a3, b1 - a3);
        let u = b1 + b2 - a3;
        let above = [r1.clone(), r2.clone(), a1.clone(), a2.clone()];
        let mut t = gammaprod(&above, &[r1, r2, one(), u], false);
        let term = |k: i64| {
            let u = b1 + b2 - a3 + k;
            if k > 0 {
                t = &t * ((b1 + k - a3 - 1) * (b2 + k - a3 - 1));
                t = &t / (k * (&u - 1));
            }
            &t * hyper(&[a1.clone(), a2.clone()], &[u], z, &Kw::default())
        };
        let mut term = term;
        if let Some(s) = unless_no_convergence(|| nsum(&mut term)) {
            let below = [a1.clone(), a2.clone(), a3.clone()];
            return s * gammaprod(&[b1.clone(), b2.clone()], &below, false);
        }
    }
    // Try to use convergence acceleration on and close to the unit circle.
    if absz < 1.1 && z.re() <= 1 {
        let mut t = one();
        let mut term = |k: i64| {
            if k > 0 {
                let m = k - 1;
                for a in &a_s {
                    t = &t * (a + m);
                }
                for b in &b_s {
                    t = &t / (b + m);
                }
                t = &t * z;
                t = &t / k;
            }
            t.clone()
        };
        return match unless_no_convergence(|| nsum(&mut term)) {
            Some(s) => s,
            None => not_ported("hyper near |z| = 1: the summation of Euler and Maclaurin"),
        };
    }
    // Use 1/z transformation
    // http://functions.wolfram.com/HypergeometricFunctions/
    //   HypergeometricPFQ/06/01/05/02/0004/
    let h = |args: &[N]| {
        let (a_s, b_s) = args.split_at(p);
        let recz = one() / z;
        let negz = fneg(z, EXACT);
        (0..=q)
            .map(|k| {
                let ak = &a_s[k];
                let others = || (0..=q).filter(move |&j| j != k);
                let mut gn = b_s.to_vec();
                gn.push(ak.clone());
                gn.extend(others().map(|j| &a_s[j] - ak));
                let mut gd = a_s.to_vec();
                gd.extend(b_s.iter().map(|b| b - ak));
                let mut f_n = vec![ak.clone()];
                f_n.extend(b_s.iter().map(|b| ak - b + 1));
                Term {
                    w: vec![negz.clone()],
                    c: vec![-ak],
                    alpha: gn,
                    beta: gd,
                    a: f_n,
                    b: others().map(|j| 1 - &a_s[j] + ak).collect(),
                    z: recz.clone(),
                }
            })
            .collect()
    };
    let params: Vec<N> = a_s.iter().chain(&b_s).cloned().collect();
    hypercomb(&h, &params, kw)
}

fn hyp_borel(a_t: &[P], b_t: &[P], z: &N, kw: &Kw) -> N {
    let (p, q) = (a_t.len(), b_t.len());
    let (a_s, b_s) = (values(a_t), values(b_t));
    let mut kw = kw.clone();
    kw.maxterms = Some(kw.maxterms.unwrap_or_else(prec));
    if let Some(v) = unless_no_convergence(|| hypsum_all(a_t, b_t, z, &kw)) {
        return v;
    }
    let s = workprec(prec(), || {
        let tol = eps() / 4;
        set_prec(prec() + 10);
        let mut t = one();
        let mut s = one();
        for k in 1..prec() {
            for a in &a_s {
                t = t * (a + (k - 1));
            }
            for b in &b_s {
                t = t / (b + (k - 1));
            }
            t = t * z;
            t = t / k;
            s = &s + &t;
            if t.abs() <= tol {
                return Some(s);
            }
        }
        None
    });
    if let Some(s) = s {
        return s;
    }
    if p <= q + 3 {
        not_ported("a divergent hypergeometric series: quad");
    }
    no_convergence("")
}

/// The end of the asymptotic expansions: whether the series with terms
/// `t` stops (`Some(true)`), or raises `NoConvergence`.
fn asymptotic_stop(k: i64, t: &N, tprev: &N) -> bool {
    if t.abs() < 0.1 * eps() {
        return true;
    }
    if k > 5 && tprev.abs() / t.abs() < 1.5 {
        no_convergence("");
    }
    false
}

fn asymptotic_kw() -> Kw {
    Kw {
        maxterms: Some(4 * prec()),
        ..force_series()
    }
}

/// Runs the asymptotic expansion `h` with `extra` more bits: `None` when it
/// does not converge.
fn asymptotic(h: &dyn Fn(&[N]) -> Vec<Term>, params: &[&P], z: &N, extra: &N) -> Option<N> {
    try_series(|| {
        set_prec(prec() + extra.small());
        let params: Vec<N> = params.iter().map(|p| p.0.clone()).collect();
        let v = hypercomb(h, &params, &asymptotic_kw());
        if params.iter().all(N::is_real) && z.is_real() {
            v.re()
        } else {
            v
        }
    })
}

fn hyp2f2_(a_s: &[P], b_s: &[P], z: &N, kw: &Kw) -> N {
    let absz = z.abs();
    let magz = mag(z);
    // Asymptotic expansion is ~ exp(z)
    // Asymptotic series is in terms of 3F1
    if !kw.force_series && mag(&absz) > 3 {
        let h = |p: &[N]| {
            let (a1, a2, b1, b2) = (&p[0], &p[1], &p[2], &p[3]);
            let x = a1 + a2 - b1 - b2;
            let aa2 = a1 + a2;
            let bb2 = b1 + b2;
            let mut c = vec![one(), (&aa2 - 1) * &x + b1 * b2 - a1 * a2];
            let mut s1 = N::from(0);
            let mut k = 0i64;
            let mut tprev = N::from(0);
            loop {
                if k as usize >= c.len() {
                    let kn = N::from(k);
                    let uu1 = 1 - &bb2 + 2 * a1 + a1.pow(2) + 2 * a2 + a2.pow(2) - &aa2 * &bb2
                        + a1 * a2
                        + b1 * b2
                        + (2 * &bb2 - 3 * (&aa2 + 1)) * &kn
                        + N::from(2 * k * k);
                    let uu2 = (&kn - &aa2 + b1 - 1) * (&kn - &aa2 + b2 - 1) * (&kn - &x - 2);
                    let (c1, c2) = (&c[k as usize - 1], &c[k as usize - 2]);
                    c.push(one() / k * (uu1 * c1 - uu2 * c2));
                }
                let t1 = &c[k as usize] * z.pow(-k);
                if asymptotic_stop(k, &t1, &tprev) {
                    break;
                }
                s1 = &s1 + &t1;
                tprev = t1;
                k += 1;
            }
            let s = exp(z) * &s1;
            vec![
                term!([z, &s], [&x, 1], [b1, b2], [a1, a2], [], [], 0),
                term!(
                    [-z],
                    [-a1],
                    [b1, b2, a2 - a1],
                    [a2, b1 - a1, b2 - a1],
                    [a1, a1 - b1 + 1, a1 - b2 + 1],
                    [a1 - a2 + 1],
                    -1 / z
                ),
                term!(
                    [-z],
                    [-a2],
                    [b1, b2, a1 - a2],
                    [a1, b1 - a2, b2 - a2],
                    [a2, a2 - b1 + 1, a2 - b2 + 1],
                    [-a1 + a2 + 1],
                    -1 / z
                ),
            ]
        };
        let params = [&a_s[0], &a_s[1], &b_s[0], &b_s[1]];
        if let Some(v) = asymptotic(&h, &params, z, &magz) {
            return v;
        }
    }
    hypsum_all(a_s, b_s, z, kw)
}

/// Whether `|z|` is large enough for the expansions of 1F2 and 2F3, and the
/// extra precision they take.
fn can_use_asymptotic(z: &N, kw: &Kw) -> Option<N> {
    let absz = z.abs();
    if isinf(&absz) || isnan(&absz) {
        raise(inf_floordiv());
    }
    let orig = prec();
    let can = !kw.force_series && mag(&absz) > 19 && sqrt(&absz) > 1.5 * orig as f64;
    if !can {
        return None;
    }
    let magz = mag(z);
    Some(N::from(magz.small().div_euclid(2)))
}

/// `(-j)**k * mpf(2)**(-k) * w`, and with `j**k`.
fn half_powers(k: i64, w: &N) -> (N, N) {
    let t1 = (-j()).pow(k) * mpf_int(2).pow(-k) * w;
    let t2 = j().pow(k) * mpf_int(2).pow(-k) * w;
    (t1, t2)
}

/// `expj(pi*X + 2*sqrt(-z))*s1 + expj(-(pi*X + 2*sqrt(-z)))*s2`.
fn oscillation(x: &N, z: &N, s1: &N, s2: &N) -> N {
    let u = || pi() * x + 2 * sqrt(&-z);
    expj(&u()) * s1 + expj(&-u()) * s2
}

fn hyp1f2_(a_: &P, b_s: &[P], z: &N, kw: &Kw) -> N {
    if let Some(extra) = can_use_asymptotic(z, kw) {
        let q = |a: i64, b: i64| N::from((a, b));
        let h = |p: &[N]| {
            let (a1, b1, b2) = (&p[0], &p[1], &p[2]);
            let x = q(1, 2) * (a1 - b1 - b2 + q(1, 2));
            let mut c = vec![
                one(),
                2 * (q(1, 4) * (3 * a1 + b1 + b2 - 2) * (a1 - b1 - b2) + b1 * b2 - q(3, 16)),
                2 * (b1 * b2 + q(1, 4) * (a1 - b1 - b2) * (3 * a1 + b1 + b2 - 2) - q(3, 16)).pow(2)
                    + q(1, 16)
                        * (-16 * (2 * a1 - 3) * b1 * b2
                            + 4 * (a1 - b1 - b2) * (-8 * a1.pow(2) + 11 * a1 + b1 + b2 - 2)
                            - 3),
            ];
            let (mut s1, mut s2) = (N::from(0), N::from(0));
            let mut k = 0i64;
            let mut tprev = N::from(0);
            loop {
                if k as usize >= c.len() {
                    let kn = N::from(k);
                    let uu1 =
                        N::from(3 * k * k) + (-6 * a1 + 2 * b1 + 2 * b2 - 4) * &kn + 3 * a1.pow(2)
                            - (b1 - b2).pow(2)
                            - 2 * a1 * (b1 + b2 - 2)
                            + q(1, 4);
                    let uu2 = (&kn - a1 + b1 - b2 - q(1, 2))
                        * (&kn - a1 - b1 + b2 - q(1, 2))
                        * (&kn - a1 + b1 + b2 - q(5, 2));
                    let (c1, c2) = (&c[k as usize - 1], &c[k as usize - 2]);
                    c.push(one() / (2 * k) * (uu1 * c1 - uu2 * c2));
                }
                let w = &c[k as usize] * (-z).pow(-0.5 * k as f64);
                let (t1, t2) = half_powers(k, &w);
                if asymptotic_stop(k, &t1, &tprev) {
                    break;
                }
                s1 = &s1 + &t1;
                s2 = &s2 + &t2;
                tprev = t1;
                k += 1;
            }
            let s = oscillation(&x, z, &s1, &s2);
            vec![
                term!(
                    [0.5 * &s, pi(), -z],
                    [1, -0.5, &x],
                    [b1, b2],
                    [a1],
                    [],
                    [],
                    0
                ),
                term!(
                    [-z],
                    [-a1],
                    [b1, b2],
                    [b1 - a1, b2 - a1],
                    [a1, a1 - b1 + 1, a1 - b2 + 1],
                    [],
                    1 / z
                ),
            ]
        };
        if let Some(v) = asymptotic(&h, &[a_, &b_s[0], &b_s[1]], z, &extra) {
            return v;
        }
    }
    hypsum(1, &[a_, &b_s[0], &b_s[1]], z, kw)
}

fn hyp2f3_(a_s: &[P], b_s: &[P], z: &N, kw: &Kw) -> N {
    if let Some(extra) = can_use_asymptotic(z, kw) {
        let q = |a: i64, b: i64| N::from((a, b));
        let h = |p: &[N]| {
            let (a1, a2, b1, b2, b3) = (&p[0], &p[1], &p[2], &p[3], &p[4]);
            let x = q(1, 2) * (a1 + a2 - b1 - b2 - b3 + q(1, 2));
            let aa2 = a1 + a2;
            let bb3 = b1 + b2 + b3;
            let a = a1 * a2;
            let b = b1 * b2 + b3 * b2 + b1 * b3;
            let r = b1 * b2 * b3;
            let c1 = 2 * (&b - &a + q(1, 4) * (3 * &aa2 + &bb3 - 2) * (&aa2 - &bb3) - q(3, 16));
            let c2 = q(1, 2) * c1.pow(2)
                + q(1, 16)
                    * (-16 * (2 * &aa2 - 3) * (&b - &a)
                        + 32 * &r
                        + 4 * (-8 * aa2.pow(2) + 11 * &aa2 + 8 * &a + &bb3 - 2) * (&aa2 - &bb3)
                        - 3);
            let mut c = vec![one(), c1.clone(), c2];
            let (mut s1, mut s2) = (N::from(0), N::from(0));
            let mut k = 0i64;
            let mut tprev = N::from(0);
            loop {
                if k as usize >= c.len() {
                    let kn = || N::from(k);
                    let k1 = k - 1;
                    let uu1 = (kn() - 2 * &x - 3)
                        * (kn() - 2 * &x - 2 * b1 - 1)
                        * (kn() - 2 * &x - 2 * b2 - 1)
                        * (kn() - 2 * &x - 2 * b3 - 1);
                    let uu2 = N::from(4 * k1 * k1 * k1) - 6 * (4 * &x + &bb3) * (k1 * k1)
                        + 2 * (24 * x.pow(2) + 12 * &bb3 * &x + 4 * &b + &bb3 - 1) * k1
                        - 32 * x.pow(3)
                        - 24 * &bb3 * x.pow(2)
                        - 4 * &b
                        - 8 * &r
                        - 4 * (4 * &b + &bb3 - 1) * &x
                        + 2 * &bb3
                        - 1;
                    let uu3 =
                        N::from(5 * k1 * k1) + 2 * (-10 * &x + &aa2 - 3 * &bb3 + 3) * k1 + 2 * &c1;
                    let n = k as usize;
                    c.push(one() / (2 * k) * (uu1 * &c[n - 3] - uu2 * &c[n - 2] + uu3 * &c[n - 1]));
                }
                let w = &c[k as usize] * power(&-z, &N::from(-0.5 * k as f64));
                let (t1, t2) = half_powers(k, &w);
                if asymptotic_stop(k, &t1, &tprev) {
                    break;
                }
                s1 = &s1 + &t1;
                s2 = &s2 + &t2;
                tprev = t1;
                k += 1;
            }
            let s = oscillation(&x, z, &s1, &s2);
            vec![
                term!(
                    [0.5 * &s, pi(), -z],
                    [1, -0.5, &x],
                    [b1, b2, b3],
                    [a1, a2],
                    [],
                    [],
                    0
                ),
                term!(
                    [-z],
                    [-a1],
                    [b1, b2, b3, a2 - a1],
                    [a2, b1 - a1, b2 - a1, b3 - a1],
                    [a1, a1 - b1 + 1, a1 - b2 + 1, a1 - b3 + 1],
                    [a1 - a2 + 1],
                    1 / z
                ),
                term!(
                    [-z],
                    [-a2],
                    [b1, b2, b3, a1 - a2],
                    [a1, b1 - a2, b2 - a2, b3 - a2],
                    [a2, a2 - b1 + 1, a2 - b2 + 1, a2 - b3 + 1],
                    [-a1 + a2 + 1],
                    1 / z
                ),
            ]
        };
        let params = [&a_s[0], &a_s[1], &b_s[0], &b_s[1], &b_s[2]];
        if let Some(v) = asymptotic(&h, &params, z, &extra) {
            return v;
        }
    }
    hypsum_all(a_s, b_s, z, kw)
}

fn hyp2f0_(a_s: &[P], z: &N, kw: &Kw) -> N {
    let (a, b) = (&a_s[0].0, &a_s[1].0);
    // We want to try aggressively to use the asymptotic expansion,
    // and fall back only when absolutely necessary
    let mut kwb = kw.clone();
    kwb.maxterms = Some(kw.maxterms.unwrap_or_else(prec));
    let series = || hypsum_all(a_s, &[], z, &kwb);
    if kw.force_series {
        return series();
    }
    if let Some(v) = unless_no_convergence(series) {
        return v;
    }
    let h = |p: &[N]| {
        let (a, b) = (&p[0], &p[1]);
        let w = sinpi(b);
        let rz = -1 / z;
        vec![
            term!(
                [pi(), &w, &rz],
                [1, -1, a],
                [],
                [a - b + 1, b],
                [a],
                [b],
                &rz
            ),
            term!(
                [-pi(), &w, &rz],
                [1, -1, 1 + a - b],
                [],
                [a, 2 - b],
                [a - b + 1],
                [2 - b],
                &rz
            ),
        ]
    };
    hypercomb(&h, &[a.clone(), 1 + a - b], kw)
}

/// `ctx.hyperu(a, b, z, **kwargs)`.
pub fn hyperu(a: impl Into<N>, b: impl Into<N>, z: &N) -> N {
    let a_ = convert_param(&a.into());
    let (a, b) = (&a_.0, &convert_param(&b.into()).0);
    let z = &z.conv();
    if !z.truthy() {
        if b.conv().re() <= 1 {
            return gammaprod(&[1 - b], &[a - b + 1], false);
        }
        return inf() + z;
    }
    let bb = convert_param(&(1 + a - b));
    let v = try_series(|| {
        set_prec(prec() + 10);
        let kw = Kw {
            maxterms: Some(prec()),
            ..Kw::default()
        };
        let v = hypsum(2, &[&a_, &bb], &(-1 / z), &kw);
        v / z.pow(a)
    });
    if let Some(v) = v {
        return v;
    }
    let h = |p: &[N]| {
        let (a, b) = (&p[0], &p[1]);
        let w = sinpi(b);
        vec![
            term!([pi(), &w], [1, -1], [], [a - b + 1, b], [a], [b], z),
            term!(
                [-pi(), &w, z],
                [1, -1, 1 - b],
                [],
                [a, 2 - b],
                [a - b + 1],
                [2 - b],
                z
            ),
        ]
    };
    hypercomb(&h, &[a.clone(), b.clone()], &Kw::default())
}

/// `ctx.meijerg([an, ap], [bm, bq], z, r)`.
pub fn meijerg(an: &[N], ap: &[N], bm: &[N], bq: &[N], z: &N, r: &N) -> N {
    let n = an.len();
    let p = n + ap.len();
    let m = bm.len();
    let q = m + bq.len();
    let params: Vec<N> = [an, ap, bm, bq].concat().iter().map(N::conv).collect();
    let z = &z.conv();
    let first = if p == q {
        !(m + n == p && z.abs() > 1)
    } else {
        p < q
    };
    let sign = |e: i64| (-one()).pow(e);
    let (pi_, qi, mi, ni) = (p as i64, q as i64, m as i64, n as i64);
    let h = |args: &[N]| -> Vec<Term> {
        let (a, b) = args.split_at(p);
        let not = |len: usize, k: usize| (0..len).filter(move |&j| j != k);
        if first {
            (0..m)
                .map(|k| {
                    let bk = &b[k];
                    let mut gn: Vec<N> = not(m, k).map(|j| &b[j] - bk).collect();
                    gn.extend(a[..n].iter().map(|a| 1 - a + bk));
                    let mut gd: Vec<N> = a[n..].iter().map(|a| a - bk).collect();
                    gd.extend(b[m..].iter().map(|b| 1 - b + bk));
                    Term {
                        w: vec![z.clone()],
                        c: vec![bk / r],
                        alpha: gn,
                        beta: gd,
                        a: a.iter().map(|a| 1 - a + bk).collect(),
                        b: not(q, k).map(|j| 1 - &b[j] + bk).collect(),
                        z: sign(pi_ - mi - ni) * z.pow(one() / r),
                    }
                })
                .collect()
        } else {
            (0..n)
                .map(|k| {
                    let ak = &a[k];
                    let e = if *r == 1 { ak - 1 } else { (ak - 1) / r.conv() };
                    let mut gn: Vec<N> = not(n, k).map(|j| ak - &a[j]).collect();
                    gn.extend(b[..m].iter().map(|b| 1 - ak + b));
                    let mut gd: Vec<N> = b[m..].iter().map(|b| ak - b).collect();
                    gd.extend(a[n..].iter().map(|a| 1 - ak + a));
                    Term {
                        w: vec![z.clone()],
                        c: vec![e],
                        alpha: gn,
                        beta: gd,
                        a: b.iter().map(|b| 1 - ak + b).collect(),
                        b: not(p, k).map(|j| 1 + &a[j] - ak).collect(),
                        z: sign(qi - mi - ni) / z.pow(one() / r),
                    }
                })
                .collect()
        }
    };
    hypercomb(&h, &params, &Kw::default())
}

/// `ctx.appellf1(a, b1, b2, c, x, y)`.
pub fn appellf1(a: &N, b1: &N, b2: &N, c: &N, x: &N, y: &N) -> N {
    let conv = |x: &N| x.conv();
    let (a, mut b1, mut b2, c) = (conv(a), conv(b1), conv(b2), conv(c));
    let (mut x, mut y) = (conv(x), conv(y));
    wrapped(|| {
        // Assume x smaller
        // We will use x for the outer loop
        if x.abs() > y.abs() {
            std::mem::swap(&mut x, &mut y);
            std::mem::swap(&mut b1, &mut b2);
        }
        let fine = |x: &N| x.abs() < 0.99;
        // Finite cases
        if isnpint(&a) || isnpint(&b1) {
        } else if isnpint(&b2) {
            std::mem::swap(&mut x, &mut y);
            std::mem::swap(&mut b1, &mut b2);
        } else if !fine(&x) {
            // Note: ok if |y| > 1 because 2F1 implements analytic continuation
            let u1 = (&x - &y) / (&x - 1);
            if !fine(&u1) {
                value_error("Analytic continuation not implemented");
            }
            return (1 - &x).pow(-&b1)
                * (1 - &y).pow(&c - &a - &b2)
                * appellf1(&(&c - &a), &b1, &(&c - &b1 - &b2), &c, &u1, &y);
        }
        hyper2d_f1(&a, &b1, &b2, &c, &x, &y)
    })
}

/// `ctx.hyper2d({'m+n':[a],'m':[b1],'n':[b2]}, {'m+n':[c]}, x, y)`.
fn hyper2d_f1(a: &N, b1: &N, b2: &N, c: &N, x: &N, y: &N) -> N {
    let maxterms = 20 * prec();
    let s = workprec(prec(), || {
        set_prec(prec() + 10);
        let tol = eps();
        let mut s = N::from(0);
        let mut outer = one();
        let mut m = mpf_int(0);
        let mut ok_count = 0;
        loop {
            let am = a + &m;
            let cm = c + &m;
            let kw = Kw {
                zeroprec: Some(prec()),
                ..Kw::default()
            };
            let inner = hyper(&[b2.clone(), am.clone()], &[cm.clone()], &(1 * y), &kw);
            let term = &outer * &inner * 1;
            if term.abs() < tol {
                ok_count += 1;
            } else {
                ok_count = 0;
            }
            if ok_count >= 3 || !outer.truthy() {
                return s;
            }
            s = &s + &term;
            outer = &outer * (b1 + &m);
            outer = &outer * &am;
            outer = &outer / &cm;
            m = &m + 1;
            outer = &outer * x / &m;
            if m > maxterms {
                no_convergence("maxterms exceeded in hyper2d");
            }
        }
    });
    s.pos()
}
