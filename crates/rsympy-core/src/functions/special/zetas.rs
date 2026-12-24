//! `sympy.functions.special.zeta_functions`: `lerchphi`, `polylog`,
//! `dirichlet_eta`, `riemann_xi` and `stieltjes`, and the rewrites of
//! `zeta` to them (`zeta` is in [`crate::functions::zeta`]).
//!
//! Not ported: the series methods.

mod series;

use super::*;
use crate::add::add;
use crate::error::not_ported;
use crate::facts::Fact;
use crate::functions::piecewise::piecewise;
use crate::functions::zeta::{zeta, zeta1};
use crate::functions::{Head, default_eval_is, exp, floor, log};
use crate::ops;
use crate::symbol::dummy;

constructors! {
    /// `lerchphi(z, s, a)`.
    lerchphi(z, s, a) => Lerchphi;
    /// `polylog(s, z)`.
    polylog(s, z) => Polylog;
    /// `dirichlet_eta(s)`.
    dirichlet_eta(s) => DirichletEta;
    /// `riemann_xi(s)`.
    riemann_xi(s) => RiemannXi;
    /// `stieltjes(n)`.
    stieltjes(n) => Stieltjes;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Lerchphi => &LerchphiHead,
        C::Polylog => &PolylogHead,
        C::DirichletEta => &DirichletEtaHead,
        C::RiemannXi => &RiemannXiHead,
        C::Stieltjes => &StieltjesHead,
        _ => return None,
    })
}

/// `t*start.diff(t)`.
fn t_diff(start: &Expr, t: &Expr) -> Expr {
    t * start.diff(t)
}

// ---------------------------------------------------------------------------
// lerchphi

/// The head of `lerchphi`.
pub struct LerchphiHead;

impl Head for LerchphiHead {
    fn class_id(&self) -> C {
        C::Lerchphi
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (z, s_, a) = (e.arg(0), e.arg(1), e.arg(2));
        match argindex {
            3 => -s_ * lerchphi(z, &(s_ + 1), a),
            1 => (lerchphi(z, &(s_ - 1), a) - a * lerchphi(z, s_, a)) / z,
            _ => argument_index_error(e, argindex),
        }
    }
}

/// `lerchphi._eval_expand_func`.
fn lerchphi_expand_func(e: &Expr, h: &Hints) -> Expr {
    let (z, s_) = (e.arg(0), e.arg(1));
    let mut a = e.arg(2).clone();
    if py_eq(z, &s::one()) {
        return zeta(s_, &a);
    }
    if s_.is_Integer() && !s_.p().is_positive() {
        let t = dummy(Some("t"), &[]);
        let n = small_int(&-s_);
        let mut start = s::one() / (s::one() - &t);
        let mut res = s::zero();
        for k in 0..=n {
            let c = poly_coeff(&a, n, k);
            res = res + c * &start;
            start = t_diff(&start, &t);
        }
        return res.subs(&t, z);
    }

    if a.is_Rational() {
        // See section 18 of
        //   Kelly B. Roach.  Hypergeometric Function Representations.
        let mut add_ = s::zero();
        let mut mul_ = s::one();
        // First reduce a to the interaval (0, 1]
        if ops::gt(&a, &s::one()).truthy() {
            let mut n = floor(&a);
            if py_eq(&n, &a) {
                n = n - 1;
            }
            a = a - &n;
            mul_ = pow(z, &-&n);
            add_ = add((0..small_int(&n))
                .map(|k| -pow(z, &(int(k) - &n)) / pow(&(&a + k), s_))
                .collect());
        } else if ops::le(&a, &s::zero()).truthy() {
            let n = floor(&-&a) + 1;
            a = a + &n;
            mul_ = pow(z, &n);
            add_ = add((0..small_int(&n))
                .map(|k| pow(z, &(&n - 1 - k)) / pow(&(&a - k - 1), s_))
                .collect());
        }

        let (m, n) = (int(a.p()), int(a.q()));
        let zet = exp_polar(&(int(2) * pi() * i() / &n));
        let root = pow(z, &(s::one() / &n));
        let up_zet = unpol(&zet);
        let addargs = (0..small_int(&n))
            .map(|k| {
                let k = int(k);
                let mut p = polylog(s_, &(pow(&zet, &k) * &root));
                if p.is_cls(C::Polylog) {
                    p = polylog_expand_func(&p, h);
                }
                p / pow(&(pow(&up_zet, &k) * &root), &m)
            })
            .collect();
        return add_ + mul_ * pow(&n, &(s_ - 1)) * add(addargs);
    }

    // TODO use minpoly instead of ad-hoc methods when issue 5888 is fixed
    let ipi = pi() * i();
    let is_root = z.is_cls(C::Exp) && (z.arg(0) / &ipi).is_Rational();
    let pq = if py_eq(z, &s::negative_one()) {
        Some((s::one(), int(2)))
    } else if py_eq(z, &i()) {
        Some((s::one(), int(4)))
    } else if py_eq(z, &-i()) {
        Some((s::negative_one(), int(4)))
    } else if is_root {
        let arg = z.arg(0) / (int(2) * &ipi);
        Some((int(arg.p()), int(arg.q())))
    } else {
        None
    };
    if let Some((p, q)) = pq {
        return add((0..small_int(&q))
            .map(|k| {
                let w = exp(&(int(2) * pi() * i() * k * &p / &q));
                w / pow(&q, s_) * zeta(s_, &((int(k) + &a) / &q))
            })
            .collect());
    }

    lerchphi(z, s_, &a)
}

/// `Poly((t + a)**n, t).all_coeffs()[n - k]`, the coefficient of `t**k`:
/// the expanded form of `binomial(n, k)*a**(n - k)`.
fn poly_coeff(a: &Expr, n: i64, k: i64) -> Expr {
    if !crate::basic::atoms(a, &[crate::basic::Pattern::Class(C::Float)]).is_empty() {
        crate::error::not_ported("lerchphi._eval_expand_func: Poly over RR");
    }
    let b = crate::functions::factorials::binomial(&int(n), &int(k));
    (b * pow(a, &int(n - k))).expand(true, &Hints::default())
}

/// `lerchphi._eval_rewrite_helper(target)`.
fn lerchphi_rewrite_helper(e: &Expr, target: C) -> Option<Expr> {
    let res = lerchphi_expand_func(e, &Hints::default());
    Some(if has_class(&res, target) {
        res
    } else {
        e.clone()
    })
}

/// `e.has(cls)`.
fn has_class(e: &Expr, cls: C) -> bool {
    crate::basic::has(e, &[crate::basic::Pattern::Class(cls)])
}

/// `lerchphi._eval_rewrite_as_zeta`.
fn lerchphi_rewrite_zeta(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    lerchphi_rewrite_helper(e, C::Zeta)
}

/// `lerchphi._eval_rewrite_as_polylog`.
fn lerchphi_rewrite_polylog(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    lerchphi_rewrite_helper(e, C::Polylog)
}

// ---------------------------------------------------------------------------
// polylog

/// `_dilogtable()[z]`.
fn dilogtable(z: &Expr) -> Option<Expr> {
    let (half, one) = (s::half(), s::one());
    let (pi2, i, cat) = (pi().powi(2), i(), s::catalan());
    let l2 = log(&int(2));
    let s5 = sqrt(&int(5));
    let lm = || log(&((&s5 - 1) / 2)).powi(2);
    let table: [(Expr, &dyn Fn() -> Expr); 11] = [
        (half, &|| &pi2 / 12 - l2.powi(2) / 2),
        (int(2), &|| &pi2 / 4 - &i * pi() * &l2),
        (-(&s5 - 1) / 2, &|| -&pi2 / 15 + lm() / 2),
        (-(&s5 + 1) / 2, &|| {
            -&pi2 / 10 - log(&((&s5 + 1) / 2)).powi(2)
        }),
        ((int(3) - &s5) / 2, &|| &pi2 / 15 - lm()),
        ((&s5 - 1) / 2, &|| &pi2 / 10 - lm()),
        (i.clone(), &|| &i * &cat - &pi2 / 48),
        (-&i, &|| -&i * &cat - &pi2 / 48),
        (&one - &i, &|| &pi2 / 16 - &i * &cat - pi() * &i / 4 * &l2),
        (&one + &i, &|| &pi2 / 16 + &i * &cat + pi() * &i / 4 * &l2),
        ((&one - &i) / 2, &|| {
            -l2.powi(2) / 8 + pi() * &i * &l2 / 8 + int(5) * &pi2 / 96 - &i * &cat
        }),
    ];
    table.iter().find(|(k, _)| k == z).map(|(_, v)| v())
}

/// `z.equals(S.One)` as `polylog.eval` needs it.
fn is_one(s_: &Expr, z: &Expr) -> Option<bool> {
    if let Some((re, im)) = crate::evalf::pure_complex(z, false)
        && (no(re.is_finite()) || no(im.is_finite()))
    {
        return None;
    }
    if *z == crate::functions::complexes::exp_polar(&s::zero()) {
        // (it is a number, but not known to be one with a value)
        return None;
    }
    let explicit = yes(s_.is_zero()) || s_.is_cls(C::NegativeOne);
    if !explicit && z.has_a(Tag::AppliedUndef) {
        // Only `True` matters here, which it is not where some values of
        // the undefined functions give something else.
        let calls = crate::basic::atoms(z, &[crate::basic::Pattern::Tag(Tag::AppliedUndef)]);
        let rule = calls
            .into_iter()
            .map(|f| (f, crate::symbol::dummy(None, &[])))
            .collect();
        if crate::simplify::constant::takes_nonzero_value(&(z.xreplace(&rule) - 1)) {
            return None;
        }
    }
    if !explicit && has_class(z, C::ExpPolar) {
        // Likewise: nor is it where the values on the main sheet differ.
        if crate::simplify::constant::takes_nonzero_value(&(unpol(z) - 1)) {
            return None;
        }
    }
    crate::relational::equals(z, &s::one())
}

/// The head of `polylog`.
pub struct PolylogHead;

impl Head for PolylogHead {
    fn class_id(&self) -> C {
        C::Polylog
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::polylog_nseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (s_, z) = (&args[0], &args[1]);
        if z.is_number() {
            if z.is_cls(C::One) {
                return Some(zeta1(s_));
            } else if z.is_cls(C::NegativeOne) {
                return Some(-dirichlet_eta(s_));
            } else if z.is_cls(C::Zero) {
                return Some(s::zero());
            } else if py_eq(s_, &int(2))
                && let Some(v) = dilogtable(z)
            {
                return Some(v);
            }
        }

        if yes(z.is_zero()) {
            return Some(s::zero());
        }

        // Make an effort to determine if z is 1 to avoid replacing into
        // expression with singularity
        let zone = is_one(s_, z);
        if yes(zone) {
            return Some(zeta1(s_));
        } else if no(zone) {
            // For s = 0 or -1 use explicit formulas to evaluate, but
            // automatically expanding polylog(1, z) to -log(1-z) seems
            // undesirable for summation methods based on hypergeometric
            // functions
            if s_.is_cls(C::Zero) {
                return Some(z / (s::one() - z));
            } else if s_.is_cls(C::NegativeOne) {
                return Some(z / (s::one() - z).powi(2));
            }
            if yes(s_.is_zero()) {
                return Some(z / (s::one() - z));
            }
        }

        // polylog is branched, but not over the unit disk
        if (has_class(z, C::ExpPolar) || has_class(z, C::PolarLift))
            && (yes(zone) || ops::le(&ops::abs(z), &s::one()).is_cls(C::BooleanTrue))
        {
            return Some(polylog(s_, &unpol(z)));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (s_, z) = (e.arg(0), e.arg(1));
        if argindex != 2 {
            argument_index_error(e, argindex);
        }
        polylog(&(s_ - 1), z) / z
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("polylog._eval_is_zero") => yes(e.arg(1).is_zero()).then_some(true),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `polylog._eval_rewrite_as_lerchphi`.
fn polylog_rewrite_lerchphi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (s_, z) = (&args[0], &args[1]);
    Some(z * lerchphi(z, s_, &s::one()))
}

/// `polylog._eval_expand_func`.
fn polylog_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (s_, z) = (e.arg(0), e.arg(1));
    if py_eq(s_, &s::one()) {
        return -log(&(s::one() - z));
    }
    if s_.is_Integer() && !s_.p().is_positive() {
        let u = dummy(Some("u"), &[]);
        let mut start = &u / (s::one() - &u);
        for _ in 0..small_int(&-s_) {
            start = t_diff(&start, &u);
        }
        return crate::expand::expand_mul(&start, true).subs(&u, z);
    }
    polylog(s_, z)
}

// ---------------------------------------------------------------------------
// zeta: the rewrites

/// The argument `a` of a rewrite `(self, s, a=1, **kwargs)`: the second
/// argument of the function, or the hint of this name.
fn rewrite_a(args: &[Expr], hints: &Hints) -> Option<Expr> {
    match (args.get(1), hints.get("a")) {
        (Some(_), Some(_)) => raise(
            ErrorKind::TypeError,
            "_eval_rewrite_as() got multiple values for argument 'a'",
        ),
        (Some(a), None) => Some(a.clone()),
        (None, Some(HintValue::Int(a))) => Some(Expr::integer(a.clone())),
        (None, Some(HintValue::Expr(a))) => Some(a.clone()),
        (None, Some(HintValue::Bool(true))) | (None, None) => None,
        (None, Some(_)) => not_ported("a rewrite with this value of a"),
    }
}

/// `zeta._eval_rewrite_as_dirichlet_eta(s, a=1)`.
fn zeta_rewrite_dirichlet_eta(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    if rewrite_a(args, h).is_some_and(|a| !py_eq(&a, &s::one())) {
        return Some(e.clone());
    }
    let s_ = e.arg(0);
    Some(dirichlet_eta(s_) / (s::one() - pow(&int(2), &(s::one() - s_))))
}

/// `zeta._eval_rewrite_as_lerchphi(s, a=1)`.
fn zeta_rewrite_lerchphi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = args.get(1).cloned().unwrap_or_else(s::one);
    Some(lerchphi(&s::one(), &args[0], &a))
}

// ---------------------------------------------------------------------------
// dirichlet_eta

/// The head of `dirichlet_eta`.
pub struct DirichletEtaHead;

/// `log(2) - digamma(a) + digamma((a + 1)/2)`.
fn eta_at_one(a: &Expr) -> Expr {
    log(&int(2)) - digamma(a) + digamma(&((a + 1) / 2))
}

impl Head for DirichletEtaHead {
    fn class_id(&self) -> C {
        C::DirichletEta
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let s_ = &args[0];
        let at_one = py_eq(s_, &s::one());
        let factor = || pow(&int(2), &(s::one() - s_));
        let Some(a) = args.get(1) else {
            if at_one {
                return Some(log(&int(2)));
            }
            let z = zeta1(s_);
            return (!has_class(&z, C::Zeta)).then(|| (s::one() - factor()) * z);
        };
        if a.is_cls(C::One) {
            return Some(dirichlet_eta(s_));
        }
        if at_one {
            return Some(eta_at_one(a));
        }
        let z1 = zeta(s_, a);
        let z2 = zeta(s_, &((a + 1) / 2));
        (!has_class(&z1, C::Zeta) && !has_class(&z2, C::Zeta)).then(|| z1 - factor() * z2)
    }

    /// `if all(i.is_number for i in self.args)`:
    /// `self.rewrite(zeta)._eval_evalf(prec)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        if !e.args().iter().all(Expr::is_number) {
            return None;
        }
        crate::evalf::eval_evalf(&e.rewrite("zeta"), prec)
    }
}

/// `dirichlet_eta._eval_rewrite_as_zeta(s, a=1)`.
fn dirichlet_eta_rewrite_zeta(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let s_ = &args[0];
    let factor = pow(&int(2), &(s::one() - s_));
    let at_one = crate::relational::equality(s_, &s::one());
    Some(match rewrite_a(args, h).filter(|a| !py_eq(a, &s::one())) {
        None => piecewise(vec![
            (log(&int(2)), at_one),
            ((s::one() - factor) * zeta1(s_), s::true_()),
        ]),
        Some(a) => piecewise(vec![
            (eta_at_one(&a), at_one),
            (zeta(s_, &a) - factor * zeta(s_, &((a + 1) / 2)), s::true_()),
        ]),
    })
}

/// `dirichlet_eta._eval_rewrite_as_genocchi(s, a=S.One)`.
fn dirichlet_eta_rewrite_genocchi(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let s_ = &args[0];
    let a = rewrite_a(args, h).unwrap_or_else(s::one);
    let g = call(C::Genocchi, vec![s::one() - s_, a.clone()]);
    Some(piecewise(vec![
        (eta_at_one(&a), crate::relational::equality(s_, &s::one())),
        (g / (int(2) * (s_ - 1)), s::true_()),
    ]))
}

// ---------------------------------------------------------------------------
// riemann_xi

/// The head of `riemann_xi`.
pub struct RiemannXiHead;

/// `s*(s - 1)*gamma(s/2)*z/(2*pi**(s/2))`.
fn xi_value(s_: &Expr, z: &Expr) -> Expr {
    s_ * (s_ - 1) * gamma(&(s_ / 2)) * z / (int(2) * pow(&pi(), &(s_ / 2)))
}

impl Head for RiemannXiHead {
    fn class_id(&self) -> C {
        C::RiemannXi
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let s_ = &args[0];
        let z = zeta1(s_);
        if s_.is_cls(C::Zero) || s_.is_cls(C::One) {
            return Some(s::half());
        }
        (!z.is_cls(C::Zeta)).then(|| xi_value(s_, &z))
    }
}

/// `riemann_xi._eval_rewrite_as_zeta`.
fn riemann_xi_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(xi_value(&args[0], &zeta1(&args[0])))
}

// ---------------------------------------------------------------------------
// stieltjes

/// The head of `stieltjes`.
pub struct StieltjesHead;

impl Head for StieltjesHead {
    fn class_id(&self) -> C {
        C::Stieltjes
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (n, a) = (&args[0], args.get(1));
        if let Some(a) = a {
            if a.is_cls(C::NaN) {
                return Some(s::nan());
            }
            if a.is_Integer() && yes(a.is_nonpositive()) {
                return Some(s::complex_infinity());
            }
        }
        let trivial = a.is_none_or(|a| py_eq(a, &s::one()));

        if n.is_Number() {
            if n.is_cls(C::NaN) {
                return Some(s::nan());
            } else if ops::lt(n, &s::zero()).truthy() || !n.is_Integer() {
                return Some(s::complex_infinity());
            } else if n.is_cls(C::Zero) && trivial {
                return Some(s::euler_gamma());
            }
        }

        if yes(n.is_extended_negative()) {
            return Some(s::complex_infinity());
        }
        if yes(n.is_zero()) && trivial {
            return Some(s::euler_gamma());
        }
        if no(n.is_integer()) {
            return Some(s::complex_infinity());
        }
        None
    }
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("lerchphi", "zeta", lerchphi_rewrite_zeta),
    ("lerchphi", "polylog", lerchphi_rewrite_polylog),
    ("polylog", "lerchphi", polylog_rewrite_lerchphi),
    ("zeta", "dirichlet_eta", zeta_rewrite_dirichlet_eta),
    ("zeta", "lerchphi", zeta_rewrite_lerchphi),
    ("dirichlet_eta", "zeta", dirichlet_eta_rewrite_zeta),
    ("dirichlet_eta", "genocchi", dirichlet_eta_rewrite_genocchi),
    ("riemann_xi", "zeta", riemann_xi_rewrite_zeta),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("lerchphi", "func", lerchphi_expand_func),
    ("polylog", "func", polylog_expand_func),
];
