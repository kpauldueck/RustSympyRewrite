//! `sympy.integrals.transforms`: the `IntegralTransform` classes and the
//! Mellin, Fourier, sine, cosine and Hankel transforms.
//!
//! A transform's `doit` gives the transform alone or with its conditions of
//! convergence: an [`Answer`]. The `_rewrite_gamma` of the inverse Mellin
//! transform is in [`gammas`]; the Laplace transforms are in
//! [`crate::integrals::laplace`].

pub mod gammas;

use crate::add::add;
use crate::basic::{Pattern, atoms};
use crate::compare::py_sort_by;
use crate::concrete::{Limit, integral};
use crate::construct::raw;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::functions::minmax::{max, min};
use crate::functions::piecewise::piecewise_fold;
use crate::functions::{Head, Hints, abs, application, arg, call, cos, exp, re, sin};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, conjuncts, disjuncts, or, to_cnf};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::relational::{gts, lts, rel_op};
use crate::simptools::count_ops;
use crate::symbol::{dummy, dummy_with_index};
use crate::traversal::{Keys, postorder_traversal};

use super::engine::{IntegrateHints, integrate};
use super::{hooks, laplace};

/// What a transform's `doit` returns.
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    /// The transform alone.
    Value(Expr),
    /// `(F, cond)`.
    Cond(Expr, Expr),
    /// `(F, plane, cond)`.
    Plane(Expr, Expr, Expr),
    /// `(F, (a, b), cond)`.
    Strip(Expr, (Expr, Expr), Expr),
}

impl Answer {
    /// `res[0]`.
    pub fn value(self) -> Expr {
        match self {
            Answer::Value(f)
            | Answer::Cond(f, _)
            | Answer::Plane(f, _, _)
            | Answer::Strip(f, _, _) => f,
        }
    }

    /// `_noconds_(default)`'s wrapper.
    fn noconds(self, noconds: bool) -> Answer {
        if noconds {
            Answer::Value(self.value())
        } else {
            self
        }
    }
}

/// The keywords of `doit`; `None` where the transform's default applies.
#[derive(Clone, Copy, Debug, Default)]
pub struct TransformHints {
    pub noconds: Option<bool>,
    pub simplify: Option<bool>,
    pub needeval: Option<bool>,
    /// (`inverse_mellin_transform` only)
    pub as_meijerg: Option<bool>,
}

/// `cls._name`.
fn name(cls: C) -> &'static str {
    match cls {
        C::LaplaceTransform => "Laplace",
        C::InverseLaplaceTransform => "Inverse Laplace",
        C::MellinTransform => "Mellin",
        C::InverseMellinTransform => "Inverse Mellin",
        C::FourierTransform => "Fourier",
        C::InverseFourierTransform => "Inverse Fourier",
        C::SineTransform => "Sine",
        C::InverseSineTransform => "Inverse Sine",
        C::CosineTransform => "Cosine",
        C::InverseCosineTransform => "Inverse Cosine",
        C::HankelTransform => "Hankel",
        C::InverseHankelTransform => "Inverse Hankel",
        c => not_ported(format!("{c:?} as an IntegralTransform")),
    }
}

/// `isinstance(e, IntegralTransform)`.
pub fn is_transform(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::LaplaceTransform
            | C::InverseLaplaceTransform
            | C::MellinTransform
            | C::InverseMellinTransform
            | C::FourierTransform
            | C::InverseFourierTransform
            | C::SineTransform
            | C::InverseSineTransform
            | C::CosineTransform
            | C::InverseCosineTransform
            | C::HankelTransform
            | C::InverseHankelTransform
    )
}

/// `raise IntegralTransformError(transform, function, msg)`.
pub(super) fn transform_error(transform: &str, msg: impl std::fmt::Display) -> ! {
    raise(
        ErrorKind::IntegralTransformError,
        format!("{transform} Transform could not be computed: {msg}."),
    )
}

// ---------------------------------------------------------------------------
// the Dummies made when the classes are

/// The indices of the class attributes `_none_sentinel` and `_c`. SymPy
/// makes those Dummies on import; here they only have to differ from every
/// other Dummy.
const CLASS_DUMMIES: u64 = i64::MAX as u64 - 100;

/// `cls._none_sentinel`: what stands for `None` in the args.
pub fn none_sentinel(cls: C) -> Expr {
    let i = u64::from(cls == C::InverseMellinTransform);
    dummy_with_index("None", CLASS_DUMMIES + i, &[])
}

/// `cls._c`.
fn contour(cls: C) -> Expr {
    let i = u64::from(cls == C::InverseMellinTransform);
    dummy_with_index("c", CLASS_DUMMIES + 2 + i, &[])
}

/// An argument that may be `None`, out of the args.
fn or_none(e: &Expr, i: usize) -> Option<Expr> {
    let a = e.arg(i);
    (*a != none_sentinel(e.cls())).then(|| a.clone())
}

/// The head of `InverseLaplaceTransform` and `InverseMellinTransform`, whose
/// `__new__` names its arguments.
pub struct InverseHead(pub C);

impl Head for InverseHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        let n = if self.0 == C::InverseLaplaceTransform {
            4
        } else {
            5
        };
        if args.len() != n {
            raise(
                ErrorKind::TypeError,
                format!("{:?}.__new__() takes {n} arguments", self.0),
            );
        }
        application::function_new(self, args, evaluate)
    }
}

/// `InverseLaplaceTransform(F, s, x, plane)`.
pub fn inverse_laplace(f: &Expr, s: &Expr, x: &Expr, plane: Option<&Expr>) -> Expr {
    let cls = C::InverseLaplaceTransform;
    let plane = plane.cloned().unwrap_or_else(|| none_sentinel(cls));
    call(cls, vec![f.clone(), s.clone(), x.clone(), plane])
}

/// `InverseMellinTransform(F, s, x, a, b)`.
pub fn inverse_mellin(f: &Expr, s: &Expr, x: &Expr, strip: (Option<&Expr>, Option<&Expr>)) -> Expr {
    let cls = C::InverseMellinTransform;
    let end = |e: Option<&Expr>| e.cloned().unwrap_or_else(|| none_sentinel(cls));
    let args = vec![f.clone(), s.clone(), x.clone(), end(strip.0), end(strip.1)];
    call(cls, args)
}

/// `e.fundamental_plane` (`InverseLaplaceTransform`).
pub fn fundamental_plane(e: &Expr) -> Option<Expr> {
    or_none(e, 3)
}

/// `e.fundamental_strip` (`InverseMellinTransform`).
pub fn fundamental_strip(e: &Expr) -> (Option<Expr>, Option<Expr>) {
    (or_none(e, 3), or_none(e, 4))
}

// ---------------------------------------------------------------------------
// as_integral

fn from_to(x: &Expr, a: Expr, b: Expr) -> [Limit; 1] {
    [Limit::Expr(raw(C::Tuple, vec![x.clone(), a, b]))]
}

fn zero_to_oo(x: &Expr) -> [Limit; 1] {
    from_to(x, s::zero(), s::infinity())
}

fn real_line(x: &Expr) -> [Limit; 1] {
    from_to(x, s::negative_infinity(), s::infinity())
}

/// The sine or cosine transform's `_kern`.
fn kern(cls: C) -> fn(&Expr) -> Expr {
    match cls {
        C::SineTransform | C::InverseSineTransform => sin,
        _ => cos,
    }
}

/// `self.a()` and `self.b()` of the Fourier, sine and cosine transforms.
fn a_b(cls: C) -> (Expr, Expr) {
    match cls {
        C::FourierTransform => (s::one(), s::pi() * -2),
        C::InverseFourierTransform => (s::one(), s::pi() * 2),
        _ => {
            let half = s::half();
            let a = Expr::integer(2).pow(&half) / s::pi().pow(&half);
            (a, s::one())
        }
    }
}

/// `a*f*exp(b*I*x*k)`.
fn fourier_integrand(cls: C, f: &Expr, x: &Expr, k: &Expr) -> Expr {
    let (a, b) = a_b(cls);
    a * f * exp(&(b * s::imaginary_unit() * x * k))
}

/// `a*f*K(b*x*k)`.
fn sine_cosine_integrand(cls: C, f: &Expr, x: &Expr, k: &Expr) -> Expr {
    let (a, b) = a_b(cls);
    a * f * kern(cls)(&(b * x * k))
}

/// `f*besselj(nu, k*r)*r`.
fn hankel_integrand(f: &Expr, r: &Expr, k: &Expr, nu: &Expr) -> Expr {
    f * hooks::call_named("besselj", vec![nu.clone(), k * r]) * r
}

/// An argument of a transform that may have been made with too few.
fn argument(e: &Expr, i: usize) -> &Expr {
    e.args()
        .get(i)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `e.as_integral`.
pub fn as_integral(e: &Expr) -> Expr {
    let cls = e.cls();
    let (f, x, k) = (argument(e, 0), argument(e, 1), argument(e, 2));
    let i = s::imaginary_unit();
    let along_contour = |f: Expr| {
        let c = contour(cls);
        let i_oo = &i * s::infinity();
        integral(&f, &from_to(x, &c - &i_oo, &c + &i_oo)) / (s::pi() * 2 * &i)
    };
    match cls {
        C::LaplaceTransform => integral(&(f * exp(&(-k * x))), &zero_to_oo(x)),
        C::InverseLaplaceTransform => along_contour(exp(&(x * k)) * f),
        C::MellinTransform => integral(&(f * x.pow(&(k - 1))), &zero_to_oo(x)),
        C::InverseMellinTransform => along_contour(f * k.pow(&-x)),
        C::FourierTransform | C::InverseFourierTransform => {
            integral(&fourier_integrand(cls, f, x, k), &real_line(x))
        }
        C::HankelTransform | C::InverseHankelTransform => {
            integral(&hankel_integrand(f, x, k, argument(e, 3)), &zero_to_oo(x))
        }
        _ => integral(&sine_cosine_integrand(cls, f, x, k), &zero_to_oo(x)),
    }
}

/// `IntegralTransform._eval_rewrite_as_Integral(*args)`.
pub(crate) fn rewrite_integral(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(as_integral(e))
}

// ---------------------------------------------------------------------------
// doit

/// `e.doit(**hints)` from inside `Basic.doit`, where only an expression is
/// of use.
pub(crate) fn doit_hook(e: &Expr, hints: &Hints) -> Expr {
    let mut own = TransformHints::default();
    for (k, _) in &hints.0 {
        let v = Some(hints.is_set(k));
        match k.as_str() {
            "noconds" => own.noconds = v,
            "simplify" => own.simplify = v,
            "needeval" => own.needeval = v,
            "as_meijerg" => own.as_meijerg = v,
            _ => not_ported(format!("{}.doit with {k}", e.class_name())),
        }
    }
    match doit(e, own) {
        Answer::Value(v) => v,
        _ => not_ported("a transform with its conditions inside an expression"),
    }
}

/// `e.doit(**hints)` of an `IntegralTransform`.
pub fn doit(e: &Expr, hints: TransformHints) -> Answer {
    match e.cls() {
        C::LaplaceTransform => laplace::laplace_doit(e, hints),
        C::InverseLaplaceTransform => laplace::inverse_laplace_doit(e, hints),
        C::HankelTransform | C::InverseHankelTransform => hankel_doit(e, hints),
        _ => integral_transform_doit(e, hints, None),
    }
}

/// The `integrator` hint of `mellin_transform`: `integrator(f, x)`.
pub type Integrator<'a> = &'a dyn Fn(&Expr, &Expr) -> Expr;

/// `F, strip, _ = mellin_transform(f, x, s, integrator=integrator,
/// simplify=False, needeval=True)`: F and the strip. Raises
/// `IntegralTransformError`.
pub(super) fn mellin_transform_by(
    f: &Expr,
    x: &Expr,
    s: &Expr,
    integrator: Integrator<'_>,
) -> (Expr, (Expr, Expr)) {
    let e = call(C::MellinTransform, vec![f.clone(), x.clone(), s.clone()]);
    let hints = TransformHints {
        simplify: Some(false),
        needeval: Some(true),
        ..TransformHints::default()
    };
    match integral_transform_doit(&e, hints, Some(integrator)) {
        Answer::Strip(f, strip, _) => (f, strip),
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    }
}

/// `inverse_mellin_transform(F, s, x, strip, as_meijerg=True,
/// needeval=True)`. Raises `IntegralTransformError` and
/// `MellinTransformStripError`.
pub(super) fn inverse_mellin_transform_meijerg(
    f: &Expr,
    s: &Expr,
    x: &Expr,
    strip: &(Expr, Expr),
) -> Expr {
    let e = inverse_mellin(f, s, x, (Some(&strip.0), Some(&strip.1)));
    let hints = TransformHints {
        needeval: Some(true),
        as_meijerg: Some(true),
        ..TransformHints::default()
    };
    match doit(&e, hints) {
        Answer::Value(g) => g,
        _ => not_ported("inverse_mellin_transform with conditions here"),
    }
}

/// `self._compute_transform(f, x, s, **hints)`.
fn compute_transform(
    e: &Expr,
    hints: TransformHints,
    integrator: Option<Integrator<'_>>,
) -> Answer {
    let (f, x, k) = (e.arg(0), e.arg(1), e.arg(2));
    let cls = e.cls();
    let simplify = hints.simplify.unwrap_or(true);
    if hints.as_meijerg.is_some() && cls != C::InverseMellinTransform {
        raise(ErrorKind::TypeError, "unexpected keyword 'as_meijerg'");
    }
    match cls {
        C::MellinTransform => {
            mellin_transform_(f, x, k, integrator, simplify).noconds(hints.noconds.unwrap_or(false))
        }
        C::InverseMellinTransform => {
            // IntegralTransform's doit will cause the hint 'simplify' to
            // exist, but InverseMellinTransform should ignore it
            for g in postorder_traversal(f, Keys::None) {
                if g.is_Function() && g.has(x) && !allowed(&g) {
                    transform_error("Inverse Mellin", format!("Component {g} not recognised."));
                }
            }
            let (a, b) = fundamental_strip(e);
            let as_meijerg = hints.as_meijerg.unwrap_or(false);
            let (h, cond) = inverse_mellin_transform_(f, x, k, (&a, &b), as_meijerg);
            Answer::Cond(h, cond).noconds(hints.noconds.unwrap_or(true))
        }
        C::FourierTransform | C::InverseFourierTransform => {
            fourier_transform_(cls, f, x, k, simplify).noconds(hints.noconds.unwrap_or(true))
        }
        _ => {
            let big_f = integrate(
                &sine_cosine_integrand(cls, f, x, k),
                &zero_to_oo(x),
                &IntegrateHints::default(),
            );
            with_condition(name(cls), big_f, simplify).noconds(hints.noconds.unwrap_or(true))
        }
    }
}

/// The functions `InverseMellinTransform` works with (`_allowed`).
fn allowed(f: &Expr) -> bool {
    matches!(
        f.cls(),
        C::Exp
            | C::Gamma
            | C::Sin
            | C::Cos
            | C::Tan
            | C::Cot
            | C::Cosh
            | C::Sinh
            | C::Tanh
            | C::Coth
            | C::Factorial
            | C::RisingFactorial
    )
}

/// Whether an undefined function in `f` has the variable `x`.
pub(super) fn has_undefined_of(f: &Expr, x: &Expr) -> bool {
    atoms(f, &[Pattern::Tag(Tag::AppliedUndef)])
        .iter()
        .any(|g| g.has(x))
}

/// `IntegralTransform.doit(**hints)`.
fn integral_transform_doit(
    e: &Expr,
    hints: TransformHints,
    integrator: Option<Integrator<'_>>,
) -> Answer {
    let needeval = hints.needeval.unwrap_or(false);
    let simplify = hints.simplify.unwrap_or(true);
    let hints = TransformHints {
        simplify: Some(simplify),
        needeval: None,
        ..hints
    };
    let x = e.arg(1);

    // self._try_directly(**hints)
    if !has_undefined_of(e.arg(0), x)
        && let Some(t) = catch_kind(ErrorKind::IntegralTransformError, || {
            compute_transform(e, hints, integrator)
        })
    {
        return t;
    }
    let mut f = e.arg(0).clone();
    if !f.is_Add() {
        f = expand_mul(&f, true);
    }

    let with_function = |g: Expr| {
        let mut args = vec![g];
        args.extend_from_slice(&e.args()[1..]);
        call(e.cls(), args)
    };
    if f.is_Add() {
        let hints = TransformHints {
            needeval: Some(needeval),
            ..hints
        };
        let mut ress = Vec::new();
        let mut extra = Vec::new();
        for g in f.args() {
            let term = with_function(g.clone());
            let res = if integrator.is_some() && term.is_cls(C::MellinTransform) {
                integral_transform_doit(&term, hints, integrator)
            } else if is_transform(&term) {
                doit(&term, hints)
            } else {
                not_ported("the transform of a term that is no transform")
            };
            match res {
                Answer::Value(v) => ress.push(v),
                Answer::Cond(v, c) => {
                    ress.push(v);
                    extra.push((None, c));
                }
                Answer::Strip(v, strip, c) => {
                    ress.push(v);
                    extra.push((Some(strip), c));
                }
                Answer::Plane(..) => not_ported("a Laplace transform here"),
            }
        }
        let mut res = add(ress);
        if simplify {
            res = hooks::simplify(&res, true);
        }
        if extra.is_empty() {
            return Answer::Value(res);
        }
        let collapsed = catch_kind(ErrorKind::IntegralTransformError, || {
            collapse_extra(e.cls(), extra)
        });
        match collapsed {
            Some((None, cond)) => return Answer::Cond(res, cond),
            Some((Some(strip), cond)) => return Answer::Strip(res, strip, cond),
            None => {}
        }
    }

    if needeval {
        transform_error(name(e.cls()), "needeval");
    }

    // pull out constant coefficients
    let (coeff, rest) = f.as_coeff_mul_deps(&[Pattern::Expr(x.clone())]);
    Answer::Value(coeff * with_function(mul(rest)))
}

type Strip = Option<(Expr, Expr)>;

/// `self._collapse_extra(extra)`.
fn collapse_extra(cls: C, extra: Vec<(Strip, Expr)>) -> (Strip, Expr) {
    if cls != C::MellinTransform {
        let cond = and(extra.into_iter().map(|(_, c)| c).collect());
        if cond == s::false_() {
            // (it means to raise an IntegralTransformError)
            raise(
                ErrorKind::AttributeError,
                format!("type object '{cls:?}' has no attribute 'name'"),
            );
        }
        return (None, cond);
    }
    let (mut a, mut b, mut cond) = (Vec::new(), Vec::new(), Vec::new());
    for (strip, c) in extra {
        let (sa, sb) = strip.expect("a Mellin transform's strip");
        a.push(sa);
        b.push(sb);
        cond.push(c);
    }
    let (a, b, cond) = (max(a), min(b), and(cond));
    if ops::ge(&a, &b) == s::true_() || cond == s::false_() {
        transform_error("Mellin", "no combined convergence.");
    }
    (Some((a, b)), cond)
}

/// `_simplify(expr, doit)`.
pub(super) fn simplify_(expr: &Expr, doit: bool) -> Expr {
    if doit {
        let folded = piecewise_fold(expr, Some(true));
        return hooks::simplify(&hooks::powdenest_polar(&folded), true);
    }
    expr.clone()
}

fn has_integral(e: &Expr) -> bool {
    e.has_cls(C::Integral)
}

/// The end of `_sine_cosine_transform` and `_hankel_transform`: the integral
/// `F` with the condition it holds under.
fn with_condition(name: &str, f: Expr, simplify: bool) -> Answer {
    if !has_integral(&f) {
        return Answer::Cond(simplify_(&f, simplify), s::true_());
    }
    if !f.is_Piecewise() {
        transform_error(name, "could not compute integral");
    }
    let (f, cond) = (f.arg(0).arg(0), f.arg(0).arg(1));
    if has_integral(f) {
        transform_error(name, "integral in unexpected form");
    }
    Answer::Cond(simplify_(f, simplify), cond.clone())
}

/// `_fourier_transform(f, x, k, a, b, name, simplify)`.
fn fourier_transform_(cls: C, f: &Expr, x: &Expr, k: &Expr, simplify: bool) -> Answer {
    let line = real_line(x);
    let hints = IntegrateHints::default();
    let big_f = integrate(&fourier_integrand(cls, f, x, k), &line, &hints);
    if has_integral(&big_f) {
        let integral_f = integrate(f, &line, &hints);
        if matches!(integral_f.cls(), C::NegativeInfinity | C::Infinity | C::NaN)
            || has_integral(&integral_f)
        {
            transform_error(name(cls), "function not integrable on real axis");
        }
    }
    with_condition(name(cls), big_f, simplify)
}

/// `HankelTypeTransform.doit(**hints)`.
fn hankel_doit(e: &Expr, hints: TransformHints) -> Answer {
    if hints.needeval.is_some() || hints.as_meijerg.is_some() {
        raise(ErrorKind::TypeError, "unexpected keyword argument");
    }
    let (f, r, k, nu) = (e.arg(0), e.arg(1), e.arg(2), argument(e, 3));
    let big_f = integrate(
        &hankel_integrand(f, r, k, nu),
        &zero_to_oo(r),
        &IntegrateHints::default(),
    );
    with_condition(name(e.cls()), big_f, hints.simplify.unwrap_or(true))
        .noconds(hints.noconds.unwrap_or(true))
}

// ---------------------------------------------------------------------------
// Mellin

/// Tuple comparison `(x0, n0) < (x1, n1)` where the first item is an
/// expression.
pub(super) fn key_less(a: &(Expr, i64), b: &(Expr, i64)) -> bool {
    if a.0 == b.0 {
        a.1 < b.1
    } else {
        ops::lt(&a.0, &b.0).truthy()
    }
}

/// `d.replace(re, lambda x: <the real part of x>)`.
pub(super) fn replace_re(d: &Expr, real: &dyn Fn(&Expr) -> Expr) -> Expr {
    d.replace(
        &ReplaceQuery::Type(Pattern::Class(C::Re)),
        &ReplaceValue::Args(&|a| Some(real(&a[0]))),
    )
}

/// `_mellin_transform(f, x, s_, integrator=integrator, simplify=simplify)`.
fn mellin_transform_(
    f: &Expr,
    x: &Expr,
    s_: &Expr,
    integrator: Option<Integrator<'_>>,
    simplify: bool,
) -> Answer {
    // We use a fresh dummy, because assumptions on s might drop conditions on
    // convergence of the integral.
    let sd = dummy(Some("s"), &[]);
    let g = x.pow(&(&sd - 1)) * f;
    let big_f = match integrator {
        Some(integrator) => integrator(&g, x),
        None => integrate(&g, &zero_to_oo(x), &IntegrateHints::default()),
    };
    if !has_integral(&big_f) {
        return Answer::Strip(
            simplify_(&big_f.subs(&sd, s_), simplify),
            (s::negative_infinity(), s::infinity()),
            s::true_(),
        );
    }
    if !big_f.is_Piecewise() {
        transform_error("Mellin", "could not compute integral");
    }
    let (big_f, cond) = (big_f.arg(0).arg(0), big_f.arg(0).arg(1));
    if has_integral(big_f) {
        transform_error("Mellin", "integral in unexpected form");
    }

    let mut keyed: Vec<_> = disjuncts(cond)
        .iter()
        .map(|c| mellin_conds(c, &sd))
        .filter(|x| x.2 != s::false_())
        .map(|x| ((&x.0 - &x.1, count_ops(&x.2)), x))
        .collect();
    py_sort_by(&mut keyed, |a, b| key_less(&a.0, &b.0));
    let Some((_, (a, b, aux))) = keyed.into_iter().next() else {
        transform_error("Mellin", "no convergence found")
    };
    Answer::Strip(simplify_(&big_f.subs(&sd, s_), simplify), (a, b), aux)
}

/// `process_conds(cond)` in `_mellin_transform`: turns `cond` into a strip
/// (a, b), and auxiliary conditions.
fn mellin_conds(cond: &Expr, sd: &Expr) -> (Expr, Expr, Expr) {
    use crate::facts::Fact;
    let mut a = s::negative_infinity();
    let mut b = s::infinity();
    let mut aux = s::true_();
    let t = dummy(Some("t"), &[(Fact::Real, true)]);
    for c in conjuncts(&to_cnf(cond, false, false)) {
        let mut a_ = s::infinity();
        let mut b_ = s::negative_infinity();
        let mut aux_ = Vec::new();
        for d in disjuncts(&c) {
            let d_ = replace_re(&d, &|x| x.as_real_imag().0).subs(&re(sd), &t);
            if !d.is_Relational() || matches!(rel_op(&d), "==" | "!=") || d_.has(sd) || !d_.has(&t)
            {
                aux_.push(d);
                continue;
            }
            let soln = hooks::solve_inequality(&d_, &t);
            if !soln.is_Relational() || matches!(rel_op(&soln), "==" | "!=") {
                aux_.push(d);
                continue;
            }
            if lts(&soln) == t {
                b_ = max(vec![gts(&soln), b_]);
            } else {
                a_ = min(vec![lts(&soln), a_]);
            }
        }
        if !a_.is_cls(C::Infinity) && a_ != b {
            a = max(vec![a_, a]);
        } else if !b_.is_cls(C::NegativeInfinity) && b_ != a {
            b = min(vec![b_, b]);
        } else {
            aux = and(vec![aux, or(aux_)]);
        }
    }
    (a, b, aux)
}

/// `_inverse_mellin_transform(F, s, x_, strip, as_meijerg)`, for real and
/// positive `x_`: the transform and its condition.
fn inverse_mellin_transform_(
    f: &Expr,
    sv: &Expr,
    x_: &Expr,
    strip: (&Option<Expr>, &Option<Expr>),
    as_meijerg: bool,
) -> (Expr, Expr) {
    use crate::facts::Fact;
    let x = dummy(Some("t"), &[(Fact::Positive, true)]);
    // Actually, we won't try integration at all. Instead we use the
    // definition of the Meijer G function as a fairly general inverse mellin
    // transform.
    let f = f.rewrite("gamma");
    let forms = [
        hooks::factor(&f, None),
        expand_mul(&f, true),
        f.expand(true, &Hints::default()),
    ];
    for g in forms {
        if g.is_Add() {
            // do all terms separately
            let (mut ress, mut conds) = (Vec::new(), Vec::new());
            for g in g.args() {
                let (r, c) = inverse_mellin_transform_(g, sv, &x, strip, as_meijerg);
                ress.push(r);
                conds.push(c);
            }
            let mut res = add(ress);
            if !as_meijerg {
                let gens = atoms(&res, &[Pattern::Class(C::Heaviside)]);
                res = hooks::factor(&res, Some(&gens));
            }
            return (res.subs(&x, x_), and(conds));
        }

        let Some(r) = catch_kind(ErrorKind::IntegralTransformError, || {
            gammas::rewrite_gamma(&g, sv, strip.0.as_ref(), strip.1.as_ref())
        }) else {
            continue;
        };
        let tuple = |v: Vec<Expr>| raw(C::Tuple, v);
        let (an, ap) = r.a;
        let (bm, bq) = r.b;
        let c = r.arg;
        let Some(big_g) = catch_kind(ErrorKind::ValueError, || {
            hooks::call_named(
                "meijerg",
                vec![
                    tuple(vec![tuple(an), tuple(ap)]),
                    tuple(vec![tuple(bm), tuple(bq)]),
                    &c / x.pow(&r.exponent),
                ],
            )
        }) else {
            continue;
        };
        let h = if as_meijerg {
            big_g.clone()
        } else {
            let h = catch_kind(ErrorKind::NotImplementedError, || {
                crate::simplify::hyperexpand::hyperexpand(&big_g, false, Some("default"), None)
            });
            let Some(h) = h else {
                transform_error("Inverse Mellin", "Could not calculate integral")
            };
            if h.is_Piecewise() && h.args().len() == 3 {
                // XXX we break modularity here!
                let heaviside = |e: Expr| call(C::Heaviside, vec![e]);
                heaviside(&x - abs(&c)) * h.arg(0).arg(0)
                    + heaviside(abs(&c) - &x) * h.arg(1).arg(0)
            } else {
                h
            }
        };
        // We must ensure that the integral along the line we want converges,
        // and return that value.
        // See [L], 5.2
        let cond = converges(&big_g);
        if cond == s::false_() {
            transform_error("Inverse Mellin", "does not converge");
        }
        return ((h * r.fac).subs(&x, x_), cond);
    }
    transform_error("Inverse Mellin", "")
}

/// The condition of convergence of the integral that defines the Meijer G
/// function `g`.
fn converges(g: &Expr) -> Expr {
    let params = |i: usize| -> (Vec<Expr>, usize) {
        let (first, other) = (g.arg(i).arg(0), g.arg(i).arg(1));
        let all = first.args().iter().chain(other.args()).cloned().collect();
        (all, first.args().len())
    };
    let ((ap, an), (bq, bm)) = (params(0), params(1));
    let argument = g.arg(2);
    // G.delta, G.nu
    let delta = Expr::integer((bm + an) as i64) - Expr::integer((ap.len() + bq.len()) as i64) / 2;
    let sum = |v: &[Expr]| v.iter().fold(s::zero(), |a, b| a + b);
    let nu = sum(&bq) - sum(&ap);
    // Note: we allow ">=" here, this corresponds to convergence if we let
    // limits go to oo symmetrically. ">" corresponds to absolute convergence.
    let size = abs(&arg(argument));
    let bound = &delta * s::pi();
    let strict = ops::lt(&size, &bound);
    let lengths = if ap.len() != bq.len() {
        s::true_()
    } else {
        s::false_()
    };
    // (`0 >= x` calls the reflected `x <= 0`)
    let real = ops::le(&(re(&nu) + 1), &s::zero());
    // (`==` of two expressions is a Python bool)
    let equal = if size == bound {
        s::true_()
    } else {
        s::false_()
    };
    or(vec![strict, and(vec![or(vec![lengths, real]), equal])])
}
