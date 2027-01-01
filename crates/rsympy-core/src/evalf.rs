//! `sympy.core.evalf`: adaptive numerical evaluation on `rsympy-mpf`.
//!
//! [`evalf_`] is the module's `evalf(x, prec, options)`: it evaluates `x`
//! to `prec` bits and says how accurate each part came out ([`Quad`]).
//! [`evalf_with`] is the method `EvalfMixin.evalf`, [`evalf`] the method
//! with default options, [`n_with`] and [`N`] the spellings `x.n()` and
//! `N(x)`.
//!
//! `raise NotImplementedError` is how SymPy's evaluators hand over to
//! `_eval_evalf`; here it is the same raised error, caught where SymPy
//! catches it. SymPy keeps accuracies as ints, with floats `inf`/`-inf`
//! for exact values and exact zeros; here they are [`Acc`], an `i128` with
//! [`INF`] standing for `inf`.

use rsympy_num::HashMap;
use rsympy_num::InOrder;

use rsympy_mpf::{self as mlib, FINF, FNAN, FNINF, FONE, FZERO, Mpf, ROUND_FAST, Rnd};
use rsympy_num::Int;

use crate::basic::{Pattern, SubsArgs};
use crate::error::{ErrorKind, catch_kind, not_ported, raise, raise_mpf};
use crate::expr::Expr;
use crate::functions;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Method, Tag};
use crate::generated_function::FUNCTION_INFO;
use crate::numbers::{self, float_new, s};
use crate::ops;
use crate::py::PyDict;

mod rough;
mod sums;
pub(crate) use sums::{hypsum, nsum};

/// `LG10 = math.log2(10)`.
const LG10: f64 = std::f64::consts::LOG2_10;
/// `rnd = round_nearest`.
const RND: Rnd = Rnd::Nearest;

/// A binary precision, magnitude or accuracy: an int, or `±INF`.
pub type Acc = i128;
/// `INF = float(mpmath_inf)` (sums with finite values stay out of the
/// range of finite values).
pub const INF: Acc = 1 << 100;
const MINUS_INF: Acc = -INF;

fn is_inf(a: Acc) -> bool {
    a.abs() > INF / 2
}

/// An [`Acc`] used as a precision, which must be finite (an infinite one
/// makes SymPy's evaluators fail in ways that depend on where it lands).
fn to_prec(a: Acc) -> i64 {
    i64::try_from(a).unwrap_or_else(|_| not_ported("evalf at an infinite working precision"))
}

/// `DEFAULT_MAXPREC` (~= 100 digits. Real men set this to INF.)
pub(crate) const DEFAULT_MAXPREC: i64 = 333;

/// A finished evaluation: `(re, im, re_acc, im_acc)`, where `None` is an
/// exact zero and an accuracy counts correct bits.
#[derive(Clone, Debug, PartialEq)]
pub struct Quad {
    pub re: Option<Mpf>,
    pub im: Option<Mpf>,
    pub re_acc: Option<Acc>,
    pub im_acc: Option<Acc>,
}

/// What an evaluator returns: a [`Quad`], or `S.ComplexInfinity`.
// (nearly every value is the large one, so a Box would only cost time)
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq)]
pub enum Res {
    ComplexInfinity,
    Quad(Quad),
}

fn quad(re: Option<Mpf>, im: Option<Mpf>, re_acc: Option<Acc>, im_acc: Option<Acc>) -> Res {
    Res::Quad(Quad {
        re,
        im,
        re_acc,
        im_acc,
    })
}

/// `x, None, prec, None`.
fn real(x: Mpf, prec: i64) -> Res {
    quad(Some(x), None, Some(prec.into()), None)
}

/// `None, x, None, prec`.
fn imag(x: Mpf, prec: i64) -> Res {
    quad(None, Some(x), None, Some(prec.into()))
}

/// `None, None, None, None`.
fn zero() -> Res {
    quad(None, None, None, None)
}

impl Res {
    /// `re, im, re_acc, im_acc = result`, which fails for zoo.
    pub(crate) fn unpack(self) -> Quad {
        match self {
            Res::Quad(q) => q,
            Res::ComplexInfinity => raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable ComplexInfinity object",
            ),
        }
    }
}

/// The `chop` option.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum Chop {
    /// `False` (or 0).
    #[default]
    No,
    /// `True`: chop at the working precision.
    Yes,
    /// A tolerance.
    Tol(f64),
}

/// The keyword options of `EvalfMixin.evalf`.
#[derive(Clone, Debug)]
pub struct EvalfOptions {
    pub subs: Option<Vec<(Expr, Expr)>>,
    /// The keys of `subs` that were texts: `subs()` reads them, but they are
    /// not equal to a Symbol.
    pub text_subs: Vec<Expr>,
    pub maxn: i64,
    pub chop: Chop,
    pub strict: bool,
    /// `quad='osc'`: mpmath's `quadosc` for the integrals.
    pub quadosc: bool,
}

impl Default for EvalfOptions {
    fn default() -> Self {
        EvalfOptions {
            subs: None,
            text_subs: Vec::new(),
            maxn: 100,
            chop: Chop::No,
            strict: false,
            quadosc: false,
        }
    }
}

/// The `options` dict the evaluators pass around (`verbose`
/// changes nothing).
#[derive(Clone, Default)]
pub struct Options {
    /// `options.get('maxprec')`.
    maxprec: Option<i64>,
    chop: Chop,
    strict: bool,
    /// `options['subs']`, when given.
    subs: Option<PyDict<Expr, Expr>>,
    /// Its keys that are texts, as `subs()` reads them.
    text_subs: Vec<Expr>,
    /// `options['_cache']`: evaluated symbols and their precision.
    cache: HashMap<Expr, (Res, i64)>,
    /// How many symbols' values are being evaluated inside each other.
    depth: usize,
    /// The values of `subs` are mpf numbers, not SymPy's.
    mpf_subs: bool,
    /// `options.get('quad') == 'osc'`.
    quadosc: bool,
    /// The only value of `subs`, for [`rough`].
    value: Option<f64>,
    /// What `subs` has, if it is a point of a numerical integral.
    point: Option<Point>,
}

/// A symbol and its real value, with the precision it is known to have.
#[derive(Clone)]
struct Point {
    symbol: Expr,
    value: Mpf,
    prec: Option<i64>,
}

impl Options {
    /// `{'chop': chop}`.
    pub(crate) fn with_chop(chop: Chop) -> Options {
        Options {
            chop,
            ..Options::default()
        }
    }

    pub(crate) fn set_strict(&mut self, strict: bool) {
        self.strict = strict;
    }

    /// `options['subs'] = {...}`.
    pub(crate) fn set_subs(&mut self, subs: Vec<(Expr, Expr)>) {
        self.subs = Some(subs.into_iter().collect());
    }

    pub(crate) fn given_maxprec(&self) -> Option<i64> {
        self.maxprec
    }

    pub(crate) fn set_maxprec(&mut self, prec: i64) {
        self.maxprec = Some(prec);
    }

    fn maxprec(&self) -> i64 {
        self.maxprec.unwrap_or(DEFAULT_MAXPREC)
    }

    fn subs_args(&self) -> SubsArgs {
        let subs = self.subs.as_ref().expect("options['subs']");
        SubsArgs::Unordered(subs.iter().map(|(a, b)| (a.clone(), b.clone())).collect())
    }
}

fn not_implemented() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

fn mpf<T>(r: mlib::MpfResult<T>) -> T {
    r.unwrap_or_else(|e| raise_mpf(e))
}

// ---------------------------------------------------------------------------
// Helper functions for arithmetic and complex parts

/// An exponent as an [`Acc`]. One too large for that is only compared with
/// others, so that it is far from 0 is all that matters.
fn near(exp: &Int) -> Acc {
    let far = INF >> 2;
    match (exp.as_i64(), (exp >> 40).as_i64()) {
        (Some(e), _) => e.into(),
        (None, Some(high)) => {
            let low = exp - &(&Int::from(high) << 40);
            ((Acc::from(high) << 40) + Acc::from(low.as_i64().expect("40 bits"))).clamp(-far, far)
        }
        _ if exp.is_negative() => -far,
        _ => far,
    }
}

/// `fastlog(x)`: fast approximation of `log2(x)` (exponent plus mantissa
/// width).
pub(crate) fn fastlog(x: Option<&Mpf>) -> Acc {
    match x {
        Some(x) if *x != FZERO => near(&x.exp) + Acc::from(x.bc),
        _ => MINUS_INF,
    }
}

/// `_evalf_with_bounded_error(x, eps, m)`: `x` to within `eps`, or within
/// `2**(-m)` without it.
pub fn evalf_with_bounded_error(x: &Expr, eps: Option<&Expr>, m: i64) -> Res {
    let parts = |r: Res| match r {
        Res::Quad(q) => (q.re, q.im),
        Res::ComplexInfinity => raise(ErrorKind::TypeError, "cannot unpack ComplexInfinity"),
    };
    let mut m = Acc::from(m);
    if let Some(eps) = eps {
        if !(eps.is_Rational() || eps.is_Float()) || eps.is_extended_positive() != Some(true) {
            raise(ErrorKind::ValueError, "eps must be positive");
        }
        let inverse = ops::div(&s::one(), eps);
        m = fastlog(
            parts(evalf_(&inverse, 1, &mut Options::default()))
                .0
                .as_ref(),
        );
    }
    let (c, d) = parts(evalf_(x, 1, &mut Options::default()));
    let n = fastlog(c.as_ref()).max(fastlog(d.as_ref())) + 1;
    // If x is 0, then n is MINUS_INF, and p will be 1. Otherwise,
    // n - 1 bits get us past the integer parts of a and b, and +1 accounts for
    // the factor of <= sqrt(2) that is |x|/max(|a|, |b|).
    let p = i64::try_from((m + n + 1).max(1));
    let p = p.unwrap_or_else(|_| not_ported("evalf to so many bits"));
    evalf_(x, p, &mut Options::default())
}

/// `pure_complex(v, or_real)`: `(a, b)` when `v` is `a + I*b` with Numbers
/// `a` and `b` (`b` nonzero), or `(v, 0)` for a Number `v` when `or_real`.
pub fn pure_complex(v: &Expr, or_real: bool) -> Option<(Expr, Expr)> {
    // Only a sum or product of two args can be one. `as_coeff_Add` would
    // build the sum of the others to find out.
    let identity = match v.cls() {
        C::Add => Some(C::Zero),
        C::Mul => Some(C::One),
        C::Pow if v.python().is_none() => return None,
        _ => None,
    };
    if let Some(identity) = identity
        && v.python().is_none()
        && (v.args().len() != 2 || !v.arg(0).is_Number())
        && !v.args().iter().any(|a| a.is_cls(identity))
    {
        return None;
    }
    let (h, t) = v.as_coeff_Add(false);
    if t.truthy() {
        let (c, i) = t.as_coeff_Mul(false);
        if i.is_cls(C::ImaginaryUnit) {
            return Some((h, c));
        }
    } else if or_real {
        return Some((h, s::zero()));
    }
    None
}

/// `scaled_zero(mag)`: a power of two of that magnitude standing for a sum
/// that cancelled, with accuracy -1. (SymPy marks the tuple by wrapping its
/// sign in a list, which `evalf_add` removes again before returning.)
fn scaled_zero(mag: Acc) -> (Mpf, Acc) {
    if is_inf(mag) {
        // mag is a float
        raise(
            ErrorKind::ValueError,
            "scaled zero expects int or scaled_zero tuple.",
        );
    }
    (mlib::mpf_shift(&FONE, to_prec(mag)), -1)
}

/// `iszero(mpf)`.
fn iszero(x: &Mpf) -> bool {
    x.man.is_zero() && x.bc == 0
}

/// `complex_accuracy(result)`: the relative accuracy of a complex number
/// with given accuracies for the real and imaginary parts.
pub fn complex_accuracy(q: &Quad) -> Acc {
    let none = || -> ! {
        raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for -: 'int' and 'NoneType'",
        )
    };
    match (&q.re, &q.im) {
        (None, None) => INF,
        (Some(_), None) => q.re_acc.unwrap_or_else(|| none()),
        (None, Some(_)) => q.im_acc.unwrap_or_else(|| none()),
        (Some(re), Some(im)) => {
            let (re_size, im_size) = (fastlog(Some(re)), fastlog(Some(im)));
            let re_acc = q.re_acc.unwrap_or_else(|| none());
            let im_acc = q.im_acc.unwrap_or_else(|| none());
            let absolute_error = (re_size - re_acc).max(im_size - im_acc);
            -(absolute_error - re_size.max(im_size))
        }
    }
}

/// `get_abs(expr, prec, options)`.
pub(crate) fn get_abs(expr: &Expr, prec: i64, options: &mut Options) -> Res {
    let result = match evalf_(expr, prec + 2, options) {
        Res::ComplexInfinity => return real(FINF, prec),
        Res::Quad(q) => q,
    };
    let Quad {
        mut re,
        mut im,
        mut re_acc,
        im_acc,
    } = result;
    if re.is_none() {
        std::mem::swap(&mut re, &mut im);
        re_acc = im_acc;
    }
    if let Some(im) = im {
        if expr.is_number() {
            // N(expr, prec + 2): that many digits
            let z = ops::abs(&evalf(expr, prec + 2));
            let q = evalf_(&z, prec + 2, options).unpack();
            return quad(q.re, None, q.re_acc, None);
        }
        if options.subs.is_some() {
            let z = (re.expect("both parts"), im);
            return quad(
                Some(mlib::mpc_abs(&z, prec, ROUND_FAST)),
                None,
                re_acc,
                None,
            );
        }
        not_ported("evalf of Abs: a symbolic result")
    }
    match re {
        Some(re) => quad(Some(mlib::mpf_abs(&re, 0, ROUND_FAST)), None, re_acc, None),
        None => zero(),
    }
}

/// `get_complex_part(expr, no, prec, options)`: no = 0 for real part,
/// no = 1 for imaginary part.
pub(crate) fn get_complex_part(expr: &Expr, no: usize, prec: i64, options: &mut Options) -> Res {
    let mut workprec = prec;
    let mut i = 0u32;
    loop {
        let q = match evalf_(expr, workprec, options) {
            Res::ComplexInfinity => return real(FNAN, prec),
            Res::Quad(q) => q,
        };
        let (value, accuracy) = if no == 0 {
            (q.re, q.re_acc)
        } else {
            (q.im, q.im_acc)
        };
        // XXX is the last one correct? Consider re((1+I)**2).n()
        let done = match &value {
            None => true,
            Some(v) => accuracy.is_some_and(|a| a >= prec.into()) || -&v.exp > prec,
        };
        if done {
            return quad(value, None, accuracy, None);
        }
        workprec += 30.max(1i64 << i.min(62));
        i += 1;
    }
}

/// `finalize_complex(re, im, prec)`.
pub(crate) fn finalize_complex(z: mlib::Mpc, prec: i64) -> Res {
    let (re, im) = z;
    if re == FZERO && im == FZERO {
        raise(
            ErrorKind::ValueError,
            "got complex zero with unknown accuracy",
        );
    } else if re == FZERO {
        return imag(im, prec);
    } else if im == FZERO {
        return real(re, prec);
    }
    let (size_re, size_im) = (fastlog(Some(&re)), fastlog(Some(&im)));
    let p = Acc::from(prec);
    let (re_acc, im_acc) = if size_re > size_im {
        (p, p + (-(size_re - size_im)).min(0))
    } else {
        (p + (-(size_im - size_re)).min(0), p)
    };
    quad(Some(re), Some(im), Some(re_acc), Some(im_acc))
}

/// `chop_parts(value, prec)`: chop off tiny real or complex parts.
pub(crate) fn chop_parts(value: Res, prec: i64) -> Res {
    let Res::Quad(mut q) = value else {
        return value;
    };
    let p = Acc::from(prec);
    let infs_nan = |x: &Mpf| *x == FINF || *x == FNINF || *x == FNAN;
    // Method 1: chop based on absolute value
    let tiny = |x: &Option<Mpf>| matches!(x, Some(x) if !infs_nan(x) && fastlog(Some(x)) < -p + 4);
    if tiny(&q.re) {
        (q.re, q.re_acc) = (None, None);
    }
    if tiny(&q.im) {
        (q.im, q.im_acc) = (None, None);
    }
    // Method 2: chop if inaccurate and relatively small
    if let (Some(re), Some(im)) = (&q.re, &q.im) {
        let delta = fastlog(Some(re)) - fastlog(Some(im));
        let (re_acc, im_acc) = (q.re_acc.expect("re_acc"), q.im_acc.expect("im_acc"));
        if re_acc < 2 && delta - re_acc <= -p + 4 {
            (q.re, q.re_acc) = (None, None);
        }
        if im_acc < 2 && delta - im_acc >= p - 4 {
            (q.im, q.im_acc) = (None, None);
        }
    }
    Res::Quad(q)
}

/// `check_target(expr, result, prec)`.
pub(crate) fn check_target(expr: &Expr, result: &Res, prec: i64) {
    let a = match result {
        Res::ComplexInfinity => INF,
        Res::Quad(q) => complex_accuracy(q),
    };
    if a < prec.into() {
        // Callers go by the kind of this error, which must not wait for
        // `str` of every class: until the printer has it, the text is the debug form.
        let expr = catch_kind(ErrorKind::NotPortedYet, || expr.to_string())
            .unwrap_or_else(|| format!("{expr:?}"));
        raise(
            ErrorKind::PrecisionExhausted,
            format!(
                "Failed to distinguish the expression: \n\n{expr}\n\n\
                 from zero. Try simplifying the input, using chop=True, or providing \
                 a higher maxn for evalf"
            ),
        );
    }
}

/// `as_int(x, strict=False)` succeeding: `int(x)` works and equals `x`.
pub(crate) fn as_int_nonstrict(x: &Expr) -> bool {
    match functions::core_mod::py_int(x) {
        // if n - result: raise ValueError
        Some(i) => !ops::sub(x, &Expr::integer(i)).truthy(),
        None => false,
    }
}

/// `is_int_reim(x)`: check for integer or integer + I*integer.
fn is_int_reim(x: &Expr) -> bool {
    if as_int_nonstrict(x) {
        return true;
    }
    let (r, i) = x.as_real_imag();
    as_int_nonstrict(&r) && as_int_nonstrict(&i)
}

/// `get_integer_part(expr, no, options)`: the ceiling (`no = 1`) or the
/// floor (`no = -1`) of `expr`, exactly, or an error.
pub(crate) fn get_integer_part(expr: &Expr, no: i32, options: &mut Options) -> Res {
    // The expression is likely less than 2^30 or so
    const ASSUMED_SIZE: i64 = 30;
    let mut q = match evalf_(expr, ASSUMED_SIZE, options) {
        Res::ComplexInfinity => raise(
            ErrorKind::ValueError,
            "Cannot get integer part of Complex Infinity",
        ),
        Res::Quad(q) => q,
    };

    // We now know the size, so we can calculate how much extra precision
    // (if any) is needed to get within the nearest integer
    let size = |x: &Option<Mpf>, acc: Option<Acc>| {
        x.as_ref()
            .map(|x| fastlog(Some(x)) - acc.expect("an accuracy"))
    };
    let gap = match (size(&q.re, q.re_acc), size(&q.im, q.im_acc)) {
        (Some(a), Some(b)) => a.max(b),
        (Some(a), None) | (None, Some(a)) => a,
        // ... or maybe the expression was exactly zero
        (None, None) => return zero(),
    };

    const MARGIN: i64 = 10;
    let prec = if gap >= -Acc::from(MARGIN) {
        let prec = to_prec(Acc::from(MARGIN + ASSUMED_SIZE) + gap);
        q = evalf_(expr, prec, options).unpack();
        prec
    } else {
        ASSUMED_SIZE
    };

    let mut part = |cls: C, x: Option<Mpf>| match x {
        Some(x) if x != FZERO => {
            let re_im = crate::construct::raw(cls, vec![expr.clone()]);
            (Some(calc_part(re_im, x, no, prec, options)), Some(INF))
        }
        _ => (None, None),
    };
    let (re, re_acc) = part(C::Re, q.re);
    let (im, im_acc) = part(C::Im, q.im);
    quad(re, im, re_acc, im_acc)
}

/// `get_integer_part(expr, no, {}, return_ints=True)`.
pub(crate) fn integer_part_ints(expr: &Expr, no: i32) -> (Int, Int) {
    let q = get_integer_part(expr, no, &mut Options::default()).unpack();
    let int = |x: Option<Mpf>| mpf(mlib::to_int(&x.unwrap_or(FZERO), None));
    (int(q.re), int(q.im))
}

/// `calc_part(re_im, nexpr)` in `get_integer_part`.
///
/// We can now easily find the nearest integer, but to find floor/ceil, we
/// must also calculate whether the difference to the nearest integer is
/// positive or negative (which may fail if very close).
fn calc_part(mut re_im: Expr, mut nexpr: Mpf, no: i32, prec: i64, options: &mut Options) -> Mpf {
    let mut is_int = nexpr.exp == 0;
    let mut nint = mpf(mlib::to_int(&nexpr, Some(RND)));
    let no_im = |q: &Quad| {
        if q.im.is_some() {
            raise(ErrorKind::AssertionError, "");
        }
    };
    if is_int {
        // make sure that we had enough precision to distinguish
        // between nint and the re or im part (re_im) of expr that
        // was passed to calc_part
        let diff = ops::sub(&re_im, &Expr::integer(nint.clone()));
        let mut q = evalf_(&diff, 10, options).unpack(); // don't need much precision
        no_im(&q);
        let size = -fastlog(q.re.as_ref()) + 2; // -ve b/c ire is less than 1
        if size > prec.into() {
            // re(int) is exact at any precision, `inf` included
            let size = if is_inf(size) && re_im.is_cls(C::Re) && re_im.arg(0).as_int().is_some() {
                1 << 60
            } else {
                to_prec(size)
            };
            let size = if rsympy_num::fixes::on() {
                // (`size` bits are needed behind the point, and the precision
                // counts those before it too)
                size + to_prec(fastlog(Some(&nexpr)).max(0.into())) + 2
            } else {
                size
            };
            q = evalf_(&re_im, size, options).unpack();
            no_im(&q);
            nexpr = q.re.clone().unwrap_or_else(|| {
                raise(
                    ErrorKind::TypeError,
                    "cannot unpack non-iterable NoneType object",
                )
            });
        }
        nint = mpf(mlib::to_int(&nexpr, Some(RND)));
        let ire = q.re.unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable NoneType object",
            )
        });
        is_int = ire.exp == 0;
    }
    if !is_int {
        // if there are subs and they all contain integer re/im parts
        // then we can (hopefully) safely substitute them into the
        // expression
        if let Some(sub) = &options.subs
            && !sub.is_empty()
            && sub.values().all(is_int_reim)
        {
            re_im = crate::basic::subs(&re_im, options.subs_args(), false);
        }
        re_im = add_unevaluated_pair(re_im, Expr::integer(-nint.clone()));
        let q = evalf_(&re_im, 10, options).unpack();
        let mut x = q.re.clone();
        let checked = catch_kind(ErrorKind::PrecisionExhausted, || {
            check_target(&re_im, &quad(q.re.clone(), None, q.re_acc, None), 3);
        });
        if checked.is_none() {
            if crate::simplify::constant::equals(&re_im, &s::zero()) != Some(true) {
                raise(ErrorKind::PrecisionExhausted, "");
            }
            x = Some(FZERO);
        }
        if mlib::mpf_cmp(&x.unwrap_or(FZERO), &FZERO) == no {
            nint = &nint + &Int::from(no);
        }
    }
    mlib::from_int(&nint, 0, ROUND_FAST)
}

// ---------------------------------------------------------------------------
// Arithmetic operations

/// `add_terms(terms, prec, target_prec)`: adds a list of (mpfval,
/// accuracy) terms. The result is normalized to `target_prec`; a sum that
/// cancels gives a [`scaled_zero`].
pub(crate) fn add_terms(
    mut terms: Vec<(Mpf, Option<Acc>)>,
    prec: i64,
    target_prec: i64,
) -> (Option<Mpf>, Option<Acc>) {
    terms.retain(|t| !iszero(&t.0));
    if terms.is_empty() {
        return (None, None);
    } else if terms.len() == 1 {
        let (x, acc) = terms.pop().expect("one term");
        return (Some(x), acc);
    }

    // see if any argument is NaN or oo and thus warrants a special return
    let special: Vec<Expr> = terms
        .iter()
        .filter(|t| t.0.is_special())
        .map(|t| float_new(t.0.clone(), 1, true))
        .collect();
    if !special.is_empty() {
        let q = evalf_(&crate::add::add(special), prec + 4, &mut Options::default()).unpack();
        return (q.re, q.re_acc);
    }

    let working_prec = 2 * i128::from(prec);
    let mut sum_man = Int::ZERO;
    let mut sum_exp = Int::ZERO;
    let mut absolute_error = None;
    for (x, accuracy) in &terms {
        let man = if x.sign != 0 {
            -x.man.clone()
        } else {
            x.man.clone()
        };
        let accuracy = accuracy.unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for -: 'int' and 'NoneType'",
            )
        });
        let err = fastlog(Some(x)) - accuracy;
        absolute_error = Some(absolute_error.map_or(err, |e: Acc| e.max(err)));
        let delta = near(&(&x.exp - &sum_exp));
        if x.exp >= sum_exp {
            // x much larger than existing sum?
            // first: quick test
            if delta > working_prec
                && (sum_man.is_zero() || delta - i128::from(sum_man.bit_length()) > working_prec)
            {
                sum_man = man;
                sum_exp = x.exp.clone();
            } else {
                sum_man = &sum_man + &mlib::lshift(&man, to_prec(delta));
            }
        } else {
            let delta = -delta;
            // x much smaller than existing sum?
            if delta - i128::from(x.bc) > working_prec {
                if sum_man.is_zero() {
                    (sum_man, sum_exp) = (man, x.exp.clone());
                }
            } else {
                sum_man = &mlib::lshift(&sum_man, to_prec(delta)) + &man;
                sum_exp = x.exp.clone();
            }
        }
    }
    let absolute_error = absolute_error.expect("terms");
    if sum_man.is_zero() {
        let (x, acc) = scaled_zero(absolute_error);
        return (Some(x), Some(acc));
    }
    let sum_sign = u8::from(sum_man.is_negative());
    let sum_man = sum_man.abs();
    let sum_bc = sum_man.bit_length() as i64;
    let sum_accuracy = near(&sum_exp) + Acc::from(sum_bc) - absolute_error;
    let r = mlib::normalize(sum_sign, sum_man, sum_exp, sum_bc, target_prec, RND);
    (Some(r), Some(sum_accuracy))
}

/// `evalf_add(v, prec, options)`.
fn evalf_add(v: &Expr, mut prec: i64, options: &mut Options) -> Res {
    if let Some((h, c)) = pure_complex(v, false) {
        let re = evalf_(&h, prec, options).unpack();
        let im = evalf_(&c, prec, options).unpack();
        return quad(re.re, im.re, re.re_acc, im.re_acc);
    }

    let oldmaxprec = options.maxprec();
    let mut i = 0u32;
    let target_prec = prec;
    let (re, im, re_acc, im_acc) = loop {
        let maxprec = oldmaxprec.min(2 * prec);
        options.maxprec = Some(maxprec);

        let terms: Vec<Res> = v
            .args()
            .iter()
            .map(|arg| evalf_(arg, prec + 10, options))
            .collect();
        let n = terms.iter().filter(|t| **t == Res::ComplexInfinity).count();
        if n >= 2 {
            return real(FNAN, prec);
        }
        let (mut res, mut ims) = (Vec::new(), Vec::new());
        for t in terms {
            if let Res::Quad(q) = t {
                if let Some(re) = q.re {
                    res.push((re, q.re_acc));
                }
                if let Some(im) = q.im {
                    ims.push((im, q.im_acc));
                }
            }
        }
        let (re, re_acc) = add_terms(res, prec, target_prec);
        let (im, im_acc) = add_terms(ims, prec, target_prec);
        if n == 1 {
            let special = |x: &Option<Mpf>| x.as_ref().is_some_and(Mpf::is_special);
            if special(&re) || special(&im) {
                return real(FNAN, prec);
            }
            return Res::ComplexInfinity;
        }
        let q = Quad {
            re,
            im,
            re_acc,
            im_acc,
        };
        let acc = complex_accuracy(&q);
        if acc >= target_prec.into() || prec - target_prec > options.maxprec() {
            break (q.re, q.im, q.re_acc, q.im_acc);
        }
        let step = Acc::from(10 + (1i64 << i.min(61)));
        prec = to_prec(Acc::from(prec) + step.max(Acc::from(target_prec) - acc));
        i += 1;
    };
    options.maxprec = Some(oldmaxprec);
    quad(re, im, re_acc, im_acc)
}

/// `mpf_mul(s, t, prec)`; `None` is its `KeyError`.
///
/// `evalf_mul` can hold a zero with an exponent (an exact zero times other
/// real factors, before `normalize`). `mpf_mul` takes that for an infinity
/// and then finds no sign for it.
fn mpf_mul_raw(s: &Mpf, t: &Mpf, prec: i64) -> Option<Mpf> {
    let odd_zero =
        |x: &Mpf| x.man.is_zero() && x.exp != 0 && *x != FINF && *x != FNINF && *x != FNAN;
    if odd_zero(s) || odd_zero(t) {
        let nan = [s, t].into_iter().any(|x| *x == FNAN || *x == FZERO);
        return nan.then_some(FNAN);
    }
    Some(mlib::mpf_mul(s, t, prec, ROUND_FAST))
}

/// `evalf_mul(v, prec, options)`; `None` is a `KeyError`, which
/// [`evalf_`] takes for a missing table entry.
fn evalf_mul(v: &Expr, prec: i64, options: &mut Options) -> Option<Res> {
    if let Some((_, h)) = pure_complex(v, false) {
        // the only pure complex that is a mul is h*I
        let q = evalf_(&h, prec, options).unpack();
        return Some(quad(None, q.re, None, q.re_acc));
    }
    let mut args = v.args().to_vec();

    // see if any argument is NaN or oo and thus warrants a special return
    let mut has_zero = false;
    let mut special = Vec::new();
    for arg in &args {
        if rough::look(arg, prec, options) {
            continue;
        }
        let q = match evalf_(arg, prec, options) {
            Res::ComplexInfinity => {
                special.push(s::complex_infinity());
                continue;
            }
            Res::Quad(q) => q,
        };
        match q.re {
            None => {
                if q.im.is_none() {
                    has_zero = true;
                }
            }
            Some(re) if re.is_nan() => return Some(real(FNAN, prec)),
            Some(re) if re.is_special() => special.push(float_new(re, 1, true)),
            Some(_) => {}
        }
    }
    if !special.is_empty() {
        if has_zero {
            return Some(real(FNAN, prec));
        }
        return Some(evalf_(
            &crate::mul::mul(special),
            prec + 4,
            &mut Options::default(),
        ));
    }
    if has_zero {
        return Some(zero());
    }

    // With guard digits, multiplication in the real case does not destroy
    // accuracy. This is also true in the complex case when considering the
    // total accuracy; however accuracy for the real or imaginary parts
    // separately may be lower.
    let mut acc = Acc::from(prec);

    // XXX: big overestimate
    let working_prec = prec + args.len() as i64 + 5;

    // Empty product is 1
    let start = (Int::ONE, Int::ZERO, 1i64);
    let (mut man, mut exp, mut bc) = start.clone();

    // First, we multiply all pure real or pure imaginary numbers.
    // direction tells us that the result should be multiplied by
    // I**direction; all other numbers get put into complex_factors
    // to be multiplied out after the first phase.
    let last = args.len();
    let mut direction = 0i64;
    args.push(s::one());
    let mut complex_factors: Vec<Quad> = Vec::new();

    for i in 0..args.len() {
        let arg = args[i].clone();
        if i != last && pure_complex(&arg, false).is_some() {
            args[last] = ops::mul(&args[last], &arg).expand(true, &Hints::default());
            continue;
        } else if i == last && arg.is_cls(C::One) {
            continue;
        }
        let q = evalf_(&arg, working_prec, options).unpack();
        let (x, w_acc) = match (&q.re, &q.im) {
            (Some(_), Some(_)) => {
                complex_factors.push(q);
                continue;
            }
            (Some(re), None) => (re, q.re_acc),
            (None, Some(im)) => {
                direction += 1;
                (im, q.im_acc)
            }
            (None, None) => return Some(zero()),
        };
        direction += 2 * i64::from(x.sign);
        man = &man * &x.man;
        exp = exp + &x.exp;
        bc += x.bc;
        while bc > 3 * working_prec {
            man = mlib::rshift(&man, working_prec);
            exp = exp + working_prec;
            bc -= working_prec;
        }
        acc = acc.min(w_acc.expect("an accuracy"));
    }
    let sign = u8::from(direction & 2 != 0);
    let man_bc = mlib::bitcount(&man);
    if complex_factors.is_empty() {
        let v = mlib::normalize(sign, man, exp, man_bc, prec, RND);
        // multiply by i
        if direction & 1 != 0 {
            Some(quad(None, Some(v), None, Some(acc)))
        } else {
            Some(quad(Some(v), None, Some(acc), None))
        }
    } else {
        // initialize with the first term
        let (mut re, mut im, i0) = if (&man, &exp, bc) != (&start.0, &start.1, start.2) {
            // there was a real part; give it an imaginary part
            let re = Mpf {
                sign,
                man,
                exp,
                bc: man_bc,
            };
            (re, FZERO, 0)
        } else {
            // there is no real part to start (other than the starting 1)
            let w = &complex_factors[0];
            acc = acc.min(complex_accuracy(w));
            (
                w.re.clone().expect("both parts"),
                w.im.clone().expect("both parts"),
                1,
            )
        };

        for w in &complex_factors[i0..] {
            // acc is the overall accuracy of the product; we aren't
            // computing exact accuracies of the product.
            acc = acc.min(complex_accuracy(w));

            let (wre, wim) = (
                w.re.as_ref().expect("both parts"),
                w.im.as_ref().expect("both parts"),
            );
            let mul = |x: &Mpf, y: &Mpf| mpf_mul_raw(x, y, working_prec);
            let a = mul(&re, wre)?;
            let b = mul(&mlib::mpf_neg(&im, 0, ROUND_FAST), wim)?;
            let c = mul(&re, wim)?;
            let d = mul(&im, wre)?;
            re = mlib::mpf_add(&a, &b, working_prec, ROUND_FAST);
            im = mlib::mpf_add(&c, &d, working_prec, ROUND_FAST);
        }
        // multiply by I
        if direction & 1 != 0 {
            (re, im) = (mlib::mpf_neg(&im, 0, ROUND_FAST), re);
        }
        Some(quad(Some(re), Some(im), Some(acc), Some(acc)))
    }
}

/// `int(math.log2(abs(p)))` for a nonzero int.
fn int_log2(p: &Int) -> i64 {
    let bits = p.bit_length() as i64;
    match p.abs().to_f64() {
        Some(x) => x.log2() as i64,
        None => {
            // math.log2 of a huge int: log2(m) + e with p = m*2**e, m < 1
            let m = mlib::from_int(&p.abs(), 53, RND);
            let m = mlib::mpf_shift(&m, -(&m.exp + m.bc));
            let e = if m == FONE { bits + 1 } else { bits };
            let m = mlib::to_float(&m, false, ROUND_FAST).expect("not strict");
            (m.log2() + e as f64) as i64
        }
    }
}

/// `evalf_pow(v, prec, options)` for `v = base**exp`.
fn evalf_pow(base: &Expr, exp: &Expr, mut prec: i64, options: &mut Options) -> Res {
    let target_prec = prec;

    // We handle x**n separately. This has two purposes: 1) it is much
    // faster, because we avoid calling evalf on the exponent, and 2) it
    // allows better handling of real/imaginary parts that are exactly zero
    if let Some(p) = exp.as_int() {
        // Exact
        if p.is_zero() {
            return real(FONE, prec);
        }
        // Exponentiation by p magnifies relative error by |p|, so the
        // base must be evaluated with increased precision if p is large
        prec += int_log2(p);
        let q = match evalf_(base, prec + 5, options) {
            Res::ComplexInfinity => {
                return if p.is_negative() {
                    zero()
                } else {
                    Res::ComplexInfinity
                };
            }
            Res::Quad(q) => q,
        };
        return match (q.re, q.im) {
            // Real to integer power
            (Some(re), None) => real(
                mpf(mlib::mpf_pow_int(&re, p, target_prec, ROUND_FAST)),
                target_prec,
            ),
            // (x*I)**n = I**n * x**n
            (None, Some(im)) => {
                let z = mpf(mlib::mpf_pow_int(&im, p, target_prec, ROUND_FAST));
                let neg = |z: &Mpf| mlib::mpf_neg(z, 0, ROUND_FAST);
                match p.py_mod(&Int::small(4)).expect("4 > 0").as_i64() {
                    Some(0) => real(z, target_prec),
                    Some(1) => imag(z, target_prec),
                    Some(2) => real(neg(&z), target_prec),
                    _ => imag(neg(&z), target_prec),
                }
            }
            // Zero raised to an integer power
            (None, None) => {
                if p.is_negative() {
                    Res::ComplexInfinity
                } else {
                    zero()
                }
            }
            // General complex number to arbitrary integer power
            (Some(re), Some(im)) => {
                let z = mpf(mlib::mpc_pow_int(&(re, im), p, prec, ROUND_FAST));
                // Assumes full accuracy in input
                finalize_complex(z, target_prec)
            }
        };
    }

    let q = match evalf_(base, prec + 5, options) {
        Res::ComplexInfinity => {
            if exp.is_Rational() {
                if exp.p().is_negative() {
                    return zero();
                }
                return Res::ComplexInfinity;
            }
            not_implemented()
        }
        Res::Quad(q) => q,
    };

    // Pure square root
    if exp.is_cls(C::Half) {
        return match (q.re, q.im) {
            // General complex square root
            (xre, Some(xim)) => {
                let z = mlib::mpc_sqrt(&(xre.unwrap_or(FZERO), xim), prec, ROUND_FAST);
                finalize_complex(z, prec)
            }
            (None, None) => zero(),
            // Square root of a negative real number
            (Some(xre), None) if mlib::mpf_lt(&xre, &FZERO) => {
                let x = mlib::mpf_neg(&xre, 0, ROUND_FAST);
                imag(mpf(mlib::mpf_sqrt(&x, prec, ROUND_FAST)), prec)
            }
            // Positive square root
            (Some(xre), None) => real(mpf(mlib::mpf_sqrt(&xre, prec, ROUND_FAST)), prec),
        };
    }

    // We first evaluate the exponent to find its magnitude
    // This determines the working precision that must be used
    prec += 10;
    let y = match evalf_(exp, prec, options) {
        Res::ComplexInfinity => return real(FNAN, prec),
        Res::Quad(y) => y,
    };
    let (mut yre, mut yim) = (y.re, y.im);
    // Special cases: x**0
    if yre.is_none() && yim.is_none() {
        return real(FONE, prec);
    }

    let ysize = fastlog(yre.as_ref());
    // Restart if too big
    // XXX: prec + ysize might exceed maxprec
    if ysize > 5 {
        prec = to_prec(Acc::from(prec) + ysize);
        let y = evalf_(exp, prec, options).unpack();
        (yre, yim) = (y.re, y.im);
    }

    let none = || -> ! { raise(ErrorKind::TypeError, "'NoneType' object is not iterable") };

    // Pure exponential function; no need to evalf the base
    if base.is_cls(C::Exp1) {
        if let Some(yim) = yim {
            let z = mlib::mpc_exp(&(yre.unwrap_or(FZERO), yim), prec, ROUND_FAST);
            return finalize_complex(z, target_prec);
        }
        let yre = yre.unwrap_or_else(|| none());
        return real(mlib::mpf_exp(&yre, target_prec, ROUND_FAST), target_prec);
    }

    let x = evalf_(base, prec + 5, options).unpack();
    let (xre, xim) = (x.re, x.im);
    // 0**y
    if xre.is_none() && xim.is_none() {
        if yim.is_some() {
            return real(FNAN, prec);
        }
        if yre.unwrap_or_else(|| none()).sign == 1 {
            // y < 0
            return Res::ComplexInfinity;
        }
        return zero();
    }

    // (real ** complex) or (complex ** complex)
    if let Some(yim) = yim {
        let z = mpf(mlib::mpc_pow(
            &(xre.unwrap_or(FZERO), xim.unwrap_or(FZERO)),
            &(yre.unwrap_or(FZERO), yim),
            target_prec,
            ROUND_FAST,
        ));
        return finalize_complex(z, target_prec);
    }
    let yre = yre.unwrap_or_else(|| none());
    let pow_mpf = |z: mlib::Mpc| {
        let z = mpf(mlib::mpc_pow_mpf(&z, &yre, target_prec, ROUND_FAST));
        finalize_complex(z, target_prec)
    };
    match (xre, xim) {
        // complex ** real
        (xre, Some(xim)) => pow_mpf((xre.unwrap_or(FZERO), xim)),
        // negative ** real
        (Some(xre), None) if mlib::mpf_lt(&xre, &FZERO) => pow_mpf((xre, FZERO)),
        // positive ** real
        (Some(xre), None) => real(
            mpf(mlib::mpf_pow(&xre, &yre, target_prec, ROUND_FAST)),
            target_prec,
        ),
        (None, None) => unreachable!("handled above"),
    }
}

// ---------------------------------------------------------------------------
// Special functions

/// `evalf_trig(v, prec, options)`: sin, cos and tan of complex arguments.
fn evalf_trig(v: &Expr, prec: i64, options: &mut Options) -> Res {
    let func = |x: &Mpf| -> Mpf {
        match v.cls() {
            C::Cos => mlib::mpf_cos(x, prec, RND),
            C::Sin => mlib::mpf_sin(x, prec, RND),
            _ => mpf(mlib::mpf_tan(x, prec, RND)),
        }
    };
    let arg = v.arg(0);
    // 20 extra bits is possibly overkill. It does make the need
    // to restart very unlikely
    let mut xprec = Acc::from(prec) + 20;
    let q = evalf_(arg, to_prec(xprec), options).unpack();
    if q.im.is_some() {
        let mut v = v.clone();
        if options.subs.is_some() {
            v = crate::basic::subs(&v, options.subs_args(), false);
        }
        return match functions::eval_evalf_of(&v, prec) {
            Some(r) => evalf_(&r, prec, options),
            None => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute '_eval_evalf'",
            ),
        };
    }
    let Some(mut re) = q.re else {
        return if v.is_cls(C::Cos) {
            real(FONE, prec)
        } else {
            zero()
        };
    };
    // For trigonometric functions, we are interested in the
    // fixed-point (absolute) accuracy of the argument.
    let xsize = fastlog(Some(&re));
    // Magnitude <= 1.0. OK to compute directly, because there is no
    // danger of hitting the first root of cos (with sin, magnitude
    // <= 2.0 would actually be ok)
    if xsize < 1 {
        return real(func(&re), prec);
    }
    let again = |xprec: Acc, options: &mut Options| -> Mpf {
        let q = evalf_(arg, to_prec(xprec), options).unpack();
        q.re.unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable NoneType object",
            )
        })
    };
    // Very large
    if xsize >= 10 {
        xprec = Acc::from(prec) + xsize;
        re = again(xprec, options);
    }
    // Need to repeat in case the argument is very close to a
    // multiple of pi (or pi/2), hitting close to a root
    loop {
        let y = func(&re);
        let gap = -fastlog(Some(&y));
        let accuracy = (xprec - xsize) - gap;
        if accuracy >= prec.into() {
            return real(y, prec);
        }
        if xprec > options.maxprec().into() {
            return quad(Some(y), None, Some(accuracy), None);
        }
        xprec += gap;
        re = again(xprec, options);
    }
}

/// `evalf_log(expr, prec, options)` for `expr = log(arg)`.
fn evalf_log(arg: &Expr, prec: i64, options: &mut Options) -> Res {
    let workprec = prec + 10;
    let q = match evalf_(arg, workprec, options) {
        Res::ComplexInfinity => return Res::ComplexInfinity,
        Res::Quad(q) => q,
    };
    let mut xre = q.re;

    if let Some(xim) = q.im {
        // XXX: use get_abs etc instead
        let abs = crate::construct::raw(C::Abs, vec![arg.clone()]);
        let re = evalf_log(&abs, prec, options).unpack();
        let im = mlib::mpf_atan2(&xim, &xre.unwrap_or(FZERO), prec, ROUND_FAST);
        return quad(re.re, Some(im), re.re_acc, Some(prec.into()));
    }
    // evalf can return NoneTypes if chop=True
    // issue 18516, 19623
    let x = xre.take().unwrap_or(FZERO);

    let imaginary_term = mlib::mpf_cmp(&x, &FZERO) < 0;

    let abs = |x: &Mpf| mlib::mpf_abs(x, 0, ROUND_FAST);
    let mut re = mpf(mlib::mpf_log(&abs(&x), prec, RND));
    let size = fastlog(Some(&re));
    if Acc::from(prec) - size > workprec.into() && re != FZERO {
        // We actually need to compute 1+x accurately, not x
        let add = add_unevaluated_pair(s::negative_one(), arg.clone());
        let none = || -> ! {
            raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable NoneType object",
            )
        };
        let xre = evalf_add(&add, prec, options)
            .unpack()
            .re
            .unwrap_or_else(|| none());
        let prec2 = to_prec(Acc::from(workprec) - fastlog(Some(&xre)));
        // xre is now x - 1 so we add 1 back here to calculate x
        let x = abs(&mlib::mpf_add(&xre, &FONE, prec2, ROUND_FAST));
        re = mpf(mlib::mpf_log(&x, prec, RND));
    }

    let acc = Some(prec.into());
    if imaginary_term {
        quad(Some(re), Some(mlib::mpf_pi(prec, ROUND_FAST)), acc, acc)
    } else {
        quad(Some(re), None, acc, None)
    }
}

/// `evalf_atan(v, prec, options)`.
fn evalf_atan(v: &Expr, prec: i64, options: &mut Options) -> Res {
    let q = evalf_(v.arg(0), prec + 5, options).unpack();
    match (q.re, q.im) {
        (None, None) => zero(),
        (_, Some(_)) => not_implemented(),
        (Some(x), None) => real(mlib::mpf_atan(&x, prec, RND), prec),
    }
}

/// `b._eval_evalf(prec)` of a Float.
pub(crate) fn float_to_prec(b: &Expr, prec: i64) -> Expr {
    float_new(numbers::as_mpf_val(b, prec), prec, true)
}

/// `evalf_subs(prec, subs)`: change all Float entries in `subs` to have
/// precision prec.
fn evalf_subs(prec: i64, subs: &PyDict<Expr, Expr>) -> SubsArgs {
    SubsArgs::Unordered(
        subs.iter()
            .map(|(a, b)| {
                let b = if b.is_Float() {
                    float_to_prec(b, prec)
                } else {
                    b.clone()
                };
                (a.clone(), b)
            })
            .collect(),
    )
}

/// `evalf_piecewise(expr, prec, options)`.
fn evalf_piecewise(expr: &Expr, prec: i64, options: &Options) -> Res {
    let Some(subs) = &options.subs else {
        // We still have undefined symbols
        not_implemented();
    };
    let expr = crate::basic::subs(expr, evalf_subs(prec, subs), false);
    let mut newopts = Options {
        subs: None,
        ..options.clone()
    };
    evalf_(&expr, prec, &mut newopts)
}

/// `evalf_symbol(x, prec, options)`; `None` is the `KeyError` of a symbol
/// that `subs` does not have.
fn evalf_symbol(x: &Expr, prec: i64, options: &mut Options) -> Option<Res> {
    if let Some(point) = &mut options.point {
        // (the same as below, without looking anything up)
        if point.symbol != *x {
            return None;
        }
        if point.value == FZERO {
            return Some(zero());
        }
        let known = point.prec.map_or(prec, |known| known.max(prec));
        point.prec = Some(known);
        return Some(real(point.value.clone(), known));
    }
    let subs = options.subs.as_ref()?;
    if options.text_subs.contains(x) {
        return None;
    }
    let val = subs.get(x)?.clone();
    if options.mpf_subs && val.is_zero() == Some(true) {
        return Some(zero());
    }
    if let Some((cached, cached_prec)) = options.cache.get(x)
        && *cached_prec >= prec
    {
        return Some(cached.clone());
    }
    if options.depth >= subs.len() {
        // A symbol is inside its own value (`{y: y}`): no end to it.
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded".to_string(),
        );
    }
    options.depth += 1;
    let v = evalf_(&val, prec, options);
    options.depth -= 1;
    options.cache.insert(x.clone(), (v.clone(), prec));
    Some(v)
}

// ---------------------------------------------------------------------------
// Integration

/// `as_mpmath(x, prec, options)`.
fn as_mpmath(x: &Expr, prec: i64, options: &mut Options) -> mlib::ctx::Value {
    use mlib::ctx::Value;
    match x.cls() {
        C::Zero => return Value::Mpf(FZERO),
        C::Infinity => return Value::Mpf(FINF),
        C::NegativeInfinity => return Value::Mpf(FNINF),
        _ => {}
    }
    match quad_to_mpmath(evalf_(x, prec, options)) {
        Mpm::Mpf(m) => Value::Mpf(m),
        Mpm::Mpc(re, im) => Value::Mpc((re, im)),
        Mpm::Int(_) => not_ported("quadts: an int as a limit"),
    }
}

/// `2*pi/A` for an integrand `cos(A*x + B)*D` or `sin(A*x + B)*D`.
fn osc_period(func: &Expr, x: &Expr) -> Expr {
    use crate::symbol::wild_with;
    let wild = |name: &str| {
        let exclude = vec![crate::basic::Pattern::Expr(x.clone())];
        wild_with(name, exclude, vec![], &[])
    };
    let (a, b) = (wild("A"), wild("B"));
    let d = wild_with("D", vec![], vec![], &[]);
    let arg = ops::add(&ops::mul(&a, x), &b);
    let found = [C::Cos, C::Sin].into_iter().find_map(|f| {
        let pattern = ops::mul(&crate::functions::call(f, vec![arg.clone()]), &d);
        func.match_(&pattern).filter(|m| !m.is_empty())
    });
    let Some(m) = found else {
        raise(
            ErrorKind::ValueError,
            "An integrand of the form sin(A*x+B)*f(x) or cos(A*x+B)*f(x) is required for \
             oscillatory quadrature",
        )
    };
    let two_pi = ops::mul(&Expr::integer(2), &s::pi());
    ops::div(&two_pi, m.get(&a).expect("a wild of the pattern"))
}

/// About `log2(abs(e))` where the symbols have the values of `options`, for
/// numbers that can be too large or too small for an `Mpf`; `None` if that
/// is not clear.
fn size_at(e: &Expr, prec: i64, options: &Options) -> Option<f64> {
    let real = |e: &Expr| {
        let v = crate::error::catch(|| evalf_(e, prec, &mut options.clone()).unpack());
        v.ok().filter(|q| q.im.is_none()).and_then(|q| q.re)
    };
    if let Some(v) = real(e) {
        return (!v.man.is_zero()).then(|| fastlog(Some(&v)) as f64);
    }
    match e.cls() {
        C::Exp => {
            let v = mlib::to_float(&real(e.arg(0))?, false, ROUND_FAST)?;
            Some(v * std::f64::consts::LOG2_E)
        }
        C::Mul => e.args().iter().map(|f| size_at(f, prec, options)).sum(),
        C::Pow if e.arg(1).is_Rational() => {
            Some(size_at(e.arg(0), prec, options)? * numbers::number_float(e.arg(1)))
        }
        C::Add => {
            let sizes = e.args().iter().map(|f| size_at(f, prec, options));
            let mut sizes: Vec<f64> = sizes.collect::<Option<_>>()?;
            sizes.in_order_by(f64::total_cmp);
            let [.., second, first] = sizes.as_slice() else {
                return None;
            };
            (first - second > 1e3).then_some(*first)
        }
        _ => None,
    }
}

/// `do_integral(expr, prec, options)`.
pub(crate) fn do_integral(expr: &Expr, prec: i64, options: &mut Options) -> Quad {
    let func = expr.arg(0);
    let [x, xlow, xhigh] = expr.arg(1).args() else {
        unreachable!("checked by evalf_integral")
    };
    let (mut xlow, mut xhigh) = (xlow.clone(), xhigh.clone());
    if xlow == xhigh {
        (xlow, xhigh) = (s::zero(), s::zero());
    } else if !func.free_symbols().contains(x) {
        // only the difference in limits matters in this case
        // so if there is a symbol in common that will cancel
        // out when taking the difference, then use that
        // difference
        let low = xlow.free_symbols();
        if xhigh.free_symbols().iter().any(|v| low.contains(v)) {
            let diff = ops::sub(&xhigh, &xlow);
            if diff.is_number() {
                (xlow, xhigh) = (s::zero(), diff);
            }
        }
    }

    let oldmaxprec = options.maxprec();
    options.maxprec = Some(oldmaxprec.min(2 * prec));

    let period = options.quadosc.then(|| osc_period(func, x));
    let mut have_part = [false, false];
    let mut max_term = [MINUS_INF, MINUS_INF];
    let (result, quadrature_err) = mlib::ctx::workprec(prec + 5, || {
        let xlow = as_mpmath(&xlow, prec + 15, options);
        let xhigh = as_mpmath(&xhigh, prec + 15, options);

        // Integration is like summation, and we can phone home from
        // the integrand function to update accuracy summation style
        // Note that this accuracy is inaccurate, since it fails
        // to account for the variable quadrature weights,
        // but it is better than nothing
        let mut f = |t: &mlib::ctx::Value| {
            let p = mlib::ctx::prec();
            let real = matches!(t, mlib::ctx::Value::Mpf(_));
            let mut point = None;
            let at = match t {
                mlib::ctx::Value::Mpf(t) => {
                    let at = float_new(t.clone(), p, true);
                    point = at.as_float().map(|(value, _)| Point {
                        symbol: x.clone(),
                        value: value.clone(),
                        prec: None,
                    });
                    at
                }
                // sympify_mpmath
                mlib::ctx::Value::Mpc((re, im)) => {
                    let im = float_new(im.clone(), p, true);
                    let im = ops::mul(&im, &s::imaginary_unit());
                    ops::add(&float_new(re.clone(), p, true), &im)
                }
            };
            let mut fresh = Options {
                subs: Some([(x.clone(), at)].into_iter().collect()),
                mpf_subs: real,
                point,
                ..Options::default()
            };
            // (mpmath's exponents have no bound: a number this small is lost
            // in the sum with the others, as a zero would be)
            let q = match crate::error::catch(|| evalf_(func, p, &mut fresh).unpack()) {
                Ok(q) => q,
                Err(e) => {
                    let size = size_at(func, p, &fresh);
                    if size.is_none_or(|size| size > -1e12) {
                        crate::error::reraise(e);
                    }
                    return mlib::ctx::Value::Mpf(FZERO);
                }
            };
            for (i, part) in [&q.re, &q.im].into_iter().enumerate() {
                have_part[i] |= part.is_some();
                max_term[i] = max_term[i].max(fastlog(part.as_ref()));
            }
            match (q.re, q.im) {
                (re, Some(im)) => mlib::ctx::Value::Mpc((re.unwrap_or(FZERO), im)),
                (re, None) => mlib::ctx::Value::Mpf(re.unwrap_or(FZERO)),
            }
        };
        if let Some(period) = &period {
            let period = as_mpmath(period, prec + 15, options);
            let real = |v: &mlib::ctx::Value| match v {
                mlib::ctx::Value::Mpf(v) => v.clone(),
                mlib::ctx::Value::Mpc(_) => not_ported("quadosc: a complex limit or period"),
            };
            let (low, high) = (real(&xlow), real(&xhigh));
            let v = crate::integrals::quadts::quadosc(&mut f, &low, &high, &real(&period));
            // XXX: quadosc does not do error detection yet
            (v, None)
        } else {
            let (v, err) = crate::integrals::quadts::quadts(&mut f, &xlow, &xhigh);
            (v, Some(err))
        }
    });
    let quadrature_error = quadrature_err.map_or(MINUS_INF, |e| fastlog(Some(&e)));

    options.maxprec = Some(oldmaxprec);

    let p = Acc::from(prec);
    let part = |i: usize, v: Mpf| {
        if !have_part[i] {
            (None, None)
        } else if v == FZERO {
            let (v, acc) = scaled_zero(-p.max(max_term[i]).max(quadrature_error));
            (Some(v), Some(acc)) // handled ok in evalf_integral
        } else {
            let acc = -(max_term[i] - fastlog(Some(&v)) - p).max(quadrature_error);
            (Some(v), Some(acc))
        }
    };
    let (re, re_acc) = part(0, result.real());
    let (im, im_acc) = part(1, result.imag());
    Quad {
        re,
        im,
        re_acc,
        im_acc,
    }
}

/// `evalf_integral(expr, prec, options)`.
fn evalf_integral(expr: &Expr, prec: i64, options: &mut Options) -> Res {
    if expr.args().len() != 2 || expr.arg(1).args().len() != 3 {
        not_implemented();
    }
    let mut workprec = prec;
    let mut i = 0u32;
    let maxprec = options.maxprec.unwrap_or(i64::MAX);
    loop {
        let result = do_integral(expr, workprec, options);
        let accuracy = complex_accuracy(&result);
        // achieved desired precision, or can't increase accuracy any more
        if accuracy >= prec.into() || workprec >= maxprec {
            return Res::Quad(result);
        }
        if accuracy == -1 {
            // maybe the answer really is zero and maybe we just haven't
            // increased the precision enough. So increase by doubling to
            // not take too long to get to maxprec.
            workprec *= 2;
        } else {
            workprec += prec.max(1i64 << i.min(62));
        }
        workprec = workprec.min(maxprec);
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// Symbolic interface

/// `evalf_table[type(x)](x, prec, options)`; `None` is a `KeyError` (no
/// entry for the class, or a symbol without a value).
pub(crate) fn table(x: &Expr, prec: i64, options: &mut Options) -> Option<Res> {
    let exact = |x: Mpf| Some(real(x, prec));
    match x.cls() {
        C::Symbol | C::Dummy => evalf_symbol(x, prec, options),
        C::Float => exact(x.as_float().expect("a Float").0.clone()),
        C::Rational => exact(mpf(mlib::from_rational(&x.p(), &x.q(), prec, ROUND_FAST))),
        C::Integer => exact(mlib::from_int(&x.p(), prec, ROUND_FAST)),
        C::Zero => Some(quad(None, None, Some(prec.into()), None)),
        C::One => exact(FONE),
        C::Half => exact(mlib::FHALF),
        C::Pi => exact(mlib::mpf_pi(prec, ROUND_FAST)),
        C::Exp1 => exact(mlib::mpf_e(prec, ROUND_FAST)),
        C::ImaginaryUnit => Some(imag(FONE, prec)),
        C::NegativeOne => exact(mlib::FNONE),
        C::ComplexInfinity => Some(Res::ComplexInfinity),
        C::NaN => exact(FNAN),
        // evalf_exp: evalf_pow(Pow(S.Exp1, expr.exp, evaluate=False), ...)
        C::Exp => Some(evalf_pow(&s::exp1(), x.arg(0), prec, options)),
        C::Cos | C::Sin | C::Tan => Some(evalf_trig(x, prec, options)),
        // evalf_alg_num
        C::AlgebraicNumber => {
            let a = crate::polys::algebraicnumber::number(x).expect("an AlgebraicNumber");
            let Some(root) = a.to_root(true, None) else {
                not_ported("evalf of an AlgebraicNumber without a root");
            };
            Some(evalf_(&root, prec, options))
        }
        C::Add => Some(evalf_add(x, prec, options)),
        C::Mul => evalf_mul(x, prec, options),
        C::Pow => Some(evalf_pow(x.arg(0), x.arg(1), prec, options)),
        C::Log => {
            if x.args().len() > 1 {
                let e = x.doit(&functions::Hints::default());
                return Some(evalf_(&e, prec, options));
            }
            Some(evalf_log(x.arg(0), prec, options))
        }
        C::Atan => Some(evalf_atan(x, prec, options)),
        C::Abs => Some(get_abs(x.arg(0), prec, options)),
        C::Re => Some(get_complex_part(x.arg(0), 0, prec, options)),
        C::Im => Some(get_complex_part(x.arg(0), 1, prec, options)),
        C::Floor => Some(get_integer_part(x.arg(0), -1, options)),
        C::Ceiling => Some(get_integer_part(x.arg(0), 1, options)),
        C::Piecewise => Some(evalf_piecewise(x, prec, options)),
        C::Integral | C::NonElementaryIntegral | C::IndexedIntegral => {
            Some(evalf_integral(x, prec, options))
        }
        C::Sum => Some(sums::evalf_sum(x, prec, options)),
        C::Product => Some(sums::evalf_prod(x, prec, options)),
        // evalf_alg_num
        c if FUNCTION_INFO[c as usize].in_evalf_table => {
            not_ported(format!("evalf_table[{}]", x.class_name()))
        }
        _ => None,
    }
}

/// An evaluation with the default options, and what it was asked for.
struct Known {
    x: Expr,
    prec: i64,
    maxprec: Option<i64>,
    flags: u32,
    result: Res,
}

/// How many evaluations are kept.
const KNOWN: usize = 1 << 9;

thread_local! {
    /// The last evaluations, each at the place of its hash. A solution that
    /// is put into its equation asks for the same radicals hundreds of times.
    static LAST: std::cell::RefCell<Vec<Option<Known>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Forgets the values that are kept.
pub(crate) fn clear() {
    let old = LAST.take();
    drop(old);
}

/// `evalf(x, prec, options)`: evaluates `x` to a binary precision of
/// `prec`.
pub fn evalf_(x: &Expr, prec: i64, options: &mut Options) -> Res {
    let plain = options.subs.is_none()
        && options.chop == Chop::No
        && !options.strict
        && !options.quadosc
        && !x.args().is_empty()
        && !crate::memo::paused();
    if !plain {
        return evaluate(x, prec, options);
    }
    let (maxprec, flags) = (options.maxprec, crate::memo::flags());
    let at = (x.hash_value() ^ (prec as u64).wrapping_mul(0x9e37_79b9)) as usize % KNOWN;
    let known = LAST.with_borrow(|t| {
        let k = t.get(at)?.as_ref()?;
        let found = k.prec == prec
            && k.maxprec == maxprec
            && k.flags == flags
            && crate::memo::same(&k.x, x);
        found.then(|| k.result.clone())
    });
    if let Some(r) = known {
        return r;
    }
    let dummies = crate::ctx::dummy_count();
    let result = evaluate(x, prec, options);
    if options.maxprec == maxprec && dummies == crate::ctx::dummy_count() && !crate::memo::paused()
    {
        let new = Known {
            x: x.clone(),
            prec,
            maxprec,
            flags,
            result: result.clone(),
        };
        let old = LAST.with_borrow_mut(|t| {
            if t.is_empty() {
                t.resize_with(KNOWN, || None);
            }
            t[at].replace(new)
        });
        drop(old);
    }
    result
}

fn evaluate(x: &Expr, prec: i64, options: &mut Options) -> Res {
    // (`evalf_table` has the types themselves, not what derives from them)
    let known = (x.python().is_none()).then(|| table(x, prec, options));
    let mut r = match known.flatten() {
        Some(r) => r,
        None => fallback(x, prec, options),
    };
    let chop_prec = match options.chop {
        Chop::No => None,
        Chop::Yes => Some(prec),
        Chop::Tol(chop) => {
            // convert (approximately) from given tolerance;
            // the formula here will will make 1e-i rounds to 0 for
            // i in the range +/-27 while 2e-i will not be chopped
            if chop <= 0.0 {
                raise(ErrorKind::ValueError, "math domain error");
            }
            let p = -3.321 * chop.log10() + 2.5;
            if p.is_nan() {
                raise(ErrorKind::ValueError, "cannot convert float NaN to integer");
            } else if p.is_infinite() {
                raise(
                    ErrorKind::OverflowError,
                    "cannot convert float infinity to integer",
                );
            }
            let p = p.round_ties_even() as i64;
            Some(if p == 3 { 2 } else { p })
        }
    };
    if let Some(p) = chop_prec {
        r = chop_parts(r, p);
    }
    if options.strict {
        check_target(x, &r, prec);
    }
    r
}

/// What [`fallback`] gives for `cot`, `sec` and `csc` of something like
/// `2*x + 1` at a point of a numerical integral, where it is asked thousands
/// of times: the same numbers, rounded as often, without an expression for
/// each step.
fn at_point(x: &Expr, prec: i64, options: &Options) -> Option<Mpf> {
    let point = options.point.as_ref()?;
    let name = match x.cls() {
        C::Cot => "cot",
        C::Sec => "sec",
        C::Csc => "csc",
        _ => return None,
    };
    if x.python().is_some() || !crate::ctx::evaluate() {
        return None;
    }
    let arg = float_at(x.arg(0), point, prec)?;
    let (value, known) = arg.as_float()?;
    if value.is_special() || value.man.is_zero() {
        return None;
    }
    // `cot(Float)` is evaluated to the digits of the Float; a sign goes to
    // the front before
    let round = |v: &Mpf, prec: i64| numbers::mpf_norm(v, prec);
    let own = mlib::dps_to_prec(mlib::prec_to_dps(known));
    let (negative, mut value) = (value.sign == 1, value.clone());
    value.sign = 0;
    let value = mlib::pynum::N::V(mlib::ctx::Value::Mpf(round(&value, own + 9)));
    let v = mlib::ctx::workprec(own + 4, || {
        functions::application::mpmath_call(name, &[value])
    });
    let mlib::ctx::Value::Mpf(mut v) = v else {
        return None;
    };
    if v.is_special() || v.man.is_zero() {
        return None;
    }
    if negative && name != "sec" {
        v.sign ^= 1;
    }
    Some(round(&round(&round(&v, own + 4), own), prec))
}

/// `x` with the point put in, if that takes sums and products of numbers
/// alone and gives a Float at each step.
fn float_at(x: &Expr, point: &Point, prec: i64) -> Option<Expr> {
    if x.python().is_some() {
        return None;
    }
    let all = |start: Expr, op: fn(&Expr, &Expr) -> Expr| {
        let mut sum = start;
        for a in x.args() {
            let a = if a.is_Rational() {
                a.clone()
            } else {
                float_at(a, point, prec)?
            };
            sum = op(&sum, &a);
        }
        Some(sum)
    };
    let v = match x.cls() {
        C::Symbol | C::Dummy if *x == point.symbol => {
            float_new(numbers::mpf_norm(&point.value, prec), prec, true)
        }
        C::Add => all(s::zero(), ops::add)?,
        C::Mul => all(s::one(), ops::mul)?,
        _ => return None,
    };
    v.is_cls(C::Float).then_some(v)
}

/// The `except KeyError` branch of `evalf`: fall back to ordinary evalf if
/// possible.
fn fallback(x: &Expr, prec: i64, options: &Options) -> Res {
    match at_point(x, prec, options) {
        Some(v) => real(v, prec),
        None => by_substitution(x, prec, options),
    }
}

fn by_substitution(x: &Expr, prec: i64, options: &Options) -> Res {
    let mut x = x.clone();
    if let Some(subs) = &options.subs {
        x = crate::basic::subs(&x, evalf_subs(prec, subs), false);
    }
    let Some(xe) = functions::eval_evalf_of(&x, prec) else {
        not_implemented()
    };
    if xe.method_owner(Method::AsRealImag).is_empty() {
        not_implemented(); // e.g. FiniteSet(-1.0, 1.0).evalf()
    }
    let (re, im) = xe.as_real_imag();
    if re.has_cls(C::Re) || im.has_cls(C::Im) {
        not_implemented();
    }
    let part = |x: &Expr| -> Option<Mpf> {
        if !x.truthy() {
            None
        } else if x.is_number() {
            match to_mpmath(x, prec, false) {
                Mpm::Mpf(m) => Some(m),
                _ => raise(
                    ErrorKind::AttributeError,
                    "'mpc' object has no attribute '_mpf_'",
                ),
            }
        } else {
            not_implemented()
        }
    };
    let (re, im) = (part(&re), part(&im));
    let acc = |x: &Option<Mpf>| x.as_ref().map(|_| Acc::from(prec));
    let (re_acc, im_acc) = (acc(&re), acc(&im));
    quad(re, im, re_acc, im_acc)
}

/// An mpmath number as `_to_mpmath` returns it: a Python int, an `mpf` or
/// an `mpc`.
#[derive(Clone, Debug, PartialEq)]
pub enum Mpm {
    Int(Int),
    Mpf(Mpf),
    Mpc(Mpf, Mpf),
}

/// `quad_to_mpmath(q)`.
pub(crate) fn quad_to_mpmath(q: Res) -> Mpm {
    let Res::Quad(q) = q else { not_implemented() };
    match (q.re, q.im) {
        (re, Some(im)) => Mpm::Mpc(re.unwrap_or(FZERO), im),
        (Some(re), None) => Mpm::Mpf(re),
        (None, None) => Mpm::Mpf(FZERO),
    }
}

/// `fastlog(evalf(x, 1, {})[0])`: `|x| < 2^n`.
pub fn log_bound(x: &Expr) -> i64 {
    match evalf_(x, 1, &mut Options::default()) {
        Res::Quad(q) => to_prec(fastlog(q.re.as_ref())),
        Res::ComplexInfinity => not_ported("log_bound of zoo"),
    }
}

/// `|ev(a) - ev(b)|**2 < bound`, where `ev` evaluates with an error below
/// `2^(-m)` (`Poly.same_root`).
pub fn close_with_bounded_error(a: &Expr, b: &Expr, m: i64, bound: &Expr) -> bool {
    use rsympy_mpf::{ctx, pynum::N as Num};
    let ev = |x: &Expr| match quad_to_mpmath(evalf_with_bounded_error(x, None, m)) {
        Mpm::Mpf(x) => (Num::from(x), Num::from(FZERO)),
        Mpm::Mpc(x, y) => (Num::from(x), Num::from(y)),
        Mpm::Int(_) => unreachable!("an evaluated number"),
    };
    let ((x, y), (u, v)) = (ev(a), ev(b));
    // (mpmath's own precision)
    let d = ctx::workprec(53, || (&x - &u).pow(2) + (&y - &v).pow(2));
    ops::lt(&float_new(d.raw_mpf(), 53, true), bound).truthy()
}

/// `x._to_mpmath(prec, allow_ints)`.
pub fn to_mpmath(x: &Expr, prec: i64, allow_ints: bool) -> Mpm {
    if !matches!(x.method_owner(Method::ToMpmath), "EvalfMixin") {
        not_ported(format!("{}._to_mpmath", x.class_name()));
    }
    // mpmath functions accept ints as input
    let err = || -> ! { raise(ErrorKind::ValueError, "cannot convert to mpmath number") };
    if allow_ints && let Some(p) = x.as_int() {
        return Mpm::Int(p.clone());
    }
    if !x.method_owner(Method::AsMpfVal).is_empty() {
        return Mpm::Mpf(numbers::as_mpf_val(x, prec));
    }
    let r = catch_kind(ErrorKind::NotImplementedError, || {
        quad_to_mpmath(evalf_(x, prec, &mut Options::default()))
    });
    if let Some(r) = r {
        return r;
    }
    let Some(v) = functions::eval_evalf_of(x, prec) else {
        err()
    };
    if let Some((m, _)) = v.as_float() {
        return Mpm::Mpf(m.clone());
    }
    // Number + Number*I is also fine
    let (re, im) = v.as_real_imag();
    let part = |x: &Expr| -> Mpf {
        if allow_ints && let Some(p) = x.as_int() {
            mlib::from_int(p, 0, ROUND_FAST)
        } else if let Some((m, _)) = x.as_float() {
            m.clone()
        } else {
            err()
        }
    };
    let re = part(&re);
    Mpm::Mpc(re, part(&im))
}

/// `Expr._from_mpmath(x, prec)`.
pub fn from_mpmath(x: &rsympy_mpf::ctx::Value, prec: i64) -> Expr {
    use rsympy_mpf::ctx::Value;
    match x {
        Value::Mpf(m) => float_new(m.clone(), prec, true),
        Value::Mpc((re, im)) => {
            let re = float_new(re.clone(), prec, true);
            let im = ops::mul(&float_new(im.clone(), prec, true), &s::imaginary_unit());
            ops::add(&re, &im)
        }
    }
}

/// `x.evalf(n)` with default options (`n` significant digits).
pub fn evalf(x: &Expr, n: i64) -> Expr {
    evalf_with(x, n, &EvalfOptions::default())
}

/// `N(x, n)` for a SymPy object.
#[allow(non_snake_case)]
pub fn N(x: &Expr, n: i64) -> Expr {
    evalf(x, n)
}

/// `x.evalf(n, subs=..., maxn=..., chop=..., strict=...)`.
pub fn evalf_with(x: &Expr, n: i64, opts: &EvalfOptions) -> Expr {
    if crate::vector::basisdependent::Family::of(x).is_some() {
        return crate::vector::basisdependent::evalf(x, n, opts);
    }
    match x.cls() {
        // Infinity.evalf: self._eval_evalf(prec), Float('inf')
        C::Infinity | C::NegativeInfinity => return x.clone(),
        // MinMaxBase.evalf
        C::Min | C::Max => {
            return x.func(x.args().iter().map(|a| evalf_with(a, n, opts)).collect());
        }
        // `evalf(self)` raises NotImplementedError, for the re and im that
        // Expr.as_real_imag leaves, and the options are for nothing else
        C::Quaternion => {
            return crate::algebras::quaternion::eval_evalf(x, rsympy_mpf::dps_to_prec(n));
        }
        C::Subs => return evalf_with(&x.doit(&crate::functions::Hints::default()), n, opts),
        _ => {}
    }
    mixin_evalf(x, n, opts)
}

/// `x.n(n, ...)`: the same as [`evalf_with`], except that the infinities,
/// which override `evalf` only, run `EvalfMixin.evalf`.
pub fn n_with(x: &Expr, n: i64, opts: &EvalfOptions) -> Expr {
    match x.cls() {
        C::Infinity | C::NegativeInfinity => {
            if n == 1 {
                // self.evalf(2, subs, maxn, ...), and theirs takes one
                raise(
                    ErrorKind::TypeError,
                    format!(
                        "{}.evalf() takes from 1 to 2 positional arguments but 8 were given",
                        x.class_name()
                    ),
                );
            }
            mixin_evalf(x, n, opts)
        }
        _ => evalf_with(x, n, opts),
    }
}

/// `EvalfMixin.evalf(self, n, ...)`.
fn mixin_evalf(x: &Expr, n: i64, opts: &EvalfOptions) -> Expr {
    if !x.is_a(Tag::Expr) && x.method_owner(Method::ToMpmath) != "EvalfMixin" {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'evalf'", x.class_name()),
        );
    }
    // for sake of sage that doesn't like evalf(1)
    if n == 1 && x.is_Number() {
        let rv = evalf_with(x, 2, opts);
        let m = crate::rounding::mag(&rv);
        return crate::rounding::round(&rv, Some(1 - m));
    }

    let prec = mlib::dps_to_prec(n);
    let mut options = Options {
        maxprec: Some(prec.max((opts.maxn as f64 * LG10) as i64)),
        chop: opts.chop,
        strict: opts.strict,
        quadosc: opts.quadosc,
        value: None,
        point: None,
        text_subs: opts.text_subs.clone(),
        subs: opts.subs.as_ref().map(|s| s.iter().cloned().collect()),
        cache: HashMap::default(),
        depth: 0,
        mpf_subs: false,
    };
    let result = catch_kind(ErrorKind::NotImplementedError, || {
        evalf_(x, prec + 4, &mut options)
    });
    let result = match result {
        Some(r) => r,
        None => {
            // Fall back to the ordinary evalf
            let v = if options.subs.is_some() {
                // issue 20291
                let e = crate::basic::subs(x, options.subs_args(), false);
                functions::eval_evalf_of(&e, prec)
            } else {
                functions::eval_evalf_of(x, prec)
            };
            let Some(v) = v else { return x.clone() };
            if !v.is_number() {
                return v;
            }
            // If the result is numerical, normalize it
            let r = catch_kind(ErrorKind::NotImplementedError, || {
                evalf_(&v, prec, &mut options)
            });
            match r {
                Some(r) => r,
                // Probably contains symbols or unknown functions
                None => return v,
            }
        }
    };
    let Res::Quad(q) = result else {
        return s::complex_infinity();
    };
    let part = |x: Mpf, acc: Option<Acc>| {
        let acc = acc.unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "'<' not supported between instances of 'NoneType' and 'int'",
            )
        });
        float_new(x, to_prec(acc.min(prec.into()).max(1)), true)
    };
    let re = match q.re {
        Some(re) => part(re, q.re_acc),
        None => s::zero(),
    };
    match q.im {
        Some(im) => {
            let im = part(im, q.im_acc);
            ops::add(&re, &ops::mul(&im, &s::imaginary_unit()))
        }
        None => re,
    }
}

/// `x._evalf(prec)`: `x._eval_evalf(prec)`, or `x` when that is `None`.
pub fn evalf_prec(x: &Expr, prec: i64) -> Expr {
    functions::eval_evalf_of(x, prec).unwrap_or_else(|| x.clone())
}

/// `x._eval_evalf(prec)` (binary precision), or `None`, for the classes
/// that are not applied functions or Lambdas.
pub fn eval_evalf(x: &Expr, prec: i64) -> Option<Expr> {
    match x.method_owner(Method::EvalEvalf) {
        "EvalfMixin" => None,
        "Number" | "NumberSymbol" => Some(float_new(numbers::as_mpf_val(x, prec), prec, true)),
        // Float('inf'), Float('-inf')
        "Infinity" | "NegativeInfinity" | "ImaginaryUnit" => Some(x.clone()),
        // Float(rv, precision=prec) of an mpf already at prec
        "TribonacciConstant" => Some(numbers::float_new(
            numbers::as_mpf_val(x, prec),
            prec,
            false,
        )),
        "Quaternion" => Some(crate::algebras::quaternion::eval_evalf(x, prec)),
        "AssocOp" => Some(assoc_eval_evalf(x, prec)),
        "Mul" => Some(mul_eval_evalf(x, prec)),
        "Pow" => pow_eval_evalf(x, prec),
        "AlgebraicNumber" => {
            let a = crate::polys::algebraicnumber::number(x).expect("an AlgebraicNumber");
            Some(evalf_prec(&a.as_expr(None), prec))
        }
        "ComplexRootOf" => {
            let r = crate::polys::rootoftools::RootOf::of(x).expect("a CRootOf");
            Some(r.eval_evalf(prec))
        }
        "RootSum" => {
            let r = crate::polys::rootoftools::RootSum::of(x).expect("a RootSum");
            Some(r.eval_evalf(prec))
        }
        "Relational" => Some(x.func(x.args().iter().map(|a| evalf_prec(a, prec)).collect())),
        "Set" | "Interval" | "FiniteSet" => Some(crate::sets::eval_evalf(x, prec)),
        "" => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_eval_evalf'", x.class_name()),
        ),
        _ if x.is_a(Tag::GeometryEntity) => {
            Some(crate::geometry::entity::class(x).eval_evalf(x, prec))
        }
        o => not_ported(format!("{o}._eval_evalf")),
    }
}

/// `AssocOp._eval_evalf(self, prec)`: evaluates the parts of a sum or
/// product that are numbers.
fn assoc_eval_evalf(x: &Expr, prec: i64) -> Expr {
    let evalf_args =
        |args: &[Expr]| -> Vec<Expr> { args.iter().map(|a| evalf_prec(a, prec)).collect() };
    if x.is_cls(C::MatMul) || x.is_cls(C::MatAdd) {
        // self.identity is the generic one, which is neither part of
        // as_independent
        let deps = [Pattern::Tag(Tag::Symbol), Pattern::Tag(Tag::AppliedUndef)];
        if !crate::basic::has(x, &deps) {
            // n is self, and n._evalf(prec) comes back here
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        if x.is_cls(C::MatAdd) {
            raise(ErrorKind::TypeError, "Mix of Matrix and Scalar symbols");
        }
        let mut args = vec![evalf_prec(&s::one(), prec)];
        args.extend(evalf_args(x.args()));
        return x.func(args);
    }
    if x.is_Mul() || x.is_Add() {
        let identity = if x.is_Add() { s::zero() } else { s::one() };
        let deps = [Pattern::Tag(Tag::Symbol), Pattern::Tag(Tag::AppliedUndef)];
        let (n, tail) = x.as_independent(&deps, None);
        // if x is an AssocOp Function then the _evalf below will
        // call _eval_evalf (here) so we must break the recursion
        // (no modelled class is one)
        // (a MatMul's or MatAdd's identity is never what as_independent gives)
        let is_identity = |e: &Expr| e.is_cls(identity.cls()) && !x.is_a(Tag::MatrixExpr);
        if !(is_identity(&tail) || is_identity(&n) && (tail.is_Add() || tail.is_Mul())) {
            // here, we have a number so we just call to _evalf with prec;
            // prec is not the same as n, it is the binary precision so
            // that's why we don't call to evalf.
            let n = if is_identity(&n) {
                n
            } else {
                evalf_prec(&n, prec)
            };
            let tail_args = if tail.cls() == x.cls() {
                tail.args().to_vec()
            } else {
                vec![tail]
            };
            let mut args = vec![n];
            args.extend(evalf_args(&tail_args));
            return x.func(args);
        }
    }

    // this is the same as above, but there were no pure-number args to
    // deal with
    x.func(evalf_args(x.args()))
}

/// `Mul._eval_evalf(self, prec)`.
fn mul_eval_evalf(x: &Expr, prec: i64) -> Expr {
    let (c, m) = x.as_coeff_Mul(false);
    let rv = if c.is_cls(C::NegativeOne) {
        if m.is_Mul() {
            ops::neg(&assoc_eval_evalf(&m, prec))
        } else {
            ops::neg(&evalf_prec(&m, prec))
        }
    } else {
        assoc_eval_evalf(x, prec)
    };
    if rv.is_number() {
        return rv.expand(true, &Hints::default());
    }
    rv
}

/// `Pow._eval_evalf(self, prec)`.
fn pow_eval_evalf(x: &Expr, prec: i64) -> Option<Expr> {
    let (base, mut exp) = x.as_base_exp();
    if base.is_cls(C::Exp1) {
        // Use mpmath function associated to class "exp":
        let e = crate::construct::raw(C::Exp, vec![x.arg(1).clone()]);
        return functions::eval_evalf_of(&e, prec);
    }
    let base = evalf_prec(&base, prec);
    if !exp.is_Integer() {
        exp = evalf_prec(&exp, prec);
    }
    if exp.is_negative() == Some(true) && base.is_number() && base.is_extended_real() == Some(false)
    {
        let conj = base.conjugate();
        let norm = evalf_prec(&ops::mul(&base, &conj), prec);
        let base = ops::div(&conj, &norm);
        return Some(
            x.func(vec![base, ops::neg(&exp)])
                .expand(true, &Hints::default()),
        );
    }
    Some(x.func(vec![base, exp]))
}

/// `Add(x, y, evaluate=False)`.
fn add_unevaluated_pair(x: Expr, y: Expr) -> Expr {
    crate::add::add_with(vec![x, y], false)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The short way for a point of an integral and SymPy's own way.
    pub(crate) fn at_point_as_by_substitution() {
        let x = crate::symbol::symbol("x");
        let q = |p: i64, q: i64| Expr::rational(p, q);
        let mut seed = 7u64;
        let mut random = move |below: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let mut seen = 0;
        for i in 0..3000 {
            let by = q(random(41) as i64 - 20, 1 + random(3) as i64);
            let plus = q(random(41) as i64 - 20, 1 + random(4) as i64);
            let arg = match i % 4 {
                0 => ops::mul(&by, &x),
                1 => ops::add(&x, &plus),
                2 => ops::add(&ops::mul(&by, &x), &plus),
                _ => ops::sub(&plus, &x),
            };
            if arg.is_number() {
                continue;
            }
            let f = [C::Cot, C::Sec, C::Csc][random(3) as usize];
            let f = functions::call(f, vec![arg]);
            // (few bits, as at the ends of an interval, and many)
            let size = 1 + random(29);
            let man = Int::from(1 + 2 * random(1 << size) as i64);
            let man = if random(2) == 0 { man } else { -man };
            let man = if random(3) == 0 {
                man
            } else {
                &(&man << 170) + &Int::from(random(1 << 30) as i64)
            };
            let bits = mlib::bitcount(&man);
            let value = mlib::from_man_exp(&man, -bits - random(20) as i64 + 6, 400, RND);
            let known = 53 + random(300) as i64;
            let at = float_new(value, known, true);
            let options = Options {
                subs: Some([(x.clone(), at.clone())].into_iter().collect()),
                mpf_subs: true,
                point: at.as_float().map(|(value, _)| Point {
                    symbol: x.clone(),
                    value: value.clone(),
                    prec: None,
                }),
                ..Options::default()
            };
            let prec = 20 + random(400) as i64;
            let Some(short) = at_point(&f, prec, &options) else {
                continue;
            };
            seen += 1;
            let long = by_substitution(&f, prec, &options).unpack();
            assert_eq!(
                (Some(&short), None),
                (long.re.as_ref(), long.im.as_ref()),
                "{f:?} at {at:?}, {prec} bits"
            );
            assert_eq!(long.re_acc, Some(prec.into()));
        }
        assert!(seen > 1500, "{seen}");
    }
}
