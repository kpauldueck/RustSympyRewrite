//! `sympy.core.random`'s numerical checks (`random_complex_number`,
//! `verify_numerically`, `test_derivative_numerically`), with
//! `Derivative.doit_numerically` and `sympy.core.numbers.comp`.
//!
//! The numbers come from the generator that all of SymPy shares
//! ([`crate::ctx::with_nt`]), drawn in SymPy's order.

use rsympy_mpf::ctx as mp;
use rsympy_mpf::prec_to_dps;
use rsympy_mpf::pynum::{self, N};

use crate::basic::{self, SubsArgs};
use crate::error::{ErrorKind, raise};
use crate::evalf::{evalf, from_mpmath, pure_complex};
use crate::expr::Expr;
use crate::functions::call;
use crate::functions::special::mpmath_args;
use crate::generated::ClassId as C;
use crate::numbers::{self, float_from_f64, s};
use crate::ops;

/// The rectangle `b <= Im z <= d, a <= Re z <= c` the numbers are from.
/// Sides that are Python's numbers are Floats here.
#[derive(Clone, Debug)]
pub struct Rect {
    pub a: Expr,
    pub b: Expr,
    pub c: Expr,
    pub d: Expr,
}

impl Default for Rect {
    /// `a=2, b=-1, c=3, d=1`.
    fn default() -> Rect {
        Rect {
            a: float_from_f64(2.0),
            b: float_from_f64(-1.0),
            c: float_from_f64(3.0),
            d: float_from_f64(1.0),
        }
    }
}

/// `rng.uniform(a, b)`.
fn uniform(a: &Expr, b: &Expr) -> Expr {
    let r = crate::ctx::with_nt(|nt| nt.rng.random());
    a + (b - a) * float_from_f64(r)
}

/// `random_complex_number(a, b, c, d)`, without `rational`.
pub fn random_complex_number(r: &Rect) -> Expr {
    let re = uniform(&r.a, &r.c);
    let im = uniform(&r.b, &r.d);
    re + s::imaginary_unit() * im
}

/// `verify_numerically(f, g, z, tol, a, b, c, d)`; `None` for `z` tests
/// all symbols.
pub fn verify_numerically(f: &Expr, g: &Expr, z: Option<&[Expr]>, tol: &Tol, r: &Rect) -> Answer {
    let z = z.map_or_else(
        || {
            // a set in SymPy, whose order depends on the process
            let mut z = f.free_symbols();
            for x in g.free_symbols() {
                if !z.contains(&x) {
                    z.push(x);
                }
            }
            z
        },
        <[Expr]>::to_vec,
    );
    let reps: Vec<(Expr, Expr)> = z
        .into_iter()
        .map(|x| (x, random_complex_number(r)))
        .collect();
    let at = |e: &Expr| evalf(&basic::subs(e, SubsArgs::Sequence(reps.clone()), false), 15);
    let z1 = at(f);
    comp(&z1, &at(g), tol)
}

/// `test_derivative_numerically(f, z, tol, a, b, c, d)`.
pub fn test_derivative_numerically(f: &Expr, z: &Expr, tol: &Tol, r: &Rect) -> Answer {
    let z0 = random_complex_number(r);
    let f1 = f.diff(z).subs(z, &z0);
    let f2 = doit_numerically(
        &crate::derivative::derivative(f, std::slice::from_ref(z)),
        &z0,
    );
    comp(&evalf(&f1, 15), &evalf(&f2, 15), tol)
}

/// `Derivative.doit_numerically(z0)` at mpmath's default precision.
pub fn doit_numerically(d: &Expr, z0: &Expr) -> Expr {
    let free = d.free_symbols();
    if free.len() != 1 || crate::derivative::variables(d).len() != 1 {
        raise(
            ErrorKind::NotImplementedError,
            "partials and higher order derivatives",
        );
    }
    let (f, z) = (d.arg(0), &free[0]);
    let eval = |x: &N| -> N {
        let prec = mp::prec();
        let f0 = f.subs(z, &from_mpmath(&x.value(), prec));
        let f0 = evalf(&f0, prec_to_dps(prec));
        mpmath_args(&[f0], prec).remove(0)
    };
    // mpmath.diff(eval, z0): one central step
    const PREC: i64 = 53;
    const ADDPREC: i64 = 10;
    let x = mpmath_args(std::slice::from_ref(z0), PREC).remove(0);
    let v = mp::workprec((PREC + 2 * ADDPREC) * 2, || {
        let h = pynum::ldexp(&pynum::one(), -PREC - ADDPREC);
        let below = eval(&(&x - &h));
        let above = eval(&(&x + &h));
        (above - below) / (N::from(2) * h)
    });
    mp::workprec(PREC, || from_mpmath(&v.pos().value(), PREC))
}

/// The tolerance of [`comp`].
#[derive(Clone, Debug)]
pub enum Tol {
    /// `None`: to the precision of the less precise number.
    Precision,
    /// `''`: the numbers print alike.
    Text,
    /// A number (nonzero).
    Number(Expr),
}

/// The answer of [`comp`], which is a Python `bool` or a SymPy one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Python(bool),
    Sympy(bool),
}

impl Answer {
    /// `bool(self)`.
    pub fn truthy(self) -> bool {
        let (Answer::Python(b) | Answer::Sympy(b)) = self;
        b
    }
}

impl From<Answer> for Expr {
    /// `sympify(answer)`.
    fn from(a: Answer) -> Expr {
        if a.truthy() { s::true_() } else { s::false_() }
    }
}

/// `comp(z1, z2, tol)` for two SymPy objects.
pub fn comp(z1: &Expr, z2: &Expr, tol: &Tol) -> Answer {
    let (z1, z2) = if z1.truthy() { (z1, z2) } else { (z2, z1) };
    if !z1.truthy() {
        return Answer::Python(true);
    }
    match tol {
        Tol::Text => Answer::Python(z1.to_string() == z2.to_string()),
        Tol::Precision => Answer::Python(comp_precision(z1, z2)),
        Tol::Number(tol) => {
            let diff = call(C::Abs, vec![ops::sub(z1, z2)]);
            let az1 = call(C::Abs, vec![z1.clone()]);
            let close = if z2.truthy() && ops::gt(&az1, &s::one()).truthy() {
                ops::le(&(diff / az1), tol)
            } else {
                ops::le(&diff, tol)
            };
            Answer::Sympy(close.truthy())
        }
    }
}

/// [`comp`] with `tol=None`.
fn comp_precision(z1: &Expr, z2: &Expr) -> bool {
    let (mut a, mut b) = (z1.clone(), z2.clone());
    if !(a.is_number() && b.is_number()) {
        raise(ErrorKind::ValueError, "expecting 2 numbers");
    }
    let precs = |e: &Expr| -> Option<i64> {
        e.atoms_where(|x| x.is_Float())
            .iter()
            .filter_map(|x| x.as_float().map(|(_, p)| p))
            .min()
    };
    let (mut fa, mut fb) = (precs(&a), precs(&b));
    if fa.is_none() && fb.is_none() {
        // no floats -- compare exactly
        return numbers::py_eq(&a, &b);
    }
    // get a to be pure_complex
    let mut ca = None;
    for _ in 0..2 {
        ca = pure_complex(&a, true);
        if ca.is_none() {
            if let Some(p) = fa {
                a = evalf(&a, prec_to_dps(p));
                ca = pure_complex(&a, true);
                break;
            }
            std::mem::swap(&mut fa, &mut fb);
            std::mem::swap(&mut a, &mut b);
        }
    }
    let mut cb = pure_complex(&b, false);
    if cb.is_none()
        && let Some(p) = fb
    {
        b = evalf(&b, prec_to_dps(p));
        cb = pure_complex(&b, true);
    }
    if let (Some(ca), Some(cb)) = (&ca, &cb)
        && (ca.1.truthy() || cb.1.truthy())
    {
        return [(&ca.0, &cb.0), (&ca.1, &cb.1)]
            .iter()
            .all(|(i, j)| comp(i, j, &Tol::Precision).truthy());
    }
    // (Number._prec is -1)
    let prec_of = |x: &Expr| match x.as_float() {
        Some((_, p)) => Some(p),
        None => x.is_Number().then_some(-1),
    };
    let Some(pa) = prec_of(&a) else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", a.class_name()),
        )
    };
    let prec = prec_of(&b).map_or(pa, |pb| pa.min(pb));
    let tol = crate::power::pow(&Expr::integer(10), &Expr::integer(prec_to_dps(prec)));
    let d = call(C::Abs, vec![ops::sub(&a, &b)]) * tol;
    crate::rounding::expr_int(&d) <= rsympy_num::Int::from(5)
}
