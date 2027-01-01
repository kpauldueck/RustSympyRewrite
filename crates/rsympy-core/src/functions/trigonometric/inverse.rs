//! `InverseTrigonometricFunction`: `asin`, `acos`, `atan`, `acot`, `asec`
//! and `acsc` (`atan2` is in the parent module).

use std::sync::LazyLock;

use super::*;
use crate::exprtools::py_lt;

/// The head of `asin`, `acos`, `atan`, `acot`, `asec` or `acsc`.
pub struct InverseHead(pub C);

impl Head for InverseHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        match self.0 {
            C::Asin => asin_eval(arg),
            C::Acos => acos_eval(arg),
            C::Atan => atan_eval(arg),
            C::Acot => acot_eval(arg),
            C::Asec => asec_eval(arg),
            _ => acsc_eval(arg),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex)
        }
        let x = e.arg(0);
        let one = s::one();
        match self.0 {
            C::Asin => &one / sqrt(&(&one - sq(x))),
            C::Acos => int(-1) / sqrt(&(&one - sq(x))),
            C::Atan => &one / (&one + sq(x)),
            C::Acot => int(-1) / (&one + sq(x)),
            C::Asec => &one / (sq(x) * sqrt(&(&one - &one / sq(x)))),
            _ => int(-1) / (sq(x) * sqrt(&(&one - &one / sq(x)))),
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(match self.0 {
            C::Asin => C::Sin,
            C::Acos => C::Cos,
            C::Atan => C::Tan,
            C::Acot => C::Cot,
            C::Asec => C::Sec,
            _ => C::Csc,
        })
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some(
                "asin._eval_is_rational"
                | "acos._eval_is_rational"
                | "atan._eval_is_rational"
                | "acot._eval_is_rational",
            ) => {
                let v = one_arg(self.0, x);
                if v.is_cls(self.0) {
                    yes(v.arg(0).is_rational()).then_some(false)
                } else {
                    v.is_rational()
                }
            }
            Some("asin._eval_is_positive") => and(between_minus_one_and_one(x), || x.is_positive()),
            Some("asin._eval_is_negative") => and(between_minus_one_and_one(x), || x.is_negative()),
            Some(
                "asin._eval_is_extended_real"
                | "acos._eval_is_extended_real"
                | "acos._eval_is_nonnegative",
            ) => between_minus_one_and_one(x),
            Some("atan._eval_is_positive") => x.is_extended_positive(),
            Some("atan._eval_is_nonnegative") => x.is_extended_nonnegative(),
            Some("atan._eval_is_zero") => x.is_zero(),
            Some("atan._eval_is_real" | "acot._eval_is_extended_real") => x.is_extended_real(),
            Some("acot._eval_is_positive") => x.is_nonnegative(),
            Some("acot._eval_is_negative") => x.is_negative(),
            Some("asec._eval_is_extended_real") => {
                if x.is_extended_real() == Some(false) {
                    return Some(false);
                }
                crate::assume::fuzzy_or([
                    (x - 1).is_nonnegative(),
                    (-x - s::one()).is_nonnegative(),
                ])
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        if self.0 != C::Acos {
            return crate::functions::expr_eval_conjugate(e);
        }
        // acos._eval_conjugate
        let z = e.arg(0);
        let r = one_arg(C::Acos, &conjugate(z));
        let real = z.is_extended_real();
        (real == Some(false)
            || yes(real) && yes((z + 1).is_nonnegative()) && yes((z - 1).is_nonpositive()))
        .then_some(r)
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::inverse_nseries;
        leading_term = series::inverse_leading_term;
        aseries_to = series::inverse_aseries;
    }
}

/// `a and b` on fuzzy booleans.
fn and(a: Option<bool>, b: impl FnOnce() -> Option<bool>) -> Option<bool> {
    if yes(a) { b() } else { a }
}

/// `asin._eval_is_extended_real` and `acos._eval_is_extended_real`.
fn between_minus_one_and_one(x: &Expr) -> Option<bool> {
    and(x.is_extended_real(), || {
        (s::one() - ops::abs(x)).is_nonnegative()
    })
}

// ---------------------------------------------------------------------------
// the tables of special values

type Table = LazyLock<Vec<(Expr, Expr)>>;

/// `table[arg]`.
fn lookup(table: &Table, arg: &Expr) -> Option<Expr> {
    table.iter().find(|(k, _)| k == arg).map(|(_, v)| v.clone())
}

/// `{k: pi*p/q}`; a key listed twice has the same value.
fn table<const N: usize>(rows: impl FnOnce() -> [(Expr, i64, i64); N]) -> Vec<(Expr, Expr)> {
    crate::ctx::with_evaluate(true, || {
        rows()
            .into_iter()
            .map(|(k, p, q)| (k, pi_times(p, q)))
            .collect()
    })
}

fn root(n: i64) -> Expr {
    sqrt(&int(n))
}

/// `InverseTrigonometricFunction._asin_table()`.
static ASIN_TABLE: Table = LazyLock::new(|| {
    table(|| {
        let (r2, r3, r5, r6, r8) = (root(2), root(3), root(5), root(6), root(8));
        let (one, half) = (s::one(), s::half());
        // Only keys with could_extract_minus_sign() == False
        // are actually needed.
        [
            (&r3 / 2, 1, 3),
            (&r2 / 2, 1, 4),
            (&one / &r2, 1, 4),
            (sqrt(&((int(5) - &r5) / 8)), 1, 5),
            (&r2 * sqrt(&(int(5) - &r5)) / 4, 1, 5),
            (sqrt(&((int(5) + &r5) / 8)), 2, 5),
            (&r2 * sqrt(&(int(5) + &r5)) / 4, 2, 5),
            (half.clone(), 1, 6),
            (sqrt(&(int(2) - &r2)) / 2, 1, 8),
            (sqrt(&(&half - &r2 / 4)), 1, 8),
            (sqrt(&(int(2) + &r2)) / 2, 3, 8),
            (sqrt(&(&half + &r2 / 4)), 3, 8),
            ((&r5 - 1) / 4, 1, 10),
            ((&one - &r5) / 4, -1, 10),
            ((&r5 + 1) / 4, 3, 10),
            (&r6 / 4 - &r2 / 4, 1, 12),
            (-&r6 / 4 + &r2 / 4, -1, 12),
            ((&r3 - 1) / &r8, 1, 12),
            ((&one - &r3) / &r8, -1, 12),
            (&r6 / 4 + &r2 / 4, 5, 12),
            ((&one + &r3) / &r8, 5, 12),
        ]
    })
});

/// `InverseTrigonometricFunction._atan_table()`.
static ATAN_TABLE: Table = LazyLock::new(|| {
    table(|| {
        let (r2, r3, r5) = (root(2), root(3), root(5));
        let (one, two) = (s::one(), int(2));
        // Only keys with could_extract_minus_sign() == False
        // are actually needed.
        [
            (&r3 / 3, 1, 6),
            (&one / &r3, 1, 6),
            (r3.clone(), 1, 3),
            (&r2 - 1, 1, 8),
            (&one - &r2, -1, 8),
            (&one + &r2, 3, 8),
            (sqrt(&(int(5) - &two * &r5)), 1, 5),
            (sqrt(&(int(5) + &two * &r5)), 2, 5),
            (sqrt(&(&one - &two * &r5 / 5)), 1, 10),
            (sqrt(&(&one + &two * &r5 / 5)), 3, 10),
            (&two - &r3, 1, 12),
            (int(-2) + &r3, -1, 12),
            (&two + &r3, 5, 12),
        ]
    })
});

/// `InverseTrigonometricFunction._acsc_table()`.
static ACSC_TABLE: Table = LazyLock::new(|| {
    table(|| {
        let (r2, r3, r5, r6) = (root(2), root(3), root(5), root(6));
        let (one, two, four) = (s::one(), int(2), int(4));
        let e58 = Expr::rational(5, 8);
        // Keys for which could_extract_minus_sign()
        // will obviously return True are omitted.
        [
            (&two * &r3 / 3, 1, 3),
            (r2.clone(), 1, 4),
            (sqrt(&(&two + &two * &r5 / 5)), 1, 5),
            (&one / sqrt(&(&e58 - &r5 / 8)), 1, 5),
            (sqrt(&(&two - &two * &r5 / 5)), 2, 5),
            (&one / sqrt(&(&e58 + &r5 / 8)), 2, 5),
            (two.clone(), 1, 6),
            (sqrt(&(&four + &two * &r2)), 1, 8),
            (&two / sqrt(&(&two - &r2)), 1, 8),
            (sqrt(&(&four - &two * &r2)), 3, 8),
            (&two / sqrt(&(&two + &r2)), 3, 8),
            (&one + &r5, 1, 10),
            (&r5 - 1, 3, 10),
            (-(&r5 - 1), -3, 10),
            (&r6 + &r2, 1, 12),
            (&r6 - &r2, 5, 12),
            (-(&r6 - &r2), -5, 12),
        ]
    })
});

// ---------------------------------------------------------------------------
// eval

/// The value of `f(arg)` for a singleton `arg`: `values` are those at nan,
/// oo, -oo, 0, 1 and -1.
fn at_number(arg: &Expr, values: [fn() -> Expr; 6]) -> Option<Expr> {
    if !arg.is_Number() {
        return None;
    }
    let i = match arg.cls() {
        C::NaN => 0,
        C::Infinity => 1,
        C::NegativeInfinity => 2,
        _ if yes(arg.is_zero()) => 3,
        C::One => 4,
        C::NegativeOne => 5,
        _ => return None,
    };
    Some(values[i]())
}

/// `ang`, restricted to [-pi/2, pi/2] by the symmetry of `sin` and `csc`.
fn restrict_sin(ang: &Expr) -> Expr {
    let pi = s::pi();
    let half_pi = pi_times(1, 2);
    let mut ang = ops::rem(ang, &(int(2) * &pi)); // restrict to [0,2*pi)
    if py_gt(&ang, &pi) {
        // restrict to (-pi,pi]
        ang = &pi - ang;
    }
    // restrict to [-pi/2,pi/2]
    if py_gt(&ang, &half_pi) {
        ang = &pi - ang;
    }
    if py_lt(&ang, &-&half_pi) {
        ang = -&pi - ang;
    }
    ang
}

/// `ang`, restricted to [0, pi] by the symmetry of `cos` and `sec`.
fn restrict_cos(ang: &Expr) -> Expr {
    let pi = s::pi();
    let two_pi = int(2) * &pi;
    let ang = ops::rem(ang, &two_pi); // restrict to [0,2*pi)
    if py_gt(&ang, &pi) { two_pi - ang } else { ang }
}

/// `if ang > pi/2: ang -= pi`.
fn restrict_tan(ang: Expr) -> Expr {
    if py_gt(&ang, &pi_times(1, 2)) {
        ang - s::pi()
    } else {
        ang
    }
}

/// The argument of `arg` if it is a comparable angle in `cls(angle)`.
fn angle(arg: &Expr, cls: C) -> Option<&Expr> {
    (arg.is_cls(cls) && arg.arg(0).is_comparable()).then(|| arg.arg(0))
}

fn i_oo() -> Expr {
    s::infinity() * s::imaginary_unit()
}

fn minus_i_oo() -> Expr {
    s::negative_infinity() * s::imaginary_unit()
}

/// `asin.eval(arg)`.
fn asin_eval(arg: &Expr) -> Option<Expr> {
    let values: [fn() -> Expr; 6] = [
        s::nan,
        minus_i_oo,
        i_oo,
        s::zero,
        || pi_times(1, 2),
        || pi_times(-1, 2),
    ];
    if let Some(v) = at_number(arg, values) {
        return Some(v);
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::complex_infinity());
    }
    if arg.could_extract_minus_sign() {
        return Some(-one_arg(C::Asin, &-arg));
    }
    if arg.is_number()
        && let Some(v) = lookup(&ASIN_TABLE, arg)
    {
        return Some(v);
    }
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(s::imaginary_unit() * one_arg(C::Asinh, &i_coeff));
    }
    if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    if let Some(ang) = angle(arg, C::Sin) {
        return Some(restrict_sin(ang));
    }
    // acos(x) + asin(x) = pi/2
    angle(arg, C::Cos).map(|_| pi_times(1, 2) - one_arg(C::Acos, arg))
}

/// `(narg, minus)`: the factor of a product `-1*narg`, or `arg` itself.
fn strip_minus(arg: &Expr) -> (&Expr, bool) {
    if arg.is_Mul() && arg.args().len() == 2 && arg.arg(0).is_cls(C::NegativeOne) {
        (arg.arg(1), true)
    } else {
        (arg, false)
    }
}

/// `acos.eval(arg)`.
fn acos_eval(arg: &Expr) -> Option<Expr> {
    let values: [fn() -> Expr; 6] = [s::nan, i_oo, minus_i_oo, || pi_times(1, 2), s::zero, s::pi];
    if let Some(v) = at_number(arg, values) {
        return Some(v);
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::complex_infinity());
    }
    let half_pi = pi_times(1, 2);
    if arg.is_number() {
        if let Some(v) = lookup(&ASIN_TABLE, arg) {
            return Some(half_pi - v);
        } else if let Some(v) = lookup(&ASIN_TABLE, &-arg) {
            return Some(half_pi + v);
        }
    }
    if imaginary_unit_as_coefficient(arg).is_some() {
        return Some(half_pi - one_arg(C::Asin, arg));
    }
    let (narg, minus) = strip_minus(arg);
    if let Some(ang) = angle(narg, C::Cos) {
        // acos(cos(x)) = x or acos(-cos(x)) = pi - x
        return Some(if minus {
            restrict_cos(&(s::pi() - ang))
        } else {
            restrict_cos(ang)
        });
    }
    // acos(x) + asin(x) = pi/2
    angle(narg, C::Sin)?;
    let v = one_arg(C::Asin, narg);
    Some(if minus { half_pi + v } else { half_pi - v })
}

/// `atan.eval(arg)`.
fn atan_eval(arg: &Expr) -> Option<Expr> {
    let values: [fn() -> Expr; 6] = [
        s::nan,
        || pi_times(1, 2),
        || pi_times(-1, 2),
        s::zero,
        || pi_times(1, 4),
        || pi_times(-1, 4),
    ];
    if let Some(v) = at_number(arg, values) {
        return Some(v);
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(crate::accumbounds::half_turn());
    }
    if arg.could_extract_minus_sign() {
        return Some(-atan(&-arg));
    }
    if arg.is_number()
        && let Some(v) = lookup(&ATAN_TABLE, arg)
    {
        return Some(v);
    }
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(s::imaginary_unit() * one_arg(C::Atanh, &i_coeff));
    }
    if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    if let Some(ang) = angle(arg, C::Tan) {
        return Some(restrict_tan(ops::rem(ang, &s::pi())));
    }
    // atan(x) + acot(x) = pi/2
    angle(arg, C::Cot).map(|_| restrict_tan(pi_times(1, 2) - one_arg(C::Acot, arg)))
}

/// `acot.eval(arg)`.
fn acot_eval(arg: &Expr) -> Option<Expr> {
    let values: [fn() -> Expr; 6] = [
        s::nan,
        s::zero,
        s::zero,
        || pi_times(1, 2),
        || pi_times(1, 4),
        || pi_times(-1, 4),
    ];
    if let Some(v) = at_number(arg, values) {
        return Some(v);
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::zero());
    }
    if arg.could_extract_minus_sign() {
        return Some(-one_arg(C::Acot, &-arg));
    }
    if arg.is_number()
        && let Some(v) = lookup(&ATAN_TABLE, arg)
    {
        return Some(restrict_tan(pi_times(1, 2) - v));
    }
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(-s::imaginary_unit() * one_arg(C::Acoth, &i_coeff));
    }
    if yes(arg.is_zero()) {
        return Some(pi_times(1, 2));
    }
    if let Some(ang) = angle(arg, C::Cot) {
        return Some(restrict_tan(ops::rem(ang, &s::pi())));
    }
    // atan(x) + acot(x) = pi/2
    angle(arg, C::Tan).map(|_| restrict_tan(pi_times(1, 2) - atan(arg)))
}

/// `arg in [S.Infinity, S.NegativeInfinity, S.ComplexInfinity]`.
fn is_infinity(arg: &Expr) -> bool {
    matches!(
        arg.cls(),
        C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    )
}

/// `asec.eval(arg)`.
fn asec_eval(arg: &Expr) -> Option<Expr> {
    if yes(arg.is_zero()) {
        return Some(s::complex_infinity());
    }
    match arg.cls() {
        C::NaN => return Some(s::nan()),
        C::One => return Some(s::zero()),
        C::NegativeOne => return Some(s::pi()),
        _ => {}
    }
    let half_pi = pi_times(1, 2);
    if is_infinity(arg) {
        return Some(half_pi);
    }
    if arg.is_number() {
        if let Some(v) = lookup(&ACSC_TABLE, arg) {
            return Some(half_pi - v);
        } else if let Some(v) = lookup(&ACSC_TABLE, &-arg) {
            return Some(half_pi + v);
        }
    }
    if yes(arg.is_infinite()) {
        return Some(half_pi);
    }
    let (narg, minus) = strip_minus(arg);
    if let Some(ang) = angle(narg, C::Sec) {
        // asec(sec(x)) = x or asec(-sec(x)) = pi - x
        return Some(if minus {
            restrict_cos(&(s::pi() - ang))
        } else {
            restrict_cos(ang)
        });
    }
    // asec(x) + acsc(x) = pi/2; SymPy drops the sign of asec(-csc(x)): its
    // `if minus:` branch lacks the `return`
    angle(narg, C::Csc).map(|_| {
        let other = one_arg(C::Acsc, narg);
        if minus && rsympy_num::fixes::on() {
            half_pi + other
        } else {
            half_pi - other
        }
    })
}

/// `acsc.eval(arg)`.
fn acsc_eval(arg: &Expr) -> Option<Expr> {
    if yes(arg.is_zero()) {
        return Some(s::complex_infinity());
    }
    match arg.cls() {
        C::NaN => return Some(s::nan()),
        C::One => return Some(pi_times(1, 2)),
        C::NegativeOne => return Some(pi_times(-1, 2)),
        _ => {}
    }
    if is_infinity(arg) {
        return Some(s::zero());
    }
    if arg.could_extract_minus_sign() {
        return Some(-one_arg(C::Acsc, &-arg));
    }
    if yes(arg.is_infinite()) {
        return Some(s::zero());
    }
    if arg.is_number()
        && let Some(v) = lookup(&ACSC_TABLE, arg)
    {
        return Some(v);
    }
    if let Some(ang) = angle(arg, C::Csc) {
        return Some(restrict_sin(ang));
    }
    // asec(x) + acsc(x) = pi/2
    angle(arg, C::Sec).map(|_| pi_times(1, 2) - one_arg(C::Asec, arg))
}
