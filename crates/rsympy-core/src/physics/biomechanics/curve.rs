//! `sympy.physics.biomechanics.curve`: the characteristic curves of
//! musculotendons. Each is a `Function` of a length, velocity or force and
//! its constants, with the formula in `doit`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::exponential::argument_index_error;
use crate::functions::{FunctionClass, Head, HintValue, Hints, exp, log};
use crate::generated::ClassId as C;
use crate::numbers::{float_from_str, s};
use crate::ops::pow;

/// `UnevaluatedExpr(x)`.
fn unevaluated(x: Expr) -> Expr {
    let class = crate::testing::class_by_name("UnevaluatedExpr")
        .unwrap_or_else(|| not_ported("calling sympy.core.expr.UnevaluatedExpr"));
    crate::construct::raw(class, vec![x])
}

fn sinh(x: &Expr) -> Expr {
    crate::functions::call(C::Sinh, vec![x.clone()])
}

fn cosh(x: &Expr) -> Expr {
    crate::functions::call(C::Cosh, vec![x.clone()])
}

fn sqrt(x: &Expr) -> Expr {
    crate::functions::misc::sqrt(x, None)
}

/// `x**n`.
fn power(x: &Expr, n: i64) -> Expr {
    pow(x, &Expr::integer(n))
}

/// The head of the curve classes.
pub struct CurveHead(C);

static HEADS: [CurveHead; 8] = [
    CurveHead(C::CharacteristicCurveFunction),
    CurveHead(C::TendonForceLengthDeGroote2016),
    CurveHead(C::TendonForceLengthInverseDeGroote2016),
    CurveHead(C::FiberForceLengthPassiveDeGroote2016),
    CurveHead(C::FiberForceLengthPassiveInverseDeGroote2016),
    CurveHead(C::FiberForceLengthActiveDeGroote2016),
    CurveHead(C::FiberForceVelocityDeGroote2016),
    CurveHead(C::FiberForceVelocityInverseDeGroote2016),
];

/// The head of a class, if it is a curve.
pub fn head(cls: C) -> Option<&'static dyn Head> {
    HEADS.iter().find(|h| h.0 == cls).map(|h| h as &dyn Head)
}

/// Whether `cls` is a curve that can be instantiated.
pub fn is_curve(cls: C) -> bool {
    HEADS[1..].iter().any(|h| h.0 == cls)
}

/// The name of the first parameter of `cls`'s methods.
pub fn parameter(cls: C) -> &'static str {
    match cls {
        C::TendonForceLengthDeGroote2016 => "l_T_tilde",
        C::TendonForceLengthInverseDeGroote2016 => "fl_T",
        C::FiberForceLengthPassiveInverseDeGroote2016 => "fl_M_pas",
        C::FiberForceVelocityDeGroote2016 => "v_M_tilde",
        C::FiberForceVelocityInverseDeGroote2016 => "fv_M",
        _ => "l_M_tilde",
    }
}

/// The constants of `cls.with_defaults`.
fn defaults(cls: C) -> &'static [&'static str] {
    match cls {
        C::TendonForceLengthDeGroote2016 | C::TendonForceLengthInverseDeGroote2016 => {
            &["0.2", "0.995", "0.25", "33.93669377311689"]
        }
        C::FiberForceLengthPassiveDeGroote2016 | C::FiberForceLengthPassiveInverseDeGroote2016 => {
            &["0.6", "4.0"]
        }
        C::FiberForceLengthActiveDeGroote2016 => &[
            "0.814", "1.06", "0.162", "0.0633", "0.433", "0.717", "-0.0299", "0.2", "0.1", "1.0",
            "0.354", "0.0",
        ],
        C::FiberForceVelocityDeGroote2016 | C::FiberForceVelocityInverseDeGroote2016 => {
            &["-0.318", "-8.149", "-0.374", "0.886"]
        }
        _ => unreachable!("only curves have defaults"),
    }
}

/// `cls.with_defaults(x)`.
pub fn with_defaults(cls: C, x: &Expr) -> Expr {
    let constants = defaults(cls).iter().map(|c| float_from_str(c, None, None));
    crate::functions::call(cls, [x.clone()].into_iter().chain(constants).collect())
}

/// The number of constants after the first argument.
pub fn number_of_constants(cls: C) -> usize {
    defaults(cls).len()
}

/// `self.doit(deep=deep, evaluate=evaluate, **hints)`.
pub fn doit(e: &Expr, deep: bool, evaluate: bool, hints: &Hints) -> Expr {
    let args: Vec<Expr> = if deep {
        let mut hints = hints.clone();
        hints.set("evaluate", HintValue::Bool(evaluate));
        hints.set("deep", HintValue::Bool(deep));
        e.args().iter().map(|a| a.doit(&hints)).collect()
    } else {
        e.args().to_vec()
    };
    formula(e.cls(), &args, evaluate)
}

/// The formula at the end of each `doit`.
fn formula(cls: C, args: &[Expr], evaluate: bool) -> Expr {
    let u = |x: Expr| if evaluate { x } else { unevaluated(x) };
    let x = &args[0];
    let c = &args[1..];
    match cls {
        C::TendonForceLengthDeGroote2016 => &c[0] * exp(&(&c[3] * u(x - &c[1]))) - &c[2],
        C::TendonForceLengthInverseDeGroote2016 => log(&u((x + &c[2]) / &c[0])) / &c[3] + &c[1],
        C::FiberForceLengthPassiveDeGroote2016 => {
            (exp(&(&c[1] * u(x - 1) / &c[0])) - 1) / (exp(&c[1]) - 1)
        }
        C::FiberForceLengthPassiveInverseDeGroote2016 => {
            &c[0] * log(&(u(x * (exp(&c[1]) - 1)) + 1)) / &c[1] + 1
        }
        C::FiberForceLengthActiveDeGroote2016 => {
            let term = |k: usize| {
                let inner = u(x - &c[k + 1]) / (&c[k + 2] + &c[k + 3] * x);
                &c[k] * exp(&(-power(&inner, 2) / 2))
            };
            term(0) + term(4) + term(8)
        }
        C::FiberForceVelocityDeGroote2016 => {
            let inner = &c[1] * x + &c[2];
            &c[0] * log(&(&inner + sqrt(&(power(&u(inner.clone()), 2) + 1)))) + &c[3]
        }
        C::FiberForceVelocityInverseDeGroote2016 => (sinh(&(u(x - &c[3]) / &c[0])) - &c[2]) / &c[1],
        _ => unreachable!("only curves have a formula"),
    }
}

/// `TendonForceLengthDeGroote2016.fdiff`.
fn fl_t_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, c1, c2, c3] = e.args() else {
        unreachable!("five arguments")
    };
    let _ = c2;
    let ex = || exp(&(c3 * unevaluated(x - c1)));
    match argindex {
        1 => c0 * c3 * ex(),
        2 => ex(),
        3 => -c0 * c3 * ex(),
        4 => s::negative_one(),
        5 => c0 * (x - c1) * ex(),
        _ => argument_index_error(e, argindex),
    }
}

/// `TendonForceLengthInverseDeGroote2016.fdiff`.
fn fl_t_inverse_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, _, c2, c3] = e.args() else {
        unreachable!("five arguments")
    };
    match argindex {
        1 | 4 => s::one() / (c3 * (x + c2)),
        2 => s::negative_one() / (c0 * c3),
        3 => s::one(),
        5 => -log(&unevaluated((x + c2) / c0)) / power(c3, 2),
        _ => argument_index_error(e, argindex),
    }
}

/// `FiberForceLengthPassiveDeGroote2016.fdiff`.
fn fl_m_pas_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, c1] = e.args() else {
        unreachable!("three arguments")
    };
    let u = || unevaluated(x - 1);
    let ex = || exp(&(c1 * u() / c0));
    let below = || exp(c1) - 1;
    match argindex {
        1 => c1 * ex() / (c0 * below()),
        2 => -c1 * ex() * u() / (power(c0, 2) * below()),
        3 => {
            -exp(c1) * (s::negative_one() + ex()) / power(&below(), 2)
                + ex() * (x - 1) / (c0 * below())
        }
        _ => argument_index_error(e, argindex),
    }
}

/// `FiberForceLengthPassiveInverseDeGroote2016.fdiff`.
fn fl_m_pas_inverse_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, c1] = e.args() else {
        unreachable!("three arguments")
    };
    let inner = || x * (exp(c1) - 1) + 1;
    match argindex {
        1 => c0 * (exp(c1) - 1) / (c1 * inner()),
        2 => log(&inner()) / c1,
        3 => c0 * x * exp(c1) / (c1 * inner()) - c0 * log(&inner()) / power(c1, 2),
        _ => argument_index_error(e, argindex),
    }
}

/// `FiberForceLengthActiveDeGroote2016.fdiff`: the three terms have the
/// same derivatives, each by its own four constants.
fn fl_m_act_fdiff(e: &Expr, argindex: usize) -> Expr {
    let x = &e.args()[0];
    let c = &e.args()[1..];
    let below = |k: usize| &c[k + 2] + &c[k + 3] * x;
    let gauss =
        |k: usize| exp(&(-power(&(x - &c[k + 1]), 2) / (Expr::integer(2) * power(&below(k), 2))));
    if argindex == 1 {
        let term = |k: usize| {
            &c[k]
                * (&c[k + 3] * power(&(x - &c[k + 1]), 2) / power(&below(k), 3)
                    + (&c[k + 1] - x) / power(&below(k), 2))
                * gauss(k)
        };
        return term(0) + term(4) + term(8);
    }
    if !(2..=13).contains(&argindex) {
        argument_index_error(e, argindex);
    }
    let k = (argindex - 2) / 4 * 4;
    let shift = || x - &c[k + 1];
    match (argindex - 2) % 4 {
        0 => gauss(k),
        1 => &c[k] * shift() / power(&below(k), 2) * gauss(k),
        2 => &c[k] * power(&shift(), 2) / power(&below(k), 3) * gauss(k),
        _ => &c[k] * x * power(&shift(), 2) / power(&below(k), 3) * gauss(k),
    }
}

/// `FiberForceVelocityDeGroote2016.fdiff`.
fn fv_m_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, c1, c2, _] = e.args() else {
        unreachable!("five arguments")
    };
    let root = || sqrt(&(power(&unevaluated(c1 * x + c2), 2) + 1));
    match argindex {
        1 => c0 * c1 / root(),
        2 => log(&(c1 * x + c2 + root())),
        3 => c0 * x / root(),
        4 => c0 / root(),
        5 => s::one(),
        _ => argument_index_error(e, argindex),
    }
}

/// `FiberForceVelocityInverseDeGroote2016.fdiff`.
fn fv_m_inverse_fdiff(e: &Expr, argindex: usize) -> Expr {
    let [x, c0, c1, c2, c3] = e.args() else {
        unreachable!("five arguments")
    };
    let inner = || (x - c3) / c0;
    match argindex {
        1 => cosh(&inner()) / (c0 * c1),
        2 => (c3 - x) * cosh(&inner()) / (power(c0, 2) * c1),
        3 => (c2 - sinh(&inner())) / power(c1, 2),
        4 => s::negative_one() / c1,
        5 => -cosh(&inner()) / (c0 * c1),
        _ => argument_index_error(e, argindex),
    }
}

/// `cls.inverse()`: the class, if it has one.
pub fn inverse(cls: C) -> Option<C> {
    Some(match cls {
        C::TendonForceLengthDeGroote2016 => C::TendonForceLengthInverseDeGroote2016,
        C::TendonForceLengthInverseDeGroote2016 => C::TendonForceLengthDeGroote2016,
        C::FiberForceLengthPassiveDeGroote2016 => C::FiberForceLengthPassiveInverseDeGroote2016,
        C::FiberForceLengthPassiveInverseDeGroote2016 => C::FiberForceLengthPassiveDeGroote2016,
        C::FiberForceVelocityDeGroote2016 => C::FiberForceVelocityInverseDeGroote2016,
        C::FiberForceVelocityInverseDeGroote2016 => C::FiberForceVelocityDeGroote2016,
        _ => return None,
    })
}

impl Head for CurveHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        if self.0 == C::CharacteristicCurveFunction {
            raise(
                ErrorKind::TypeError,
                "Cannot directly instantiate 'CharacteristicCurveFunction', instances of \
                 characteristic curves must be of a concrete subclass.",
            );
        }
        None
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let e = doit(e, false, false, &Hints::default());
        crate::functions::eval_evalf_of(&e, prec)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        match self.0 {
            C::TendonForceLengthDeGroote2016 => fl_t_fdiff(e, argindex),
            C::TendonForceLengthInverseDeGroote2016 => fl_t_inverse_fdiff(e, argindex),
            C::FiberForceLengthPassiveDeGroote2016 => fl_m_pas_fdiff(e, argindex),
            C::FiberForceLengthPassiveInverseDeGroote2016 => fl_m_pas_inverse_fdiff(e, argindex),
            C::FiberForceLengthActiveDeGroote2016 => fl_m_act_fdiff(e, argindex),
            C::FiberForceVelocityDeGroote2016 => fv_m_fdiff(e, argindex),
            C::FiberForceVelocityInverseDeGroote2016 => fv_m_inverse_fdiff(e, argindex),
            _ => unreachable!("the base class has no instances"),
        }
    }

    fn inverse(&self, e: &Expr, _argindex: usize) -> FunctionClass {
        match inverse(self.0) {
            Some(c) => FunctionClass::Defined(c),
            None => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'inverse'", e.class_name()),
            ),
        }
    }
}

/// `self._latex(printer)`, `x` being the printed first argument.
pub fn latex(cls: C, x: &str) -> String {
    let name = match cls {
        C::TendonForceLengthDeGroote2016 => r"\operatorname{fl}^T",
        C::TendonForceLengthInverseDeGroote2016 => r"\left( \operatorname{fl}^T \right)^{-1}",
        C::FiberForceLengthPassiveDeGroote2016 => r"\operatorname{fl}^M_{pas}",
        C::FiberForceLengthPassiveInverseDeGroote2016 => {
            r"\left( \operatorname{fl}^M_{pas} \right)^{-1}"
        }
        C::FiberForceLengthActiveDeGroote2016 => r"\operatorname{fl}^M_{act}",
        C::FiberForceVelocityDeGroote2016 => r"\operatorname{fv}^M",
        C::FiberForceVelocityInverseDeGroote2016 => r"\left( \operatorname{fv}^M \right)^{-1}",
        _ => unreachable!("only curves print themselves"),
    };
    format!(r"{name} \left( {x} \right)")
}

/// `CharacteristicCurveCollection`'s fields, in the order `__iter__` gives
/// them.
pub const FIELDS: [&str; 7] = [
    "tendon_force_length",
    "tendon_force_length_inverse",
    "fiber_force_length_passive",
    "fiber_force_length_passive_inverse",
    "fiber_force_length_active",
    "fiber_force_velocity",
    "fiber_force_velocity_inverse",
];
