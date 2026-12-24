//! `sympy.physics.optics.waves`: `TWave`, a transverse sine wave.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, type_name};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, f, fk, or, strict, sympify, v};
use crate::printing::str::{StrSettings, sstr_obj};

use super::medium::c;

/// `TWave.__new__`.
pub(super) fn new(mut a: Args) -> Obj {
    let [amplitude, frequency, phase, time_period, n] =
        a.bind(["amplitude", "frequency", "phase", "time_period", "n"], 1);
    let given = |o: Option<Obj>| match o {
        None | Some(Obj::None) => None,
        Some(o) => Some(strict(&o)),
    };
    let time_period = given(time_period);
    let frequency = given(frequency);
    let (frequency, time_period) = match (frequency, time_period) {
        (Some(f), Some(t)) => {
            if f != 1 / &t {
                raise(
                    ErrorKind::ValueError,
                    "frequency and time_period should be consistent.",
                );
            }
            (f, t)
        }
        (Some(f), None) => (f.clone(), 1 / f),
        (None, Some(t)) => (1 / &t, t),
        (None, None) => raise(
            ErrorKind::ValueError,
            "Either frequency or time period is needed.",
        ),
    };
    let amplitude = strict(&amplitude.expect("required"));
    let phase = strict(&or(phase, crate::numbers::s::zero()));
    let n = match n {
        None => v(crate::symbol::symbol("n")),
        Some(n) => sympify(&n),
    };
    let args = [amplitude, frequency, phase, time_period, n];
    Obj::Expr(crate::construct::raw(
        C::TWave,
        args.iter().map(V::expr).collect(),
    ))
}

/// The properties of a `TWave`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let own = |name: &str| get(e, name);
    let pi = || v(crate::numbers::s::pi());
    Some(
        match name {
            "amplitude" => v(e.arg(0)),
            "frequency" => v(e.arg(1)),
            "phase" => v(e.arg(2)),
            "time_period" => v(e.arg(3)),
            "n" => v(e.arg(4)),
            "wavelength" => c() / (own("frequency") * own("n")),
            "speed" => own("wavelength") * own("frequency"),
            "angular_velocity" => 2 * pi() * own("frequency"),
            "wavenumber" => 2 * pi() / own("wavelength"),
            _ => return None,
        }
        .0,
    )
}

fn get(e: &Expr, name: &str) -> V {
    V(attribute(e, name).expect("a property of a TWave"))
}

/// `TWave.__str__` and `TWave.__repr__`.
pub(super) fn text(e: &Expr) -> String {
    let args = e.args().iter().cloned().map(Obj::Expr).collect();
    format!(
        "TWave{}",
        sstr_obj(
            &crate::printing::obj_from_py(&Obj::tuple(args)),
            StrSettings::default()
        )
    )
}

fn is_wave(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.is_cls(C::TWave))
}

/// `TWave.__add__`.
fn add(e: &Expr, other: &Obj) -> V {
    let o = match other {
        Obj::Expr(o) if o.is_cls(C::TWave) => o,
        _ => raise(
            ErrorKind::TypeError,
            format!("{} and TWave objects cannot be added.", type_name(other)),
        ),
    };
    let (a, b) = (|n: &str| get(e, n), |n: &str| get(o, n));
    if a("frequency") != b("frequency") || a("wavelength") != b("wavelength") {
        raise(
            ErrorKind::NotImplementedError,
            "Interference of waves with different frequencies has not been implemented.",
        );
    }
    let sin = |x: V| f("sin", args![x]);
    let cos = |x: V| f("cos", args![x]);
    let amplitude = f(
        "sqrt",
        args![
            a("amplitude").pow(2)
                + b("amplitude").pow(2)
                + 2 * a("amplitude") * b("amplitude") * cos(a("phase") - b("phase"))
        ],
    );
    let phase = f(
        "atan2",
        args![
            a("amplitude") * sin(a("phase")) + b("amplitude") * sin(b("phase")),
            a("amplitude") * cos(a("phase")) + b("amplitude") * cos(b("phase"))
        ],
    );
    V(new(Args {
        name: "TWave".into(),
        pos: args![amplitude, a("frequency"), phase],
        kw: vec![],
    }))
}

/// `TWave.__mul__`.
fn mul(e: &Expr, other: &Obj) -> V {
    let other = sympify(other);
    match &other.0 {
        Obj::Expr(o) if o.is_a(Tag::Number) => {
            let mut pos: Vec<Obj> = e.args().iter().cloned().map(Obj::Expr).collect();
            pos[0] = (get(e, "amplitude") * &other).0;
            V(new(Args {
                name: "TWave".into(),
                pos,
                kw: vec![],
            }))
        }
        o => raise(
            ErrorKind::TypeError,
            format!("{} and TWave objects cannot be multiplied.", type_name(o)),
        ),
    }
}

/// The operators of `TWave`: its own on the left; on the right of a
/// Python number too, since the number's own method declines.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    // -1*other
    let negated = |o: &Obj| -1 * V(o.clone());
    Some(
        match (a, b) {
            (Obj::Expr(e), _) if is_wave(a) => match op {
                Kind::Add => add(e, b),
                Kind::Sub => add(e, &negated(b).0),
                Kind::Mult => mul(e, b),
                _ => return None,
            },
            // Expr.__add__ and the others make an Add or a Mul of it
            (Obj::Expr(x), Obj::Expr(e)) if is_wave(b) => {
                let g = match op {
                    Kind::Add => crate::ops::add,
                    Kind::Sub => crate::ops::sub,
                    Kind::Mult => crate::ops::mul,
                    _ => return None,
                };
                if !x.is_a(Tag::Expr) || x.info().area {
                    return None;
                }
                v(g(x, e))
            }
            (_, Obj::Expr(e)) if is_wave(b) => match op {
                Kind::Add => add(e, a),
                Kind::Mult => mul(e, a),
                // (-self).__radd__(other)
                Kind::Sub => add(&mul(e, &(-v(1)).0).expr(), a),
                _ => return None,
            },
            _ => return None,
        }
        .0,
    )
}

/// `-wave`.
pub(super) fn neg(e: &Expr) -> Obj {
    mul(e, &v(-1).0).0
}

/// `TWave.rewrite(rule)`, for the rules it has (the others rebuild it from
/// its rewritten args).
pub(super) fn rewrite(e: &Expr, a: Args) -> Obj {
    let rule = match (a.pos.as_slice(), a.kw.as_slice()) {
        ([Obj::Str(s)], []) => s.to_string(),
        ([Obj::Entry(r)], []) => r.name.to_string(),
        _ => not_ported("TWave.rewrite with these arguments"),
    };
    let own = |name: &str| get(e, name);
    let sym = |name: &str| v(crate::symbol::symbol(name));
    let angle = || own("wavenumber") * sym("x") - own("angular_velocity") * sym("t") + own("phase");
    match rule.as_str() {
        "sin" => {
            let x = angle() + v(crate::numbers::s::pi()) / 2;
            own("amplitude") * fk("sin", args![x], vec![("evaluate", Obj::Bool(false))])
        }
        "cos" => own("amplitude") * f("cos", args![angle()]),
        "exp" => {
            let i = v(crate::numbers::s::imaginary_unit());
            own("amplitude") * f("exp", args![i * angle()])
        }
        "pde" => {
            let (x, t) = (sym("x"), sym("t"));
            let e = V(crate::parsing::dispatch::call(
                &f("Function", args!["E"]).0,
                args![x, t],
                vec![],
            ));
            f("Derivative", args![e, x, 2])
                + sym("mu") * sym("epsilon") * f("Derivative", args![e, t, 2])
        }
        _ => not_ported(format!("TWave.rewrite({rule})")),
    }
    .0
}
