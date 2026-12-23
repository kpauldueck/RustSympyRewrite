//! `sympy.physics.optics.medium`: what light travels through.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, f, strict, v};

const SECOND: &str = "sympy.physics.units.quantities.Quantity(Symbol('second'), Symbol('s'))";
const METER: &str = "sympy.physics.units.quantities.Quantity(Symbol('meter'), Symbol('m'))";
const AMPERE: &str = "sympy.physics.units.quantities.Quantity(Symbol('ampere'), Symbol('A'))";
/// (Objects read from texts are told apart by number: one that no recording
/// uses.)
const KILOGRAM: &str = "New_(4000000001, 'sympy.physics.units.quantities.Quantity', \
     (Symbol('kilogram'), Symbol('kg'), ), {'_name': Symbol('kilogram'), \
     '_abbrev': Symbol('kg'), '_latex_repr': None, '_unicode_repr': None, \
     '_ascii_repr': None, '_mathml_repr': None, '_is_prefixed': True})";

/// `c`: the speed of light in `meter/second`.
pub(super) fn c() -> V {
    v(crate::testing::parse(&format!(
        "Mul(Integer(299792458), Pow({SECOND}, Integer(-1)), {METER})"
    )))
}

/// `_e0mksa` and `_u0mksa`.
fn vacuum() -> (Expr, Expr) {
    let both = crate::testing::parse(&format!(
        "Tuple(Mul(Rational(625000, 22468879468420441), Pow(pi, Integer(-1)), \
         Pow({AMPERE}, Integer(2)), Pow({KILOGRAM}, Integer(-1)), \
         Pow({METER}, Integer(-3)), Pow({SECOND}, Integer(4))), \
         Mul(Rational(1, 2500000), pi, Pow({AMPERE}, Integer(-2)), \
         Pow({SECOND}, Integer(-2)), Ref_(4000000001), {METER}))"
    ));
    (both.arg(0).clone(), both.arg(1).clone())
}

/// `Basic.__new__(cls, *args)`.
pub(super) fn raw<const N: usize>(cls: C, args: [Option<Obj>; N]) -> Obj {
    let args = args.map(|o| match o {
        Some(Obj::Expr(e)) => e,
        _ => not_ported(format!("{cls:?} of what is no expression")),
    });
    Obj::Expr(crate::construct::raw(cls, args.to_vec()))
}

/// `MediumPP(name, permittivity, permeability)`.
fn medium_pp(name: Expr, permittivity: Expr, permeability: Expr) -> Obj {
    Obj::Expr(crate::construct::raw(
        C::MediumPP,
        vec![name, permittivity, permeability],
    ))
}

/// `Medium.__new__`.
pub(super) fn new(mut a: Args) -> Obj {
    let [name, permittivity, permeability, n] =
        a.bind(["name", "permittivity", "permeability", "n"], 1);
    let name = match name.expect("required") {
        Obj::Expr(e) if e.is_cls(C::Str) => e,
        Obj::Str(s) => Expr::make(C::Str, Data::Str(std::sync::Arc::from(&*s)), vec![]),
        // Str.__new__
        _ => raise(ErrorKind::TypeError, "name should be a string"),
    };
    let given = |o: Option<Obj>| match o {
        None | Some(Obj::None) => None,
        Some(o) => Some(strict(&o)),
    };
    let (permittivity, permeability, n) = (given(permittivity), given(permeability), given(n));
    match (n, permittivity, permeability) {
        (Some(n), Some(e), None) => {
            let mu = n.pow(2) / (c().pow(2) * &e);
            medium_pp(name, e.expr(), mu.expr())
        }
        (Some(n), None, Some(mu)) => {
            let e = n.pow(2) / (c().pow(2) * &mu);
            medium_pp(name, e.expr(), mu.expr())
        }
        (Some(_), Some(_), Some(_)) => raise(
            ErrorKind::ValueError,
            "Specifying all of permittivity, permeability, and n is not allowed",
        ),
        (Some(n), None, None) => Obj::Expr(crate::construct::raw(C::MediumN, vec![name, n.expr()])),
        (None, Some(e), Some(mu)) => medium_pp(name, e.expr(), mu.expr()),
        (None, None, None) => {
            let (e, mu) = vacuum();
            medium_pp(name, e, mu)
        }
        _ => raise(
            ErrorKind::ValueError,
            "Arguments are underspecified. Either specify n or any two of permittivity, \
             permeability, and n",
        ),
    }
}

/// The properties of `MediumN` and `MediumPP`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let pp = e.is_cls(C::MediumPP);
    let own = |name: &str| V(attribute(e, name).expect("a property of a Medium"));
    Some(
        match name {
            "name" => v(e.arg(0)),
            "speed" => c() / own("n"),
            "refractive_index" => c() / own("speed"),
            "n" if pp => c() * f("sqrt", args![own("permittivity") * own("permeability")]),
            "n" => v(e.arg(1)),
            "intrinsic_impedance" if pp => {
                f("sqrt", args![own("permeability") / own("permittivity")])
            }
            "permittivity" if pp => v(e.arg(1)),
            "permeability" if pp => v(e.arg(2)),
            _ => return None,
        }
        .0,
    )
}
