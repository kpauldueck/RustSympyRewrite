//! `sympy.vector.parametricregion`.

use crate::construct::raw;
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::{deps, implicitregion};

/// A parameter as the functions here take it: a string or a symbol.
#[derive(Clone, Debug, PartialEq)]
pub enum Param {
    Name(String),
    Symbol(Expr),
}

impl Param {
    pub fn name(s: &str) -> Param {
        Param::Name(s.to_string())
    }

    /// `parameter == s` (a Symbol is not equal to a string).
    pub(crate) fn is(&self, s: &str) -> bool {
        matches!(self, Param::Name(n) if n == s)
    }

    /// `_symbol(parameter, real=True)`.
    pub(crate) fn real_symbol(&self) -> Expr {
        match self {
            Param::Name(n) => deps::real_symbol(n),
            Param::Symbol(e) if e.is_Symbol() => e.clone(),
            Param::Symbol(e) => raise(
                ErrorKind::ValueError,
                format!("symbol must be string for symbol name or Symbol, not {e}"),
            ),
        }
    }
}

/// `ParametricRegion(definition, *bounds)`, with a tuple as a `Tuple`.
pub fn new(definition: &Expr, bounds: &[Expr]) -> Expr {
    for bound in bounds {
        if bound.is_cls(C::Tuple) && bound.args().len() != 3 {
            raise(
                ErrorKind::ValueError,
                "Tuple should be in the form (parameter, lowerbound, upperbound)",
            );
        }
    }
    let definition = if definition.is_cls(C::Tuple) {
        definition.clone()
    } else {
        tuple(vec![definition.clone()])
    };
    let mut args = vec![definition];
    args.extend_from_slice(bounds);
    raw(C::ParametricRegion, args)
}

/// `region.definition`.
pub fn definition(region: &Expr) -> &Expr {
    region.arg(0)
}

/// `region.parameters`.
pub fn parameters(region: &Expr) -> Vec<Expr> {
    region.args()[1..]
        .iter()
        .map(|b| if b.is_cls(C::Tuple) { b.arg(0) } else { b }.clone())
        .collect()
}

/// `region.limits`: parameter -> (lower, upper).
pub fn limits(region: &Expr) -> PyDict<Expr, (Expr, Expr)> {
    let mut limits = PyDict::new();
    for b in &region.args()[1..] {
        if b.is_cls(C::Tuple) {
            limits.insert(b.arg(0).clone(), (b.arg(1).clone(), b.arg(2).clone()));
        }
    }
    limits
}

/// `region.dimensions`.
pub fn dimensions(region: &Expr) -> usize {
    limits(region).len()
}

/// `(t, 0, 2*pi)`.
fn full_turn(t: Expr) -> Expr {
    let two_pi = ops::mul(&Expr::integer(2), &s::pi());
    tuple(vec![t, s::zero(), two_pi])
}

/// `parametric_region_list(reg, parameter)`; for an ImplicitRegion the
/// parameters are `parameters`. `None`: the default ones.
pub fn parametric_region_list(reg: &Expr, params: Option<&[Param]>) -> Vec<Expr> {
    let is = |name: &str| reg.is_instance(&format!("sympy.geometry.{name}"));
    if reg.is_cls(C::ImplicitRegion) {
        let default = [Param::name("t"), Param::name("s")];
        return implicit_region(reg, params.unwrap_or(&default));
    }
    let given = params.map(|p| p[0].clone());
    if (is("point.Point") || is("curve.Curve")) && given.is_some() {
        raise(
            ErrorKind::TypeError,
            "_() takes 1 positional argument but 2 were given",
        );
    }
    let parameter = given.unwrap_or(Param::name("t"));
    if is("point.Point") {
        vec![new(&tuple(reg.args().to_vec()), &[])]
    } else if is("curve.Curve") {
        // obj.parameter is obj.limits[0]
        let limits = reg.arg(1);
        let definition = deps::arbitrary_point(reg, limits.arg(0));
        vec![new(&tuple(definition), std::slice::from_ref(limits))]
    } else if is("ellipse.Ellipse") {
        let t = parameter.real_symbol();
        let definition = deps::arbitrary_point(reg, &t);
        vec![new(&tuple(definition), &[full_turn(t)])]
    } else if is("line.Segment") {
        vec![segment(reg, &parameter)]
    } else if is("polygon.Polygon") {
        deps::polygon_sides(reg)
            .iter()
            .map(|side| segment(side, &parameter))
            .collect()
    } else {
        raise(
            ErrorKind::ValueError,
            "SymPy cannot determine parametric representation of the region.",
        )
    }
}

fn segment(obj: &Expr, parameter: &Param) -> Expr {
    let t = parameter.real_symbol();
    let definition = deps::arbitrary_point(obj, &t);
    let mut bounds = None;
    for i in 0..3 {
        let Some(d) = definition.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let at = |k: usize| deps::solve_linear(&ops::sub(d, obj.arg(k).arg(i)), &t);
        if let ([lower], [upper]) = (at(0).as_slice(), at(1).as_slice()) {
            bounds = Some(tuple(vec![t.clone(), lower.clone(), upper.clone()]));
            break;
        }
    }
    let Some(bounds) = bounds else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'bounds'",
        );
    };
    new(&tuple(definition), &[bounds])
}

fn implicit_region(obj: &Expr, parameters: &[Param]) -> Vec<Expr> {
    let mut definition = implicitregion::rational_parametrization(obj, parameters, None);
    let mut bounds = vec![];
    for i in 0..implicitregion::variables(obj)
        .args()
        .len()
        .saturating_sub(1)
    {
        // Each parameter is replaced by its tangent to simplify integration
        let Some(p) = parameters.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let parameter = p.real_symbol();
        let half = ops::div(&parameter, &Expr::integer(2));
        let tan = functions::call(C::Tan, vec![half]);
        definition = definition
            .iter()
            .map(|e| deps::trigsimp(&e.subs(&parameter, &tan)))
            .collect();
        bounds.push(full_turn(parameter));
    }
    vec![new(&tuple(definition), &bounds)]
}
