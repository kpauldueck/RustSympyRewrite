//! `sympy.diffgeom.rn`: the plane `R2` and the space `R3`, with their usual
//! coordinate systems.
//!
//! The module sets attributes on these objects (`R2.x`, `R2_p.e_r`, ...)
//! which no equal object made otherwise has. An object with the
//! [`Attrs`](crate::expr::Attrs) entry [`FLAG`] is one of the module's.

use std::sync::LazyLock;

use super::coords::{
    base_oneforms, base_scalars, base_vectors, canonical_symbol, coord_system, str_node,
};
use crate::expr::{AttrValue, Expr};
use crate::facts::Fact;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::ops::{add, div, mul, pow};
use crate::symbol::symbol_with;

const FLAG: &str = "rn";

/// `e` as the object of `sympy.diffgeom.rn` equal to it.
fn flagged(cls: C, args: Vec<Expr>) -> Expr {
    Expr::make_with_attrs(cls, args, vec![(FLAG, AttrValue::Bool(true))])
}

/// Marks a decoded `Manifold`, `Patch` or `CoordSystem` that has the
/// attributes of this module.
pub(crate) fn flag(e: &Expr) -> Expr {
    flagged(e.cls(), e.args().to_vec())
}

fn sq(e: &Expr) -> Expr {
    pow(e, &Expr::integer(2))
}

fn sqrt(e: &Expr) -> Expr {
    pow(e, &crate::numbers::s::half())
}

fn sum_of_squares(v: &[&Expr]) -> Expr {
    let v: Vec<Expr> = v.iter().map(|e| sq(e)).collect();
    v[1..].iter().fold(v[0].clone(), |acc, e| add(&acc, e))
}

fn f1(cls: C, x: &Expr) -> Expr {
    call(cls, vec![x.clone()])
}

fn atan2(y: &Expr, x: &Expr) -> Expr {
    call(C::Atan2, vec![y.clone(), x.clone()])
}

/// The expressions of the relation between two systems of `R2` or `R3`, in
/// the variables of the first.
fn relation(from: &str, to: &str, v: &[Expr]) -> Option<Vec<Expr>> {
    let polar = |r: &Expr, t: &Expr| [mul(r, &f1(C::Cos, t)), mul(r, &f1(C::Sin, t))];
    Some(match (from, to, v) {
        ("rectangular", "polar", [x, y]) => {
            vec![sqrt(&sum_of_squares(&[x, y])), atan2(y, x)]
        }
        ("polar", "rectangular", [r, theta]) => polar(r, theta).to_vec(),
        ("rectangular", "cylindrical", [x, y, z]) => {
            vec![sqrt(&sum_of_squares(&[x, y])), atan2(y, x), z.clone()]
        }
        ("cylindrical", "rectangular", [rho, psi, z]) => {
            let [x, y] = polar(rho, psi);
            vec![x, y, z.clone()]
        }
        ("rectangular", "spherical", [x, y, z]) => {
            let r = sqrt(&sum_of_squares(&[x, y, z]));
            vec![r.clone(), f1(C::Acos, &div(z, &r)), atan2(y, x)]
        }
        ("spherical", "rectangular", [r, theta, phi]) => {
            let s = mul(r, &f1(C::Sin, theta));
            vec![
                mul(&s, &f1(C::Cos, phi)),
                mul(&s, &f1(C::Sin, phi)),
                mul(r, &f1(C::Cos, theta)),
            ]
        }
        ("cylindrical", "spherical", [rho, psi, z]) => {
            let r = sqrt(&sum_of_squares(&[rho, z]));
            vec![r.clone(), f1(C::Acos, &div(z, &r)), psi.clone()]
        }
        ("spherical", "cylindrical", [r, theta, phi]) => vec![
            mul(r, &f1(C::Sin, theta)),
            phi.clone(),
            mul(r, &f1(C::Cos, theta)),
        ],
        _ => return None,
    })
}

/// A manifold's systems in order, each with its variables.
fn systems(name: &str, dim: i64, coordinates: &[(&str, Vec<Expr>)]) -> Vec<Expr> {
    let manifold = flagged(C::Manifold, vec![str_node(name), Expr::integer(dim)]);
    let patch = flagged(C::Patch, vec![str_node("origin"), manifold]);
    let mut relations = Vec::new();
    for (from, v) in coordinates {
        for (to, _) in coordinates {
            if let Some(exprs) = relation(from, to, v) {
                relations.push(((str_node(from), str_node(to)), (v.clone(), exprs)));
            }
        }
    }
    coordinates
        .iter()
        .map(|(name, v)| {
            flag(&coord_system(
                str_node(name),
                patch.clone(),
                Some(v.iter().map(canonical_symbol).collect()),
                relations.clone(),
            ))
        })
        .collect()
}

fn variables(names: &[&str], fact: Fact) -> Vec<Expr> {
    names
        .iter()
        .map(|n| symbol_with(n, &[(fact, true)]))
        .collect()
}

/// `[R2_r, R2_p]`.
static R2: LazyLock<Vec<Expr>> = LazyLock::new(|| {
    systems(
        "R^2",
        2,
        &[
            ("rectangular", variables(&["x", "y"], Fact::Real)),
            ("polar", variables(&["rho", "theta"], Fact::Nonnegative)),
        ],
    )
});

/// `[R3_r, R3_c, R3_s]`.
static R3: LazyLock<Vec<Expr>> = LazyLock::new(|| {
    let z = variables(&["z"], Fact::Real);
    let cylindrical = variables(&["rho", "psi"], Fact::Nonnegative);
    systems(
        "R^3",
        3,
        &[
            ("rectangular", variables(&["x", "y", "z"], Fact::Real)),
            ("cylindrical", [cylindrical, z].concat()),
            (
                "spherical",
                variables(&["r", "theta", "phi"], Fact::Nonnegative),
            ),
        ],
    )
});

/// An object of the module by its name: `R2`, `R3_origin`, `R2_p`, ...
pub fn object(name: &str) -> Option<Expr> {
    let (systems, rest) = match name.split_at_checked(2)? {
        ("R2", rest) => (&*R2, rest),
        ("R3", rest) => (&*R3, rest),
        _ => return None,
    };
    let patch = systems[0].arg(1);
    let i = match (rest, systems.len()) {
        ("", _) => return Some(patch.arg(1).clone()),
        ("_origin", _) => return Some(patch.clone()),
        ("_r", _) => 0,
        ("_p", 2) | ("_c", 3) => 1,
        ("_s", 3) => 2,
        _ => return None,
    };
    Some(systems[i].clone())
}

/// `e.name` for the attributes this module sets on its objects.
pub fn attribute(e: &Expr, name: &str) -> Option<Expr> {
    e.attr(FLAG)?;
    let patch = R2[0].arg(1);
    let systems: Vec<&Expr> = match e.cls() {
        C::CoordSystem => vec![e],
        // the shortcuts of R2 and of its patch
        C::Manifold if e == patch.arg(1) => R2.iter().collect(),
        C::Patch if e == patch => R2.iter().collect(),
        _ => return None,
    };
    systems.into_iter().find_map(|sys| {
        // (R2_p's first coordinate, `rho`, goes by `r`)
        let polar = R2.get(1).is_some_and(|p| p == sys);
        let coordinates: Vec<&str> = sys
            .arg(2)
            .args()
            .iter()
            .map(|s| match s.name().expect("a Symbol") {
                "rho" if polar => "r",
                n => n,
            })
            .collect();
        let place = |n: &str| coordinates.iter().position(|c| *c == n);
        if let Some(i) = place(name) {
            return Some(base_scalars(sys)[i].clone());
        }
        if let Some(i) = name.strip_prefix("e_").and_then(place) {
            return Some(base_vectors(sys)[i].clone());
        }
        let i = name.strip_prefix('d').and_then(place)?;
        Some(base_oneforms(sys)[i].clone())
    })
}

/// Whether `e` is an object of this module.
pub(crate) fn is_ours(e: &Expr) -> bool {
    e.attr(FLAG).is_some()
}

/// `from.coord_tuple_transform_to(to, coords)` for two different systems of
/// this module, whose deprecated `transforms` are the relations written in
/// `Dummy`s.
pub fn transform_coordinates(from: &Expr, to: &Expr, coords: &[Expr]) -> Option<Vec<Expr>> {
    from.attr(FLAG)?;
    if from.arg(1) != to.arg(1) {
        return None;
    }
    let dummies: Vec<Expr> = from
        .arg(2)
        .args()
        .iter()
        .map(|s| crate::symbol::dummy(s.name(), &[]))
        .collect();
    let exprs = relation(from.arg(0).name()?, to.arg(0).name()?, &dummies)?;
    let pairs: Vec<(Expr, Expr)> = dummies.into_iter().zip(coords.iter().cloned()).collect();
    Some(
        exprs
            .iter()
            .map(|e| crate::exprtools::via::subs_list(e, &pairs))
            .collect(),
    )
}
