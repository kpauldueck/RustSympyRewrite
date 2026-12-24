//! `sympy.physics.units.prefixes`: `Prefix` and `prefix_unit`.

use crate::error::not_ported;
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::eval::{Args, sympify_expr, sympify_strict};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::str_repr;
use crate::symbol::symbol;

use super::quantities::{self, is_quantity, new_quantity};
use super::state;

/// `isinstance(e, Prefix)`.
pub(super) fn is_prefix(e: &Expr) -> bool {
    e.is_cls(C::Prefix)
}

/// `Prefix.__new__(cls, name, abbrev, exponent, base=sympify(10),
/// latex_repr=None)`.
pub(super) fn new(mut args: Args) -> Expr {
    let names = ["name", "abbrev", "exponent", "base", "latex_repr"];
    let [name, abbrev, exponent, base, latex] = args.bind(names, 3);
    let all = [name, abbrev, exponent].map(|o| sympify_expr(&o.expect("required")));
    let base = base.map_or_else(|| Expr::integer(10), |b| sympify_expr(&b));
    let args = all.into_iter().chain([base]).collect();
    make(args, &latex.unwrap_or(Obj::None))
}

/// The prefix with these args. Only `_latex_repr` is stored: the other
/// attributes are the args, or made from them.
pub(super) fn make(args: Vec<Expr>, latex: &Obj) -> Expr {
    match latex {
        Obj::None => crate::construct::raw(C::Prefix, args),
        l => Expr::make_with_attrs(
            C::Prefix,
            args,
            vec![("_latex_repr", AttrValue::from_obj(l))],
        ),
    }
}

/// `Prefix.func(*args)`.
pub(crate) fn rebuild(args: Vec<Expr>) -> Expr {
    new(Args {
        name: "Prefix.__new__".to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw: vec![],
    })
}

/// `Prefix.scale_factor`: `base**exponent`.
pub(super) fn scale_factor(e: &Expr) -> Expr {
    ops::pow(e.arg(3), e.arg(2))
}

/// The first of `PREFIXES` with this `scale_factor`.
fn by_scale(fact: &Expr) -> Option<Expr> {
    state::prefixes()
        .into_iter()
        .find(|p| py_eq(&scale_factor(p), fact))
}

/// `Prefix.__mul__(other)`; `None` for what `Expr.__mul__` does.
pub(super) fn mul(e: &Expr, other: &Obj) -> Option<Obj> {
    let Obj::Expr(other) = other else {
        return None;
    };
    if is_prefix(other) {
        let fact = ops::mul(&scale_factor(e), &scale_factor(other));
        if fact == s::one() {
            return Some(Obj::Expr(fact));
        }
        // simplify prefix
        return Some(Obj::Expr(by_scale(&fact).unwrap_or(fact)));
    }
    // (`fact` is not used for a Quantity)
    is_quantity(other).then(|| Obj::Expr(ops::mul(&scale_factor(e), other)))
}

/// `Prefix.__truediv__(other)`; `None` for what `Expr.__truediv__` does.
pub(super) fn truediv(e: &Expr, other: &Obj) -> Option<Obj> {
    let Obj::Expr(other) = other else {
        return None;
    };
    let scale = if is_prefix(other) {
        scale_factor(other)
    } else if is_quantity(other) {
        quantities::scale_factor(other)
    } else {
        return None;
    };
    let fact = ops::div(&scale_factor(e), &scale);
    Some(Obj::Expr(if fact == s::one() {
        fact
    } else if is_prefix(other) {
        by_scale(&fact).unwrap_or(fact)
    } else {
        ops::div(&scale_factor(e), other)
    }))
}

/// `Prefix.__rtruediv__(other)`.
pub(super) fn rtruediv(e: &Expr, other: &Obj) -> Obj {
    let scale = scale_factor(e);
    if crate::parsing::eval::py_eq(other, &crate::parsing::instance::int(1))
        && let Some(p) = by_scale(&ops::div(&s::one(), &scale))
    {
        return Obj::Expr(p);
    }
    Obj::Expr(ops::div(&sympify_strict(other), &scale))
}

/// `Prefix.__str__` and `Prefix.__repr__`.
pub(super) fn text(e: &Expr, name: &str) -> String {
    if name == "__str__" {
        return e.arg(1).to_string();
    }
    let mut out = format!(
        "Prefix({}, {}, {}",
        str_repr(&e.arg(0).to_string()),
        str_repr(&e.arg(1).to_string()),
        e.arg(2)
    );
    if !py_eq(e.arg(3), &Expr::integer(10)) {
        out.push_str(&format!(", {}", e.arg(3)));
    }
    out + ")"
}

/// `Prefix._latex(printer)`.
pub(super) fn latex(e: &Expr) -> String {
    match e.attr_str("_latex_repr") {
        Some(text) => text.to_string(),
        None => format!(r"\text{{{}}}", e.arg(1)),
    }
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "name" | "_name" => Obj::Expr(e.arg(0).clone()),
        "abbrev" | "_abbrev" => Obj::Expr(e.arg(1).clone()),
        "scale_factor" | "_scale_factor" => Obj::Expr(scale_factor(e)),
        "_exponent" => Obj::Expr(e.arg(2).clone()),
        "base" | "_base" => Obj::Expr(e.arg(3).clone()),
        "_latex_repr" => e.attr(name).map_or(Obj::None, AttrValue::to_obj),
        _ => return None,
    })
}

/// `prefix_unit(unit, prefixes)`.
pub(super) fn prefix_unit(mut args: Args) -> Obj {
    let [unit, prefixes] = args.bind(["unit", "prefixes"], 2);
    let (Some(Obj::Expr(unit)), Some(Obj::Dict(prefixes))) = (unit, prefixes) else {
        not_ported("prefix_unit of other than a Quantity and a dict");
    };
    if !is_quantity(&unit) {
        not_ported("prefix_unit of other than a Quantity");
    }
    let mut prefixed_units = vec![];
    for (_, prefix) in prefixes.borrow().iter() {
        let Obj::Expr(prefix) = prefix else {
            not_ported("prefix_unit with a dict of other than prefixes")
        };
        let join = |i: usize| symbol(&format!("{}{}", prefix.arg(i), unit.arg(i)));
        let quantity = new_quantity(
            C::Quantity,
            join(0),
            join(1),
            [Obj::None, Obj::None, Obj::None, Obj::None],
            Obj::Bool(true),
        );
        state::set_global_scale(&quantity, scale_factor(prefix), unit.clone());
        prefixed_units.push(Obj::Expr(quantity));
    }
    Obj::list(prefixed_units)
}
