//! `sympy.physics.units.quantities`: `Quantity` and `PhysicalConstant`.

use crate::error::not_ported;
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::matching::replace_where;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::printing::stringpict::Pict;
use crate::symbol::symbol;

use super::prefixes::{is_prefix, scale_factor as prefix_scale_factor};
use super::{state, unitsystem};

/// `isinstance(e, Quantity)`.
pub(super) fn is_quantity(e: &Expr) -> bool {
    matches!(e.cls(), C::Quantity | C::PhysicalConstant)
}

/// `e.has(Quantity)`.
pub(super) fn has_quantity(e: &Expr) -> bool {
    super::any_node(e, &is_quantity)
}

/// `Quantity.__new__(cls, name, abbrev, latex_repr, pretty_unicode_repr,
/// pretty_ascii_repr, mathml_presentation_repr, is_prefixed)`.
pub(super) fn new(cls: C, mut args: Args) -> Expr {
    // (**assumptions are taken and ignored)
    let names = [
        "name",
        "abbrev",
        "latex_repr",
        "pretty_unicode_repr",
        "pretty_ascii_repr",
        "mathml_presentation_repr",
        "is_prefixed",
    ];
    args.kw.retain(|(k, _)| names.contains(&k.as_str()));
    let [name, abbrev, latex, unicode, ascii, mathml, prefixed] = args.bind(names, 1);
    let name = match name.expect("required") {
        Obj::Expr(e) if e.is_Symbol() => e,
        Obj::Str(s) => symbol(&s),
        _ => not_ported("Quantity.__new__: a name that is no string or Symbol"),
    };
    let abbrev = match abbrev {
        None | Some(Obj::None) => name.clone(),
        Some(Obj::Str(s)) => symbol(&s),
        Some(Obj::Expr(e)) => e,
        Some(_) => not_ported("Quantity.__new__: an abbrev that is no string or Symbol"),
    };
    let texts = [latex, unicode, ascii, mathml].map(|o| o.unwrap_or(Obj::None));
    let prefixed = prefixed.unwrap_or(Obj::Bool(false));
    new_quantity(cls, name, abbrev, texts, prefixed)
}

/// The object with these attributes: `_latex_repr`, `_unicode_repr`,
/// `_ascii_repr`, `_mathml_repr` and `_is_prefixed`. They are only stored if
/// one of them is not the default, which is what the recordings write too.
pub(super) fn new_quantity(
    cls: C,
    name: Expr,
    abbrev: Expr,
    texts: [Obj; 4],
    prefixed: Obj,
) -> Expr {
    let args = vec![name.clone(), abbrev.clone()];
    if texts.iter().chain([&prefixed]).all(|o| !o.truthy()) {
        return crate::construct::raw(cls, args);
    }
    let [latex, unicode, ascii, mathml] = texts.map(|o| AttrValue::from_obj(&o));
    let attrs = vec![
        ("_name", AttrValue::Expr(name)),
        ("_abbrev", AttrValue::Expr(abbrev)),
        ("_latex_repr", latex),
        ("_unicode_repr", unicode),
        ("_ascii_repr", ascii),
        ("_mathml_repr", mathml),
        ("_is_prefixed", AttrValue::from_obj(&prefixed)),
    ];
    Expr::make_with_attrs(cls, args, attrs)
}

/// `Quantity(name, abbrev, **keywords)`, as `oracle/suite/codec.py` writes it
/// where it writes no `New_`.
pub(crate) fn quantity_with(args: Vec<Expr>, keywords: &[(String, AttrValue)]) -> Expr {
    let Ok([name, abbrev]) = <[Expr; 2]>::try_from(args) else {
        not_ported("a Quantity written with other than two args")
    };
    let kw = |key: &str| {
        let found = keywords.iter().find(|(k, _)| k == key);
        found.map(|(_, v)| v.to_obj())
    };
    let texts = [
        "latex_repr",
        "pretty_unicode_repr",
        "pretty_ascii_repr",
        "mathml_presentation_repr",
    ];
    let texts = texts.map(|key| kw(key).unwrap_or(Obj::None));
    let prefixed = kw("is_prefixed").unwrap_or(Obj::Bool(false));
    new_quantity(C::Quantity, name, abbrev, texts, prefixed)
}

/// `Quantity.func(*args)`.
pub(crate) fn rebuild(cls: C, args: Vec<Expr>) -> Expr {
    let args = Args {
        name: "Quantity.__new__".to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw: vec![],
    };
    new(cls, args)
}

/// `x.scale_factor` for each `Prefix` x in `e`.
pub(super) fn replace_prefixes(e: &Expr) -> Expr {
    replace_where(e, &is_prefix, &prefix_scale_factor)
}

/// `Quantity.set_global_relative_scale_factor(scale_factor,
/// reference_quantity)`.
fn set_global_relative_scale_factor(e: &Expr, scale_factor: &Obj, reference: &Obj) {
    let scale_factor = sympify_expr(scale_factor);
    if is_prefix(&scale_factor) {
        state::set_prefixed(e);
    }
    // replace all prefixes by their ratio to canonical units:
    let scale_factor = replace_prefixes(&scale_factor);
    state::set_global_scale(e, scale_factor, sympify_expr(reference));
}

/// `Quantity.scale_factor`.
pub(super) fn scale_factor(e: &Expr) -> Expr {
    unitsystem::quantity_scale_factor(&unitsystem::default_system(), e)
}

/// `Quantity.dimension`.
pub(super) fn dimension(e: &Expr) -> Expr {
    unitsystem::quantity_dimension(&unitsystem::default_system(), e)
}

/// `Quantity._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    (is_quantity(new) && e != old).then(|| e.clone())
}

/// `Quantity._latex(printer)`.
pub(super) fn latex(e: &Expr) -> String {
    match e.attr_str("_latex_repr") {
        Some(text) if !text.is_empty() => text.to_string(),
        _ => format!(r"\text{{{}}}", e.arg(1)),
    }
}

/// `PrettyPrinter._print_Quantity(e)`.
pub(super) fn pretty(e: &Expr) -> Pict {
    if e.arg(0).name() == Some("degree") {
        // (chr(176) in ASCII too)
        return Pict::from("\u{b0}");
    }
    Pict::from(e.to_string())
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "name" | "_name" => Obj::Expr(e.arg(0).clone()),
        "abbrev" | "_abbrev" => Obj::Expr(e.arg(1).clone()),
        "dimension" => Obj::Expr(dimension(e)),
        "scale_factor" => Obj::Expr(scale_factor(e)),
        "free_symbols" => Obj::Set(vec![].into()),
        "is_prefixed" | "_is_prefixed" => state::is_prefixed(e),
        "is_number" => Obj::Bool(false),
        "is_physical_constant" => Obj::Bool(e.is_cls(C::PhysicalConstant)),
        "_latex_repr" | "_unicode_repr" | "_ascii_repr" | "_mathml_repr" => {
            e.attr(name).map_or(Obj::None, AttrValue::to_obj)
        }
        _ => return None,
    })
}

pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "set_global_dimension" => {
            let [dimension] = args.bind(["dimension"], 1);
            let Some(Obj::Expr(d)) = dimension else {
                not_ported("Quantity.set_global_dimension of a Python object")
            };
            state::set_global_dimension(e, d);
            Obj::None
        }
        "set_global_relative_scale_factor" => {
            let [factor, reference] = args.bind(["scale_factor", "reference_quantity"], 2);
            set_global_relative_scale_factor(
                e,
                &factor.expect("required"),
                &reference.expect("required"),
            );
            Obj::None
        }
        "convert_to" => {
            let [other, system] = args.bind(["other", "unit_system"], 1);
            let system = system.unwrap_or_else(|| Obj::str("SI"));
            super::util::convert_to(&Obj::Expr(e.clone()), &other.expect("required"), &system)
        }
        "_eval_is_constant" | "_eval_is_positive" => Obj::Bool(true),
        "_eval_Abs" => Obj::Expr(e.clone()),
        _ => return Err(args),
    })
}
