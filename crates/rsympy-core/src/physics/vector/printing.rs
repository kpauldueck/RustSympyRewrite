//! `sympy.physics.vector.printing`: the printers that leave out the time a
//! dynamicsymbol depends on and write its derivatives with primes and dots.
//!
//! `VectorStrPrinter` and its like are the core's printers with their flag
//! `vector` set; they ask [`str`], [`latex`] and [`pretty`] first.

use crate::derivative::variables;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{latex_settings, printed, str_settings};
use crate::parsing::routes_printing::pretty_settings;
use crate::printing::latex::LatexPrinter;
use crate::printing::precedence::PREC_POW;
use crate::printing::pretty::PrettyPrinter;
use crate::printing::pretty_symbology::center_accent;
use crate::printing::str::{StrPrinter, StrSettings};
use crate::printing::stringpict::Pict;
use crate::symbol::symbol;

/// `dynamicsymbols._t`.
fn time() -> Expr {
    match super::functions::time() {
        Obj::Expr(t) => t,
        _ => not_ported("printing with this dynamicsymbols._t"),
    }
}

/// `isinstance(type(e), UndefinedFunction)`.
fn is_undefined(e: &Expr) -> bool {
    e.is_a(Tag::AppliedUndef)
}

/// `isinstance(type(e), UndefinedFunction) and e.args == (t,)`.
fn of_time(e: &Expr) -> bool {
    is_undefined(e) && e.args() == [time()]
}

/// `VectorStrPrinter`'s own method for `e`, if `method` is one.
pub(crate) fn str(p: &StrPrinter, method: &str, e: &Expr) -> Option<String> {
    let plain = || StrPrinter::new(StrSettings::default()).doprint(e);
    match method {
        "_print_Derivative" => {
            let (variables, t) = (variables(e), time());
            let f = e.arg(0);
            if variables.contains(&t) && is_undefined(f) {
                let prime = match super::functions::prime() {
                    Obj::Str(s) => s,
                    _ => not_ported("printing with this dynamicsymbols._str"),
                };
                return Some(format!(
                    "{}{}",
                    f.class_name(),
                    prime.repeat(variables.len())
                ));
            }
            Some(plain())
        }
        "_print_Function" if is_undefined(e) => Some(plain().replace("(t)", "")),
        "_print_Function" => Some(format!(
            "{}({})",
            e.class_name(),
            p.stringify(e.args(), ", ", 0)
        )),
        _ => None,
    }
}

/// `VectorLatexPrinter`'s own method for `e`.
pub(crate) fn latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if e.is_cls(C::Derivative) {
        return Some(latex_derivative(p, e));
    }
    of_time(e).then(|| latex_function(p, e, exp))
}

/// `VectorLatexPrinter._print_Function(expr, exp)`.
fn latex_function(p: &LatexPrinter, expr: &Expr, exp: Option<&str>) -> String {
    if !of_time(expr) {
        if !expr.is_Function() {
            not_ported("VectorLatexPrinter: the derivative of what is no function");
        }
        return p.own_method(expr, exp);
    }
    // treat this function like a symbol
    let expr = symbol(expr.class_name());
    match exp {
        Some(exp) => {
            let base = p.parenthesize_super(p.parenthesize(&expr, PREC_POW, false));
            format!("{base}^{{{exp}}}")
        }
        None => p.print(&expr),
    }
}

/// `VectorLatexPrinter._print_Derivative(der_expr)`.
fn latex_derivative(p: &LatexPrinter, der_expr: &Expr) -> String {
    // make sure it is in the right form
    let der_expr = der_expr.doit(&Hints::default());
    if !der_expr.is_cls(C::Derivative) {
        return format!(r"\left({}\right)", p.doprint(&der_expr));
    }
    // (test1 is never true: `all(True for i in red if ...)`)
    let syms = variables(&der_expr);
    let t = time();
    let dot = match syms.len() {
        1 => "dot",
        2 => "ddot",
        3 => "dddot",
        4 => "ddddot",
        _ => "",
    };
    if dot.is_empty() || !syms.iter().all(|i| *i == t) {
        return p.own_method(&der_expr, None);
    }
    let base = latex_function(p, der_expr.arg(0), None);
    match base.split_once('_') {
        Some((base, rest)) => format!(r"\{dot}{{{base}}}_{rest}"),
        None => format!(r"\{dot}{{{base}}}"),
    }
}

/// `VectorPrettyPrinter`'s own method for `e`; `None` where it calls that of
/// `PrettyPrinter`.
pub(crate) fn pretty(p: &PrettyPrinter, e: &Expr) -> Option<Pict> {
    let name = |e: &Expr| p.print(&symbol(e.class_name()));
    if of_time(e) {
        return Some(name(e));
    }
    if !e.is_cls(C::Derivative) {
        return None;
    }
    let syms = variables(e);
    let t = time();
    if !syms.iter().all(|i| *i == t) || !of_time(e.arg(0)) {
        return None;
    }
    let mut pform = name(e.arg(0));
    // There are only special symbols up to fourth-order derivatives
    if pform.picture.len() > 1 || syms.len() >= 5 {
        return None;
    }
    let dots = ["", "\u{307}", "\u{308}", "\u{20db}", "\u{20dc}"][syms.len()];
    pform.made_from = Some(pform.s().into_owned());
    pform.picture[0] = match p.unicode() {
        true => center_accent(&pform.picture[0], dots),
        // if unicode is false then calculate number of apostrophes needed
        false => format!("{}{}(t)", pform.picture[0], "'".repeat(syms.len())),
    };
    Some(pform)
}

/// The functions of the module.
pub(crate) fn function(name: &str, args: &mut Args) -> Option<Obj> {
    let text = match name {
        "vprint" => {
            let settings = str_settings(args);
            let text = StrPrinter::vector(settings, false).print_obj(&printed(args));
            if text != "None" {
                crate::parsing::pyrun::print(&(text + "\n"));
            }
            return Some(Obj::None);
        }
        "vsprint" | "vsstrrepr" => {
            let settings = str_settings(args);
            StrPrinter::vector(settings, name == "vsstrrepr").print_obj(&printed(args))
        }
        "vlatex" => {
            crate::parsing::printers::add_globals("LatexPrinter", args);
            let settings = latex_settings(args);
            LatexPrinter::vector(settings).doprint_obj(&printed(args))
        }
        "vpprint" => {
            crate::parsing::printers::add_globals("PrettyPrinter", args);
            let settings = pretty_settings(args);
            PrettyPrinter::vector(settings).doprint(&printed(args))
        }
        // (it sets how Python's prompt prints from then on)
        "init_vprinting" => {
            args.take("pretty_print");
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("init_vprinting with settings of the printers");
            }
            return Some(Obj::None);
        }
        _ => return None,
    };
    Some(Obj::str(&text))
}
