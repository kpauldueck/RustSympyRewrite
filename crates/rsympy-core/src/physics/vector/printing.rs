//! `sympy.physics.vector.printing`: the printers that leave out the time a
//! dynamicsymbol depends on and write its derivatives with primes and dots.
//!
//! `VectorStrPrinter` and its like are the core's printers with their flag
//! `vector` set; they ask [`str`], [`latex`] and [`pretty`] first.

use std::rc::Rc;

use crate::derivative::variables;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{latex_settings, printed, str_settings};
use crate::parsing::routes_printing::pretty_settings;
use crate::physics::pyval::{V, dict};
use crate::printing::latex::LatexPrinter;
use crate::printing::obj_from_py;
use crate::printing::objects::{has_method, is_method_for};
use crate::printing::precedence::PREC_POW;
use crate::printing::pretty::PrettyPrinter;
use crate::printing::pretty_symbology::center_accent;
use crate::printing::str::{StrPrinter, StrSettings};
use crate::printing::stringpict::Pict;
use crate::symbol::symbol;

/// `dynamicsymbols._t`.
fn time() -> Expr {
    symbol("t")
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
                return Some(format!("{}{}", f.class_name(), "'".repeat(variables.len())));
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
        "vsprint" | "vsstrrepr" => {
            let settings = str_settings(args);
            StrPrinter::vector(settings, name == "vsstrrepr").print_obj(&printed(args))
        }
        "vlatex" => {
            let settings = latex_settings(args);
            LatexPrinter::vector(settings).doprint_obj(&printed(args))
        }
        "vprint" => {
            let settings = str_settings(args);
            let text = StrPrinter::vector(settings, false).print_obj(&printed(args));
            if text != "None" {
                crate::parsing::pyrun::print(&(text + "\n"));
            }
            return Some(Obj::None);
        }
        "vpprint" => {
            let settings = pretty_settings(args);
            PrettyPrinter::vector(settings).doprint(&printed(args))
        }
        _ => return None,
    };
    Some(Obj::str(&text))
}

// ---------------------------------------------------------------------------
// LatexPrinter objects

const VECTOR_LATEX: &str = "sympy.physics.vector.printing.VectorLatexPrinter";

/// The settings that `LatexPrinter.__init__` works out from the others.
const DERIVED: [&str; 4] = [
    "mul_symbol_latex",
    "mul_symbol_latex_numbers",
    "imaginary_unit_latex",
    "diff_operator_latex",
];

/// `LatexPrinter._default_settings`.
fn default_settings() -> V {
    let text = |s: &str| Obj::str(s);
    let (yes, no, none) = (Obj::Bool(true), Obj::Bool(false), Obj::None);
    dict([
        ("full_prec", no.clone()),
        ("fold_frac_powers", no.clone()),
        ("fold_func_brackets", no.clone()),
        ("fold_short_frac", none.clone()),
        ("inv_trig_style", text("abbreviated")),
        ("itex", no.clone()),
        ("ln_notation", no.clone()),
        ("long_frac_ratio", none.clone()),
        ("mat_delim", text("[")),
        ("mat_str", none.clone()),
        ("mode", text("plain")),
        ("mul_symbol", none.clone()),
        ("order", none.clone()),
        ("symbol_names", dict::<Obj, Obj>([]).0),
        ("root_notation", yes.clone()),
        ("mat_symbol_style", text("plain")),
        ("imaginary_unit", text("i")),
        ("gothic_re_im", no.clone()),
        ("decimal_separator", text("period")),
        ("perm_cyclic", yes.clone()),
        ("parenthesize_super", yes),
        ("min", none.clone()),
        ("max", none),
        ("diff_operator", text("d")),
        ("adjoint_style", text("dagger")),
        ("disable_split_super_sub", no),
    ])
}

/// The settings of `LatexPrinter(given)`.
fn all_settings(given: Option<Obj>) -> V {
    let all = default_settings();
    if let Some(given) = given.filter(|g| !matches!(g, Obj::None)) {
        let given = V(given);
        let known: Vec<String> = all.pairs().iter().map(|(k, _)| k.str()).collect();
        for (k, v) in given.pairs() {
            if !known.contains(&k.str()) {
                type_error(format!("Unknown setting '{}'.", k.str()));
            }
            all.put(k.str().as_str(), v.0);
        }
    }
    let of = |k: &str| match all.at(k).0 {
        Obj::None => None,
        v => Some(V(v).str()),
    };
    let mode = of("mode").unwrap_or_default();
    if !["inline", "plain", "equation", "equation*"].contains(&mode.as_str()) {
        raise(
            ErrorKind::ValueError,
            "'mode' must be one of 'inline', 'plain', 'equation' or 'equation*'",
        );
    }
    if mode == "inline" && of("fold_short_frac").is_none() {
        all.put("fold_short_frac", Obj::Bool(true));
    }
    let table = |name: &str| match name {
        "ldot" => Some(r" \,.\, "),
        "dot" => Some(r" \cdot "),
        "times" => Some(r" \times "),
        _ => None,
    };
    let given = of("mul_symbol");
    let symbol = given.as_deref().unwrap_or(" ");
    let number = given.as_deref().filter(|m| !m.is_empty()).unwrap_or("dot");
    let blank = ["", "\\", "\\,", "\\:", "\\;", "\\quad"].contains(&number.trim());
    let number = table(number).unwrap_or(if blank { r" \cdot " } else { number });
    all.put(
        "mul_symbol_latex",
        Obj::str(table(symbol).unwrap_or(symbol)),
    );
    all.put("mul_symbol_latex_numbers", Obj::str(number));
    // `i`, or in roman (`ri`) or text (`ti`) letters
    let letter = |setting: &str, plain: [&str; 2], default: &str| {
        let given = of(setting).unwrap_or(default.to_string());
        let text = match given.split_at_checked(1) {
            Some(("r", x)) if plain.contains(&x) => format!(r"\mathrm{{{x}}}"),
            Some(("t", x)) if plain.contains(&x) => format!(r"\text{{{x}}}"),
            _ => given,
        };
        all.put(format!("{setting}_latex").as_str(), Obj::str(&text));
    };
    letter("imaginary_unit", ["i", "j"], "i");
    letter("diff_operator", ["d", "d"], "d");
    all
}

/// The methods of a `LatexPrinter` object.
pub(crate) fn latex_printer(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    match name {
        "__init__" => {
            let [settings] = args.bind(["settings"], 0);
            obj.set("_str", dispatch::object("builtins.str", true));
            obj.set("_settings", all_settings(settings).0);
            obj.set("_context", dict::<Obj, Obj>([]).0);
            obj.set("_print_level", int(0));
            obj.set("_delim_dict", dict([("(", ")"), ("[", "]")]).0);
            Some(Obj::None)
        }
        "doprint" | "_print" => {
            let [expr] = args.bind(["expr"], 1);
            let (printer, expr) = (printer_of(obj), obj_from_py(&expr?));
            Some(Obj::str(&match name {
                "doprint" => printer.doprint_obj(&expr),
                _ => printer.print_obj(&expr),
            }))
        }
        name if name.starts_with("_print_") => {
            let [expr] = args.bind(["expr"], 1);
            let Obj::Expr(e) = expr? else { return None };
            is_method_for(&e, name, |c| has_method(obj, c))
                .then(|| Obj::str(&printer_of(obj).print(&e)))
        }
        _ => None,
    }
}

/// The printer that the object `obj` is.
fn printer_of(obj: &Rc<Inst>) -> LatexPrinter {
            let mut kw = vec![];
            for (k, x) in V(obj.attr("_settings")).pairs() {
                let k = k.str();
                let default = match k.as_str() {
                    "mat_delim" => x == "[",
                    "mat_str" => x.is_none(),
                    "long_frac_ratio" => x.is_none(),
                    k => DERIVED.contains(&k),
                };
                if !default {
                    kw.push((k, x.0));
                }
            }
            let settings = latex_settings(&mut Args {
                name: "LatexPrinter".to_string(),
                pos: vec![],
                kw,
            });
    match obj.path() == VECTOR_LATEX {
        true => LatexPrinter::vector(settings),
        false => LatexPrinter::new(settings),
    }
}
