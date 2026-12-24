//! `MathMLContentPrinter` and `MathMLPresentationPrinter` as Python objects:
//! their constructor and methods. The printing itself is [`super::mathml`].

use std::rc::Rc;

use super::mathml::{self, MathMlPrinter, Node, el, joined, paren, text};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated_codeprinters::PRINT_NAMES;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::minidom::{self, Dom};
use crate::parsing::protocol::ObjectArea;

const CONTENT: &str = "sympy.printing.mathml.MathMLContentPrinter";
const PRESENTATION: &str = "sympy.printing.mathml.MathMLPresentationPrinter";
const BASE: &str = "sympy.printing.mathml.MathMLPrinterBase";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.printing.mathml.",
    method,
    class_value: |owner, name| {
        (owner == BASE && name == "_default_settings")
            .then(|| Obj::dict(mathml::default_settings()))
    },
    ..ObjectArea::NONE
};

/// `Printer`, the base class.
pub(crate) static PRINTER: ObjectArea = ObjectArea {
    prefix: "sympy.printing.printer.",
    method: printer_method,
    property: |_, name, obj| match name {
        "order" => Some(dispatch::subscript(
            &obj.attr("_settings"),
            &Obj::str("order"),
        )),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// The printer with the object's settings.
fn printer_of(obj: &Rc<Inst>) -> MathMlPrinter {
    let presentation = match obj.path() {
        CONTENT => false,
        PRESENTATION => true,
        path => not_ported(format!("printing with a {path}")),
    };
    let Obj::Dict(settings) = obj.attr("_settings") else {
        not_ported("a printer whose settings are no dict")
    };
    MathMlPrinter::new(presentation, &settings.borrow())
}

/// The node as the printer's document makes it.
fn answer(obj: &Rc<Inst>, node: &Node) -> Obj {
    let node = node.to_dom();
    match minidom::find(&obj.attr("dom")) {
        Some(document) => node.owned_by(document).obj(),
        None => not_ported("a printer with another dom"),
    }
}

/// `MathMLPrinterBase.__init__(self, settings=None)`.
fn init(obj: &Rc<Inst>, args: &mut Args) {
    let [settings] = args.bind(["settings"], 0);
    let given = match settings {
        None | Some(Obj::None) => vec![],
        Some(Obj::Dict(d)) => d.borrow().to_vec(),
        Some(o) => not_ported(format!("the settings {o:?}")),
    };
    obj.set("_str", dispatch::object("builtins.str", true));
    obj.set("_settings", Obj::dict(mathml::settings_with(&given)));
    obj.set("_context", Obj::dict(vec![]));
    obj.set("_print_level", int(0));
    let dom = Dom::new(minidom::Kind::MathMlDocument, "");
    obj.set("dom", dom.obj());
}

fn printer_method(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "_print" => {
            let [expr] = args.bind(["expr"], 1);
            let expr = expr.expect("required");
            match printer_of(obj).print_known(&expr) {
                Some(node) => answer(obj, &node),
                // emptyPrinter
                None => Obj::str(&super::obj_from_py(&expr).py_str()),
            }
        }
        "emptyPrinter" => {
            let [expr] = args.bind(["expr"], 1);
            Obj::str(&super::obj_from_py(&expr.expect("required")).py_str())
        }
        "_as_ordered_terms" => {
            let [expr, order] = args.bind(["expr", "order"], 1);
            let Some(Obj::Expr(e)) = expr else {
                return None;
            };
            let p = printer_of(obj);
            let terms = super::as_ordered_terms(p.order(), &e, order_text(order).as_deref());
            Obj::list(terms.into_iter().map(Obj::Expr).collect())
        }
        _ => return None,
    })
}

/// An argument `order=None`.
fn order_text(order: Option<Obj>) -> Option<String> {
    match order {
        None | Some(Obj::None) => None,
        Some(Obj::Str(s)) => Some(s.to_string()),
        Some(o) => not_ported(format!("printing with the order {o:?}")),
    }
}

fn method(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        init(obj, args);
        return Some(Obj::None);
    }
    let p = printer_of(obj);
    if let Some(s) = sign(name) {
        let [] = args.bind([], 0);
        return Some(answer(obj, &text("mo", s)));
    }
    let node = match name {
        "doprint" => {
            let [expr] = args.bind(["expr"], 1);
            return Some(Obj::str(&p.doprint(&expr.expect("required"))));
        }
        "_split_super_sub" => {
            let [Some(Obj::Str(name))] = args.bind(["name"], 1) else {
                return None;
            };
            let (name, supers, subs) = p.split_super_sub(name.to_string());
            let list = |v: Vec<String>| Obj::list(v.iter().map(|s| Obj::str(s)).collect());
            return Some(Obj::tuple(vec![Obj::str(&name), list(supers), list(subs)]));
        }
        "mathml_tag" => {
            let [e] = args.bind(["e"], 1);
            let tag = match (e.expect("required"), p.presentation) {
                (Obj::Expr(e), _) => p.tag(&e),
                // (a bool too)
                (Obj::Int(_) | Obj::Bool(_), false) => "cn".to_string(),
                (Obj::Int(_) | Obj::Bool(_), true) => "mn".to_string(),
                (Obj::None, false) => "nonetype".to_string(),
                (Obj::None, true) => "None".to_string(),
                _ => return None,
            };
            return Some(Obj::str(&tag));
        }
        "_paren_comma_separated" | "_paren_bar_separated" => {
            if !args.kw.is_empty() {
                type_error(format!("{name}() got an unexpected keyword argument"));
            }
            let all = args.pos.iter().map(|x| p.print_obj(x)).collect();
            let sep = if name == "_paren_bar_separated" {
                "|"
            } else {
                ","
            };
            paren(joined(all, sep))
        }
        "parenthesize" => {
            let [item, level, strict] = args.bind(["item", "level", "strict"], 2);
            let (Some(Obj::Expr(e)), Some(Obj::Int(level))) = (item, level) else {
                return None;
            };
            let level = level.as_i64().and_then(|i| i32::try_from(i).ok())?;
            p.parenthesize(&e, level, strict.is_some_and(|s| s.truthy()))
        }
        "_get_printed_Rational" => {
            let [e, folded] = args.bind(["e", "folded"], 1);
            match e {
                Some(Obj::Expr(e)) if e.is_Rational() => {
                    p.printed_Rational(&e, folded.is_some_and(|f| f.truthy()))
                }
                _ => return None,
            }
        }
        name => print_method(&p, name, args)?,
    };
    Some(answer(obj, &node))
}

/// What `_l_paren()` and its like put in an `mo`.
fn sign(name: &str) -> Option<&'static str> {
    Some(match name {
        "_l_paren" => "(",
        "_r_paren" => ")",
        "_l_brace" => "{",
        "_r_brace" => "}",
        "_comma" => ",",
        "_bar" => "|",
        "_semicolon" => ";",
        _ => return None,
    })
}

/// `self._print_<Class>(expr)`, for an object that `_print` can give it.
fn print_method(p: &MathMlPrinter, name: &str, args: &mut Args) -> Option<Node> {
    let short = name.strip_prefix("_print_")?;
    let function = p.method_for(short)?;
    match name {
        "_print_operator_after" => {
            let [op, e] = args.bind(["op", "expr"], 2);
            let (Some(Obj::Str(op)), Some(Obj::Expr(e))) = (op, e) else {
                return None;
            };
            let e = p.parenthesize(&e, super::precedence::PREC_FUNC, false);
            return Some(el("mrow", vec![e, text("mo", &*op)]));
        }
        "_print_re_im" => {
            let [c, e] = args.bind(["c", "expr"], 2);
            let (Some(Obj::Str(c)), Some(e)) = (c, e) else {
                return None;
            };
            return Some(el(
                "mrow",
                vec![text("mi", &*c), paren(vec![p.print_obj(&e)])],
            ));
        }
        "_print_number_function" => {
            let [e, name] = args.bind(["e", "name"], 2);
            let (Some(Obj::Expr(e)), Some(Obj::Str(name))) = (e, name) else {
                return None;
            };
            return Some(p.number_function(&e, &name));
        }
        _ => {}
    }
    let (mut order, mut style) = (None, None);
    let e = match function {
        "_print_Add" => {
            let [e, given] = args.bind(["expr", "order"], 1);
            order = order_text(given);
            e
        }
        "_print_Symbol" if p.presentation => {
            let [e, given] = args.bind(["sym", "style"], 1);
            style = given;
            e
        }
        _ => {
            let [e] = args.bind(["expr"], 1);
            e
        }
    };
    let bold = matches!(&style, Some(Obj::Str(s)) if &**s == "bold");
    let e: Expr = match e.expect("required") {
        Obj::Expr(e) => e,
        o => {
            // the Python objects that have a method of this name
            let class = crate::parsing::eval::type_name(&o);
            return (class == short).then(|| p.print_obj(&o));
        }
    };
    if !PRINT_NAMES[e.cls() as usize].contains(&short) {
        // (the method would find other attributes than it expects)
        return None;
    }
    Some(match function {
        "_print_Add" => p.print_Add(&e, order.as_deref()),
        "_print_Symbol" if bold => p.presentation_Symbol(&e, true),
        f if p.presentation => p.presentation_method(f, &e),
        f => p.content_method(f, &e),
    })
}
