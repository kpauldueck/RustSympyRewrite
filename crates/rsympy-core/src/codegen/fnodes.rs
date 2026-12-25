//! `sympy.codegen.fnodes`: syntax tree nodes of Fortran.

use super::ast;
use super::cnodes::function_call;
use crate::construct;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::Head;
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::parsing::calls;
use crate::parsing::eval::sympify_expr;

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// `FFunction` and its subclasses, which only have a name and `nargs`.
struct FortranFunction(C);

impl Head for FortranFunction {
    fn class_id(&self) -> C {
        self.0
    }
}

/// The head of a function class of this module.
pub(crate) fn head(cls: C) -> Option<&'static dyn Head> {
    static HEADS: [FortranFunction; 7] = [
        FortranFunction(C::FFunction),
        FortranFunction(C::F95Function),
        FortranFunction(C::Isign),
        FortranFunction(C::Dsign),
        FortranFunction(C::Cmplx),
        FortranFunction(C::FKind),
        FortranFunction(C::FMerge),
    ];
    HEADS
        .iter()
        .find(|h| h.0 == cls)
        .map(|h| h as &'static dyn Head)
}

/// `_name(arg)`: `arg.name if hasattr(arg, 'name') else String(arg)`.
pub(crate) fn name_of(arg: &Obj) -> Expr {
    if let Obj::Expr(e) = arg {
        if let Some(n) = ast::field(e, "name") {
            return n.clone();
        }
        let string = matches!(e.cls(), C::StringToken | C::QuotedString | C::Comment);
        if !string && (e.name().is_some() || calls::class_has_attribute(e, "name")) {
            // (a Python string, which a Token takes as it is)
            not_ported("a Token that holds a Python string");
        }
    }
    ast::new_token(C::StringToken, vec![arg.clone()], vec![])
}

/// `arg if isinstance(arg, use_rename) else use_rename(*arg)`.
pub(crate) fn use_rename(arg: &Obj) -> Expr {
    match arg {
        Obj::Expr(e) if e.is_cls(C::UseRename) => e.clone(),
        o => ast::new_token(C::UseRename, ast::items(o), vec![]),
    }
}

/// `Extent(*args)`.
pub fn extent(args: &[Obj]) -> Expr {
    let args = match args {
        [low, high] => vec![sympify_expr(low), sympify_expr(high)],
        [] | [Obj::None] => vec![],
        [Obj::Str(t)] if &**t == ":" => vec![],
        // (none == None)
        [Obj::Expr(e)] if e.is_cls(C::NoneToken) => vec![],
        _ => value_error("Expected 0 or 2 args (or one argument == None or ':')"),
    };
    construct::raw(C::Extent, args)
}

/// `dimension(*args)`.
pub fn dimension(args: &[Obj]) -> Expr {
    if args.len() > 7 {
        value_error("Fortran only supports up to 7 dimensional arrays");
    }
    let parameter = |arg: &Obj| match arg {
        Obj::Expr(e) if e.is_cls(C::Extent) => e.clone(),
        Obj::Str(t) if &**t == ":" => extent(&[]),
        Obj::Str(t) => ast::string(t),
        o if ast::iterable(o) => extent(&ast::items(o)),
        o => sympify_expr(o),
    };
    let parameters = args.iter().map(parameter).collect();
    if args.is_empty() {
        value_error("Need at least one dimension");
    }
    ast::attribute("dimension", parameters)
}

/// `array(symbol, dim, intent, attrs=attrs, value=value, type=type)`.
pub fn array(
    symbol: &Obj,
    dim: &Obj,
    intent: Option<&Obj>,
    attrs: Option<&Obj>,
    value: Option<&Obj>,
    type_: Option<&Obj>,
) -> Expr {
    let dim = match dim {
        Obj::Expr(e) if e.is_cls(C::Attribute) => {
            if ast::text(e.arg(0)) != "dimension" {
                value_error("Got an unexpected Attribute argument as dim");
            }
            e.clone()
        }
        o => dimension(&ast::items(o)),
    };
    let mut attrs = attrs.map_or_else(Vec::new, ast::items);
    attrs.push(Obj::Expr(dim));
    if let Some(intent) = intent.filter(|i| !matches!(i, Obj::None)) {
        let intents = ["in", "out", "inout"];
        let attribute = |i: &str| ast::attribute(&format!("intent_{i}"), vec![]);
        attrs.push(Obj::Expr(match intent {
            Obj::Expr(e) if intents.iter().any(|i| attribute(i) == *e) => e.clone(),
            Obj::Str(t) if intents.contains(&&**t) => attribute(t),
            _ => raise(ErrorKind::KeyError, "intent"),
        }));
    }
    let attrs = Obj::list(attrs);
    match type_.filter(|t| !matches!(t, Obj::None)) {
        None => ast::deduced(C::Variable, symbol, value, Some(&attrs), true),
        Some(t) => ast::new_token(
            C::Variable,
            vec![symbol.clone(), t.clone()],
            vec![
                ("value".to_string(), value.cloned().unwrap_or(Obj::None)),
                ("attrs".to_string(), attrs),
            ],
        ),
    }
}

/// `allocated(array)`, `lbound(array, dim, kind)`, `shape(source, kind)`,
/// ...: a call with the first argument and those of the others that are
/// true.
pub fn intrinsic(name: &str, first: &Obj, others: &[Option<Obj>]) -> Expr {
    let mut args = vec![ast::printable(first)];
    args.extend(
        others
            .iter()
            .flatten()
            .filter(|o| o.truthy())
            .map(ast::printable),
    );
    function_call(name, args)
}

/// `reshape(source, shape, pad, order)`.
pub fn reshape(source: &Obj, shape: &Obj, pad: Option<&Obj>, order: Option<&Obj>) -> Expr {
    let mut args = vec![ast::printable(source), ast::printable(shape)];
    if let Some(pad) = pad.filter(|p| p.truthy()) {
        args.push(ast::printable(pad));
        // (order goes with pad, given or not)
        args.push(ast::printable(order.unwrap_or(&Obj::None)));
    }
    function_call("reshape", args)
}

/// `bind_C(name)`.
pub fn bind_c(name: Option<&Obj>) -> Expr {
    let name = name.filter(|n| n.truthy());
    let string = |n: &Obj| ast::new_token(C::StringToken, vec![n.clone()], vec![]);
    ast::attribute("bind_C", name.map(string).into_iter().collect())
}

/// Whether `cls` is `_literal` or a subclass: a Float with another way to
/// print.
pub(crate) fn is_literal(cls: C) -> bool {
    matches!(cls, C::FortranLiteral | C::LiteralSp | C::LiteralDp)
}

/// `cls(num, dps, precision)` for a literal class.
pub fn literal(cls: C, num: &Obj, dps: Option<Obj>, precision: Option<Obj>) -> Expr {
    let x = calls::new_float(num, dps, precision);
    match x.as_float() {
        Some((m, prec)) => Expr::make(cls, Data::Float(Box::new((m.clone(), prec))), vec![]),
        // nan and the infinities
        None => x,
    }
}

/// The Float that a literal is; any other expression as it is.
pub(crate) fn plain_float(e: &Expr) -> Expr {
    match e.as_float() {
        Some((m, prec)) if is_literal(e.cls()) => {
            Expr::make(C::Float, Data::Float(Box::new((m.clone(), prec))), vec![])
        }
        _ => e.clone(),
    }
}
