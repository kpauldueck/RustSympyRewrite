//! Single methods and properties that give or take Python's own objects.

use rsympy_mpf::Rnd;
use rsympy_mpf::ctx::Value;
use rsympy_mpf::{from_float, from_str};

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Closure;
use crate::parsing::routes::sympified;
use crate::parsing::{dispatch, matobj};
use crate::random;

use super::{expr, int, mpnum, required};

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        // (sympify makes a matrix immutable)
        "sympy.core.evalf.N" if args.pos.first().is_some_and(matobj::is_matrix) => {
            let m = dispatch::method(&args.pos.remove(0), "as_immutable", vec![], vec![]);
            Ok(dispatch::method(&m, "evalf", args.pos, args.kw))
        }
        "sympy.core.decorators._sympifyit" => {
            let [arg, retval] = args.bind(["arg", "retval"], 1);
            let captured = vec![
                ("arg".to_string(), required(arg)),
                ("retval".to_string(), retval.unwrap_or(Obj::None)),
            ];
            let name = "_sympifyit.<locals>.deco";
            Ok(Closure::object("sympy.core.decorators", name, 0, captured))
        }
        "builtins.hasattr" => match args.pos.as_slice() {
            // the methods that a class defines or inherits
            [Obj::Entry(class), Obj::Str(name)]
                if class.target == "sympy.assumptions.wrapper.AssumptionsWrapper" =>
            {
                match name.strip_prefix("_eval_is_") {
                    Some(fact) if crate::facts::Fact::from_name(fact).is_some() => {
                        Ok(Obj::Bool(true))
                    }
                    _ => Err(args),
                }
            }
            _ => Err(args),
        },
        // (with mpmath's usual precision)
        "mpmath.ctx_mp_python.mpf" => match args.pos.as_slice() {
            [Obj::Float(x)] if args.kw.is_empty() => Ok(mpnum::from_value(&Value::Mpf(
                from_float(*x, 53, Rnd::Nearest),
            ))),
            [Obj::Str(text)] if args.kw.is_empty() => match from_str(text, 53, Rnd::Nearest) {
                Ok(x) => Ok(mpnum::from_value(&Value::Mpf(x))),
                Err(_) => Err(args),
            },
            _ => Err(args),
        },
        STR_PRINTER if args.pos.is_empty() && args.kw.is_empty() => Ok(Obj::Inst(Instance::new(
            STR_PRINTER,
            Obj::None,
            vec![
                ("_str", dispatch::object("builtins.str", true)),
                ("_settings", usual_settings()),
                ("_context", Obj::dict(vec![])),
                ("_print_level", int(0)),
            ],
        ))),
        _ => Err(args),
    }
}

/// `StrPrinter()`, with the usual settings.
const STR_PRINTER: &str = "sympy.printing.str.StrPrinter";

/// `StrPrinter._default_settings`.
fn usual_settings() -> Obj {
    let setting = |name: &str, v: Obj| (Obj::str(name), v);
    Obj::dict(vec![
        setting("order", Obj::None),
        setting("full_prec", Obj::str("auto")),
        setting("sympy_integers", Obj::Bool(false)),
        setting("abbrev", Obj::Bool(false)),
        setting("perm_cyclic", Obj::Bool(true)),
        setting("min", Obj::None),
        setting("max", Obj::None),
        setting("dps", Obj::None),
    ])
}

fn is_usual_printer(p: &Instance) -> bool {
    p.is(STR_PRINTER) && py_eq(&p.get("_settings"), &usual_settings())
}

/// `M.table(printer, rowstart='[', rowend=']', rowsep='\n', colsep=', ',
/// align='right')`.
fn table(m: &Obj, mut args: Args) -> Result<Obj, Args> {
    let (Some(matrix), Some(Obj::Inst(p))) = (matobj::matrix(m), args.pos.first()) else {
        return Err(args);
    };
    if !is_usual_printer(p) {
        return Err(args);
    }
    let names = ["printer", "rowstart", "rowend", "rowsep", "colsep", "align"];
    let [_, start, end, rowsep, colsep, align] = args.bind(names, 1);
    let text = |o: Option<Obj>, default: &str| match o {
        None => default.to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => not_ported("a table of a matrix with this setting"),
    };
    let (start, end) = (text(start, "["), text(end, "]"));
    let (rowsep, colsep) = (text(rowsep, "\n"), text(colsep, ", "));
    let align = text(align, "right");
    let (rows, cols) = matrix.shape();
    if rows == 0 || cols == 0 {
        return Ok(Obj::str("[]"));
    }
    let cells: Vec<Vec<String>> = (0..rows)
        .map(|i| (0..cols).map(|j| matrix.get(i, j).to_string()).collect())
        .collect();
    let len = |s: &str| s.chars().count();
    let pad = |s: &String, j: usize| {
        let width = cells.iter().map(|r| len(&r[j])).max().unwrap_or(0);
        let more = width - len(s);
        // (as str.center does)
        let left = match align.as_str() {
            "left" | "<" => 0,
            "right" | ">" => more,
            "center" | "^" => more / 2 + (more & width & 1),
            _ => raise(ErrorKind::KeyError, align.clone()),
        };
        format!("{}{s}{}", " ".repeat(left), " ".repeat(more - left))
    };
    let row = |r: &Vec<String>| {
        let r: Vec<String> = r.iter().enumerate().map(|(j, s)| pad(s, j)).collect();
        format!("{start}{}{end}", r.join(&colsep))
    };
    let rows: Vec<String> = cells.iter().map(row).collect();
    Ok(Obj::str(&rows.join(&rowsep)))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (o, "table") if matobj::is_matrix(o) => table(o, args),
        (Obj::Inst(p), "doprint" | "_print" | "emptyPrinter") if is_usual_printer(p) => {
            let [e] = args.bind(["expr"], 1);
            Ok(match required(e) {
                Obj::Str(s) => Obj::Str(s),
                e => Obj::str(&sympified(Some(e)).to_string()),
            })
        }
        (Obj::Expr(e), "doit_numerically") if e.is_cls(C::Derivative) => {
            let [z0] = args.bind(["z0"], 1);
            let z0 = required(z0);
            Ok(expr(random::doit_numerically(e, &sympified(Some(z0)))))
        }
        _ => Err(args),
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match (o, name) {
        // mpmath.mpf(self._mpf_), rounded to mpmath's precision
        (Obj::Expr(e), "num") if e.is_cls(C::Float) => {
            let raw = mpnum::from_mpm(evalf::to_mpmath(e, evalf_prec(e), false));
            mpnum::unary(Some(Kind::UAdd), &raw)
        }
        (Obj::Expr(e), "numerator" | "denominator") if e.is_Rational() => {
            Some(int(if name == "numerator" { e.p() } else { e.q() }))
        }
        _ => None,
    }
}

/// `PartComponent.__eq__`.
pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let part = |o: &Obj| match o {
        Obj::Inst(i) if i.is("sympy.utilities.enumerative.PartComponent") => {
            Some(["c", "u", "v"].map(|n| i.find(n)))
        }
        _ => None,
    };
    let (x, y) = (part(a)?, part(b)?);
    Some(x.iter().zip(&y).all(|(x, y)| match (x, y) {
        (Some(x), Some(y)) => py_eq(x, y),
        _ => raise(ErrorKind::AttributeError, "c"),
    }))
}

fn evalf_prec(e: &crate::expr::Expr) -> i64 {
    e.as_float().expect("a Float").1
}
