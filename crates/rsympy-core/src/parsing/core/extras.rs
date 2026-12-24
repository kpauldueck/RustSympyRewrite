//! Single methods and properties that give or take Python's own objects.

use rsympy_mpf::Rnd;
use rsympy_mpf::ctx::{self as mp, Value};
use rsympy_mpf::{from_float, from_str};

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::{Closure, Native};
use crate::parsing::routes::sympified;
use crate::parsing::{dispatch, lambdify, matobj, utilities};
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
        Native::WRAPS if args.kw.is_empty() && args.pos.len() == 1 => {
            Ok(Native::returned(Native::WRAPS, vec![args.pos.remove(0)]))
        }
        "itertools.permutations" if args.kw.is_empty() => {
            let items = |o: &Obj| dispatch::iterate(o);
            let (items, r) = match args.pos.as_slice() {
                [v] | [v, Obj::None] => (items(v), None),
                [v, Obj::Int(r)] if !r.is_negative() => (items(v), r.as_i64()),
                _ => return Err(args),
            };
            let r = r.map_or(items.len(), |r| r as usize);
            if items.len() > 9 && r > 4 {
                not_ported("so many permutations"); // (it makes them all)
            }
            let all = utilities::iterables::permutations(&items, r);
            Ok(Obj::iter(all.into_iter().map(Obj::tuple)))
        }
        "mpmath.ctx_mp_python.mpc" => lambdify::mpmath_function("mpc", args),
        "mpmath.ctx_mp_python.mpf" => match args.pos.as_slice() {
            [Obj::Float(x)] if args.kw.is_empty() => Ok(mpnum::from_value(&Value::Mpf(
                from_float(*x, mp::prec(), Rnd::Nearest),
            ))),
            [Obj::Str(text)] if args.kw.is_empty() => {
                match from_str(text, mp::prec(), Rnd::Nearest) {
                    Ok(x) => Ok(mpnum::from_value(&Value::Mpf(x))),
                    Err(_) => Err(args),
                }
            }
            _ => Err(args),
        },
        _ => Err(args),
    }
}

/// `M.table(printer, rowstart='[', rowend=']', rowsep='\n', colsep=', ',
/// align='right')`.
fn table(m: &Obj, mut args: Args) -> Result<Obj, Args> {
    let (Some(matrix), Some(printer @ Obj::Printer(_))) = (matobj::matrix(m), args.pos.first())
    else {
        return Err(args);
    };
    let printer = printer.clone();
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
    let cell = |i, j| {
        let x = expr(matrix.get(i, j).clone());
        match dispatch::method(&printer, "_print", vec![x], vec![]) {
            Obj::Str(s) => s.to_string(),
            _ => not_ported("a table of a matrix with this printer"),
        }
    };
    let cells: Vec<Vec<String>> = (0..rows)
        .map(|i| (0..cols).map(|j| cell(i, j)).collect())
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
        (Obj::Expr(e), "num")
            if (e.is_cls(C::Float) || crate::codegen::fnodes::is_literal(e.cls())) =>
        {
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
