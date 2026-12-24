//! Small helpers of several modules: `cmath`, `sympy.plotting.utils`,
//! `ExprBuilder`, `LRARational`, and tables of `sympy.logic.boolalg`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::logic::simplify::patterns;
use crate::rounding;
use crate::traversal::Keys;

use super::super::ast::Kind;
use super::super::dispatch;
use super::super::eval::{self, Args, index, is_plain, py_eq, sympify, type_error, type_name};
use super::super::instance::Instance;
use super::super::pyobj::Obj;
use super::super::routes::given;
use super::{expr, int, required};

const BUILDER: &str = "sympy.core.expr.ExprBuilder";
const LRA_RATIONAL: &str = "sympy.logic.algorithms.lra_theory.LRARational";

pub(super) const CLASSES: &[&str] = &[BUILDER, LRA_RATIONAL];

// ---------------------------------------------------------------------------
// cmath

/// `complex(z)`.
fn complex(o: &Obj) -> (f64, f64) {
    match o {
        Obj::Complex(re, im) => (*re, *im),
        Obj::Float(x) => (*x, 0.0),
        Obj::Int(_) | Obj::Bool(_) => (eval::int_to_float(&index(o).expect("an int")), 0.0),
        Obj::Expr(e) if e.is_a(Tag::Expr) && is_plain(e) => rounding::py_complex(e),
        o => not_ported(format!("cmath with a {}", type_name(o))),
    }
}

/// `cmath.tanh(x + iy)`, as CPython computes it.
fn tanh(x: f64, y: f64) -> (f64, f64) {
    let (tx, ty, cx) = (x.tanh(), y.tan(), 1.0 / x.cosh());
    let txty = tx * ty;
    let denom = 1.0 + txty * txty;
    (tx * (1.0 + ty * ty) / denom, ((ty / denom) * cx) * cx)
}

fn cmath(name: &str, o: &Obj) -> Option<Obj> {
    if !matches!(
        name,
        "cos" | "sin" | "tan" | "cosh" | "sinh" | "tanh" | "exp"
    ) {
        return None;
    }
    let (x, y) = complex(o);
    // (CPython has tables for these, and other formulas near an overflow)
    if !x.is_finite() || !y.is_finite() || x.abs() > 300.0 || y.abs() > 300.0 {
        not_ported("cmath with a number of this size");
    }
    let sinh = |x: f64, y: f64| (y.cos() * x.sinh(), y.sin() * x.cosh());
    let cosh = |x: f64, y: f64| (y.cos() * x.cosh(), y.sin() * x.sinh());
    // sin(z) = -i sinh(iz), cos(z) = cosh(iz), tan(z) = -i tanh(iz)
    let turned = |(re, im): (f64, f64)| (im, -re);
    let (re, im) = match name {
        "sinh" => sinh(x, y),
        "cosh" => cosh(x, y),
        "tanh" => tanh(x, y),
        "sin" => turned(sinh(-y, x)),
        "cos" => cosh(-y, x),
        "tan" => turned(tanh(-y, x)),
        _ => (x.exp() * y.cos(), x.exp() * y.sin()),
    };
    Some(Obj::Complex(re, im))
}

// ---------------------------------------------------------------------------
// sympy.plotting.utils

/// `_plot_sympify(args)`.
fn plot_sympify(args: &Obj) -> Obj {
    if matches!(args, Obj::Expr(e) if e.is_a(Tag::Expr)) {
        return args.clone();
    }
    let part = |a: Obj| match &a {
        Obj::List(_) | Obj::Tuple(_) => {
            // Tuple(*items, sympify=False)
            let items = dispatch::iterate(&plot_sympify(&a));
            let sympified = |o: &Obj| match o {
                Obj::Expr(e) => e.clone(),
                Obj::Str(s) => crate::symbol::str(s),
                o => not_ported(format!("a Tuple that holds a {}", type_name(o))),
            };
            if items.iter().any(|o| matches!(o, Obj::Str(_))) {
                not_ported("a Tuple that holds a string");
            }
            expr(crate::containers::tuple(
                items.iter().map(sympified).collect(),
            ))
        }
        Obj::Str(_) | Obj::Dict(_) => a,
        a if a.as_expr().is_none() && a.callable() => a.clone(),
        Obj::Inst(i) if i.path() == "sympy.physics.vector.vector.Vector" => a,
        a => sympify(a),
    };
    Obj::list(dispatch::iterate(args).into_iter().map(part).collect())
}

/// `_get_free_symbols(exprs)`.
fn plot_symbols(exprs: &Obj) -> Vec<Expr> {
    let items = match exprs {
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) => dispatch::iterate(exprs),
        o => vec![o.clone()],
    };
    if items.iter().all(|o| o.as_expr().is_none() && o.callable()) {
        return vec![];
    }
    let items: Vec<Expr> = (items.iter())
        .map(|o| match o {
            Obj::Expr(e) => e.clone(),
            o => not_ported(format!("the free symbols of a {} to plot", type_name(o))),
        })
        .collect();
    let mut out: Vec<Expr> = vec![];
    let add = |e: Expr, out: &mut Vec<Expr>| {
        if !out.contains(&e) {
            out.push(e);
        }
    };

    for e in &items {
        for x in crate::traversal::preorder_traversal(e, Keys::None) {
            if x.is_cls(C::Indexed) || x.is_a(Tag::AppliedUndef) {
                add(x, &mut out);
            }
        }
    }
    if out.is_empty() {
        for x in items.iter().flat_map(|e| e.free_symbols()) {
            add(x, &mut out);
        }
    }
    out
}

/// `_create_ranges(exprs, ranges, npar, label, params)`, which changes the
/// list `ranges`.
fn create_ranges(mut args: Args) -> Obj {
    let [exprs, ranges, npar, _, params] =
        args.bind(["exprs", "ranges", "npar", "label", "params"], 3);
    let ranges = required(ranges);
    let Obj::List(list) = &ranges else {
        not_ported("_create_ranges with ranges that are no list")
    };
    let npar = index(&required(npar))
        .and_then(|n| n.as_i64())
        .unwrap_or_else(|| not_ported("this number of parameters")) as usize;
    let mut free = plot_symbols(&required(exprs));
    if let Some(p) = given(params) {
        let keys = dispatch::iterate(&p);
        free.retain(|s| !keys.iter().any(|k| k.as_expr() == Some(s)));
    }
    let error = |m: &str| -> ! { raise(ErrorKind::ValueError, m) };
    if free.len() > npar {
        error("Too many free symbols.");
    }
    let mut v = list.borrow().clone();
    if v.len() > npar {
        error("Too many ranges.");
    }
    let of = |v: &[Obj]| {
        let mut out: Vec<Expr> = vec![];
        for r in v {
            match dispatch::subscript(r, &int(0)) {
                Obj::Expr(s) if !out.contains(&s) => out.push(s),
                Obj::Expr(_) => {}
                _ => not_ported("a range of another object than a symbol"),
            }
        }
        out
    };
    let named = of(&v);
    if named.len() != v.len() {
        error("Multiple ranges with the same symbol");
    }
    let range = |s: Expr| {
        expr(crate::containers::tuple(vec![
            s,
            Expr::integer(-10),
            Expr::integer(10),
        ]))
    };
    if v.len() < npar {
        let missing: Vec<&Expr> = free.iter().filter(|s| !named.contains(s)).collect();
        if missing.len() > 1 {
            not_ported("default ranges in the order of a Python set");
        }
        v.extend(missing.into_iter().cloned().map(range));
        while v.len() < npar {
            v.push(range(crate::symbol::dummy(None, &[])));
        }
        *list.borrow_mut() = v.clone();
    }
    if free.len() == npar {
        let named = of(&v);
        if free.iter().any(|s| !named.contains(s)) {
            error("Incompatible free symbols of the expressions with the ranges.");
        }
    }
    ranges
}

// ---------------------------------------------------------------------------
// ExprBuilder and LRARational

/// `ExprBuilder._build_args(args)`.
fn built(args: &Obj) -> Vec<Obj> {
    let build = |a: Obj| match &a {
        Obj::Inst(i) if i.is(BUILDER) => dispatch::method(&a, "build", vec![], vec![]),
        _ => a,
    };
    dispatch::iterate(args).into_iter().map(build).collect()
}

fn lra_rational(value: Vec<Obj>) -> Obj {
    let value = vec![("value", Obj::tuple(value))];
    Obj::Inst(Instance::new(LRA_RATIONAL, Obj::None, value))
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("cmath.") {
        return match args.pos.as_slice() {
            [z] => cmath(name, z).ok_or(args),
            _ => Err(args),
        };
    }
    Ok(match target {
        "sympy.logic.boolalg._simplify_patterns_and"
        | "sympy.logic.boolalg._simplify_patterns_and3"
        | "sympy.logic.boolalg._simplify_patterns_or"
        | "sympy.logic.boolalg._simplify_patterns_xor" => {
            let name = target.rsplit('_').next().expect("a name");
            let pair = |(p, s): &(Expr, Expr)| Obj::tuple(vec![expr(p.clone()), expr(s.clone())]);
            Obj::tuple(patterns(name).iter().map(pair).collect())
        }
        "sympy.plotting.utils._plot_sympify" => {
            let [a] = args.bind(["args"], 1);
            plot_sympify(&required(a))
        }
        "sympy.utilities.lambdify.implemented_function" => {
            let [f, implementation] = args.bind(["symfunc", "implementation"], 2);
            let made = match required(f) {
                Obj::UndefFunction(f) => f,
                Obj::Str(name) => {
                    crate::functions::application::undefined_function(&name, &[], None)
                }
                _ => raise(
                    ErrorKind::ValueError,
                    "symfunc should be either a string or an UndefinedFunction instance.",
                ),
            };
            Obj::UndefFunction(made.with_imp(&required(implementation)))
        }
        "sympy.plotting.utils._create_ranges" => create_ranges(args),
        BUILDER => {
            let [op, a, validator, check] = args.bind(["op", "args", "validator", "check"], 1);
            let op = required(op);
            if !op.callable() {
                type_error("this op needs to be callable");
            }
            if given(validator).is_some() {
                not_ported("an ExprBuilder with a validator");
            }
            drop(check);
            let slots = vec![
                ("op", op),
                ("args", given(a).unwrap_or_else(|| Obj::list(vec![]))),
                ("validator", Obj::None),
            ];
            Obj::Inst(Instance::new(BUILDER, Obj::None, slots))
        }
        LRA_RATIONAL => {
            let [r, d] = args.bind(["rational", "delta"], 2);
            lra_rational(vec![required(r), required(d)])
        }
        _ => return Err(args),
    })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::SubsSet(s) = o {
        let pair = |(k, v): (&Expr, &Expr)| (expr(k.clone()), expr(v.clone()));
        let items = s.vars.iter().map(pair);
        return Ok(Obj::list(match name {
            "keys" => items.map(|p| p.0).collect(),
            "values" => items.map(|p| p.1).collect(),
            "items" => items.map(|(k, v)| Obj::tuple(vec![k, v])).collect(),
            _ => return Err(args),
        }));
    }
    let Obj::Inst(i) = o else { return Err(args) };
    if !i.is(BUILDER) || !matches!(i.get("validator"), Obj::None) {
        return Err(args);
    }
    Ok(match name {
        "build" => eval::call(&i.get("op"), built(&i.get("args")), vec![]),
        "append_argument" => {
            let [a, _] = args.bind(["arg", "check"], 1);
            let Obj::List(v) = i.get("args") else {
                not_ported("append_argument with args that are no list")
            };
            v.borrow_mut().push(required(a));
            Obj::None
        }
        "validate" => Obj::None,
        _ => return Err(args),
    })
}

fn rational_value(o: &Obj) -> Option<Obj> {
    match o {
        Obj::Inst(i) if i.is(LRA_RATIONAL) => Some(i.get("value")),
        _ => None,
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let (a, b) = (rational_value(a)?, rational_value(b)?);
    Some(py_eq(&a, &b))
}

pub(super) fn order(op: crate::relational::CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let (a, b) = (rational_value(a)?, rational_value(b)?);
    Some(eval::order(op, &a, &b))
}

/// `a op b` of `LRARational`s.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let v = dispatch::iterate(&rational_value(a)?);
    let w = match (op, rational_value(b)) {
        (Kind::Add | Kind::Sub, Some(w)) => dispatch::iterate(&w),
        (Kind::Mult, None) => vec![b.clone(), b.clone()],
        _ => return None,
    };
    let parts = v.iter().zip(&w).map(|(x, y)| eval::binop(op, x, y));
    Some(lra_rational(parts.collect()))
}
