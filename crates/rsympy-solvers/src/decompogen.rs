//! `sympy.solvers.decompogen`.

use rsympy_core::error::{ErrorKind, catch_kind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::exponential::exp_arg;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify, sympify_expr};
use rsympy_core::{ClassId as C, Tag};

use crate::need_solveset as need;

/// The functions of this module, by the name after `sympy.solvers.decompogen.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(Obj::Expr).collect());
    Ok(match name {
        "decompogen" => {
            let [f, symbol] = args.bind(["f", "symbol"], 2);
            match sympify(&f.expect("required")) {
                Obj::Expr(f) => list(decompogen(&f, &sympify_expr(&symbol.expect("required")))),
                _ => raise(ErrorKind::TypeError, "expecting Expr"),
            }
        }
        "compogen" => {
            let [g_s, symbol] = args.bind(["g_s", "symbol"], 2);
            let g_s = rsympy_core::parsing::dispatch::iterate(&g_s.expect("required"));
            match g_s.as_slice() {
                [first] => return Ok(first.clone()),
                [Obj::Int(_) | Obj::Float(_), ..] => raise(
                    ErrorKind::AttributeError,
                    "a number has no attribute 'subs'",
                ),
                _ => {}
            }
            let g_s: Vec<Expr> = g_s.iter().map(sympify_expr).collect();
            Obj::Expr(compogen(&g_s, &sympify_expr(&symbol.expect("required"))))
        }
        _ => return Err(args),
    })
}

/// `decompogen(f, symbol)`.
pub fn decompogen(f: &Expr, symbol: &Expr) -> Vec<Expr> {
    if !f.is_a(Tag::Expr) || f.is_Relational() {
        raise(
            ErrorKind::TypeError,
            format!("expecting Expr but got: `{}`", f.class_name()),
        );
    }
    if !f.free_symbols().contains(symbol) {
        return vec![f.clone()];
    }

    // ===== Simple Functions ===== #
    if f.is_a(Tag::Function) || f.is_Pow() {
        let arg = if f.is_Pow() && f.arg(0).is_cls(C::Exp1) {
            exp_arg(f)
        } else {
            f.arg(0)
        };
        if arg == symbol {
            return vec![f.clone()];
        }
        let mut out = vec![f.subs(arg, symbol)];
        out.extend(decompogen(arg, symbol));
        return out;
    }

    // ===== Min/Max Functions ===== #
    if f.is_a(Tag::MinMaxBase) {
        let mut args = f.args().to_vec();
        let mut d0: Option<Vec<Expr>> = None;
        let mut first = None; // d[0]
        for arg in &mut args {
            if !rsympy_core::basic::has_free(
                arg,
                &[rsympy_core::basic::Pattern::Expr(symbol.clone())],
            ) {
                continue;
            }
            let mut d = decompogen(arg, symbol);
            if d.len() == 1 {
                d.insert(0, symbol.clone());
            }
            let rest = d.split_off(1);
            let head = d.pop().expect("d is not empty");
            match &d0 {
                None => d0 = Some(rest),
                Some(d0) if *d0 != rest => {
                    // decomposition is not the same for each arg:
                    // mark as having no decomposition
                    first = Some(symbol.clone());
                    break;
                }
                Some(_) => {}
            }
            *arg = head.clone();
            first = Some(head);
        }
        if first.as_ref() == Some(symbol) {
            return vec![f.clone()];
        }
        let mut out = vec![f.func(args)];
        out.extend(d0.unwrap_or_default());
        return out;
    }

    // ===== Convert to Polynomial ===== #
    let fp = need::Poly::new(f, &[]);
    let gens: Vec<Expr> = fp
        .gens()
        .into_iter()
        .filter(|x| x.free_symbols().contains(symbol))
        .collect();
    if let [g] = gens.as_slice()
        && g != symbol
    {
        if g == f {
            // (such as a Derivative: the same call again and again)
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        let mut out = vec![f.subs(g, symbol)];
        out.extend(decompogen(g, symbol));
        return out;
    }

    // ===== Polynomial decompose() ====== #
    catch_kind(ErrorKind::ValueError, || need::decompose(f)).unwrap_or_else(|| vec![f.clone()])
}

/// `compogen(g_s, symbol)`.
pub fn compogen(g_s: &[Expr], symbol: &Expr) -> Expr {
    let Some((first, rest)) = g_s.split_first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    rest.iter().fold(first.clone(), |e, g| e.subs(symbol, g))
}
