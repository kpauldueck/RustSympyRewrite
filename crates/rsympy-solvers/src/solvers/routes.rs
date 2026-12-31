//! The Python arguments of the functions of `sympy.solvers.solvers`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::ErrorKind::{TypeError, ValueError};
use rsympy_core::error::{not_ported, raise};
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, new_set, sympify_expr, type_error};
use rsympy_core::{ClassId as C, Expr};
use rsympy_mpf::ctx::{Num, Value};

use super::nsolve::Fs;
use super::*;
use crate::need_solve::solvers::{matrix, matrix_rows};

/// The functions of `sympy.solvers.solvers` by name.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "solve" => {
            let flags = take_flags(&mut args);
            if args.pos.is_empty() {
                type_error("solve() missing 1 required positional argument: 'f'");
            }
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let f = pos.next().expect("not empty");
            let symbols = symbols(pos.collect());
            if let Obj::Dict(d) = &f {
                refuse_dict(&d.borrow(), &symbols);
            }
            let f = equations(&f);
            solution(solve(f, symbols, flags))
        }
        "checksol" => {
            let flags = take_flags(&mut args);
            args.kw
                .retain(|(k, _)| matches!(k.as_str(), "f" | "symbol" | "sol"));
            let [f, symbol, sol] = args.bind(["f", "symbol", "sol"], 2);
            let (f, symbol) = (f.expect("required"), symbol.expect("required"));
            // (sympify is what the names in SymPy's `subs` do with them)
            let mut sol: Sol = match (sol, &symbol) {
                (Some(sol), _) if !matches!(sol, Obj::None) => {
                    [(sympify_expr(&symbol), sympify_expr(&sol))]
                        .into_iter()
                        .collect()
                }
                (_, Obj::Dict(d)) => d
                    .borrow()
                    .iter()
                    .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                    .collect(),
                _ => raise(ValueError, "Expecting (sym, val) or ({sym: val}, None)"),
            };
            let r = match equations(&f) {
                Eqs::Bare(f) => checksol_dict(&f, &mut sol, &flags),
                Eqs::Many(f) => checksol_many(&f, &mut sol, &flags),
            };
            option_bool(r)
        }
        "denoms" => {
            let (eq, symbols) = first_and_rest(&mut args);
            let symbols = flat(symbols);
            let given = (!symbols.is_empty()).then_some(symbols.as_slice());
            new_set(exprs(denoms(&eq, given)))
        }
        "_simple_dens" => {
            let [f, symbols] = args.bind(["f", "symbols"], 2).map(|o| o.expect("required"));
            new_set(exprs(simple_dens(&sympify_expr(&f), &items(&symbols))))
        }
        "_ispow" => {
            let [e] = args.bind(["e"], 1).map(|o| o.expect("required"));
            Obj::Bool(ispow(&sympify_expr(&e)))
        }
        "recast_to_symbols" => {
            let [eqs, symbols] = args
                .bind(["eqs", "symbols"], 2)
                .map(|o| o.expect("required"));
            if !is_iterable(&eqs) || !is_iterable(&symbols) {
                raise(ValueError, "Both eqs and symbols must be iterable");
            }
            let (f, symbols, swap) = recast_to_symbols(&items(&eqs), &items(&symbols));
            Obj::tuple(vec![
                Obj::list(exprs(f)),
                Obj::list(exprs(symbols)),
                dict(swap),
            ])
        }
        "solve_linear" => {
            let [lhs, rhs, symbols, exclude] = args.bind(["lhs", "rhs", "symbols", "exclude"], 1);
            let lhs = sympify_expr(&lhs.expect("required"));
            let rhs = rhs.map(|r| sympify_expr(&r));
            let symbols = symbols.map(|s| items(&s));
            let exclude = exclude.map_or(vec![], |e| items(&e));
            let (a, b) = solve_linear(&lhs, rhs.as_ref(), symbols.as_deref(), &exclude);
            Obj::tuple(exprs([a, b]))
        }
        "_invert" => {
            let integer_power = args.take("integer_power").is_some_and(|o| o.truthy());
            args.kw.clear();
            let (eq, symbols) = first_and_rest(&mut args);
            let (i, d) = invert(&eq, &symbols, integer_power);
            Obj::tuple(exprs([i, d]))
        }
        "unrad" => {
            let mut flags = UnradFlags::default();
            for (k, v) in std::mem::take(&mut args.kw) {
                match k.as_str() {
                    "_reverse" => flags.reverse = v.truthy(),
                    _ => not_ported(format!("unrad with {k}")),
                }
            }
            let (eq, syms) = first_and_rest(&mut args);
            match unrad(&eq, &syms, flags) {
                None => Obj::None,
                Some((eq, cov)) => {
                    let cov = cov.map_or(vec![], |(p, e)| vec![p, e]);
                    Obj::tuple(vec![Obj::Expr(eq), Obj::list(exprs(cov))])
                }
            }
        }
        "_vsolve" => {
            let flags = take_flags(&mut args);
            args.kw.clear();
            let [e, s] = args
                .bind(["e", "s"], 2)
                .map(|o| sympify_expr(&o.expect("required")));
            Obj::list(exprs(vsolve(&e, &s, &flags)))
        }
        "_tsolve" => {
            let flags = take_flags(&mut args);
            args.kw.clear();
            let [eq, sym] = args
                .bind(["eq", "sym"], 2)
                .map(|o| sympify_expr(&o.expect("required")));
            match tsolve(&eq, &sym, flags) {
                Some(v) => Obj::list(exprs(v)),
                None => Obj::None,
            }
        }
        "_solve" => {
            let flags = take_flags(&mut args);
            args.kw.clear();
            let (f, symbols) = first_and_rest(&mut args);
            Obj::list(
                solve_one(&f, &symbols, flags)
                    .into_iter()
                    .map(dict)
                    .collect(),
            )
        }
        "solve_undetermined_coeffs" => {
            let flags = take_flags(&mut args);
            args.kw.clear();
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let (Some(equ), Some(coeffs)) = (pos.next(), pos.next()) else {
                type_error("solve_undetermined_coeffs() missing a required argument")
            };
            if !coeffs.truthy() {
                raise(ValueError, "must provide symbols for coeffs");
            }
            let rest: Vec<Obj> = pos.collect();
            // (`len(syms) == 1 and iterable(syms[0])`)
            let syms = match rest.as_slice() {
                [one] if python_items(one).is_some() => items(one),
                _ => flat(rest.iter().map(sympify_expr).collect()),
            };
            let given = (!syms.is_empty()).then_some(syms.as_slice());
            match solve_undetermined_coeffs(&sympify_expr(&equ), &items(&coeffs), given, flags) {
                None => Obj::None,
                Some(Solution::Set(k, v)) if k.is_empty() && v.is_empty() => {
                    Obj::tuple(vec![Obj::list(vec![]), dict(Sol::new())])
                }
                Some(soln) => solution(soln),
            }
        }
        "solve_linear_system" | "minsolve_linear_system" => {
            let flags = take_flags(&mut args);
            args.kw.clear();
            let columns = columns(&args);
            let (system, symbols) = matrix_and_rest(&mut args)?;
            if name == "solve_linear_system" && columns != Some(symbols.len() + 1) {
                raise(ErrorKind::AssertionError, "");
            }
            let sol = if name == "solve_linear_system" {
                solve_linear_system(&system, &symbols)
            } else {
                minsolve_linear_system(&system, &symbols, flags.quick.unwrap_or(false))
            };
            sol.map_or(Obj::None, dict)
        }
        "solve_linear_system_LU" => {
            let columns = columns(&args);
            let (system, symbols) = matrix_and_rest(&mut args)?;
            if columns != Some(system.len() + 1) {
                raise(ErrorKind::ValueError, "Rows should be equal to columns - 1");
            }
            dict(solve_linear_system_lu(&system, &symbols))
        }
        "det_perm" => Obj::Expr(det_perm(&matrix_and_rest(&mut args)?.0)),
        "det_minor" => Obj::Expr(det_minor(&matrix_and_rest(&mut args)?.0)),
        "det_quick" => {
            let method = args.take("method").and_then(|m| match m {
                Obj::Str(m) => Some(m.to_string()),
                _ => None,
            });
            Obj::Expr(det_quick(&matrix_and_rest(&mut args)?.0, method.as_deref()))
        }
        "inv_quick" => matrix(inv_quick(&matrix_and_rest(&mut args)?.0)),
        "nsolve" => route_nsolve(args),
        _ => return Err(args),
    })
}

fn exprs(v: impl IntoIterator<Item = Expr>) -> Vec<Obj> {
    v.into_iter().map(Obj::Expr).collect()
}

fn dict(sol: Sol) -> Obj {
    let items = sol
        .into_iter()
        .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
        .collect();
    Obj::Dict(Rc::new(RefCell::new(items)))
}

fn option_bool(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

/// The Python object that `solve` returns.
fn solution(soln: Solution) -> Obj {
    let tuple = |t: Vec<Expr>| Obj::tuple(exprs(t));
    match soln {
        Solution::Expr(e) => Obj::Expr(e),
        Solution::List(v) => Obj::list(exprs(v)),
        Solution::Dict(d) => dict(d),
        Solution::Dicts(v) => Obj::list(v.into_iter().map(dict).collect()),
        Solution::Tuple(t) => tuple(t),
        Solution::Tuples(v) => Obj::list(v.into_iter().map(tuple).collect()),
        Solution::Set(k, v) => Obj::tuple(vec![
            Obj::list(exprs(k)),
            new_set(v.into_iter().map(tuple).collect()),
        ]),
    }
}

/// The items of an iterable Python object that is no SymPy object.
fn python_items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(v) => Some(v.borrow().clone()),
        Obj::Tuple(v) => Some(v.to_vec()),
        Obj::Set(v) | Obj::FrozenSet(v) => Some(v.to_vec()),
        Obj::Dict(d) => Some(d.borrow().iter().map(|(k, _)| k.clone()).collect()),
        o => matrix_rows(o).map(|rows| exprs(rows.into_iter().flatten())),
    }
}

/// `iterable(o)`
fn is_iterable(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) if !e.is_Matrix() => iterable_items(e).is_some(),
        o => python_items(o).is_some(),
    }
}

/// The items of an iterable, sympified.
fn items(o: &Obj) -> Vec<Expr> {
    if let Some(v) = python_items(o) {
        return v.iter().map(sympify_expr).collect();
    }
    match o {
        Obj::Expr(e) if let Some(v) = iterable_items(e) => v,
        _ => type_error("object is not iterable"),
    }
}

/// The first argument of `solve`.
fn equations(f: &Obj) -> Eqs {
    match f {
        f if let Some(v) = python_items(f) => {
            // (`sympify` leaves these as they are)
            let nested = |o: &Obj| matches!(o, Obj::List(_) | Obj::Set(_) | Obj::Dict(_));
            if v.iter().any(nested) {
                raise(
                    ErrorKind::AttributeError,
                    "'list' object has no attribute 'is_Relational'",
                );
            }
            Eqs::Many(items(f))
        }
        f => sympify_expr(f).into(),
    }
}

/// What `solve` raises for a Python dict, which it takes for one equation: a
/// `Dict` has free symbols, but neither `-` nor `is_constant`.
fn refuse_dict(d: &[(Obj, Obj)], symbols: &Syms) -> ! {
    let free: Vec<Expr> = (d.iter())
        .flat_map(|(k, v)| [sympify_expr(k), sympify_expr(v)])
        .flat_map(|e| e.free_symbols())
        .collect();
    let wanted = match symbols {
        Syms::Free => !free.is_empty(),
        Syms::Seq(v) | Syms::Set(v) => v.iter().any(|s| free.contains(s)),
    };
    if wanted {
        type_error("unsupported operand type(s) for -: 'Dict' and 'int'")
    }
    raise(
        ErrorKind::AttributeError,
        "'Dict' object has no attribute 'is_constant'",
    )
}

/// `*symbols` of `solve`.
fn symbols(given: Vec<Obj>) -> Syms {
    match given.as_slice() {
        [] => Syms::Free,
        [Obj::Set(v) | Obj::FrozenSet(v)] => Syms::Set(v.iter().map(sympify_expr).collect()),
        [Obj::Expr(e)] if e.is_a(Tag::Set) && iterable_items(e).is_some() => {
            Syms::Set(iterable_items(e).expect("some"))
        }
        [one] if is_iterable(one) => Syms::Seq(items(one)),
        many => Syms::Seq(many.iter().map(sympify_expr).collect()),
    }
}

/// `symbols[0]` if it is an iterable and the only one, else `symbols`.
fn flat(symbols: Vec<Expr>) -> Vec<Expr> {
    match symbols.as_slice() {
        [one] => iterable_items(one).unwrap_or(symbols),
        _ => symbols,
    }
}

/// `(eq, *symbols)`
fn first_and_rest(args: &mut Args) -> (Expr, Vec<Expr>) {
    args.no_more_keywords();
    if args.pos.is_empty() {
        type_error(format!("{}() missing a required argument", args.name));
    }
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let eq = sympify_expr(&pos.next().expect("not empty"));
    let mut rest: Vec<Obj> = pos.collect();
    if let [one] = rest.as_slice()
        && let Some(v) = python_items(one)
    {
        rest = v;
    }
    (eq, rest.iter().map(sympify_expr).collect())
}

/// `(matrix, *symbols)`, or `(matrix, symbols)`
#[allow(clippy::type_complexity)]
/// `system.cols` of the first argument, a Matrix (its rows do not tell when
/// there are none).
fn columns(args: &Args) -> Option<usize> {
    let system = args
        .pos
        .first()
        .and_then(rsympy_core::parsing::matobj::matrix)?;
    Some(system.cols())
}

fn matrix_and_rest(args: &mut Args) -> Result<(Vec<Vec<Expr>>, Vec<Expr>), Args> {
    let rows = args.pos.first().and_then(matrix_rows);
    let Some(rows) = rows else {
        not_ported("Matrix")
    };
    args.pos.remove(0);
    let rest = std::mem::take(&mut args.pos);
    let rest = match rest.as_slice() {
        [one] if is_iterable(one) => items(one),
        many => many.iter().map(sympify_expr).collect(),
    };
    Ok((rows, rest))
}

/// The keywords that `solve` and its helpers read.
fn take_flags(args: &mut Args) -> Flags {
    let mut flags = Flags::default();
    // flags.get(name, default): None is a value like any other
    let mut flag = |name: &str| args.take(name).map(|v| v.truthy());
    flags.dict = flag("dict");
    flags.set = flag("set");
    flags.check = flag("check");
    flags.numerical = flag("numerical");
    flags.minimal = flag("minimal");
    flags.warn = flag("warn");
    flags.simplify = flag("simplify");
    flags.force = flag("force");
    flags.manual = flag("manual");
    flags.implicit = flag("implicit");
    flags.cubics = flag("cubics");
    flags.quartics = flag("quartics");
    flags.quintics = flag("quintics");
    flags.incomplete = flag("incomplete");
    flags.unrad = flag("_unrad");
    flags.split = flag("_split");
    flags.bivariate = flag("bivariate");
    flags.tsolve = flag("tsolve").unwrap_or(false);
    // (None is what they are when not given)
    let mut or_none = |name: &str| match args.take(name) {
        None | Some(Obj::None) => None,
        Some(v) => Some(v.truthy()),
    };
    flags.rational = or_none("rational");
    flags.particular = or_none("particular");
    flags.quick = or_none("quick");
    if let Some(exclude) = args.take("exclude").filter(|e| e.truthy()) {
        flags.exclude = match &exclude {
            Obj::Expr(e) if e.is_a(Tag::Expr) => vec![e.clone()],
            e => items(e),
        };
    }
    flags
}

/// A Python int or an Integer.
fn small_int(o: &Obj) -> Option<i64> {
    match o {
        Obj::Int(n) => n.as_i64(),
        Obj::Expr(e) => e.as_int().and_then(|n| n.as_i64()),
        _ => None,
    }
}

/// A float or an int for mpmath.
fn number(o: &Obj) -> Num {
    match o {
        Obj::Int(i) => Num::Int(i.clone()),
        Obj::Float(x) => Num::Float(*x),
        Obj::Expr(e) if e.is_Integer() => Num::Int(e.p().clone()),
        Obj::Expr(e) if e.is_cls(C::Float) => {
            Num::Val(Value::Mpf(e.as_float().expect("Float").0.clone()))
        }
        _ => not_ported("nsolve: this tol"),
    }
}

fn route_nsolve(mut args: Args) -> Obj {
    // there are several other SymPy functions that use method= so
    // guard against that here
    if args.take("method").is_some() {
        raise(
            ValueError,
            "\nKeyword \"method\" should not be used in this context. When using some\n\
             mpmath solvers directly, the keyword \"method\" is used, but when using\n\
             nsolve (and findroot) the keyword to use is \"solver\".",
        );
    }
    let small = |o: Option<Obj>, what: &str| {
        o.map(|n| small_int(&n).unwrap_or_else(|| not_ported(format!("nsolve: this {what}"))))
    };
    let prec = small(args.take("prec"), "prec");
    let maxsteps = small(args.take("maxsteps"), "maxsteps");
    let as_dict = args.take("dict").is_some_and(|d| d.truthy());
    let solver = args.take("solver").map(|s| match s {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("nsolve: a solver class"),
    });
    let tol = args.take("tol").filter(|t| !matches!(t, Obj::None));
    let verify = args.take("verify").is_none_or(|v| v.truthy());
    if let Some((k, _)) = args.kw.first() {
        not_ported(format!("nsolve with {k}"));
    }
    let fs = |o: &Obj| {
        if is_iterable(o) {
            // (a Matrix is iterable, and only an immutable one has a hash)
            Fs::Many(items(o), matches!(o, Obj::Tuple(_) | Obj::Expr(_)))
        } else {
            Fs::One(sympify_expr(o))
        }
    };
    let (f, given_args, x0) = match args.pos.as_slice() {
        [f, x0] => (f, None, x0),
        [f, fargs, x0] => (f, Some(fargs), x0),
        pos => raise(
            TypeError,
            format!("nsolve expected 2 or 3 arguments, got {}", pos.len()),
        ),
    };
    let count = |o: &Obj| is_iterable(o).then(|| items(o).len());
    let guesses = given_args.and_then(count).zip(count(x0));
    if let Some((want, got)) = guesses.filter(|(want, got)| want != got) {
        type_error(format!(
            "nsolve expected exactly {want} guess vectors, got {got}"
        ));
    }
    if let Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Str(_) = f {
        raise(
            rsympy_core::ErrorKind::AttributeError,
            "the function has no attribute 'is_Relational'",
        );
    }
    let fargs = given_args.map(fs);
    let x0 = match x0 {
        Obj::Expr(e) if let Some(v) = iterable_items(e) => X0::Many(exprs(v)),
        o => match python_items(o) {
            Some(v) => X0::Many(v),
            None => X0::One(o.clone()),
        },
    };
    let result = nsolve(&NsolveArgs {
        f: fs(f),
        fargs,
        x0,
        prec,
        solver,
        tol: tol.as_ref().map(number),
        verify,
        maxsteps: maxsteps.map(|n| n.max(0) as usize),
    });
    match result {
        NsolveResult::One(sym, x) if as_dict => {
            Obj::list(vec![dict([(sym, x)].into_iter().collect())])
        }
        NsolveResult::One(_, x) => Obj::Expr(x),
        NsolveResult::Many(v) if as_dict => Obj::list(vec![dict(v.into_iter().collect())]),
        NsolveResult::Many(v) => matrix(v.into_iter().map(|(_, x)| vec![x]).collect()),
    }
}
