//! The Python arguments of the functions of `sympy.solvers.solveset`.

use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{
    Args, basic_class, sympify, sympify_expr, sympify_strict, type_error,
};
use rsympy_core::parsing::matobj;
use std::cell::RefCell;

use super::transolve::{solve_exponential, solve_logarithm, term_factors};
use super::*;

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn sym(o: Option<Obj>) -> Expr {
    sympify_expr(&o.expect("required"))
}

fn pair((a, b): (Expr, Expr)) -> Obj {
    Obj::tuple(vec![Obj::Expr(a), Obj::Expr(b)])
}

fn list(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

/// `hasattr(o, '__iter__')`.
fn has_iter(o: &Obj) -> bool {
    match o {
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) | Obj::Str(_) => true,
        // (matrices have none)
        Obj::Expr(e) if e.is_Matrix() || e.is_a(Tag::MatrixExpr) => false,
        Obj::Expr(e) => {
            e.is_cls(C::Tuple)
                || e.is_a(Tag::Set)
                || !e.is_a(Tag::Expr) && !e.is_Boolean() && not_ported("iterating this object")
        }
        Obj::Py(_) => not_ported("iterating this object"),
        _ => false,
    }
}

/// The items of a system or of the symbols, sympified.
fn items(o: &Obj) -> Vec<Expr> {
    match o {
        // (the order of a set is Python's own)
        Obj::Set(v) if v.len() > 1 => not_ported("a set of equations or symbols"),
        Obj::Set(v) => v.iter().map(sympify_expr).collect(),
        Obj::Expr(e) if e.is_cls(C::FiniteSet) || e.is_cls(C::EmptySet) => e.args().to_vec(),
        o => iterate(o).iter().map(sympify_expr).collect(),
    }
}

/// `*symbols`, or the one iterable given in their place.
fn unpacked(symbols: &[Obj]) -> Vec<Expr> {
    match symbols {
        [first, ..] if has_iter(first) => items(first),
        v => v.iter().map(sympify_expr).collect(),
    }
}

/// The first positional argument; the others stay.
fn first(args: &mut Args, name: &str) -> Obj {
    if let Some(o) = args.take(name) {
        return o;
    }
    if args.pos.is_empty() {
        type_error(format!("{}() missing 1 required argument", args.name));
    }
    args.pos.remove(0)
}

/// `func_class`: a class as `isinstance` takes it.
fn class(o: &Obj) -> Pattern {
    let Obj::Entry(e) = o else {
        not_ported("this function class");
    };
    match e.target {
        "sympy.functions.elementary.trigonometric.TrigonometricFunction" => {
            Pattern::Tag(Tag::TrigonometricFunction)
        }
        "sympy.functions.elementary.hyperbolic.HyperbolicFunction" => {
            Pattern::Tag(Tag::HyperbolicFunction)
        }
        t => not_ported(format!("_is_function_class_equation with the class {t}")),
    }
}

/// `{key: value}` for `substitution`'s `result=`.
fn dicts(o: &Obj) -> Vec<PyDict<Expr, Expr>> {
    iterate(o)
        .iter()
        .map(|d| match d {
            Obj::Dict(d) => d
                .borrow()
                .iter()
                .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                .collect(),
            _ => not_ported("substitution with this result"),
        })
        .collect()
}

/// `solveset(f, symbol, domain)`, with its checks of what is no SymPy
/// object.
fn call_solveset(f: &Obj, symbol: Option<Obj>, domain: Option<Obj>) -> Obj {
    let f = match sympify(f) {
        Obj::Expr(f) => Some(f),
        Obj::List(_) => None,
        _ => not_ported("solveset of this object"),
    };
    let symbol = match symbol {
        None | Some(Obj::None) => None,
        Some(x) => match sympify(&x) {
            Obj::Expr(x) => Some(x),
            _ => {
                if f.is_some_and(|f| f.is_a(Tag::BooleanAtom)) {
                    not_ported("solveset of a Boolean for this symbol");
                }
                raise(ErrorKind::ValueError, "not a valid SymPy symbol")
            }
        },
    };
    let Some(f) = f else {
        raise(ErrorKind::ValueError, "not a valid SymPy expression")
    };
    let domain = match domain {
        None => complexes(),
        Some(Obj::Expr(d)) => d,
        // (returned as it is)
        Some(d) if f.is_cls(C::BooleanTrue) => return d,
        // stands for what is no Set
        Some(_) => s::zero(),
    };
    Obj::Expr(solveset(&f, symbol.as_ref(), &domain))
}

/// `sympy.polys.matrices.linsolve`.
pub(crate) fn linsolve_route(name: &str, mut args: Args) -> Result<Obj, Args> {
    if name != "_linsolve" {
        return Err(args);
    }
    let [eqs, syms] = args.bind(["eqs", "syms"], 2);
    let list = |o: Option<Obj>| -> Vec<Expr> {
        let v = iterate(&o.expect("required"));
        v.iter().map(sympify_expr).collect()
    };
    Ok(match linsolve_dict(&list(eqs), &list(syms)) {
        None => Obj::None,
        Some(d) => {
            let items = d.into_iter().map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)));
            Obj::Dict(std::rc::Rc::new(items.collect::<Vec<_>>().into()))
        }
    })
}

/// The functions of this module, by the name after `sympy.solvers.solveset.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "solveset" => {
            let [f, symbol, domain] = args.bind(["f", "symbol", "domain"], 1);
            call_solveset(&f.expect("required"), symbol, domain)
        }
        "solveset_real" | "solveset_complex" => {
            let [f, symbol] = args.bind(["f", "symbol"], 2);
            let domain = if name == "solveset_real" {
                reals()
            } else {
                complexes()
            };
            call_solveset(&f.expect("required"), symbol, Some(Obj::Expr(domain)))
        }
        "_solveset" => {
            let [f, symbol, domain, check] = args.bind(["f", "symbol", "domain", "_check"], 3);
            let check = check.is_some_and(|c| c.truthy());
            Obj::Expr(solveset_(&sym(f), &sym(symbol), &sym(domain), check))
        }
        // `invert_complex = _invert`
        "_invert" | "invert_complex" => {
            let [f_x, y, x, domain] = args.bind(["f_x", "y", "x", "domain"], 3);
            let domain = domain.map_or_else(complexes, |d| sympify_expr(&d));
            pair(invert(&sym(f_x), &sym(y), &sym(x), &domain))
        }
        "invert_real" => {
            let [f_x, y, x] = args.bind(["f_x", "y", "x"], 3);
            pair(invert_real(&sym(f_x), &sym(y), &sym(x)))
        }
        "_invert_real"
        | "_invert_complex"
        | "_invert_abs"
        | "_invert_trig_hyp_real"
        | "_invert_trig_hyp_complex" => {
            let f: fn(&Expr, &Expr, &Expr) -> (Expr, Expr) = match name {
                "_invert_real" => invert_real_,
                "_invert_complex" => invert_complex_,
                "_invert_abs" => invert_abs,
                "_invert_trig_hyp_real" => invert_trig_hyp_real,
                _ => invert_trig_hyp_complex,
            };
            let [e, g_ys, symbol] = args.bind(["f", "g_ys", "symbol"], 3);
            pair(f(&sym(e), &sym(g_ys), &sym(symbol)))
        }
        "domain_check" => {
            let [f, symbol, p] = args.bind(["f", "symbol", "p"], 3);
            domain_check(&sym(f), &sym(symbol), &sym(p)).map_or(Obj::None, Obj::Bool)
        }
        "_is_finite_with_finite_vars" => {
            let [f, domain] = args.bind(["f", "domain"], 1);
            let domain = domain.map_or_else(complexes, |d| sympify_expr(&d));
            is_finite_with_finite_vars(&sym(f), &domain).map_or(Obj::None, Obj::Bool)
        }
        "_is_function_class_equation" => {
            let [func_class, f, symbol] = args.bind(["func_class", "f", "symbol"], 3);
            let class = class(&func_class.expect("required"));
            Obj::Bool(is_function_class_equation(&class, &sym(f), &sym(symbol)))
        }
        "_is_modular" => {
            let [e, symbol] = args.bind(["f", "symbol"], 2);
            is_modular(&sym(e), &sym(symbol)).map_or(Obj::None, Obj::Bool)
        }
        "_is_exponential" | "_is_logarithmic" | "_is_lambert" => {
            let f: fn(&Expr, &Expr) -> bool = match name {
                "_is_exponential" => is_exponential,
                "_is_logarithmic" => is_logarithmic,
                _ => is_lambert,
            };
            let [e, symbol] = args.bind(["f", "symbol"], 2);
            Obj::Bool(f(&sym(e), &sym(symbol)))
        }
        "_invert_modular" => {
            let [modterm, rhs, n, symbol] = args.bind(["modterm", "rhs", "n", "symbol"], 4);
            pair(transolve::invert_modular(
                &sym(modterm),
                &sym(rhs),
                &sym(n),
                &sym(symbol),
            ))
        }
        "_term_factors" => {
            let [f] = args.bind(["f"], 1);
            let v = term_factors(&sympify_expr(&f.expect("required")));
            Obj::list(v.into_iter().map(Obj::Expr).collect())
        }
        "_solve_exponential" | "_solve_logarithm" => {
            let v = args.bind(["lhs", "rhs", "symbol", "domain"], 4);
            let [lhs, rhs, symbol, domain] = v.map(|o| sympify_expr(&o.expect("required")));
            Obj::Expr(if name == "_solve_exponential" {
                solve_exponential(&lhs, &rhs, &symbol, &domain)
            } else {
                solve_logarithm(&lhs, &rhs, &symbol, &domain)
            })
        }
        "_transolve" | "_solve_modular" | "_solve_trig" => {
            let f: fn(&Expr, &Expr, &Expr) -> Expr = match name {
                "_transolve" => transolve::transolve,
                "_solve_modular" => transolve::solve_modular,
                _ => solve_trig,
            };
            let [e, symbol, domain] = args.bind(["f", "symbol", "domain"], 3);
            Obj::Expr(f(&sym(e), &sym(symbol), &sym(domain)))
        }
        "_masked" => {
            let f = first(&mut args, "f");
            args.no_more_keywords();
            let class = |o: &Obj| match o {
                Obj::Entry(e) => basic_class(e).map(Pattern::Class),
                _ => None,
            };
            let types: Option<Vec<Pattern>> = args.pos.iter().map(class).collect();
            let types = types.unwrap_or_else(|| not_ported("_masked with these atoms"));
            let (f, mask) = masked(&sympify_expr(&f), &types);
            let mask = Obj::list(mask.into_iter().map(pair).collect());
            Obj::tuple(vec![Obj::Expr(f), mask])
        }
        "solve_decomposition" => {
            let [f, symbol, domain] = args.bind(["f", "symbol", "domain"], 3);
            Obj::Expr(solve_decomposition(&sym(f), &sym(symbol), &sym(domain)))
        }
        "_solveset_multi" => {
            let [eqs, syms, domains] = args
                .bind(["eqs", "syms", "domains"], 3)
                .map(|o| items(&o.expect("required")));
            solveset_multi(&eqs, &syms, &domains).map_or(Obj::None, Obj::Expr)
        }
        "solvify" => {
            let [f, symbol, domain] = args.bind(["f", "symbol", "domain"], 3);
            solvify(&sym(f), &sym(symbol), &sym(domain)).map_or(Obj::None, list)
        }
        "linear_coeffs" => call_linear_coeffs(args),
        "linear_eq_to_matrix" => call_linear_eq_to_matrix(args),
        "linsolve" => call_linsolve(args),
        "nonlinsolve" => call_nonlinsolve(args),
        "substitution" => call_substitution(args),
        _ => return Err(args),
    })
}

fn call_linear_coeffs(mut args: Args) -> Obj {
    let as_dict = args.take("dict").is_some_and(|d| d.truthy());
    let eq = sympify_strict(&first(&mut args, "eq"));
    args.no_more_keywords();
    if let [Obj::List(_) | Obj::Tuple(_) | Obj::Set(_)] = args.pos.as_slice() {
        raise(ErrorKind::ValueError, "expecting unpacked symbols, *syms");
    }
    let syms = args.sympify();
    if !as_dict {
        return list(linear_coeffs(&eq, &syms));
    }
    let pairs = linear_coeffs_dict(&eq, &syms)
        .into_iter()
        .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
        .collect();
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(pairs)))
}

fn call_linear_eq_to_matrix(mut args: Args) -> Obj {
    let equations = first(&mut args, "equations");
    args.no_more_keywords();
    if args.pos.is_empty() {
        raise(ErrorKind::ValueError, "Symbols must be given");
    }
    if matches!(args.pos[0], Obj::Set(_)) {
        type_error("Unordered 'set' type is not supported as input for symbols.");
    }
    let symbols = unpacked(&args.pos);
    if linear::has_dups(&symbols) {
        raise(ErrorKind::ValueError, "Symbols must be unique");
    }
    let bad = || -> ! {
        raise(
            ErrorKind::ValueError,
            "Equation(s) must be given as a sequence, Expr, Eq or Matrix.",
        )
    };
    let equations = match &equations {
        o if matobj::matrix(o).is_some() => matobj::matrix(o).expect("a matrix").flat(),
        Obj::List(_) | Obj::Tuple(_) => items(&equations),
        Obj::Set(_) | Obj::Dict(_) => bad(),
        o => match sympify_expr(o) {
            e if e.is_a(Tag::Expr) || e.is_cls(C::Equality) => vec![e],
            e if e.is_cls(C::Tuple) => e.args().to_vec(),
            e if e.is_a(Tag::Set) || e.is_Boolean() => bad(),
            _ => not_ported("linear_eq_to_matrix of this object"),
        },
    };
    let (a, b) = linear_eq_to_rows(&equations, &symbols);
    let b = b.into_iter().map(|i| vec![i]).collect();
    Obj::tuple(vec![need::matrix(a, symbols.len()), need::matrix(b, 1)])
}

/// The error for a system that cannot be indexed.
fn check_indexed(system: &Obj) {
    match system {
        Obj::Set(_) => type_error("'set' object is not subscriptable"),
        Obj::Dict(_) => not_ported("a dict as a system"),
        Obj::Expr(e) if e.is_a(Tag::Set) => {
            type_error(format!("'{}' object is not subscriptable", e.class_name()))
        }
        _ => {}
    }
}

fn call_linsolve(mut args: Args) -> Obj {
    let system = first(&mut args, "system");
    args.no_more_keywords();
    if !system.truthy() {
        return Obj::Expr(s::empty_set());
    }
    let invalid = || -> ! { raise(ErrorKind::ValueError, "Invalid arguments") };
    let generator = match args.pos.first() {
        Some(Obj::Iter(i)) => Some(i.clone()),
        _ => None,
    };
    // unpack system
    let mut b_matrix = true;
    let (a, b) = if has_iter(&system) {
        check_indexed(&system);
        let parts = iterate(&system);
        let Some(a) = parts.first().and_then(matobj::matrix) else {
            // 2). (eq1, eq2, ...)
            if generator.is_some() {
                raise(
                    ErrorKind::ValueError,
                    "When passing a system of equations, the explicit symbols for which a \
                     solution is being sought must be given as a sequence, too.",
                );
            }
            return Obj::Expr(linsolve_eqs(&items(&system), &unpacked(&args.pos)));
        };
        // 1). (A, b)
        let [_, b] = parts.as_slice() else { invalid() };
        let b = match matobj::matrix(b) {
            Some(b) => b.flat(),
            None => {
                b_matrix = false;
                iterate(b).iter().map(sympify_expr).collect()
            }
        };
        (a, b)
    } else {
        // 3). A augmented with b
        let Some(m) = matobj::matrix(&system) else {
            invalid()
        };
        if args
            .pos
            .first()
            .is_some_and(|o| matobj::matrix(o).is_some())
        {
            invalid();
        }
        let (rows, cols) = m.shape();
        (m.block(0..rows, 0..cols - 1), m.col(cols - 1).flat())
    };
    let given;
    let mut next;
    let symbols = match generator {
        Some(g) => {
            next = std::iter::from_fn(move || g.next().map(|x| sympify_expr(&x)));
            Symbols::Generator(&mut next)
        }
        None => {
            given = unpacked(&args.pos);
            if given.is_empty() {
                if !b_matrix {
                    // (of `_uniquely_named_symbol('tau', (A, b), ...)`)
                    raise(ErrorKind::AttributeError, "object has no attribute 'atoms'");
                }
                Symbols::Default
            } else {
                Symbols::Given(given)
            }
        }
    };
    Obj::Expr(linear::linsolve_matrix(&a.tolist(), a.cols(), &b, symbols))
}

fn call_nonlinsolve(mut args: Args) -> Obj {
    let system = first(&mut args, "system");
    args.no_more_keywords();
    if !system.truthy() {
        return Obj::Expr(s::empty_set());
    }
    let missing = |kind| -> ! { raise(kind, "Symbols must be given") };
    match args.pos.first() {
        None => missing(ErrorKind::ValueError),
        // not a sequence
        Some(Obj::Set(_) | Obj::Dict(_)) => missing(ErrorKind::IndexError),
        Some(Obj::Expr(e)) if e.is_a(Tag::Set) => missing(ErrorKind::IndexError),
        _ => {}
    }
    let symbols = unpacked(&args.pos);
    if symbols.is_empty() {
        missing(ErrorKind::IndexError);
    }
    if !has_iter(&system) {
        not_ported("nonlinsolve of a system that is no list");
    }
    Obj::Expr(nonlinsolve(&items(&system), &symbols))
}

fn call_substitution(mut args: Args) -> Obj {
    let [system, symbols, result, known, exclude, all_symbols] = args.bind(
        [
            "system",
            "symbols",
            "result",
            "known_symbols",
            "exclude",
            "all_symbols",
        ],
        2,
    );
    let (system, symbols) = (system.expect("required"), symbols.expect("required"));
    if !system.truthy() {
        return Obj::Expr(s::empty_set());
    }
    let system = items(&system);
    if !symbols.truthy() {
        raise(ErrorKind::ValueError, "Symbols must be given");
    }
    match &symbols {
        Obj::List(_) | Obj::Tuple(_) => {
            // a string, or anything else that is no Symbol
            let first = &iterate(&symbols)[0];
            if !matches!(first, Obj::Expr(e) if e.is_Symbol()) {
                raise(
                    ErrorKind::ValueError,
                    "Iterable of symbols must be given as second argument",
                );
            }
        }
        Obj::Expr(e) if e.is_cls(C::Tuple) => {}
        _ => type_error("symbols should be given as a sequence, e.g. a list."),
    }
    let list = |o: Option<Obj>| {
        given(o).map_or_else(Vec::new, |o| match &o {
            // (whose order does not matter: these are only searched)
            Obj::Set(v) => v.iter().map(sympify_expr).collect(),
            o => items(o),
        })
    };
    let given_result = result;
    let result = (given_result.as_ref()).map_or_else(|| vec![PyDict::new()], dicts);
    let left = RefCell::new(result.clone());
    let all_symbols = given(all_symbols).map(|o| items(&o));
    let answer = substitution(
        &system,
        &items(&symbols),
        result,
        &left,
        &list(known),
        &list(exclude),
        all_symbols.as_deref(),
    );
    if let Some(Obj::List(l)) = &given_result {
        let left = left.into_inner();
        l.borrow_mut()
            .retain(|d| left.contains(&dicts(&Obj::list(vec![d.clone()]))[0]));
    }
    Obj::Expr(answer)
}
