//! Single functions, methods and attributes from here and there in SymPy
//! that its own tests call: helpers with an underscore, printing helpers,
//! methods that only pass on to a function.
//!
//! The conventions are those of [`super::routes_gaps`].

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::printing::latex;
use crate::sets;

use super::dispatch;
use super::eval::{self, Args, index, py_eq, sympify_expr, type_error};
use super::pyobj::Obj;
use super::routes;
use super::routes_gaps::{dict, expr, exprs, flag, given, int, items, set};

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

fn text(o: Option<Obj>, what: &str) -> String {
    match required(o) {
        Obj::Str(t) => t.to_string(),
        o => not_ported(format!("{what} of a {}", eval::type_name(&o))),
    }
}

fn small(o: &Obj, what: &str) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) if i.unsigned_abs() < 1 << 20 => i,
        _ => not_ported(format!("{what} of this type or size")),
    }
}

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    match name {
        "normal" | "collect" | "invert" => e.is_a(Tag::Expr),
        "from_real" => e.is_a(Tag::Set),
        "__iter__" => {
            e.is_cls(C::PowerSet) || e.is_a(Tag::Set) && super::routes_sets::gives_items(e)
        }
        _ => false,
    }
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    Ok(match name {
        "normal" => {
            args.bind::<0>([], 0);
            expr(e.normal())
        }
        "collect" => {
            // collect(self, syms, func, evaluate, exact, distribute_order_term)
            args.pos.insert(0, expr(e.clone()));
            return routes::call_function("sympy.simplify.radsimp.collect", args);
        }
        "invert" if !e.is_Number() => {
            let g = args.pos.first().cloned();
            let Some(g) = g else {
                type_error("invert() missing 1 required positional argument: 'g'");
            };
            // if self.is_number and getattr(g, 'is_number', True)
            let number = !matches!(&g, Obj::Expr(g) if !g.is_number());
            if !e.is_number() || !number {
                args.pos.insert(0, expr(e.clone()));
                let invert = dispatch::object("sympy.polys.polytools.invert", false);
                return Ok(dispatch::call(&invert, args.pos, args.kw));
            }
            super::routes_numbers::mod_inverse(e, &sympify_expr(&g))
        }
        "from_real" if matches!(e.cls(), C::CartesianComplexRegion | C::PolarComplexRegion) => {
            let [sets] = args.bind(["sets"], 1);
            expr(sets::complex_region_from_real(&sympify_expr(&required(
                sets,
            ))))
        }
        "__iter__" => {
            args.bind::<0>([], 0);
            match dispatch::iterate_some(&expr(e.clone()), 1 << 10) {
                (items, true) => Obj::list(items),
                // (or without an end)
                _ if e.is_a(Tag::Set) => Obj::Iter(std::rc::Rc::new(super::pyobj::PyIter::new(
                    super::routes_sets::iterate(e),
                ))),
                _ => not_ported(format!("iterating over a long {}", e.class_name())),
            }
        }
        _ => return Err(args),
    })
}

/// `e.name`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match (e.cls(), name) {
        (C::Contains, "binary_symbols") => {
            let mut out: Vec<Expr> = Vec::new();
            for i in e.arg(1).args() {
                if i.is_a(Tag::Boolean) || i.is_Symbol() {
                    for x in crate::relational::binary_symbols(i) {
                        if !out.contains(&x) {
                            out.push(x);
                        }
                    }
                }
            }
            set(out)
        }
        // Lambda.nargs: FiniteSet(len(signature))
        (C::Lambda | C::IdentityFunction, "nargs") => {
            let n = crate::functions::lambda::signature(e).args().len();
            expr(sets::finite_set(vec![Expr::integer(n as i64)]))
        }
        _ => return None,
    })
}

/// `cls.name(*args)` for a class.
pub(super) fn class_method(cls: C, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match (cls, name) {
        (C::CartesianComplexRegion | C::PolarComplexRegion | C::Complexes, "from_real") => {
            let [sets] = args.bind(["sets"], 1);
            expr(sets::complex_region_from_real(&sympify_expr(&required(
                sets,
            ))))
        }
        // Basic.compare(e, other), the method taken from the class
        (C::Basic, "compare") if args.kw.is_empty() && args.pos.len() == 2 => {
            let e = sympify_expr(&args.pos.remove(0));
            return Ok(routes::call_method(&e, name, args));
        }
        (C::Add | C::Mul, "flatten") => {
            let [seq] = args.bind(["seq"], 1);
            let seq: Vec<Expr> = items(&required(seq), name)
                .iter()
                .map(sympify_expr)
                .collect();
            if cls == C::Add {
                let (c, nc) = crate::add::flatten(seq);
                parts(c, nc, None)
            } else {
                let (c, nc, o) = crate::mul::flatten_parts(seq);
                parts(c, nc, o)
            }
        }
        _ => return super::core::classmethods::call(cls, name, args),
    })
}

/// What `flatten` returns.
fn parts(c: Vec<Expr>, nc: Vec<Expr>, order: Option<Vec<(Expr, Expr)>>) -> Obj {
    let order = order.map_or(Obj::None, |o| {
        Obj::tuple(
            o.into_iter()
                .map(|(a, b)| Obj::tuple(vec![expr(a), expr(b)]))
                .collect(),
        )
    });
    Obj::tuple(vec![Obj::list(exprs(c)), Obj::list(exprs(nc)), order])
}

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        // -------------------------------------------------- sympy.printing
        "sympy.printing.latex.latex_escape" => {
            let [t] = args.bind(["s"], 1);
            Obj::str(&latex::latex_escape(&text(t, target)))
        }
        "sympy.printing.latex.translate" => {
            let [t] = args.bind(["s"], 1);
            Obj::str(&latex::translate(&text(t, target)))
        }
        "sympy.printing.latex.multiline_latex" => {
            let names = ["lhs", "rhs", "terms_per_line", "environment", "use_dots"];
            let mut own = Vec::new();
            for name in &names[2..] {
                own.extend(args.take(name).map(|v| (name.to_string(), v)));
            }
            if !args.kw.is_empty() {
                type_error("LatexPrinter.__init__() got an unexpected keyword argument");
            }
            args.kw = own;
            let [lhs, rhs, terms, environment, dots] = args.bind(names, 2);
            let rhs = required(rhs);
            let known = matches!(&environment, None | Some(Obj::Str(_)))
                && environment.as_ref().is_none_or(|v| {
                    matches!(v, Obj::Str(s)
                        if ["align*", "eqnarray", "IEEEeqnarray"].contains(&&**s))
                });
            let ordered = matches!(&rhs, Obj::Expr(e)
                if super::calls::class_has_attribute(e, "as_ordered_terms"));
            if known
                && let Obj::Entry(class) = &rhs
                && super::members::owner(class.target, "as_ordered_terms").is_some()
            {
                type_error("as_ordered_terms() missing 1 required positional argument: 'self'");
            }
            if known && !ordered {
                raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute 'as_ordered_terms'",
                        eval::type_name(&rhs)
                    ),
                );
            }
            Obj::str(&latex::multiline_latex(
                &crate::printing::obj_from_py(&required(lhs)),
                &sympify_expr(&rhs),
                terms.map_or(1, |n| small(&n, target)),
                &environment.map_or("align*".to_string(), |v| text(Some(v), target)),
                flag(dots, false),
            ))
        }
        // ------------------------------------------------------ sympy.core
        "math.isnan" => {
            let [x] = args.bind(["x"], 1);
            match required(x) {
                Obj::Float(x) => Obj::Bool(x.is_nan()),
                Obj::Int(_) | Obj::Bool(_) => Obj::Bool(false),
                Obj::Expr(e) if e.is_Number() => Obj::Bool(e.is_cls(C::NaN)),
                x => not_ported(format!("math.isnan of a {}", eval::type_name(&x))),
            }
        }
        "math.isclose" => {
            let [a, b, rel_tol, abs_tol] = args.bind(["a", "b", "rel_tol", "abs_tol"], 2);
            let float = |o: Option<Obj>, default: f64| match o {
                None => default,
                Some(Obj::Float(x)) => x,
                Some(Obj::Expr(e)) if e.is_Number() => crate::numbers::number_float(&e),
                Some(x) => super::numpy::real(&x).unwrap_or_else(|| {
                    not_ported(format!("math.isclose of a {}", eval::type_name(&x)))
                }),
            };
            let (a, b) = (float(a, 0.0), float(b, 0.0));
            let (rel, abs) = (float(rel_tol, 1e-9), float(abs_tol, 0.0));
            if rel < 0.0 || abs < 0.0 {
                raise(ErrorKind::ValueError, "tolerances must be non-negative");
            }
            let diff = (b - a).abs();
            let close = diff <= (rel * b).abs() || diff <= (rel * a).abs() || diff <= abs;
            Obj::Bool(a == b || a.is_finite() && b.is_finite() && close)
        }
        "math.trunc" => {
            let [x] = args.bind(["x"], 1);
            match required(x) {
                Obj::Expr(e) => return routes_int(e),
                x => not_ported(format!("math.trunc of a {}", eval::type_name(&x))),
            }
        }
        "sympy.core.power.power" => {
            let [b, x] = args.bind(["base", "exp"], 2);
            expr(ops::pow(
                &sympify_expr(&required(b)),
                &sympify_expr(&required(x)),
            ))
        }
        "sympy.core.basic._atomic" => {
            let [e, recursive] = args.bind(["e", "recursive"], 1);
            match required(e) {
                Obj::Expr(e) => set(crate::derivative::atomic(&e, flag(recursive, false))),
                _ => set(vec![]),
            }
        }
        "sympy.core.exprtools._mask_nc" => {
            let [e, name] = args.bind(["eq", "name"], 1);
            let name = given(name).map(|n| text(Some(n), target));
            let (e, rep, syms) = exprtools::mask_nc(&sympify_expr(&required(e)), name.as_deref());
            Obj::tuple(vec![
                expr(e),
                dict(rep.into_iter().map(|(a, b)| (expr(a), expr(b))).collect()),
                Obj::list(exprs(syms)),
            ])
        }
        // ----------------------------------------------------- sympy.logic
        "sympy.logic.boolalg.to_int_repr" => {
            let [clauses, symbols] = args.bind(["clauses", "symbols"], 2);
            let symbols = items(&required(symbols), target);
            let number = |arg: &Expr| {
                let (sign, x) = match arg.cls() {
                    C::Not => (-1, arg.arg(0).clone()),
                    _ => (1, arg.clone()),
                };
                let x = expr(x);
                match symbols.iter().rposition(|s| py_eq(s, &x)) {
                    Some(i) => int(sign * (i as i64 + 1)),
                    None => raise(ErrorKind::KeyError, "a symbol that is not listed"),
                }
            };
            let clause = |c: &Obj| {
                let c = crate::logic::boolalg::make_args(C::Or, &sympify_expr(c));
                Obj::set(c.iter().map(number).collect())
            };
            let clauses = items(&required(clauses), target);
            Obj::list(clauses.iter().map(clause).collect())
        }
        "sympy.logic.boolalg._check_pair" => {
            let [a, b] = args.bind(["minterm1", "minterm2"], 2);
            let (a, b) = (items(&required(a), target), items(&required(b), target));
            if b.len() < a.len() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            let mut differ = (0..a.len()).filter(|&i| !py_eq(&a[i], &b[i]));
            int(match (differ.next(), differ.next()) {
                (Some(i), None) => i as i64,
                _ => -1,
            })
        }
        // ------------------------------------------------- sympy.functions
        "sympy.functions.combinatorial.numbers._nT" => {
            let [n, k] = args.bind(["n", "k"], 2);
            Obj::Int(partitions_into(
                small(&required(n), target),
                small(&required(k), target),
            ))
        }
        // ------------------------------------------------ sympy.utilities
        "sympy.simplify.sqrtdenest._sqrt_numeric_denest" => {
            let [a, b, r, d2] = args.bind(["a", "b", "r", "d2"], 4);
            let [a, b, r, d2] = [a, b, r, d2].map(|o| sympify_expr(&required(o)));
            crate::sqrtdenest::sqrt_numeric_denest(&a, &b, &r, &d2).map_or(Obj::None, expr)
        }
        _ => return Err(args),
    })
}

/// `Expr.__trunc__()`: `Integer(self)`, that is `int(self)`.
fn routes_int(e: Expr) -> Result<Obj, Args> {
    if !e.is_number() {
        type_error("Cannot truncate symbols and expressions");
    }
    Ok(expr(sympify_expr(&dispatch::call(
        &dispatch::object("builtins.int", true),
        vec![expr(e)],
        vec![],
    ))))
}

/// `_nT(n, k)`: the partitions of `n` into `k` parts.
pub(super) fn partitions_into(n: i64, k: i64) -> Int {
    if k > n || k < 0 {
        return Int::ZERO;
    }
    if k == 1 || k == n {
        return Int::ONE;
    }
    if k == 0 {
        return Int::ZERO;
    }
    if k == 2 {
        return Int::from(n / 2);
    }
    let (n, k) = (n as usize, k as usize);
    let mut d = n - k;
    if d <= 3 {
        return Int::from(d as i64);
    }
    if 3 * k >= n {
        // the partitions of d, less those of 0 .. d - k - 1
        let mut p = vec![Int::ZERO; d + 1];
        p[0] = Int::ONE;
        for i in 1..=d {
            for m in i..=d {
                p[m] = &p[m] + &p[m - i];
            }
        }
        let less = &p[..d.saturating_sub(k)];
        return less.iter().fold(p[d].clone(), |a, b| &a - b);
    }
    let mut p = vec![Int::ONE; d];
    for i in 2..=k {
        for m in i + 1..d {
            p[m] = &p[m] + &p[m - i];
        }
        d = d.saturating_sub(1);
    }
    // sum(p[1 - k:])
    let from = p.len().saturating_sub(k - 1);
    p[from..].iter().fold(Int::ONE, |a, b| &a + b)
}

/// `isinstance(e, _Inequality)`.
pub(super) fn is_inequality(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::StrictLessThan | C::LessThan | C::StrictGreaterThan | C::GreaterThan
    )
}
