//! Single functions, methods and attributes from here and there in SymPy
//! that its own tests call: helpers with an underscore, printing helpers,
//! methods that only pass on to a function.
//!
//! The conventions are those of [`super::routes_gaps`].

use rsympy_num::Int;

use crate::basic::SubsArgs;
use crate::compare::{default_sort_key, sorted_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::Nargs;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::printing::latex;
use crate::sets;
use crate::traversal::{Keys, PreorderTraversal, preorder_traversal};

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
        "__iter__" => e.is_cls(C::PowerSet),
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
            expr(crate::radsimp::normal(e))
        }
        "collect" => {
            // collect(self, syms, func, evaluate, exact, distribute_order_term)
            args.pos.insert(0, expr(e.clone()));
            return routes::call_function("sympy.simplify.radsimp.collect", args);
        }
        "invert" if !e.is_Number() => {
            let g = args.pos.first().cloned();
            let Some(g) = g.filter(|_| args.pos.len() == 1 && args.kw.is_empty()) else {
                not_ported("invert with generators");
            };
            let g = sympify_expr(&g);
            // if self.is_number and getattr(g, 'is_number', True)
            if !e.is_number() || !g.is_number() {
                not_ported("invert of polynomials");
            }
            super::routes_numbers::mod_inverse(e, &g)
        }
        "from_real" if matches!(e.cls(), C::CartesianComplexRegion | C::PolarComplexRegion) => {
            let [sets] = args.bind(["sets"], 1);
            expr(sets::complex_region_from_real(&sympify_expr(&required(
                sets,
            ))))
        }
        "__iter__" => {
            args.bind::<0>([], 0);
            Obj::list(dispatch::iterate_some(&expr(e.clone()), 1 << 10).0)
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
        (C::ExpPolar, "exp") => expr(e.arg(0).clone()),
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
        _ => return Err(args),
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

/// `cls.name` for a class.
pub(super) fn class_attribute(cls: C, name: &str) -> Option<Obj> {
    if name != "nargs"
        || crate::generated::CLASSES[cls as usize].tags >> Tag::Application as u8 & 1 == 0
    {
        return None;
    }
    Some(expr(match crate::functions::head(cls).nargs() {
        Nargs::Naturals0 => sets::naturals0(),
        Nargs::Finite(v) => sets::finite_set(v.iter().map(|i| Expr::integer(*i)).collect()),
    }))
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
            Obj::str(&latex::multiline_latex(
                &sympify_expr(&required(lhs)),
                &sympify_expr(&required(rhs)),
                terms.map_or(1, |n| small(&n, target)),
                &environment.map_or("align*".to_string(), |v| text(Some(v), target)),
                flag(dots, false),
            ))
        }
        // ------------------------------------------------------ sympy.core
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
                Obj::Expr(e) => set(atomic(&e, flag(recursive, false))),
                _ => set(vec![]),
            }
        }
        "sympy.core.traversal.use" => {
            let [e, func, level, a, kw] = args.bind(["expr", "func", "level", "args", "kwargs"], 2);
            let level = level.map_or(0, |l| small(&l, target));
            let a = a.map_or(vec![], |a| items(&a, target));
            let kw = match kw {
                None => vec![],
                Some(Obj::Dict(d)) => {
                    let named = |(k, v): &(Obj, Obj)| (text(Some(k.clone()), target), v.clone());
                    d.borrow().iter().map(named).collect()
                }
                Some(_) => not_ported("use with these kwargs"),
            };
            let func = required(func);
            let call = |e: &Expr| {
                let mut pos = vec![expr(e.clone())];
                pos.extend(a.iter().cloned());
                dispatch::call(&func, pos, kw.clone())
            };
            using(&sympify_expr(&required(e)), level, &call)
        }
        "sympy.core.exprtools._mask_nc" => {
            let [e, name] = args.bind(["eq", "name"], 1);
            let name = given(name).map_or("mask".to_string(), |n| text(Some(n), target));
            let (e, rep, syms) = mask_nc(&sympify_expr(&required(e)), &name);
            Obj::tuple(vec![
                expr(e),
                dict(rep.into_iter().map(|(a, b)| (expr(b), expr(a))).collect()),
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
                Obj::Set(std::rc::Rc::new(c.iter().map(number).collect()))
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
        // An endless generator in SymPy: only its first items here.
        "sympy.utilities.iterables.numbered_symbols" => {
            let [prefix, cls, start, exclude] = args.bind(["prefix", "cls", "start", "exclude"], 0);
            if given(cls).is_some() {
                not_ported("numbered_symbols with a class");
            }
            let prefix = prefix.map_or("x".to_string(), |p| text(Some(p), target));
            let start = start.map_or(0, |n| small(&n, target));
            let exclude = given(exclude).map_or(vec![], |e| dispatch::iterate(&e));
            Obj::list(
                (start..)
                    .map(|i| expr(crate::symbol::symbol(&format!("{prefix}{i}"))))
                    .filter(|s| !exclude.iter().any(|x| py_eq(x, s)))
                    .take(1 << 10)
                    .collect(),
            )
        }
        "sympy.concrete.summations._dummy_with_inherited_properties_concrete" => {
            let [limits] = args.bind(["limits"], 1);
            let limits = items(&required(limits), target);
            let [x, a, b] = limits.as_slice() else {
                raise(ErrorKind::ValueError, "not three values to unpack");
            };
            inherited_dummy(&sympify_expr(x), &sympify_expr(a), &sympify_expr(b))
                .map_or(Obj::None, expr)
        }
        "sympy.simplify.sqrtdenest._sqrt_numeric_denest" => {
            let [a, b, r, d2] = args.bind(["a", "b", "r", "d2"], 4);
            let [a, b, r, d2] = [a, b, r, d2].map(|o| sympify_expr(&required(o)));
            crate::sqrtdenest::numeric_denest(&a, &b, &r, &d2).map_or(Obj::None, expr)
        }
        _ => return Err(args),
    })
}

/// `Expr.__trunc__()`: `Integer(self)`, that is `int(self)`.
fn routes_int(e: Expr) -> Result<Obj, Args> {
    if e.is_number() != true {
        type_error("Cannot truncate symbols and expressions");
    }
    Ok(expr(sympify_expr(&dispatch::call(
        &dispatch::object("builtins.int", true),
        vec![expr(e)],
        vec![],
    ))))
}

/// `_atomic(e, recursive=recursive)`.
fn atomic(e: &Expr, recursive: bool) -> Vec<Expr> {
    let free = e.free_symbols();
    let mut seen: Vec<Expr> = Vec::new();
    let mut atoms: Vec<Expr> = Vec::new();
    let mut pot = preorder_traversal(e, Keys::None);
    while let Some(p) = Iterator::next(&mut pot) {
        if seen.contains(&p) {
            PreorderTraversal::skip(&mut pot);
            continue;
        }
        seen.push(p.clone());
        if p.is_Symbol() && free.contains(&p) {
            atoms.push(p);
        } else if p.is_cls(C::Derivative) || p.is_a(Tag::Function) {
            if !recursive {
                PreorderTraversal::skip(&mut pot);
            }
            atoms.push(p);
        }
    }
    atoms
}

/// `use(expr, func, level)`.
fn using(e: &Expr, level: i64, func: &dyn Fn(&Expr) -> Obj) -> Obj {
    if level == 0 {
        return func(e);
    }
    if e.is_Atom() {
        return expr(e.clone());
    }
    let args = e
        .args()
        .iter()
        .map(|a| sympify_expr(&using(a, level - 1, func)));
    expr(e.func(args.collect()))
}

/// `_nT(n, k)`: the partitions of `n` into `k` parts.
fn partitions_into(n: i64, k: i64) -> Int {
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

/// `_mask_nc(eq, name)`, with the pairs that were replaced.
fn mask_nc(eq: &Expr, name: &str) -> (Expr, Vec<(Expr, Expr)>, Vec<Expr>) {
    if eq.is_commutative() == Some(true) {
        return (eq.clone(), vec![], vec![]);
    }
    let mut count = 0;
    let mut dummy = |commutative: bool| {
        let facts: &[(Fact, bool)] = match commutative {
            true => &[],
            false => &[(Fact::Commutative, false)],
        };
        count += 1;
        crate::symbol::dummy(Some(&format!("{name}{}", count - 1)), facts)
    };
    let (mut nc_obj, mut nc_syms): (Vec<Expr>, Vec<Expr>) = (vec![], vec![]);
    let key = |e: &Expr| default_sort_key(e, None);
    let keys: [&dyn Fn(&Expr) -> crate::compare::SortKey; 1] = [&key];
    let mut pot = preorder_traversal(eq, Keys::With(&keys));
    while let Some(a) = pot.next() {
        if a.is_commutative() == Some(true) {
            continue;
        }
        let into = if a.is_symbol() {
            &mut nc_syms
        } else if !(a.is_Add() || a.is_Mul() || a.is_Pow()) {
            &mut nc_obj
        } else {
            continue;
        };
        if !into.contains(&a) {
            into.push(a);
        }
        PreorderTraversal::skip(&mut pot);
    }
    let mut rep = Vec::new();
    if nc_obj.len() == 1 && nc_syms.is_empty() {
        rep.push((nc_obj.remove(0), dummy(true)));
    } else if nc_syms.len() == 1 && nc_obj.is_empty() {
        rep.push((nc_syms.remove(0), dummy(true)));
    }
    sorted_default(&mut nc_obj);
    for n in nc_obj {
        let nc = dummy(false);
        rep.push((n, nc.clone()));
        nc_syms.push(nc);
    }
    let e = crate::basic::subs_with_hints(eq, SubsArgs::Sequence(rep.clone()), false, false);
    sorted_default(&mut nc_syms);
    (e, rep, nc_syms)
}

/// `_dummy_with_inherited_properties_concrete((x, a, b))`.
fn inherited_dummy(x: &Expr, a: &Expr, b: &Expr) -> Option<Expr> {
    let consider = [
        Fact::ExtendedNonnegative,
        Fact::Nonnegative,
        Fact::ExtendedNonpositive,
        Fact::Nonpositive,
        Fact::ExtendedPositive,
        Fact::Positive,
        Fact::ExtendedNegative,
        Fact::Negative,
        Fact::Integer,
        Fact::Rational,
        Fact::Finite,
        Fact::Zero,
        Fact::Real,
        Fact::ExtendedReal,
    ];
    let known = x.assumptions_kb().items(false);
    let (mut keep, mut add) = (vec![], vec![]);
    for fact in consider {
        if known.contains(&(fact, Some(true))) {
            keep.push((fact, true));
        } else if a.is(fact) == Some(true) && b.is(fact) == Some(true) {
            add.push((fact, true));
        }
    }
    if add.is_empty() {
        return None;
    }
    keep.extend(add);
    Some(crate::symbol::dummy(Some("d"), &keep))
}

/// `isinstance(e, _Inequality)`.
pub(super) fn is_inequality(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::StrictLessThan | C::LessThan | C::StrictGreaterThan | C::GreaterThan
    )
}
