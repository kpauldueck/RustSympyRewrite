//! The methods of `sympy.core.numbers`' classes, the functions of
//! `sympy.core.logic`, `intfunc` and `evalf`, and other small functions of
//! `sympy.core` by name.

use rsympy_num::Int;

use crate::assume;
use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, combnumbers};
use crate::generated::{ClassId as C, Tag};
use crate::number_methods::{self as nm, Comp};
use crate::simplify::constant::{Constancy, ConstantFlags, is_constant_with};
use crate::numbers::{self, s};
use crate::ops;
use crate::py::PyDict;

use super::calls;
use super::eval::{Args, index, sympify, sympify_expr, sympify_strict, type_error, type_name};
use super::pyobj::Obj;
use super::routes_gaps::{dict, expr, exprs, flag, fuzzy, given, int, items, pair};

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    match name {
        "gcd" | "lcm" | "cofactors" | "factors" | "limit_denominator" => e.is_Rational(),
        "invert" | "floor" | "ceiling" | "__rmod__" => e.is_Number(),
        "epsilon_eq" => e.is_Float(),
        "approximation_interval" | "_as_mpf_val" => e.is_a(Tag::NumberSymbol),
        "_evalf" | "is_algebraic_expr" | "is_constant" | "as_terms" | "_random" => {
            e.is_a(Tag::Expr)
        }
        "period" => e.is_a(Tag::TrigonometricFunction),
        "inverse" => e.is_a(Tag::Function),
        "_eval_is_extended_negative" | "_eval_is_extended_positive" => {
            e.is_Mul() || e.is_Add() || e.is_Pow()
        }
        "_eval_derivative" => e.is_a(Tag::Expr),
        "intersection" | "__iter__" | "__len__" => e.is_a(Tag::Set),
        "_intervals" => e.is_cls(C::Piecewise),
        _ => false,
    }
}

/// `factorrat(rat).copy()` as a Python dict of ints.
fn factorrat(e: &Expr) -> Obj {
    let small = |n: u64| i64::try_from(n).expect("an exponent");
    let mut f: Vec<(Int, i64)> = Vec::new();
    // Integer.factors is factorint of its p alone
    for (p, n) in combnumbers::factors(&e.p()) {
        f.push((p, small(n)));
    }
    if e.q() != Int::ONE {
        for (p, n) in combnumbers::factors(&e.q()) {
            match f.iter_mut().find(|(q, _)| *q == p) {
                Some(x) => x.1 -= small(n),
                None => f.push((p, -small(n))),
            }
        }
        if f.len() > 1 {
            f.retain(|(p, _)| *p != Int::ONE);
        }
    }
    dict(f.into_iter().map(|(p, n)| (Obj::Int(p), int(n))).collect())
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    let one = |args: &mut Args| -> Expr {
        let [x] = args.bind(["other"], 1);
        sympify_expr(&x.expect("required"))
    };
    let bare = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    Ok(match name {
        "gcd" | "lcm" | "cofactors" => {
            let o = one(&mut args);
            if !o.is_Rational() {
                not_ported(format!("{}.{name} of a {}", e.class_name(), o.class_name()));
            }
            match name {
                "gcd" => expr(nm::rational_gcd(e, &o)),
                "lcm" => expr(nm::rational_lcm(e, &o)),
                _ => {
                    let g = nm::rational_gcd(e, &o);
                    if g.is_cls(C::Zero) {
                        not_ported("Rational.cofactors of zeros");
                    }
                    let parts = vec![g.clone(), ops::div(e, &g), ops::div(&o, &g)];
                    Obj::tuple(exprs(parts))
                }
            }
        }
        "factors" => {
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("Rational.factors with options");
            }
            if e.is_cls(C::One) {
                dict(vec![])
            } else {
                factorrat(e)
            }
        }
        "limit_denominator" => {
            let [m] = args.bind(["max_denominator"], 0);
            let m = m.map_or_else(
                || Int::from(1_000_000),
                |m| index(&m).unwrap_or_else(|| not_ported("this max_denominator")),
            );
            expr(nm::limit_denominator(e, &m))
        }
        "invert" => {
            let o = one(&mut args);
            if o.is_a(Tag::Expr) && !o.is_number() {
                not_ported("Number.invert of a symbol (needs Poly)");
            }
            mod_inverse(e, &o)
        }
        "floor" | "ceiling" => {
            bare(&mut args);
            expr(nm::floor_or_ceiling(e, name == "ceiling"))
        }
        "__rmod__" => {
            let o = one(&mut args);
            if !o.is_Number() {
                not_ported("Number.__rmod__ of this object");
            }
            expr(if o.is_Float() {
                ops::rem(&o, e)
            } else {
                ops::reflected::rem(&o, e)
            })
        }
        "epsilon_eq" => {
            let [o, eps] = args.bind(["other", "epsilon"], 1);
            let o = sympify_expr(&o.expect("required"));
            let eps = eps.unwrap_or_else(|| Obj::str("1e-15"));
            let eps = calls::new_float(&eps, None, None);
            expr(ops::lt(&ops::abs(&ops::sub(e, &o)), &eps))
        }
        "approximation_interval" => {
            let [cls] = args.bind(["number_cls"], 1);
            let rational = match &cls {
                Some(Obj::Entry(c)) if c.target == "sympy.core.numbers.Integer" => false,
                Some(Obj::Entry(c)) if c.target == "sympy.core.numbers.Rational" => true,
                _ => return Ok(Obj::None),
            };
            match nm::approximation_interval(e, rational) {
                Some((a, b)) => pair(a, b),
                None => Obj::None,
            }
        }
        "_as_mpf_val" => {
            let prec = precision(args);
            let m = numbers::as_mpf_val(e, prec);
            Obj::tuple(vec![
                int(i64::from(m.sign)),
                Obj::Int(m.man.clone()),
                int(m.exp),
                int(m.bc),
            ])
        }
        "_evalf" => {
            // Helper for evalf. Does the same thing but takes binary precision
            let prec = precision(args);
            expr(functions::eval_evalf_of(e, prec).unwrap_or_else(|| e.clone()))
        }
        "is_algebraic_expr" => {
            args.no_more_keywords();
            let syms = args.sympify();
            let syms = if syms.is_empty() {
                let free = e.free_symbols();
                if free.is_empty() {
                    // constant expression -> no information
                    return Ok(Obj::Bool(true));
                }
                free
            } else {
                syms.iter().flat_map(Expr::free_symbols).collect()
            };
            fuzzy(is_algebraic_expr(e, &syms))
        }
        "is_constant" => {
            let simplify = flag(args.take("simplify"), true);
            args.no_more_keywords();
            let wrt = args.sympify();
            fuzzy(is_constant(e, &wrt, simplify))
        }
        "as_terms" => {
            bare(&mut args);
            let (terms, gens) = crate::compare::as_terms(e);
            let terms = terms
                .into_iter()
                .map(|t| {
                    let (re, im) = t.coeff;
                    let monom = t.monom.into_iter().map(int).collect();
                    Obj::tuple(vec![
                        expr(t.term),
                        Obj::tuple(vec![
                            Obj::tuple(vec![Obj::Float(re), Obj::Float(im)]),
                            Obj::tuple(monom),
                            Obj::tuple(exprs(t.ncpart)),
                        ]),
                    ])
                })
                .collect();
            Obj::tuple(vec![Obj::list(terms), Obj::list(exprs(gens))])
        }
        "period" => {
            let [x] = args.bind(["symbol"], 0);
            let x = given(x).map(|x| sympify_expr(&x));
            expr(functions::trigonometric::period(e, x.as_ref()))
        }
        "inverse" => {
            let [i] = args.bind(["argindex"], 0);
            let i = i.and_then(|i| index(&i)).and_then(|i| i.as_i64());
            let i = usize::try_from(i.unwrap_or(1)).unwrap_or(0);
            match functions::head_of(e).inverse(e, i) {
                functions::FunctionClass::Defined(c) => super::routes::class_named(c),
                _ => not_ported("this inverse"),
            }
        }
        "_eval_is_extended_negative" => fuzzy(own_fact(e, Fact::ExtendedNegative)),
        "_eval_is_extended_positive" => fuzzy(own_fact(e, Fact::ExtendedPositive)),
        "_eval_derivative" => {
            let [x] = args.bind(["s"], 1);
            let x = sympify_expr(&x.expect("required"));
            crate::derivative::eval_derivative(e, &x).map_or(Obj::None, expr)
        }
        "intersection" => {
            let o = one(&mut args);
            expr(crate::sets::intersection(vec![e.clone(), o]))
        }
        "__len__" => {
            bare(&mut args);
            Obj::Int(crate::sets::iter::len(e))
        }
        "_intervals" => {
            let [x, err] = args.bind(["sym", "err_on_Eq"], 1);
            let x = sympify_expr(&x.expect("required"));
            let v = functions::piecewise::intervals(e, &x, flag(err, false))
                .unwrap_or_else(|| not_ported("the message of Piecewise._intervals"));
            let v = v
                .into_iter()
                .map(|(a, b, f, i)| Obj::tuple(vec![expr(a), expr(b), expr(f), int(i as i64)]))
                .collect();
            Obj::tuple(vec![Obj::Bool(true), Obj::list(v)])
        }
        _ => return Err(args),
    })
}

/// `e._eval_is_<fact>()`, which the property asks first: decided the same
/// way unless another fact decides it.
fn own_fact(e: &Expr, fact: Fact) -> Option<bool> {
    assume::handler(e, fact)
}

fn precision(mut args: Args) -> i64 {
    let [p] = args.bind(["prec"], 1);
    index(&p.expect("required"))
        .and_then(|p| p.as_i64())
        .filter(|p| (1..1 << 24).contains(p))
        .unwrap_or_else(|| not_ported("this precision"))
}

/// `mod_inverse(a, m)`: a Python int for integers.
pub(super) fn mod_inverse(a: &Expr, m: &Expr) -> Obj {
    let none = || -> ! {
        raise(
            ErrorKind::ValueError,
            format!("inverse of {a} (mod {m}) does not exist"),
        )
    };
    if a.is_Integer() && m.is_Integer() {
        let (a, m) = (a.p(), m.p());
        if m.is_zero() {
            // igcdex(a, 0) has gcd |a|, and then x % 0
            not_ported("mod_inverse modulo 0");
        }
        if m.abs() == Int::ONE {
            none();
        }
        let r = a.py_mod(&m).expect("m != 0");
        let (g, x, _) = rsympy_ntheory::gcdext(&r, &m);
        if g.abs() != Int::ONE {
            none();
        }
        let x = if g.is_negative() { -&x } else { x };
        return Obj::Int(x.py_mod(&m).expect("m != 0"));
    }
    if !(a.is_number() && m.is_number()) {
        type_error("Expected numbers for arguments");
    }
    let big = ops::gt(m, &s::one());
    if !big.is_a(Tag::BooleanAtom) {
        raise(ErrorKind::ValueError, "m > 1 did not evaluate");
    }
    if !big.truthy() {
        none();
    }
    expr(ops::div(&s::one(), a))
}

/// `self._eval_is_algebraic_expr(syms)`.
fn is_algebraic_expr(e: &Expr, syms: &[Expr]) -> Option<bool> {
    let has = |e: &Expr| syms.iter().any(|x| e.has(x));
    match e.cls() {
        // all(): stops at the first that is not True
        C::Add | C::Mul => Some(
            e.args()
                .iter()
                .all(|a| is_algebraic_expr(a, syms) == Some(true)),
        ),
        C::Pow => {
            if has(e.arg(1)) {
                Some(false)
            } else if has(e.arg(0)) {
                // base._eval_is_algebraic_expr(syms) and exp.is_Rational
                match is_algebraic_expr(e.arg(0), syms) {
                    Some(true) => Some(e.arg(1).is_Rational()),
                    other => other,
                }
            } else {
                Some(true)
            }
        }
        _ if e.is_a(Tag::AtomicExpr) => Some(true),
        _ => (syms.contains(e) || !has(e)).then_some(true),
    }
}

/// `self.is_constant(*wrt, simplify=simplify)`, where it is decided before
/// anything is simplified.
fn is_constant(e: &Expr, wrt: &[Expr], simplify: bool) -> Option<bool> {
    if e.is_Number() {
        return Some(true);
    }
    if e.is_a(Tag::Symbol) {
        return Some(!wrt.is_empty() && !wrt.contains(e));
    }
    let free = e.free_symbols();
    if e.is_number() || free.is_empty() || !wrt.is_empty() && !wrt.iter().any(|x| free.contains(x))
    {
        return Some(true);
    }
    let flags = ConstantFlags {
        simplify,
        failing_number: false,
    };
    match is_constant_with(e, wrt, flags) {
        Constancy::Known(v) => v,
        Constancy::Number(_) => unreachable!("only for failing_number"),
    }
}

/// A Python argument as `fuzzy_bool` reads it.
fn fuzzy_bool(o: &Obj) -> Option<bool> {
    match o {
        Obj::None => None,
        Obj::Bool(b) => Some(*b),
        // x in {True, False}
        Obj::Int(i) if *i == Int::ONE => Some(true),
        Obj::Int(i) if i.is_zero() => Some(false),
        Obj::Expr(e) if e.is_a(Tag::BooleanAtom) => Some(e.truthy()),
        _ => not_ported("fuzzy_bool of this object"),
    }
}

/// `nfloat(expr, n=n, exponent=exponent)` of a SymPy object.
fn nfloat(e: &Expr, n: i64, exponent: bool, dkeys: bool) -> Expr {
    let again = |e: &Expr| nfloat(e, n, exponent, dkeys);
    // (applyfunc and the functions pass no dkeys on)
    let inner = |e: &Expr| nfloat(e, n, exponent, false);
    let evalf = |e: &Expr| crate::evalf::n_with(e, n, &crate::evalf::EvalfOptions::default());
    let float = |e: &Expr| calls::new_float(&expr(e.clone()), Some(int(n)), None);
    if e.is_cls(C::Dict) {
        let pairs = e.args().iter();
        let pairs = pairs.map(|p| {
            let key = if dkeys {
                again(p.arg(0))
            } else {
                p.arg(0).clone()
            };
            crate::containers::tuple(vec![key, again(p.arg(1))])
        });
        return crate::containers::dict(pairs.collect());
    }
    if matches!(
        e.cls(),
        C::Tuple | C::FiniteSet | C::EmptySet | C::ExprCondPair
    ) {
        return e.func(e.args().iter().map(again).collect());
    }
    if e.is_a(Tag::Set) {
        not_ported("nfloat of this set");
    }
    if e.is_Number() {
        return float(e);
    }
    if e.is_a(Tag::Expr) && e.is_number() {
        // evalf doesn't always set the precision
        let rv = evalf(e);
        return if rv.is_Number() {
            float(&evalf(&rv))
        } else {
            rv
        };
    }
    if e.is_Atom() {
        return e.clone();
    }
    if e.is_Relational() {
        return e.func(e.args().iter().map(again).collect());
    }
    let xreplace = |e: &Expr, r: &PyDict<Expr, Expr>| e.xreplace(r);
    let mut rv = e.clone();
    let mut reps: Vec<(Expr, Expr)> = Vec::new();
    if !exponent {
        for p in rv.atoms_where(Expr::is_Pow) {
            let d = crate::symbol::dummy(None, &[]);
            let q = crate::power::pow(p.arg(0), &d);
            reps.push((p, q));
        }
        rv = xreplace(&rv, &reps.iter().cloned().collect());
    }
    rv = evalf(&rv);
    if exponent {
        rv = crate::basic::xreplace_with(
            &rv,
            &crate::basic::Transform {
                transform: &|x| crate::power::pow(x.arg(0), &float(x.arg(1))),
                filter: &|x| x.is_Pow() && x.arg(1).is_Integer(),
            },
        );
    } else {
        let back = reps
            .iter()
            .map(|(p, d)| (d.arg(1).clone(), p.arg(1).clone()));
        rv = xreplace(&rv, &back.collect());
    }
    crate::basic::xreplace_with(
        &rv,
        &crate::basic::Transform {
            transform: &|x| x.func(x.args().iter().map(inner).collect()),
            filter: &|x| x.is_a(Tag::Function) && !x.is_a(Tag::AppliedUndef),
        },
    )
}

/// `nfloat` of any object.
fn nfloat_obj(o: &Obj, n: i64, exponent: bool, dkeys: bool) -> Obj {
    let again = |o: &Obj| nfloat_obj(o, n, exponent, dkeys);
    if let Some(m) = super::matobj::matrix(o) {
        return super::matobj::wrap(m.applyfunc(&mut |e| nfloat(e, n, exponent, dkeys)));
    }
    match o {
        Obj::List(v) => Obj::list(v.borrow().iter().map(again).collect()),
        Obj::Tuple(v) => Obj::tuple(v.iter().map(again).collect()),
        Obj::Set(v) => super::eval::new_set(v.iter().map(again).collect()),
        Obj::Dict(d) => {
            let of = |(k, v): &(Obj, Obj)| (if dkeys { again(k) } else { k.clone() }, again(v));
            dict(d.borrow().iter().map(of).collect())
        }
        o => match sympify(o) {
            Obj::Expr(e) => expr(nfloat(&e, n, exponent, dkeys)),
            o => not_ported(format!("nfloat of a {}", type_name(&o))),
        },
    }
}

/// `disambiguate(*iter)`.
fn disambiguate(new: &Expr) -> Expr {
    use crate::symbol::symbol_with;
    let known = |x: &Expr| -> Vec<(Fact, bool)> {
        let all = x.assumptions_kb().items(false);
        all.into_iter().filter_map(|(f, v)| Some((f, v?))).collect()
    };
    let mut free = new.free_symbols();
    // ordered(free_symbols, keys=sorted(assumptions0.items()))
    let key = |x: &Expr| -> Vec<(&'static str, bool)> {
        let mut v: Vec<_> = known(x).iter().map(|(f, b)| (f.name(), *b)).collect();
        v.sort();
        v
    };
    crate::compare::sorted_default(&mut free);
    free.sort_by_key(key);
    let mut mapping: Vec<(String, Vec<Expr>)> = Vec::new();
    for x in free {
        let name = x.to_string().trim_start_matches('_').to_string();
        match mapping.iter_mut().find(|(k, _)| *k == name) {
            Some((_, v)) => v.push(x),
            None => mapping.push((name, vec![x])),
        }
    }
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for (k, v) in &mapping {
        let first = symbol_with(k, &known(&v[0]));
        if v[0] != first {
            reps.insert(v[0].clone(), first);
        }
        // the others get subscripts (and are made into Symbols)
        let mut skip = 0;
        for (i, x) in v.iter().enumerate().skip(1) {
            let name = loop {
                let name = format!("{k}_{}", i + skip);
                if !mapping.iter().any(|(k, _)| *k == name) {
                    break name;
                }
                skip += 1;
            };
            reps.insert(x.clone(), symbol_with(&name, &known(x)));
        }
    }
    new.xreplace(&reps)
}

/// `integer_log(n, b)`.
fn integer_log(n: &Int, b: &Int) -> (i64, bool) {
    if b.is_negative() {
        let (e, t) = integer_log(&n.abs(), &b.abs());
        return (e, t && (e % 2 == 1) == n.is_negative());
    }
    if *b <= Int::ONE {
        raise(ErrorKind::ValueError, "base must be 2 or more");
    }
    if n.is_negative() {
        if *b != Int::from(2) {
            return (0, false);
        }
        return (integer_log(&n.abs(), b).0, false);
    }
    if n.is_zero() {
        raise(ErrorKind::ValueError, "n cannot be 0");
    }
    let (mut e, mut power) = (0, Int::ONE);
    loop {
        let next = &power * b;
        if next > *n {
            return (e, power == *n);
        }
        power = next;
        e += 1;
    }
}

/// The function or class `target` called with `args`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let required = |o: Option<Obj>| o.expect("required");
    let fuzzies = |args: &mut Args| -> Vec<Option<bool>> {
        let [v] = args.bind(["args"], 1);
        items(&required(v), "a fuzzy function")
            .iter()
            .map(fuzzy_bool)
            .collect()
    };
    Ok(match target {
        "sympy.core.numbers.comp" => {
            let [a, b, tol] = args.bind(["z1", "z2", "tol"], 2);
            let (a, b) = (required(a), required(b));
            if let Obj::Str(z2) = &b {
                let a = sympify_expr(&a);
                if crate::evalf::pure_complex(&a, true).is_none() {
                    raise(
                        ErrorKind::ValueError,
                        "when z2 is a str z1 must be a Number",
                    );
                }
                return Ok(Obj::Bool(a.to_string() == **z2));
            }
            let (a, b, z1, z2) = (sympify_expr(&a), sympify_expr(&b), a, b);
            match given(tol) {
                None => Obj::Bool(nm::comp(&a, &b)),
                Some(Obj::Str(t)) if t.is_empty() => {
                    let text = |o: &Obj| {
                        super::dispatch::call(
                            &super::dispatch::object("builtins.str", true),
                            vec![o.clone()],
                            vec![],
                        )
                    };
                    Obj::Bool(
                        !(z1.truthy() || z2.truthy()) || super::eval::py_eq(&text(&z1), &text(&z2)),
                    )
                }
                Some(t) => match nm::comp_tol(&a, &b, &sympify_expr(&t)) {
                    Comp::Bool(v) => Obj::Bool(v),
                    Comp::Expr(e) => expr(e),
                },
            }
        }
        "sympy.core.numbers.all_close" => {
            let [a, b, rtol, atol] = args.bind(["expr1", "expr2", "rtol", "atol"], 2);
            let default = |o: Option<Obj>, d: f64| sympify_expr(&o.unwrap_or(Obj::Float(d)));
            Obj::Bool(nm::all_close(
                &sympify_expr(&required(a)),
                &sympify_expr(&required(b)),
                &default(rtol, 1e-5),
                &default(atol, 1e-8),
            ))
        }
        "sympy.core.function.nfloat" => {
            let [e, n, exponent, dkeys] = args.bind(["expr", "n", "exponent", "dkeys"], 1);
            let n = n.map_or(15, |n| {
                index(&n)
                    .and_then(|n| n.as_i64())
                    .filter(|n| (1..1 << 20).contains(n))
                    .unwrap_or_else(|| not_ported("nfloat to this n"))
            });
            nfloat_obj(&required(e), n, flag(exponent, false), flag(dkeys, false))
        }
        "sympy.core.logic.fuzzy_not" => {
            let [v] = args.bind(["v"], 1);
            match required(v) {
                Obj::None => Obj::None,
                v => Obj::Bool(!v.truthy()),
            }
        }
        "sympy.core.logic.fuzzy_and" => fuzzy(assume::fuzzy_and(fuzzies(&mut args))),
        "sympy.core.logic.fuzzy_or" => fuzzy(assume::fuzzy_or(fuzzies(&mut args))),
        "sympy.core.logic.fuzzy_xor" => fuzzy(assume::fuzzy_xor(fuzzies(&mut args))),
        "sympy.core.logic.fuzzy_nand" => fuzzy(assume::fuzzy_nand(fuzzies(&mut args))),
        "sympy.core.logic._torf" => fuzzy(assume::torf(fuzzies(&mut args))),
        "sympy.core.logic._fuzzy_group" => {
            let quick = flag(args.take("quick_exit"), false);
            fuzzy(assume::fuzzy_group(fuzzies(&mut args), quick))
        }
        "sympy.core.logic.fuzzy_bool" => {
            let [v] = args.bind(["x"], 1);
            fuzzy(fuzzy_bool(&required(v)))
        }
        "sympy.core.basic.as_Basic" => {
            let [e] = args.bind(["expr"], 1);
            let e = required(e);
            match catch(|| sympify_strict(&e)) {
                Ok(e) => expr(e),
                Err(x) if x.kind == ErrorKind::SympifyError => type_error(format!(
                    "Argument must be a Basic object, not `{}`",
                    type_name(&e)
                )),
                Err(x) => crate::error::reraise(x),
            }
        }
        "sympy.core.symbol.disambiguate" => {
            args.no_more_keywords();
            expr(disambiguate(&crate::containers::tuple(args.sympify())))
        }
        "sympy.core.intfunc.integer_log" => {
            let [n, b] = args
                .bind(["n", "b"], 2)
                .map(|o| super::routes::as_int(&required(o)));
            let (e, exact) = integer_log(&n, &b);
            Obj::tuple(vec![int(e), Obj::Bool(exact)])
        }
        "sympy.core.intfunc.isqrt" => {
            let [n] = args.bind(["n"], 1);
            let n = match required(n) {
                Obj::Int(n) => n,
                _ => not_ported("isqrt of this object"),
            };
            Obj::Int(
                n.isqrt()
                    .unwrap_or_else(|| raise(ErrorKind::ValueError, "n must be nonnegative")),
            )
        }
        "sympy.core.intfunc.igcd_lehmer" => {
            let [a, b] = args
                .bind(["a", "b"], 2)
                .map(|o| super::routes::as_int(&required(o)));
            Obj::Int(a.gcd(&b))
        }
        "sympy.core.intfunc.mod_inverse" => {
            let [a, m] = args.bind(["a", "m"], 2).map(|o| sympify_expr(&required(o)));
            mod_inverse(&a, &m)
        }
        "sympy.core.evalf.scaled_zero" => {
            let [mag, sign] = args.bind(["mag", "sign"], 1);
            match required(mag) {
                Obj::Int(m) => {
                    let one = Obj::Int(Int::ONE);
                    let sign = sign.unwrap_or(one.clone());
                    let sign = match index(&sign).and_then(|s| s.as_i64()) {
                        Some(1) => 0,
                        Some(-1) => 1,
                        _ => raise(ErrorKind::ValueError, "sign must be +/-1"),
                    };
                    let zero = Obj::tuple(vec![
                        Obj::list(vec![int(sign)]),
                        one.clone(),
                        Obj::Int(m),
                        one,
                    ]);
                    Obj::tuple(vec![zero, int(-1)])
                }
                Obj::Tuple(t) if t.len() == 4 => match &t[0] {
                    Obj::List(sign) if is_one(&t[1]) && is_one(&t[3]) => {
                        let mut v = t.to_vec();
                        v[0] = sign.borrow()[0].clone();
                        Obj::tuple(v)
                    }
                    _ => scaled_zero_error(),
                },
                _ => scaled_zero_error(),
            }
        }
        _ => return Err(args),
    })
}

fn is_one(o: &Obj) -> bool {
    matches!(o, Obj::Int(i) if *i == Int::ONE)
}

fn scaled_zero_error() -> ! {
    raise(
        ErrorKind::ValueError,
        "scaled zero expects int or scaled_zero tuple.",
    )
}
