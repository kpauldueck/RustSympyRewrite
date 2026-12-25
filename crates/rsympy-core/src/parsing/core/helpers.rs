//! Functions of `sympy.core` and `sympy.functions` that SymPy's own code
//! uses and that anyone can call: `cos_257`, `check_convergence`,
//! `transitive_closure`, `bottom_up`, ...

use crate::concrete::summations;
use crate::ctx;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{Hints, piecewise, special, trigonometric::special as roots};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, binop, index, py_eq, sympify, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::small;
use crate::parsing::{dispatch, members};
use crate::polys::polyroots;

use super::{class, expr, function, int, required};

/// `hasattr(o, "__iter__")`.
fn has_iter(o: &Obj) -> bool {
    match o {
        Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::Dict(_) => true,
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::None => false,
        Obj::Expr(e) if e.python().is_none() => members::owner(e.info().path, "__iter__").is_some(),
        o => not_ported(format!(
            "iter_copy of a {}",
            crate::parsing::eval::type_name(o)
        )),
    }
}

/// `iter_copy(structure)`.
fn iter_copy(structure: &Obj) -> Obj {
    if matches!(structure, Obj::Str(_)) {
        not_ported("iter_copy of a string, which does not end");
    }
    let copy = |i: Obj| if has_iter(&i) { iter_copy(&i) } else { i };
    Obj::list(dispatch::iterate(structure).into_iter().map(copy).collect())
}

/// `bottom_up(rv, F, atoms, nonbasic)`.
fn bottom_up(rv: &Obj, f: &Obj, atoms: bool, nonbasic: bool) -> Obj {
    let apply = |rv: Obj| dispatch::call(f, vec![rv], vec![]);
    let Obj::Expr(e) = rv else {
        if nonbasic || !matches!(rv, Obj::Int(_) | Obj::Str(_) | Obj::Float(_) | Obj::None) {
            not_ported("bottom_up of an object that is not Basic");
        }
        return rv.clone();
    };
    if e.args().is_empty() {
        return if atoms { apply(rv.clone()) } else { rv.clone() };
    }
    let old: Vec<Obj> = e.args().iter().cloned().map(expr).collect();
    let args: Vec<Obj> = (old.iter())
        .map(|a| bottom_up(a, f, atoms, nonbasic))
        .collect();
    let same = args.iter().zip(&old).all(|(a, b)| py_eq(a, b));
    apply(if same {
        rv.clone()
    } else {
        dispatch::call(&dispatch::attribute(rv, "func"), args, vec![])
    })
}

/// `transitive_closure(implications)`.
fn transitive_closure(implications: &Obj) -> Obj {
    let mut full: Vec<(Obj, Obj)> = vec![];
    let mut literals: Vec<Obj> = vec![];
    let has = |full: &[(Obj, Obj)], a: &Obj, b: &Obj| {
        full.iter().any(|(x, y)| py_eq(x, a) && py_eq(y, b))
    };
    for pair in dispatch::iterate(implications) {
        let pair = dispatch::iterate(&pair);
        let [a, b] = pair.as_slice() else {
            not_ported("transitive_closure of other than pairs");
        };
        for l in [a, b] {
            if !literals.iter().any(|x| py_eq(x, l)) {
                literals.push(l.clone());
            }
        }
        if !has(&full, a, b) {
            full.push((a.clone(), b.clone()));
        }
    }
    for k in &literals {
        for i in &literals {
            if has(&full, i, k) {
                for j in &literals {
                    if has(&full, k, j) && !has(&full, i, j) {
                        full.push((i.clone(), j.clone()));
                    }
                }
            }
        }
    }
    let pairs = full.into_iter().map(|(a, b)| Obj::tuple(vec![a, b]));
    Obj::Set(pairs.collect::<Vec<_>>().into())
}

/// `check_convergence(numer, denom, n)`.
fn check_convergence(numer: Obj, denom: Obj, n: &Obj) -> Obj {
    let poly = |e: Obj| class("sympy.polys.polytools.Poly", vec![e, n.clone()]);
    let get = |p: &Obj, name: &str| dispatch::method(p, name, vec![], vec![]);
    let (npol, dpol) = (poly(numer), poly(denom));
    let (p, q) = (get(&npol, "degree"), get(&dpol, "degree"));
    let rate = binop(Kind::Sub, &q, &p);
    if rate.truthy() {
        return Obj::tuple(vec![rate, Obj::None, Obj::None]);
    }
    let lc = sympify_expr(&get(&dpol, "LC"));
    let constant = ops::div(&lc, &sympify_expr(&get(&npol, "LC")));
    let abs = crate::functions::call(C::Abs, vec![constant.clone()]);
    if !crate::numbers::equal_valued(&abs, &s::one()) {
        return Obj::tuple(vec![rate, expr(constant), Obj::None]);
    }
    if !p.truthy() && !q.truthy() {
        return Obj::tuple(vec![rate, expr(constant), int(0)]);
    }
    let second = |p: &Obj| sympify_expr(&dispatch::iterate(&get(p, "all_coeffs"))[1]);
    let slope = ops::div(&(second(&dpol) - second(&npol)), &lc);
    Obj::tuple(vec![rate, expr(constant), expr(slope)])
}

/// `iszero(mpf, scaled)`.
fn iszero(mpf: &Obj, scaled: bool) -> Obj {
    let (Obj::Tuple(_) | Obj::List(_) | Obj::None) = mpf else {
        not_ported("iszero of this object");
    };
    if !mpf.truthy() {
        return if scaled { mpf.clone() } else { Obj::Bool(true) };
    }
    let v = dispatch::iterate(mpf);
    if scaled {
        // isinstance(mpf[0], list) and mpf[1] == mpf[-1] == 1
        let one = |o: &Obj| py_eq(o, &int(1));
        let is = matches!(v[0], Obj::List(_)) && one(&v[1]) && one(&v[v.len() - 1]);
        return Obj::Bool(is);
    }
    let [_, man, .., last] = v.as_slice() else {
        not_ported("iszero of a short tuple");
    };
    // not mpf[1] and not mpf[-1]
    Obj::Bool(!man.truthy() && !last.truthy())
}

/// `components_canon_args(components)`.
fn components_canon_args(components: &Obj) -> Obj {
    let mut numtyp: Vec<(Obj, i64)> = vec![];
    for t in dispatch::iterate(components) {
        match numtyp.last_mut() {
            Some((prev, n)) if py_eq(prev, &t) => *n += 1,
            _ => numtyp.push((t, 1)),
        }
    }
    let made = numtyp.into_iter().map(|(h, n)| {
        let mut comm = dispatch::attribute(&h, "comm");
        if !matches!(comm, Obj::Int(ref c) if c.is_zero() || c.is_one()) {
            let Obj::Int(c) = &comm else {
                not_ported("components_canon_args with this comm");
            };
            let group = usize::try_from(small(&Obj::Int(c.clone()), "a group")).expect("a group");
            comm = crate::tensor::tensor::get_comm(group, group).map_or(Obj::None, int);
        }
        let symmetry = dispatch::attribute(&h, "symmetry");
        let of = |name: &str| dispatch::attribute(&symmetry, name);
        Obj::tuple(vec![of("base"), of("generators"), int(n), comm])
    });
    Obj::list(made.collect())
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some((module, name)) = target.rsplit_once('.') else {
        return Err(args);
    };
    Ok(match (module, name) {
        ("sympy.functions.elementary._trigonometric_special", "fermat_coords") => {
            let [n] = args.bind(["n"], 1);
            let n = index(&required(n)).unwrap_or_else(|| not_ported("fermat_coords of this"));
            if n.is_zero() {
                not_ported("fermat_coords(0)");
            }
            match roots::fermat_coords(&n) {
                Some(v) => Obj::list(v.into_iter().map(int).collect()),
                None => Obj::None,
            }
        }
        ("sympy.functions.elementary._trigonometric_special", "cos_table") => {
            args.bind::<0>([], 0);
            let made = [3, 5, 17, 257].map(|n| {
                let cos = dispatch::object(&format!("{module}.cos_{n}"), false);
                (int(n), cos)
            });
            super::dict(made.to_vec())
        }
        ("sympy.functions.elementary._trigonometric_special", _) if name.starts_with("cos_") => {
            let Some(e) = (name[4..].parse().ok()).and_then(|q: i64| roots::cos_table(&q.into()))
            else {
                return Err(args);
            };
            args.bind::<0>([], 0);
            expr(e)
        }
        ("sympy.functions.special.gamma_functions", "intlike") => {
            let [n] = args.bind(["n"], 1);
            Obj::Bool(match required(n) {
                Obj::Int(_) | Obj::Bool(_) => true,
                Obj::Expr(e) => crate::evalf::as_int_nonstrict(&e),
                _ => not_ported("intlike of this object"),
            })
        }
        ("sympy.functions.special.beta_functions", "betainc_mpmath_fix") => {
            let v = args.bind(["a", "b", "x1", "x2", "reg"], 4);
            let [a, b, x1, x2, reg] = v;
            let (x1, x2) = (required(x1), required(x2));
            if py_eq(&x1, &x2) {
                return Ok(super::mpnum::read("mpf", vec![int(0)]));
            }
            let args = vec![
                required(a),
                required(b),
                x1,
                x2,
                reg.unwrap_or_else(|| int(0)),
            ];
            function("mpmath.betainc", args)
        }
        ("sympy.functions.special.error_functions", "real_to_real_as_real_imag") => {
            if !args.kw.is_empty() || args.pos.len() != 1 {
                not_ported("real_to_real_as_real_imag with options");
            }
            let e = sympify_expr(&args.pos[0]);
            if e.args().is_empty() {
                not_ported("real_to_real_as_real_imag of an atom");
            }
            let Some((re, im)) = special::real_to_real_as_real_imag(&e, true, &Hints::default())
            else {
                return Err(args);
            };
            Obj::tuple(vec![expr(re), expr(im)])
        }
        ("sympy.functions.special.tensor_functions", "eval_levicivita") => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                return Ok(int(1));
            }
            let given: Vec<Expr> = (args.pos.iter())
                .map(|o| match o {
                    Obj::Expr(e) if e.is_a(Tag::Expr) => e.clone(),
                    Obj::Int(_) => sympify_expr(o),
                    _ => not_ported("eval_levicivita of this object"),
                })
                .collect();
            if given.len() == 1 && matches!(args.pos[0], Obj::Int(_)) {
                return Ok(int(1));
            }
            expr(crate::functions::tensor::eval_levicivita(&given))
        }
        ("sympy.core.mul", "expand_2arg") => {
            let [e] = args.bind(["e"], 1);
            match required(e) {
                Obj::Expr(e) => expr(polyroots::expand_2arg(&e)),
                e @ (Obj::Str(_) | Obj::Int(_)) => e,
                _ => not_ported("expand_2arg of this object"),
            }
        }
        ("sympy.core.traversal", "bottom_up") => {
            let [rv, f, atoms, nonbasic] = args.bind(["rv", "F", "atoms", "nonbasic"], 2);
            let yes = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
            bottom_up(&required(rv), &required(f), yes(atoms), yes(nonbasic))
        }
        ("sympy.core.multidimensional", "iter_copy") => {
            let [structure] = args.bind(["structure"], 1);
            iter_copy(&required(structure))
        }
        ("sympy.core.multidimensional", "structure_copy") => {
            let [structure] = args.bind(["structure"], 1);
            let o = required(structure);
            match &o {
                Obj::Tuple(_) | Obj::Str(_) => iter_copy(&o),
                Obj::List(_) | Obj::Dict(_) | Obj::Set(_) => {
                    dispatch::method(&o, "copy", vec![], vec![])
                }
                Obj::Expr(e) if members::owner(e.info().path, "copy").is_some() => {
                    dispatch::method(&o, "copy", vec![], vec![])
                }
                _ => not_ported("structure_copy of this object"),
            }
        }
        ("sympy.core.numbers", "sympify_fractions") => {
            let [f] = args.bind(["f"], 1);
            let f = required(f);
            let part = |name: &str| {
                let o = dispatch::attribute(&f, name);
                index(&o).unwrap_or_else(|| not_ported("sympify_fractions of this object"))
            };
            // Rational._new(p, q, 1), which does not reduce
            let (p, q) = (part("numerator"), part("denominator"));
            if !p.gcd(&q).is_one() {
                not_ported("sympify_fractions of an unreduced fraction");
            }
            expr(ops::div(&Expr::integer(p), &Expr::integer(q)))
        }
        ("sympy.core.numbers", "sympify_complex") => {
            let [a] = args.bind(["a"], 1);
            let a = required(a);
            let part = |name: &str| sympify_expr(&dispatch::attribute(&a, name));
            expr(part("real") + s::imaginary_unit() * part("imag"))
        }
        ("sympy.core.assumptions", "as_property") => {
            let [fact] = args.bind(["fact"], 1);
            let fact = match required(fact) {
                Obj::Str(s) => s.to_string(),
                o => crate::parsing::objects::py_str(&o, false),
            };
            Obj::str(&format!("is_{fact}"))
        }
        ("sympy.core.facts", "transitive_closure") => {
            let [implications] = args.bind(["implications"], 1);
            transitive_closure(&required(implications))
        }
        ("sympy.core.evalf", "check_convergence") => {
            let [numer, denom, n] = args.bind(["numer", "denom", "n"], 3);
            ctx::with_evaluate(true, || {
                check_convergence(required(numer), required(denom), &required(n))
            })
        }
        ("sympy.core.evalf", "evalf_subs") => {
            let [prec, subs] = args.bind(["prec", "subs"], 2);
            let prec = small(&required(prec), "a precision");
            let Obj::Dict(d) = required(subs) else {
                not_ported("evalf_subs of other than a dict");
            };
            let pairs = d.borrow().iter().cloned().collect::<Vec<_>>();
            let float = |b: Obj| match sympify(&b) {
                Obj::Expr(b) if b.is_Float() => expr(crate::evalf::float_to_prec(&b, prec)),
                b => b,
            };
            super::dict(pairs.into_iter().map(|(a, b)| (a, float(b))).collect())
        }
        ("sympy.concrete.summations", "eval_sum" | "eval_sum_direct" | "eval_sum_symbolic") => {
            let f = if name == "eval_sum_direct" {
                "expr"
            } else {
                "f"
            };
            let [f, limits] = args.bind([f, "limits"], 2);
            let limits: Vec<Expr> = (dispatch::iterate(&required(limits)).iter())
                .map(sympify_expr)
                .collect();
            if limits.len() != 3 {
                not_ported(format!("{name} without two bounds"));
            }
            let (f, limits) = (sympify_expr(&required(f)), crate::containers::tuple(limits));
            match name {
                "eval_sum" => summations::eval_sum(&f, &limits).map_or(Obj::None, expr),
                "eval_sum_direct" => expr(summations::eval_sum_direct(&f, &limits)),
                _ => summations::eval_sum_symbolic(&f, &limits).map_or(Obj::None, expr),
            }
        }
        ("sympy.concrete.summations", "eval_sum_hyper") => {
            let [f, limits] = args.bind(["f", "i_a_b"], 2).map(required);
            let limits: Vec<Expr> = (dispatch::iterate(&limits).iter())
                .map(sympify_expr)
                .collect();
            if limits.len() != 3 {
                not_ported("eval_sum_hyper without two bounds");
            }
            let limits = crate::containers::tuple(limits);
            summations::hyper::eval_sum_hyper(&sympify_expr(&f), &limits).map_or(Obj::None, expr)
        }
        (
            "sympy.functions.elementary.piecewise",
            "piecewise_simplify" | "piecewise_simplify_arguments",
        ) => {
            let [e] = args.bind(["expr"], 1).map(required);
            let e = sympify_expr(&e);
            if !e.is_cls(C::Piecewise) {
                not_ported(format!("{name} of what is no Piecewise"));
            }
            let options = crate::simplify::SimplifyOptions::default();
            expr(match name {
                "piecewise_simplify" => piecewise::piecewise_simplify(&e, &options),
                _ => piecewise::piecewise_simplify_arguments(&e, &options),
            })
        }
        ("sympy.tensor.tensor", "components_canon_args") => {
            let [components] = args.bind(["components"], 1).map(required);
            components_canon_args(&components)
        }
        ("sympy.strategies.util", "assoc") => {
            let [d, k, v] = args.bind(["d", "k", "v"], 3);
            crate::parsing::objects::assoc(&required(d), required(k), required(v))
        }
        ("sympy.tensor.array.array_comprehension", "isLambda") => {
            let [v] = args.bind(["v"], 1);
            Obj::Bool(match required(v) {
                Obj::Lambda(f) => f.name == "<lambda>",
                Obj::Expr(_) | Obj::Int(_) | Obj::Str(_) | Obj::None | Obj::Entry(_) => false,
                _ => not_ported("isLambda of this object"),
            })
        }
        (
            "sympy.tensor.tensor",
            "deprecate_call" | "deprecate_data" | "deprecate_fun_eval" | "deprecate_TensorType",
        ) => {
            args.bind::<0>([], 0);
            ctx::warn_deprecated();
            Obj::None
        }
        ("sympy.diffgeom.diffgeom", "dummyfy") => {
            let [symbols, exprs] = args.bind(["args", "exprs"], 2);
            let symbols: Vec<Expr> = (dispatch::iterate(&required(symbols)).iter())
                .map(sympify_expr)
                .collect();
            let dummies: Vec<Expr> = (symbols.iter())
                .map(
                    |a| match dispatch::method(&expr(a.clone()), "as_dummy", vec![], vec![]) {
                        Obj::Expr(e) => e,
                        _ => not_ported("as_dummy of this object"),
                    },
                )
                .collect();
            let reps: Vec<(Expr, Expr)> = symbols
                .iter()
                .cloned()
                .zip(dummies.iter().cloned())
                .collect();
            let exprs = dispatch::iterate(&required(exprs));
            let exprs = exprs.iter().map(|e| {
                let d = super::dict(
                    (reps.iter())
                        .map(|(a, b)| (expr(a.clone()), expr(b.clone())))
                        .collect(),
                );
                dispatch::method(&expr(sympify_expr(e)), "subs", vec![d], vec![])
            });
            let matrix = |v: Vec<Obj>| {
                class(
                    "sympy.matrices.immutable.ImmutableDenseMatrix",
                    vec![Obj::list(v)],
                )
            };
            let exprs = exprs.collect();
            Obj::tuple(vec![
                matrix(dummies.into_iter().map(expr).collect()),
                matrix(exprs),
            ])
        }
        ("sympy.core.evalf", "iszero") => {
            let [mpf, scaled] = args.bind(["mpf", "scaled"], 1);
            iszero(&required(mpf), scaled.is_some_and(|s| s.truthy()))
        }
        _ => return Err(args),
    })
}
