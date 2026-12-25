//! Routes of the functions that SymPy's modules keep for themselves (most of
//! them begin with an underscore). Its docstrings show them, and Python code
//! can import them.

use std::rc::Rc;

use rsympy_num::Int;

use crate::assumptions::{self, refine};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{hyperbolic, piecewise, special, trigonometric};
use crate::integrals::meijerint as meijer;
use crate::logic::boolalg::and;
use crate::logic::{boolmap, lra_theory};
use crate::matrices::expressions::{hadamard, matadd, matmul};
use crate::numbers::s;
use crate::radsimp;
use crate::relational::equality;
use crate::rounding;
use crate::series::formal::compute as formal;
use crate::series::fourier;
use crate::simplify::sums;
use crate::simptools;
use crate::traversal;
use crate::vector;

use super::dispatch;
use super::eval::{self, Args, sympify_strict, type_error};
use super::objects;
use super::pyobj::{Obj, PyIter};
use super::routes::{
    as_int, expr, expr_items, exprs, flag, given, isinstance, pair, small, string, sympified,
};
use super::routes_gaps::{dict, items, set};

fn int(i: impl Into<Int>) -> Obj {
    Obj::Int(i.into())
}

fn optional(e: Option<Expr>) -> Obj {
    e.map_or(Obj::None, expr)
}

/// The groups of `re.match("([0-9]+)/([1-9][0-9]*)", split)`.
fn split_numbers(split: &str) -> Option<(Int, Int)> {
    let (i, rest) = split.split_once('/')?;
    let end = rest.find(|c: char| !c.is_ascii_digit());
    let t = &rest[..end.unwrap_or(rest.len())];
    let digits = !i.is_empty() && i.bytes().all(|c| c.is_ascii_digit());
    if !digits || t.is_empty() || t.starts_with('0') {
        return None;
    }
    Some((i.parse().ok()?, t.parse().ok()?))
}

/// All the arguments, as the Basic objects they have to be.
fn plain(args: &Args) -> Vec<Expr> {
    args.no_more_keywords();
    args.pos.iter().map(sympify_strict).collect()
}

/// What the handlers of `refine` raise for an expression that is not theirs.
fn check_refined(handler: &str, e: &Expr) {
    match handler {
        "refine_Pow" if !e.is_Pow() => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'base'", e.class_name()),
        ),
        "refine_atan2" | "refine_matrixelement" => {
            let n = if handler == "refine_atan2" { 2 } else { 3 };
            if e.args().len() != n {
                raise(ErrorKind::ValueError, format!("{n} values to unpack"));
            }
        }
        _ if e.args().is_empty() => raise(ErrorKind::IndexError, "tuple index out of range"),
        _ => {}
    }
}

/// The functions of this file by module path; gives the arguments back if
/// `target` is none of them.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    // the only argument
    let one = |mut args: Args| {
        let [e] = args.bind(["expr"], 1);
        sympified(e)
    };
    let Some(name) = target.strip_prefix("sympy.") else {
        return Err(args);
    };
    Ok(match name {
        // ----------------------------------------------------- assumptions
        "assumptions.ask._ask_single_fact" => {
            let [key, facts] = args.bind(["key", "local_facts"], 2);
            let facts = objects::logic::cnf(&facts.expect("required"));
            assumptions::ask_single_fact(&sympified(key), &facts).map_or(Obj::None, Obj::Bool)
        }
        n if let Some(f) = n
            .strip_prefix("assumptions.refine.")
            .and_then(refine::handler) =>
        {
            let [e, assumptions] = args.bind(["expr", "assumptions"], 2);
            let e = sympified(e);
            check_refined(&name["assumptions.refine.".len()..], &e);
            optional(f(&e, &sympified(assumptions)))
        }
        // --------------------------------------------------------- testing
        "testing.runtests.split_list" => {
            let [l, split, density] = args.bind(["l", "split", "density"], 2);
            let split = string(&split.expect("required"), "split_list");
            let (i, t) = split_numbers(&split).unwrap_or_else(|| {
                raise(
                    ErrorKind::ValueError,
                    "split must be a string of the form a/b where a and b are ints",
                )
            });
            if density.is_some_and(|d| d.truthy()) {
                not_ported("split_list with a density");
            }
            let l = l.expect("required");
            let n = Int::from(items(&l, "split_list").len() as i64);
            let at = |k: Int| (&k * &n).floor_div(&t).expect("t > 0");
            let slice = Obj::Slice(Rc::new((int(at(&i - 1)), int(at(i)), Obj::None)));
            dispatch::subscript(&l, &slice)
        }
        // --------------------------------------------------- combinatorics
        "combinatorics.partitions.RGS_generalized" => {
            let [m] = args.bind(["m"], 1);
            let m = small(&m.expect("required"), "RGS_generalized");
            rgs_generalized(m)
        }
        // -------------------------------------------------------- concrete
        "concrete.summations.telescopic_direct" => {
            let [l, r, n, limits] = args.bind(["L", "R", "n", "limits"], 4);
            let limits = sympify_strict(&limits.expect("required"));
            let (l, r, n) = (sympified(l), sympified(r), sympified(n));
            expr(crate::concrete::summations::telescopic_direct(
                &l, &r, &n, &limits,
            ))
        }
        // ------------------------------------------------------------ core
        "core.expr._mag" => {
            let x = one(args);
            // (S.Zero for a zero)
            match rounding::mag(&x) {
                0 if !crate::evalf::N(&x, 15).truthy() => expr(s::zero()),
                i => int(i),
            }
        }
        "core.function._coeff_isneg" => Obj::Bool(simptools::coeff_isneg(&one(args))),
        "core.symbol.var" => {
            let o = super::routes::call_function("sympy.core.symbol.symbols", args);
            if let Ok(o) = &o {
                super::pyrun::inject(o);
            }
            return o;
        }
        "printing.aesaracode.aesara_function" | "printing.aesaracode.aesara_code" => {
            let name = target.rsplit('.').next().expect("a name");
            crate::ctx::warn_deprecated();
            raise(
                ErrorKind::ImportError,
                format!("Aesara is required for {name}"),
            )
        }
        "printing.theanocode.theano_function" | "printing.theanocode.theano_code" => {
            let name = target.rsplit('.').next().expect("a name");
            crate::ctx::warn_deprecated();
            raise(
                ErrorKind::ImportError,
                format!("theano is required for {name}"),
            )
        }
        "printing.llvmjitcode.llvm_callable" => raise(
            ErrorKind::ImportError,
            "llvmlite is required for llvmjitcode",
        ),
        "core.traversal.walk" => {
            args.no_more_keywords();
            let [e, targets @ ..] = args.pos.as_slice() else {
                type_error("walk() missing 1 required positional argument: 'e'");
            };
            let (e, targets) = (sympify_strict(e), targets.to_vec());
            // (nothing is looked at before the first item is wanted)
            let found = move || {
                let is = |x: &Expr| {
                    let x = expr(x.clone());
                    targets.iter().any(|t| isinstance(&x, t))
                };
                exprs(traversal::walk(&e, &is))
            };
            Obj::Iter(Rc::new(PyIter::new(std::iter::once_with(found).flatten())))
        }
        // ------------------------------------------------------- functions
        "functions.elementary._trigonometric_special.migcdex" => {
            args.no_more_keywords();
            let x: Vec<Int> = args.pos.iter().map(as_int).collect();
            let (y, g) = trigonometric::special::migcdex(&x);
            let y = Obj::tuple(y.into_iter().map(int).collect());
            Obj::tuple(vec![y, int(g)])
        }
        "functions.elementary._trigonometric_special.ipartfrac" => {
            args.no_more_keywords();
            let x: Vec<Int> = args.pos.iter().map(as_int).collect();
            let y = trigonometric::special::ipartfrac(&x);
            Obj::tuple(y.into_iter().map(int).collect())
        }
        "functions.elementary.hyperbolic._peeloff_ipi" => {
            let (rest, m) = hyperbolic::peeloff_ipi(&one(args));
            pair(rest, m)
        }
        "functions.elementary.trigonometric._peeloff_pi" => {
            let (rest, m) = trigonometric::peeloff_pi(&one(args));
            pair(rest, m)
        }
        "functions.elementary.trigonometric._pi_coeff" => {
            let [e, _cycles] = args.bind(["arg", "cycles"], 1);
            optional(trigonometric::pi_coeff(&sympified(e)))
        }
        "functions.elementary.piecewise._clip" => {
            let [a, b, k] = args.bind(["A", "B", "k"], 3);
            let ends = |o: Option<Obj>| {
                let v = expr_items(&o.expect("required"), "_clip");
                let [a, b] = v.as_slice() else {
                    raise(
                        ErrorKind::ValueError,
                        "too many values to unpack (expected 2)",
                    );
                };
                (a.clone(), b.clone())
            };
            let (a, b) = (ends(a), ends(b));
            let k = small(&k.expect("required"), "the index of _clip");
            let parts = piecewise::clip((&a.0, &a.1), (&b.0, &b.1), k);
            let part = |(a, b, k)| Obj::tuple(vec![expr(a), expr(b), int(k)]);
            Obj::list(parts.into_iter().map(part).collect())
        }
        "functions.special.hyper._prep_tuple" => {
            let [v] = args.bind(["v"], 1);
            let v = expr_items(&v.expect("required"), "_prep_tuple");
            expr(special::hyper::prep_tuple(&v))
        }
        // ------------------------------------------------------- integrals
        "integrals.meijerint._exponents" => {
            let [e, x] = args.bind(["expr", "x"], 2);
            let (e, x) = (sympified(e), sympified(x));
            let found = meijer::exponents(&e, &x).into_iter();
            // (a power never has the exponent 1, and `x` gives a Python int)
            let item = |e: Expr| if e == s::one() { int(1) } else { expr(e) };
            Obj::set(found.map(item).collect())
        }
        "integrals.meijerint._find_splitting_points" => {
            let [e, x] = args.bind(["expr", "x"], 2);
            set(meijer::find_splitting_points(&sympified(e), &sympified(x)))
        }
        "integrals.meijerint._mul_as_two_parts" => {
            let [f] = args.bind(["f"], 1);
            match meijer::mul_as_two_parts(&sympified(f)) {
                Some(v) => Obj::list(v.into_iter().map(|(a, b)| pair(a, b)).collect()),
                None => Obj::None,
            }
        }
        // ----------------------------------------------------------- logic
        "logic.algorithms.lra_theory._sep_const_coeff" => {
            let (var, konst) = lra_theory::sep_const_coeff(&one(args));
            pair(var, konst)
        }
        "logic.algorithms.lra_theory._sep_const_terms" => {
            let (var, konst) = lra_theory::sep_const_terms(&one(args));
            pair(var, konst)
        }
        "logic.boolalg._finger" => {
            let inner = |v: &[(usize, usize, i64)]| {
                let of = |&(n, nots, j): &(usize, usize, i64)| {
                    Obj::tuple(vec![int(n as i64), int(nots as i64), int(j)])
                };
                Obj::tuple(v.iter().map(of).collect())
            };
            let fingers = boolmap::finger(&one(args));
            let key = |(counts, v): &boolmap::Finger| {
                let mut key: Vec<Obj> = counts.iter().map(|&i| int(i)).collect();
                key.push(inner(v));
                Obj::tuple(key)
            };
            let found = fingers
                .iter()
                .map(|(k, v)| (key(k), Obj::list(exprs(v.clone()))));
            dict(found.collect())
        }
        // -------------------------------------------------------- matrices
        "matrices.expressions._shape.is_matadd_valid" => {
            let shapes = shapes(&plain(&args));
            let eq = |f: fn(&[Expr; 2]) -> &Expr| {
                let v: Vec<&Expr> = shapes.iter().map(f).collect();
                let pairs = v.windows(2).map(|w| equality(w[0], w[1]));
                pairs.collect::<Vec<Expr>>()
            };
            let mut all = eq(|s| &s[0]);
            all.extend(eq(|s| &s[1]));
            expr(and(all))
        }
        "matrices.expressions._shape.is_matmul_valid" => {
            let mut v = plain(&args);
            v.retain(|a| a.is_a(crate::generated::Tag::MatrixExpr));
            let shapes = shapes(&v);
            let fits = |w: &[[Expr; 2]]| equality(&w[0][1], &w[1][0]);
            expr(and(shapes.windows(2).map(fits).collect()))
        }
        "matrices.expressions._shape.is_square" => {
            let [shape] = <[_; 1]>::try_from(shapes(&[one(args)])).expect("one");
            expr(equality(&shape[0], &shape[1]))
        }
        "matrices.expressions.blockmatrix.bounds" => {
            let [sizes] = args.bind(["sizes"], 1);
            let mut low = Obj::Int(Int::ZERO);
            let mut rv = Vec::new();
            for size in items(&sizes.expect("required"), "bounds") {
                let high = eval::binop(super::ast::Kind::Add, &low, &size);
                rv.push(Obj::tuple(vec![low, high.clone()]));
                low = high;
            }
            Obj::list(rv)
        }
        "matrices.expressions.hadamard.canonicalize" => expr(hadamard::canonicalize(&one(args))),
        "matrices.expressions.matadd.merge_explicit" => expr(matadd::merge_explicit(&one(args))),
        "matrices.expressions.matmul.merge_explicit" => expr(matmul::merge_explicit(&one(args))),
        // ---------------------------------------------------------- series
        "series.formal.rsolve_hypergeometric" => {
            let v = args.bind(["f", "x", "P", "Q", "k", "m"], 6).map(sympified);
            let [f, x, p, q, k, m] = &v;
            formula(formal::rsolve_hypergeometric(f, x, p, q, k, m))
        }
        "series.formal.solve_de" => {
            let [f, x, de, order, g, k] = args.bind(["f", "x", "DE", "order", "g", "k"], 6);
            let order = small(&order.expect("required"), "the order of an equation");
            let g = match g {
                Some(Obj::UndefFunction(g)) => formal::Unknown(g),
                _ => not_ported("solve_de with this g"),
            };
            formula(formal::solve_de(
                &sympified(f),
                &sympified(x),
                &sympified(de),
                order,
                &g,
                &sympified(k),
            ))
        }
        "series.fourier._process_limits" => {
            let [f, limits] = args.bind(["func", "limits"], 2);
            expr(fourier::process_limits(
                &sympified(f),
                super::routes_sequences::limits(limits),
            ))
        }
        // -------------------------------------------------------- simplify
        "simplify.radsimp._split_gcd" => {
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_strict).collect();
            if v.is_empty() {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            // (Python's ints stay what they are)
            let back = |e: Expr| match args.pos.iter().find(|o| sympify_strict(o) == e) {
                Some(o) => o.clone(),
                None => expr(e),
            };
            let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(back).collect());
            let (g, b1, b2) = radsimp::split_gcd(&v);
            Obj::tuple(vec![back(g), list(b1), list(b2)])
        }
        "simplify.simplify.factor_sum" => {
            let [e, limits, radical, clear, fraction, sign] = args.bind(
                ["self", "limits", "radical", "clear", "fraction", "sign"],
                1,
            );
            let settled = [radical, clear, fraction]
                .into_iter()
                .any(|o| flag(o, false));
            if settled || !flag(sign, true) {
                not_ported("factor_sum with these options");
            }
            let limits = given(limits).map_or_else(Vec::new, |l| items(&l, "factor_sum"));
            let limits: Vec<_> = limits.iter().map(eval::limit_arg).collect();
            let e = match limits.as_slice() {
                [] => sympified(e),
                limits => crate::concrete::sum(&sympified(e), limits),
            };
            expr(sums::factor_sum(&e))
        }
        // ------------------------------------------------------- utilities
        "utilities.source.get_mod_func" => {
            let [callback] = args.bind(["callback"], 1);
            let callback = string(&callback.expect("required"), "get_mod_func");
            let (module, name) = callback.rsplit_once('.').unwrap_or((&callback, ""));
            Obj::tuple([module, name].map(|t| Obj::Str(t.into())).to_vec())
        }
        // ---------------------------------------------------------- vector
        "vector.functions.matrix_to_vector" => {
            let [matrix, system] = args.bind(["matrix", "system"], 2);
            expr(vector::express::matrix_to_vector(
                &sympified(matrix),
                &sympified(system),
            ))
        }
        _ => return Err(args),
    })
}

/// `arg.shape` of each.
fn shapes(args: &[Expr]) -> Vec<[Expr; 2]> {
    args.iter()
        .map(|a| {
            let (rows, cols) = crate::matrices::expressions::shape(a);
            [rows, cols]
        })
        .collect()
}

/// `RGS_generalized(m)`: how many unrestricted ways there are to go on with
/// a restricted growth string.
fn rgs_generalized(m: i64) -> Obj {
    let m = usize::try_from(m).unwrap_or_else(|_| not_ported("RGS_generalized of this number"));
    let mut d = vec![vec![Int::ZERO; m + 1]; m + 1];
    d[0].fill(Int::ONE);
    for i in 1..=m {
        for j in 0..=m - i {
            if j < m {
                d[i][j] = &(&Int::from(j as i64) * &d[i - 1][j]) + &d[i - 1][j + 1];
            }
        }
    }
    let row = |r: Vec<Int>| Obj::list(r.into_iter().map(int).collect());
    let rows = Obj::list(d.into_iter().map(row).collect());
    let class = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
    dispatch::call(&class, vec![rows], vec![])
}

fn formula(f: Option<formal::Formula>) -> Obj {
    match f {
        Some((ak, ind, start)) => Obj::tuple(vec![expr(ak), expr(ind), expr(start)]),
        None => Obj::None,
    }
}
