//! `sympy.simplify.combsimp.combsimp`, `hypersimp` and `hypersimilar`:
//! written here because the recurrences live on them. They go when
//! `rsympy-core` has its own.

use rsympy_core::exprtools::Exponent;
use rsympy_core::functions::piecewise::piecewise_fold;
use rsympy_core::functions::{HintValue, Hints, call};
use rsympy_core::mul::mul;
use rsympy_core::numbers::s;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::powsimp::powsimp_deep_exp;
use rsympy_core::py::PyDict;
use rsympy_core::simplify::gammasimp::{gammasimp, gammasimp_};
use rsympy_core::simptools::count_ops;
use rsympy_core::traversal::{Keys, bottom_up, preorder_traversal};
use rsympy_core::{ClassId as C, Expr, ops};

/// `combsimp(expr)`
pub(crate) fn combsimp(expr: &Expr) -> Expr {
    let mut hints = Hints::default();
    hints.set("piecewise", HintValue::Bool(false));
    let expr = rsympy_core::rewrite::rewrite(expr, &[], "gamma", true, &hints);
    let bad = |n: &Expr| n.is_cls(C::Gamma) && n.arg(0).is_integer() != Some(true);
    if preorder_traversal(&expr, Keys::None).any(|n| bad(&n)) {
        return gammasimp(&expr);
    }
    gamma_as_comb(&gammasimp_(&expr, true))
}

/// `_gamma_as_comb(expr)`: in terms of factorials and binomials.
fn gamma_as_comb(expr: &Expr) -> Expr {
    let factorial = |k: &Expr| call(C::Factorial, vec![k.clone()]);

    let f = |rv: &Expr| -> Expr {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let value = |x: &Exponent| match x {
            Exponent::Int(i) => Expr::integer(i.clone()),
            Exponent::Expr(e) => e.clone(),
        };
        let powers = rv.as_powers_dict();
        let mut rvd: PyDict<Expr, Expr> =
            powers.iter().map(|(k, v)| (k.clone(), value(v))).collect();
        let mut nd_fact_args: [Vec<Expr>; 2] = [vec![], vec![]]; // numerator, denominator

        for (k, v) in rvd.iter_mut() {
            if k.is_cls(C::Factorial)
                && let Some(n) = v.as_int().and_then(|n| n.as_i64())
            {
                let side = usize::from(n <= 0);
                let many = std::iter::repeat_n(k.arg(0).clone(), n.unsigned_abs() as usize);
                nd_fact_args[side].extend(many);
                *v = s::zero();
            }
        }
        if nd_fact_args.iter().any(Vec::is_empty) {
            return rv.clone();
        }

        let mut hit = false;
        for m in 0..2 {
            let mut i = 0;
            while i < nd_fact_args[m].len() {
                let ai = nd_fact_args[m][i].clone();
                let found = (i + 1..nd_fact_args[m].len()).find_map(|j| {
                    let sum = ops::add(&ai, &nd_fact_args[m][j]);
                    let at = nd_fact_args[1 - m].iter().position(|x| *x == sum)?;
                    Some((j, sum, at))
                });
                let Some((j, sum, at)) = found else {
                    i += 1;
                    continue;
                };
                hit = true;
                let aj = nd_fact_args[m][j].clone();

                nd_fact_args[1 - m].remove(at);
                nd_fact_args[m].remove(j);
                nd_fact_args[m].remove(i);

                let k = if count_ops(&ai) < count_ops(&aj) {
                    ai
                } else {
                    aj
                };
                let b = call(C::Binomial, vec![sum, k]);
                let old = rvd.get(&b).cloned().unwrap_or_else(s::zero);
                let one = Expr::integer(if m == 0 { -1 } else { 1 });
                rvd.insert(b, ops::add(&old, &one));
            }
        }

        if hit {
            let [numer, denom] = &nd_fact_args;
            let powers = rvd.iter().map(|(k, v)| ops::pow(k, v));
            let numer = mul(powers.chain(numer.iter().map(factorial)).collect());
            return ops::div(&numer, &mul(denom.iter().map(factorial).collect()));
        }
        rv.clone()
    };
    bottom_up(&expr.rewrite("factorial"), &f, false)
}

/// `hypersimp(f, k)`
pub(crate) fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let mut g = ops::div(&f.subs(k, &ops::add(k, &s::one())), f);
    g = g.rewrite("gamma");
    if g.has_cls(C::Piecewise) {
        g = piecewise_fold(&g, Some(true));
        g = g.args().last().expect("a piece").arg(0).clone();
    }
    g = rsympy_core::expand::expand_func(&g, true);
    g = powsimp_deep_exp(&g);
    (g.is_rational_function(std::slice::from_ref(k)) == Some(true))
        .then(|| super::simplify::simplify_with(&g, f64::INFINITY))
}

/// `hypersimilar(f, g, k)`
pub(crate) fn hypersimilar(f: &Expr, g: &Expr, k: &Expr) -> bool {
    let h = ops::div(f, g).rewrite("gamma");
    let mut hints = Hints::default();
    hints.set("func", HintValue::Bool(true));
    hints.set("basic", HintValue::Bool(false));
    let h = h.expand(true, &hints);
    h.is_rational_function(std::slice::from_ref(k)) == Some(true)
}

/// The functions of this module, by their names in `sympy.simplify`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "combsimp" => {
            let [e] = args.bind(["expr"], 1).map(|o| o.expect("required"));
            Obj::Expr(combsimp(&sympify_expr(&e)))
        }
        "hypersimp" => {
            let [f, k] = args.bind(["f", "k"], 2).map(|o| o.expect("required"));
            let r = hypersimp(&sympify_expr(&f), &sympify_expr(&k));
            r.map_or(Obj::None, Obj::Expr)
        }
        "hypersimilar" => {
            let [f, g, k] = args
                .bind(["f", "g", "k"], 3)
                .map(|o| sympify_expr(&o.expect("required")));
            Obj::Bool(hypersimilar(&f, &g, &k))
        }
        _ => return Err(args),
    })
}
