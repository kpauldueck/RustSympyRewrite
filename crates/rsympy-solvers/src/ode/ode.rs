//! `sympy.solvers.ode.ode`: `dsolve`, `classify_ode`, and what they share.
//!
//! Split over [`constants`] (naming, absorbing and renumbering the arbitrary
//! constants), [`series`] (the power series solvers) and [`sysode`]
//! (`classify_sysode` and the solvers of special systems).

use rsympy_core::basic::{Pattern, SubsArgs, has, subs};
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::Hints as ExpandHints;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr, type_name};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Fact, Tag, ops, s};

use crate::deutils::expr_arg;
use crate::need;

pub mod constants;

pub use constants::{
    constant_renumber, constantsimp, get_numbered_constants, iter_numbered_constants,
    numbered_symbols,
};

/// `allhints`: the hints in the order in which they are preferred.
pub const ALLHINTS: [&str; 45] = [
    "factorable",
    "nth_algebraic",
    "separable",
    "1st_exact",
    "1st_linear",
    "Bernoulli",
    "1st_rational_riccati",
    "Riccati_special_minus2",
    "1st_homogeneous_coeff_best",
    "1st_homogeneous_coeff_subs_indep_div_dep",
    "1st_homogeneous_coeff_subs_dep_div_indep",
    "almost_linear",
    "linear_coefficients",
    "separable_reduced",
    "1st_power_series",
    "lie_group",
    "nth_linear_constant_coeff_homogeneous",
    "nth_linear_euler_eq_homogeneous",
    "nth_linear_constant_coeff_undetermined_coefficients",
    "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients",
    "nth_linear_constant_coeff_variation_of_parameters",
    "nth_linear_euler_eq_nonhomogeneous_variation_of_parameters",
    "Liouville",
    "2nd_linear_airy",
    "2nd_linear_bessel",
    "2nd_hypergeometric",
    "2nd_hypergeometric_Integral",
    "nth_order_reducible",
    "2nd_power_series_ordinary",
    "2nd_power_series_regular",
    "nth_algebraic_Integral",
    "separable_Integral",
    "1st_exact_Integral",
    "1st_linear_Integral",
    "Bernoulli_Integral",
    "1st_homogeneous_coeff_subs_indep_div_dep_Integral",
    "1st_homogeneous_coeff_subs_dep_div_indep_Integral",
    "almost_linear_Integral",
    "linear_coefficients_Integral",
    "separable_reduced_Integral",
    "nth_linear_constant_coeff_variation_of_parameters_Integral",
    "nth_linear_euler_eq_nonhomogeneous_variation_of_parameters_Integral",
    "Liouville_Integral",
    "2nd_nonlinear_autonomous_conserved",
    "2nd_nonlinear_autonomous_conserved_Integral",
];

/// `expand(e)`.
pub(crate) fn expand(e: &Expr) -> Expr {
    e.expand(true, &ExpandHints::default())
}

/// `homogeneous_order(eq, *symbols)`; `None` when it is not homogeneous.
pub fn homogeneous_order(eq: &Expr, symbols: &[Expr]) -> Option<Expr> {
    if symbols.is_empty() {
        raise(
            ErrorKind::ValueError,
            "homogeneous_order: no symbols were given.",
        );
    }
    let mut symset: Vec<Expr> = Vec::new();
    for i in symbols {
        if !symset.contains(i) {
            symset.push(i.clone());
        }
    }
    let mut eq = eq.clone();

    // The following are not supported
    if has(
        &eq,
        &[Pattern::Class(C::Order), Pattern::Class(C::Derivative)],
    ) {
        return None;
    }
    // These are all constants
    if eq.is_Number() || eq.is_NumberSymbol() || eq.is_number() {
        return Some(s::zero());
    }

    // Replace all functions with dummy variables
    let mut newsyms: Vec<Expr> = Vec::new();
    let functions: Vec<Expr> = symset.iter().filter(|j| j.is_Function()).cloned().collect();
    for i in functions {
        if i.args().iter().any(|a| !symset.contains(a)) {
            return None;
        }
        let dummyvar = dummy(Some(&format!("d{}", newsyms.len())), &[]);
        eq = eq.subs(&i, &dummyvar);
        symset.retain(|s| *s != i);
        newsyms.push(dummyvar);
    }
    symset.extend(newsyms);

    if !eq.free_symbols().iter().any(|s| symset.contains(s)) {
        return None;
    }

    // assuming order of a nested function can only be equal to zero
    if eq.is_a(Tag::Function) {
        let order = homogeneous_order(eq.arg(0), &symset);
        return (order == Some(s::zero())).then(s::zero);
    }

    // make the replacement of x with x*t and see if t can be factored out
    let t = dummy(Some("t"), &[(Fact::Positive, true)]); // It is sufficient that t > 0
    let reps = symset
        .iter()
        .map(|i| (i.clone(), ops::mul(&t, i)))
        .collect();
    let eq = subs(&eq, SubsArgs::Sequence(reps), false);
    let Some(eqs) = need::separatevars(&eq, std::slice::from_ref(&t), true, false) else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        );
    };
    let eqs = eqs.get(&t).expect("separatevars has a key for each symbol");
    if eqs.is_cls(C::One) {
        return Some(s::zero()); // there was no term with only t
    }
    let (_i, d) = eqs.as_independent(&[Pattern::Expr(t.clone())], Some(false));
    let (b, e) = d.as_base_exp();
    (b == t).then_some(e)
}

// ---------------------------------------------------------------------------
// routes

/// The items of a list, tuple or set of SymPy objects.
fn items(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Set(t) => t.to_vec(),
        Obj::Dict(d) => d.borrow().iter().map(|(k, _)| k.clone()).collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Obj::Expr).collect(),
        _ => return None,
    })
}

fn exprs(o: &Obj, what: &str) -> Vec<Expr> {
    match items(o) {
        Some(v) => v.iter().map(sympify_expr).collect(),
        None => not_ported(format!("{what} with a {}", type_name(o))),
    }
}

/// The same kind of container as `like`.
fn container(like: &Obj, v: Vec<Obj>) -> Obj {
    match like {
        Obj::Tuple(_) => Obj::tuple(v),
        Obj::Set(_) => rsympy_core::parsing::eval::new_set(v),
        _ => Obj::list(v),
    }
}

/// `@vectorize(0)`: maps `f` over the items of nested lists and tuples.
fn vectorized(o: &Obj, f: &dyn Fn(&Expr) -> Obj) -> Obj {
    match o {
        Obj::Expr(e) if !e.is_cls(C::Tuple) => f(e),
        Obj::List(l) => Obj::list(l.borrow().iter().map(|i| vectorized(i, f)).collect()),
        _ => not_ported(format!("a vectorized function of a {}", type_name(o))),
    }
}

/// The functions of this module, by the name after `sympy.solvers.ode.ode.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "get_numbered_constants" => {
            let [eq, num, start, prefix] = args.bind(["eq", "num", "start", "prefix"], 1);
            let eq = eq.expect("required");
            let eqs = match (&eq, items(&eq)) {
                (_, Some(v)) => v.iter().map(sympify_expr).collect(),
                (Obj::Expr(e), _) if e.is_a(Tag::Expr) || e.is_cls(C::Equality) => {
                    vec![e.clone()]
                }
                (Obj::Expr(_) | Obj::Str(_) | Obj::Py(_), _) => {
                    not_ported("get_numbered_constants of this type")
                }
                _ => constants::not_iterable(),
            };
            let small = |o: Option<Obj>| match o {
                None => 1,
                Some(o) => rsympy_core::parsing::eval::index(&o)
                    .and_then(|i| i.as_i64())
                    .and_then(|i| usize::try_from(i).ok())
                    .unwrap_or_else(|| not_ported("get_numbered_constants with this number")),
            };
            let (num, start) = (small(num), small(start));
            let prefix = match prefix {
                None => "C".to_string(),
                Some(Obj::Str(p)) => p.to_string(),
                Some(_) => not_ported("a prefix that is no string"),
            };
            let mut cs = get_numbered_constants(&eqs, num, start, &prefix);
            if num == 1 {
                Obj::Expr(cs.remove(0))
            } else {
                Obj::tuple(cs.into_iter().map(Obj::Expr).collect())
            }
        }
        "constantsimp" => {
            let [expr, constants] = args.bind(["expr", "constants"], 2);
            let cs = exprs(&constants.expect("required"), name);
            vectorized(&expr.expect("required"), &|e| {
                Obj::Expr(constantsimp(e, &cs))
            })
        }
        "constant_renumber" => {
            let [expr, variables, new] = args.bind(["expr", "variables", "newconstants"], 1);
            let expr = expr.expect("required");
            let list = |o: Option<Obj>| {
                o.filter(|o| !matches!(o, Obj::None))
                    .map(|o| exprs(&o, name))
            };
            let (variables, new) = (list(variables), list(new));
            let one = |e: &Expr| constant_renumber(e, variables.as_deref(), new.as_deref());
            match &expr {
                Obj::Expr(e) => Obj::Expr(one(e)),
                // System of expressions
                o => {
                    let system = rsympy_core::containers::tuple(exprs(o, name));
                    let args = one(&system).args().to_vec();
                    container(o, args.into_iter().map(Obj::Expr).collect())
                }
            }
        }
        "homogeneous_order" => {
            if args.pos.is_empty() {
                args.bind::<1>(["eq"], 1);
            }
            args.no_more_keywords();
            let symbols: Vec<Expr> = args.pos[1..]
                .iter()
                .map(|o| expr_arg(Some(o.clone()), name))
                .collect();
            match homogeneous_order(&sympify_expr(&args.pos[0]), &symbols) {
                Some(e) => Obj::Expr(e),
                None => Obj::None,
            }
        }
        _ => return Err(args),
    })
}
