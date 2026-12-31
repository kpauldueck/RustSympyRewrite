//! The functions of this module by their Python names.

use std::ops::ControlFlow;
use std::rc::Rc;

use rsympy_core::error::not_ported;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, type_name};
use rsympy_core::parsing::ext::{DefaultDict, pairs_of};
use rsympy_core::parsing::pyrun::python_value;
use rsympy_num::Int;

use super::equation::{Equation, Kind, classify};
use super::pell::{self, integer_symbol};
use super::solution_set::{self, SolutionSet};
use super::sums::{self, Emit, Feasible};
use super::transform;
use super::value::{V, items, tuple};
use super::{
    diop_general_pythagorean, diop_general_sum_of_even_powers, diop_general_sum_of_squares,
    diop_linear, diop_quadratic, diop_solve, diop_univariate, diophantine, is_solution_quad,
    merge_solution,
};

fn ints(v: &[Int]) -> Obj {
    Obj::tuple(v.iter().cloned().map(Obj::Int).collect())
}

/// What a generator yields, all of it.
fn generated(run: impl FnOnce(Emit) -> ControlFlow<()>) -> Obj {
    let mut out = vec![];
    let _ = run(&mut |t| {
        out.push(ints(&t));
        ControlFlow::Continue(())
    });
    Obj::list(out)
}

fn pairs(v: Vec<(V, V)>) -> Obj {
    Obj::list(
        v.iter()
            .map(|(x, y)| tuple(&[x.clone(), y.clone()]))
            .collect(),
    )
}

fn triple(t: &(V, V, V)) -> Obj {
    tuple(&[t.0.clone(), t.1.clone(), t.2.clone()])
}

/// A `dict` or `defaultdict` of coefficients.
fn coefficients(o: &Obj) -> DefaultDict {
    match o {
        Obj::Dict(d) => DefaultDict::new(d.borrow().to_vec()),
        Obj::Py(p) => match p.as_any().downcast_ref::<DefaultDict>() {
            Some(d) => DefaultDict::new(d.0.borrow().to_vec()),
            None => not_ported("coefficients from this object"),
        },
        Obj::Inst(i) if i.is("collections.defaultdict") => coefficients(&i.base()),
        o if let Some(Obj::Dict(d)) = python_value(o) => DefaultDict::new(d.borrow().to_vec()),
        o if let Some(pairs) = pairs_of(o) => DefaultDict::new(pairs),
        o => not_ported(format!("coefficients from a {}", type_name(o))),
    }
}

/// The value of an argument that must already be an `int`, because its type
/// would show in the answer.
fn plain_int(o: &V) -> Int {
    match &o.0 {
        Obj::Int(i) => i.clone(),
        _ => not_ported("a partition of something else than an int"),
    }
}

fn required<const K: usize>(args: &mut Args, names: [&str; K]) -> [V; K] {
    args.bind(names, K).map(|o| V(o.expect("required")))
}

/// A bool as the int it is in Python's arithmetic (for functions that use
/// the number without `as_int`).
fn int_like(v: V) -> V {
    match v.0 {
        Obj::Bool(b) => V::from(i64::from(b)),
        o => V(o),
    }
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// The functions of this module, by the name after
/// `sympy.solvers.diophantine.diophantine.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let a = &mut args;
    // f(eq, param=symbols(default, integer=True))
    let with_param = |a: &mut Args, default: &str| {
        let [eq, param] = a.bind(["eq", "param"], 1);
        let param = param.map_or_else(|| integer_symbol(default), V);
        (V(eq.expect("required")).s(), param)
    };
    let with_limit = |a: &mut Args| {
        let [eq, limit] = a.bind(["eq", "limit"], 1);
        (V(eq.expect("required")).s(), limit.map_or(1.into(), V))
    };
    let with_flag = |a: &mut Args, flag: &str, default: bool| {
        let [eq, f] = a.bind(["eq", flag], 1);
        let f = f.map_or(default, |f| f.truthy());
        (V(eq.expect("required")).s(), f)
    };
    let pell_args = |a: &mut Args| {
        let [d, n, t] = a.bind(["D", "N", "t"], 2);
        let t = t.map_or_else(|| integer_symbol("t"), V);
        (V(d.expect("required")), V(n.expect("required")), t)
    };
    Ok(match name {
        "diophantine" => {
            let [eq, param, syms, permute] = a.bind(["eq", "param", "syms", "permute"], 1);
            let eq = V(eq.expect("required")).s();
            let param = param.map_or_else(|| integer_symbol("t"), V);
            let permute = permute.is_some_and(|p| p.truthy());
            diophantine(&eq, &param, given(syms).as_ref(), permute).obj()
        }
        "classify_diop" => {
            let (eq, dict) = with_flag(a, "_dict", true);
            let c = classify(&eq);
            let coeff = if dict {
                Obj::Dict(Rc::new(c.coeff.0.borrow().clone().into()))
            } else {
                Obj::Py(c.coeff.clone())
            };
            Obj::tuple(vec![c.free_symbols, coeff, Obj::str(c.kind.name())])
        }
        "diop_solve" => {
            let (eq, param) = with_param(a, "t");
            diop_solve(&eq, &param)
        }
        "diop_linear" => {
            let (eq, param) = with_param(a, "t");
            diop_linear(&eq, &param)
        }
        "diop_quadratic" => {
            let (eq, param) = with_param(a, "t");
            diop_quadratic(&eq, &param)
        }
        "diop_univariate" => {
            let [eq] = required(a, ["eq"]);
            diop_univariate(&eq.s())
        }
        "diop_general_pythagorean" => {
            let (eq, param) = with_param(a, "m");
            diop_general_pythagorean(&eq, &param)
        }
        "diop_general_sum_of_squares" => {
            let (eq, limit) = with_limit(a);
            diop_general_sum_of_squares(&eq, &limit)
        }
        "diop_general_sum_of_even_powers" => {
            let (eq, limit) = with_limit(a);
            diop_general_sum_of_even_powers(&eq, &limit)
        }
        "diop_ternary_quadratic" => {
            let (eq, p) = with_flag(a, "parameterize", false);
            transform::diop_ternary_quadratic(&eq, p)
        }
        "diop_ternary_quadratic_normal" => {
            let (eq, p) = with_flag(a, "parameterize", false);
            transform::diop_ternary_quadratic_normal(&eq, p)
        }
        "_diop_ternary_quadratic" => {
            let [var, coeff] = required(a, ["_var", "coeff"]);
            Obj::Py(transform::diop_ternary(
                &items(&var.0),
                &coefficients(&coeff.0),
            ))
        }
        "_diop_ternary_quadratic_normal" => {
            let [var, coeff] = required(a, ["var", "coeff"]);
            Obj::Py(transform::diop_ternary_normal(
                &items(&var.0),
                &coefficients(&coeff.0),
            ))
        }
        "parametrize_ternary_quadratic" => {
            let [eq] = required(a, ["eq"]);
            transform::parametrize_ternary_quadratic(&eq.s())
        }
        "transformation_to_DN" => {
            let [eq] = required(a, ["eq"]);
            transform::transformation_to_DN_of(&eq.s())
                .map_or(Obj::None, |(a, b)| Obj::tuple(vec![a.obj(), b.obj()]))
        }
        "transformation_to_normal" => {
            let [eq] = required(a, ["eq"]);
            transform::transformation_to_normal_of(&eq.s()).map_or(Obj::None, |t| t.obj())
        }
        "find_DN" => {
            let [eq] = required(a, ["eq"]);
            transform::find_DN_of(&eq.s()).map_or(Obj::None, |(d, n)| tuple(&[d, n]))
        }
        "check_param" => {
            let [x, y, m, params] = required(a, ["x", "y", "a", "params"]);
            transform::check_param(&x, &y, &m, &params.0).map_or(Obj::None, |s| Obj::Py(s))
        }
        "merge_solution" => {
            let [var, var_t, solution] = required(a, ["var", "var_t", "solution"]);
            merge_solution(&items(&var.0), &items(&var_t.0), &items(&solution.0))
        }
        "is_solution_quad" => {
            let [var, coeff, u, v] = required(a, ["var", "coeff", "u", "v"]);
            Obj::Bool(is_solution_quad(
                &items(&var.0),
                &coefficients(&coeff.0),
                &u,
                &v,
            ))
        }
        "base_solution_linear" => {
            let [c, x, y, t] = a.bind(["c", "a", "b", "t"], 3);
            let [c, x, y] = [c, x, y].map(|o| V(o.expect("required")));
            match pell::base_solution_linear(&c, &x, &y, given(t).map(V).as_ref()) {
                Some((x, y)) => tuple(&[x, y]),
                None => Obj::tuple(vec![Obj::None, Obj::None]),
            }
        }
        "diop_DN" => {
            let (d, n, t) = pell_args(a);
            pairs(pell::diop_DN(&d, &n, &t))
        }
        "diop_bf_DN" => {
            let (d, n, t) = pell_args(a);
            pairs(pell::diop_bf_DN(&d, &n, &t))
        }
        "_special_diop_DN" => {
            let [d, n] = required(a, ["D", "N"]);
            pairs(pell::special_diop_DN(&d, &n))
        }
        "PQa" => {
            let [p, q, d] = required(a, ["P_0", "Q_0", "D"]);
            let mut steps = None;
            Obj::iter(std::iter::from_fn(move || {
                let steps = steps.get_or_insert_with(|| pell::PQa::new(&p, &q, &d));
                let i = steps.step();
                Some(tuple(&[i.P, i.Q, i.a, i.A, i.B, i.G]))
            }))
        }
        "cornacchia" => {
            let [x, y, m] = required(a, ["a", "b", "m"]).map(int_like);
            pell::cornacchia_set(&x.as_int(), &y.as_int(), &m.as_int()).obj()
        }
        "divisible" => {
            let [x, y] = required(a, ["a", "b"]);
            Obj::Bool(pell::divisible(&x, &y))
        }
        "equivalent" => {
            let [u, v, r, s, d, n] = required(a, ["u", "v", "r", "s", "D", "N"]);
            Obj::Bool(pell::equivalent(&u, &v, &r, &s, &d, &n))
        }
        "length" => {
            let [p, q, d] = required(a, ["P", "Q", "D"]);
            Obj::Int(Int::from(pell::length(&p, &q, &d) as i64))
        }
        "sqf_normal" => {
            let [x, y, z, steps] = a.bind(["a", "b", "c", "steps"], 3);
            let [x, y, z] = [x, y, z].map(|o| V(o.expect("required")));
            let (sq, sqf, abc) = pell::sqf_normal(&x, &y, &z);
            if steps.is_some_and(|s| s.truthy()) {
                Obj::tuple(vec![triple(&sq), triple(&sqf), triple(&abc)])
            } else {
                triple(&abc)
            }
        }
        "square_factor" => {
            let [x] = required(a, ["a"]);
            match &x.0 {
                Obj::Dict(d) => {
                    let f: Vec<(Int, u64)> = d
                        .borrow()
                        .iter()
                        .map(|(p, e)| {
                            let e = V(e.clone()).as_int().as_i64();
                            let e = e.and_then(|e| u64::try_from(e).ok());
                            let e = e.unwrap_or_else(|| not_ported("a negative exponent"));
                            (V(p.clone()).as_int(), e)
                        })
                        .collect();
                    pell::square_factor_of(&f).0
                }
                _ => pell::square_factor(&x).0,
            }
        }
        "reconstruct" => {
            let [x, y, z] = required(a, ["A", "B", "z"]);
            pell::reconstruct(&x, &y, &z).0
        }
        "ldescent" => {
            let [x, y] = required(a, ["A", "B"]);
            pell::ldescent(&x, &y).map_or(Obj::None, |t| triple(&t))
        }
        "descent" => {
            let [x, y] = required(a, ["A", "B"]).map(int_like);
            triple(&pell::descent(&x, &y))
        }
        "gaussian_reduce" => {
            let [w, x, y] = required(a, ["w", "a", "b"]);
            let (x, z) = pell::gaussian_reduce(&w, &x, &y);
            tuple(&[x, z])
        }
        "holzer" => {
            let [x, y, z, a, b, c] = required(a, ["x", "y", "z", "a", "b", "c"]);
            triple(&pell::holzer(&x, &y, &z, &a, &b, &c))
        }
        "partition" => {
            let [n, k, zeros] = a.bind(["n", "k", "zeros"], 1);
            let n = plain_int(&V(n.expect("required")));
            let k = given(k).map(|k| plain_int(&V(k)));
            let zeros = zeros.is_some_and(|z| z.truthy());
            generated(|emit| sums::partition(&n, k.as_ref(), zeros, emit))
        }
        "pow_rep_recursive" => {
            let [n_i, k, n_remaining, terms, p] =
                required(a, ["n_i", "k", "n_remaining", "terms", "p"]);
            let [n_i, k, n_remaining, p] = [n_i, k, n_remaining, p].map(|v| plain_int(&v));
            let mut terms: Vec<Int> = items(&terms.0).iter().map(plain_int).collect();
            if !k.is_positive() {
                return Ok(Obj::list(vec![]));
            }
            let (Some(k), Some(p)) = (k.as_usize(), p.as_u64()) else {
                not_ported("pow_rep_recursive with numbers of this size");
            };
            let mut out = vec![];
            let _ = sums::pow_rep(&n_i, k, &n_remaining, &mut terms, p, &mut |t| {
                out.push(ints(t));
                ControlFlow::Continue(())
            });
            Obj::list(out)
        }
        "power_representation" | "sum_of_powers" => {
            let [n, p, k, zeros] = a.bind(["n", "p", "k", "zeros"], 3);
            let [n, p, k] = [n, p, k].map(|o| V(o.expect("required")).as_int());
            let zeros = zeros.is_some_and(|z| z.truthy());
            generated(|emit| sums::power_representation(&n, &p, &k, zeros, emit))
        }
        "sum_of_squares" => {
            let [n, k, zeros] = a.bind(["n", "k", "zeros"], 2);
            let [n, k] = [n, k].map(|o| V(o.expect("required")).as_int());
            let zeros = zeros.is_some_and(|z| z.truthy());
            generated(|emit| sums::power_representation(&n, &Int::from(2), &k, zeros, emit))
        }
        "prime_as_sum_of_two_squares" => {
            let [p] = required(a, ["p"]);
            sums::prime_as_sum_of_two_squares(&p.as_int()).map_or(Obj::None, |(x, y)| ints(&[x, y]))
        }
        "sum_of_three_squares" => {
            let [n] = required(a, ["n"]);
            sums::sum_of_three_squares(&n.as_int()).map_or(Obj::None, |t| ints(&t))
        }
        "sum_of_four_squares" => {
            let [n] = required(a, ["n"]);
            ints(&sums::sum_of_four_squares(&n.as_int()))
        }
        "_can_do_sum_of_squares" => {
            let [n, k] = required(a, ["n", "k"]);
            match sums::can_do_sum_of_squares(&n.as_int(), &k.as_int()) {
                Feasible::No => Obj::Bool(false),
                Feasible::Yes => Obj::Bool(true),
                Feasible::Prime => Obj::Int(Int::ONE),
            }
        }
        "_nint_or_floor" => {
            let [p, q] = required(a, ["p", "q"]);
            pell::nint_or_floor(&p, &q).0
        }
        "_odd" => {
            let [i] = required(a, ["i"]);
            Obj::Bool(pell::odd(&i))
        }
        "_even" => {
            let [i] = required(a, ["i"]);
            Obj::Bool(pell::even(&i))
        }
        "_remove_gcd" => {
            a.no_more_keywords();
            let x: Vec<V> = std::mem::take(&mut a.pos).into_iter().map(V).collect();
            tuple(&pell::remove_gcd(&x))
        }
        "_rational_pq" => {
            let [x, y] = required(a, ["a", "b"]);
            let (p, q) = pell::rational_pq(&x, &y);
            tuple(&[p, q])
        }
        "DiophantineSolutionSet" => {
            let [symbols, parameters] = required(a, ["symbols_seq", "parameters"]);
            Obj::Py(Rc::new(SolutionSet::new(&symbols.0, &parameters.0)))
        }
        _ => match Kind::of_class(name) {
            Some(kind) => {
                let [eq, free] = a.bind(["equation", "free_symbols"], 1);
                let eq = V(eq.expect("required")).s();
                Obj::Py(Rc::new(Equation::new(kind, &eq, given(free))))
            }
            None => return Err(args),
        },
    })
}

/// Reads the objects of this module's classes back.
pub(crate) fn read(class: &str, text: &str) -> Option<Obj> {
    if class == solution_set::CLASS {
        return SolutionSet::read(text);
    }
    Equation::read(class, text)
}
