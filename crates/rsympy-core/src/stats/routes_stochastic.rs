//! What the evaluator sees of `stats::stochastic` (see `parsing::areas`).

use std::cell::RefCell;
use std::rc::Rc;

use super::stochastic as st;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr, sympify_strict, type_error};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, exprs, flag, given, pair, sympified};
use crate::testing::class_by_path;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    subscript,
    call_object,
    ..Area::NONE
};

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.stats.rv.RandomIndexedSymbol" {
        let [idx, ps] = args.bind(["idx_obj", "pspace"], 1);
        let mut v = vec![idx.expect("required")];
        v.extend(given(ps));
        return Ok(expr(
            st::new_from(C::RandomIndexedSymbol, &v).expect("one or two arguments"),
        ));
    }
    let Some(name) = target
        .strip_prefix("sympy.stats.stochastic_process_types.")
        .or_else(|| target.strip_prefix("sympy.stats.stochastic_process."))
    else {
        return Err(args);
    };
    Ok(expr(match name {
        "StochasticProcess"
        | "DiscreteTimeStochasticProcess"
        | "ContinuousTimeStochasticProcess"
        | "MarkovProcess"
        | "CountingProcess" => {
            // (**kwargs are ignored)
            args.kw.retain(|(k, _)| k == "sym" || k == "state_space");
            let [sym, states] = args.bind(["sym", "state_space"], 1);
            let cls = class_by_path(target).expect("a class of the table");
            st::base_process(cls, &sym.expect("required"), states.as_ref())
        }
        "DiscreteMarkovChain" | "ContinuousMarkovChain" => {
            let (cls, matrix) = if name == "DiscreteMarkovChain" {
                (C::DiscreteMarkovChain, "trans_probs")
            } else {
                (C::ContinuousMarkovChain, "gen_mat")
            };
            let [sym, states, m] = args.bind(["sym", "state_space", matrix], 1);
            st::markov_chain(
                cls,
                &sym.expect("required"),
                given(states).as_ref(),
                given(m).as_ref(),
            )
        }
        "BernoulliProcess" => {
            let [sym, p, success, failure] = args.bind(["sym", "p", "success", "failure"], 2);
            st::bernoulli_process(
                &sym.expect("required"),
                &p.expect("required"),
                success.as_ref(),
                failure.as_ref(),
            )
        }
        "PoissonProcess" => {
            let [sym, lamda] = args.bind(["sym", "lamda"], 2);
            st::poisson_process(&sym.expect("required"), &lamda.expect("required"))
        }
        "WienerProcess" => {
            let [sym] = args.bind(["sym"], 1);
            st::wiener_process(&sym.expect("required"))
        }
        "GammaProcess" => {
            let [sym, lamda, gamma] = args.bind(["sym", "lamda", "gamma"], 3);
            st::gamma_process(
                &sym.expect("required"),
                &lamda.expect("required"),
                &gamma.expect("required"),
            )
        }
        "TransitionMatrixOf" | "GeneratorMatrixOf" => {
            let cls = if name == "TransitionMatrixOf" {
                C::TransitionMatrixOf
            } else {
                C::GeneratorMatrixOf
            };
            let [p, m] = args.bind(["process", "matrix"], 2);
            st::matrix_of(cls, &p.expect("required"), &m.expect("required"))
        }
        "StochasticStateSpaceOf" => {
            let [p, states] = args.bind(["process", "state_space"], 2);
            st::state_space_of(&p.expect("required"), &states.expect("required"))
        }
        "get_timerv_swaps" => {
            let [e, condition] = args.bind(["expr", "condition"], 2);
            let [e, condition] = [e, condition].map(|o| sympify_expr(&o.expect("required")));
            let (intervals, swaps) = st::timerv_swaps(&e, &condition);
            let swaps = swaps.into_iter().map(|(a, b)| (expr(a), expr(b)));
            return Ok(Obj::tuple(vec![
                Obj::list(exprs(intervals)),
                Obj::Dict(Rc::new(RefCell::new(swaps.collect()))),
            ]));
        }
        "StochasticPSpace" => {
            let [sym, process, dist] = args.bind(["sym", "process", "distribution"], 2);
            let sym = st::symbol_converter(&sym.expect("required"));
            let process = match process.expect("required") {
                Obj::Expr(p) => p,
                _ => type_error("`process` must be an instance of StochasticProcess."),
            };
            st::stochastic_pspace(&sym, &process, given(dist).as_ref().map(sympify_expr))
        }
        _ => return Err(args),
    }))
}

fn process(obj: &Obj) -> Option<&Expr> {
    obj.as_expr().filter(|e| e.is_a(Tag::StochasticProcess))
}

fn discrete(obj: &Obj) -> Option<&Expr> {
    obj.as_expr().filter(|e| e.is_cls(C::DiscreteMarkovChain))
}

fn states_and(states: Vec<Expr>, matrices: Vec<Expr>) -> Obj {
    let mut v = vec![Obj::list(exprs(states))];
    v.extend(exprs(matrices));
    Obj::tuple(v)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(p) = discrete(obj) {
        let nothing = |args: &mut Args| {
            args.bind::<0>([], 0);
        };
        match name {
            "communication_classes" => {
                nothing(&mut args);
                let classes = st::communication_classes(p).into_iter().map(|c| {
                    Obj::tuple(vec![
                        Obj::list(exprs(c.states)),
                        expr(crate::sets::boolean(c.recurrent)),
                        expr(st::int(c.period)),
                    ])
                });
                return Ok(Obj::list(classes.collect()));
            }
            "decompose" => {
                nothing(&mut args);
                let (states, a, b, c) = st::decompose(p);
                return Ok(states_and(states, vec![a, b, c]));
            }
            "canonical_form" => {
                nothing(&mut args);
                let (states, m) = st::canonical_form(p);
                return Ok(states_and(states, vec![m]));
            }
            "is_regular"
            | "is_ergodic"
            | "is_absorbing_chain"
            | "fundamental_matrix"
            | "absorbing_probabilities"
            | "absorbing_probabilites"
            | "fixed_row_vector" => {
                nothing(&mut args);
                if name == "absorbing_probabilites" {
                    crate::ctx::warn_deprecated();
                }
                return Ok(expr(match name {
                    "is_regular" => st::is_regular(p),
                    "is_ergodic" => st::is_ergodic(p),
                    "is_absorbing_chain" => st::is_absorbing_chain(p),
                    "fundamental_matrix" => st::fundamental_matrix(p),
                    "fixed_row_vector" => st::stationary_distribution(p, false),
                    _ => st::absorbing_probabilities(p),
                }));
            }
            "is_absorbing_state" => {
                let [state] = args.bind(["state"], 1);
                let v = st::is_absorbing_state(p, &sympified(state));
                return Ok(v.map_or(Obj::None, Obj::Bool));
            }
            "stationary_distribution" => {
                let [set] = args.bind(["condition_set"], 0);
                return Ok(expr(st::stationary_distribution(p, flag(set, false))));
            }
            _ => {}
        }
    }
    let Some(p) = process(obj) else {
        return Err(args);
    };
    match name {
        "limiting_distribution" if p.is_cls(C::ContinuousMarkovChain) => {
            args.bind::<0>([], 0);
            Ok(expr(st::continuous_limiting_distribution(p)))
        }
        "transition_probabilities" if p.is_cls(C::ContinuousMarkovChain) => {
            let [m] = args.bind(["gen_mat"], 0);
            let m = given(m).map(|m| {
                super::mx::immutable(&m)
                    .unwrap_or_else(|| not_ported("transition_probabilities of no matrix"))
            });
            Ok(st::transition_function(m.as_ref()).map_or(Obj::None, expr))
        }
        "distribution" => {
            let [key] = args.bind(["key"], 0);
            Ok(expr(st::distribution(
                p,
                given(key).as_ref().map(sympify_expr).as_ref(),
            )))
        }
        "simple_rv" if p.is_cls(C::BernoulliProcess) => {
            let [v] = args.bind(["rv"], 1);
            let name = crate::parsing::eval::getattr(&v.expect("required"), "name");
            let new = dispatch::object("sympy.stats.frv_types.Bernoulli", false);
            let keyword = |k: &str, i: usize| (k.to_string(), expr(p.arg(i).clone()));
            let kw = vec![keyword("p", 1), keyword("succ", 2), keyword("fail", 3)];
            Ok(dispatch::call(&new, vec![name], kw))
        }
        "simple_rv" => {
            let [v] = args.bind(["rv"], 1);
            Ok(expr(st::simple_rv(p, &sympified(v))))
        }
        "density" => {
            let [x] = args.bind(["x"], 1);
            let x = sympified(x);
            if !matches!(
                p.cls(),
                C::BernoulliProcess | C::PoissonProcess | C::WienerProcess | C::GammaProcess
            ) {
                type_error("Density.__new__() missing 1 required positional argument: 'expr'");
            }
            Ok(expr(st::density(p, &x)))
        }
        "joint_distribution" => {
            args.no_more_keywords();
            Ok(expr(st::joint_distribution(p, &args.sympify())))
        }
        // StochasticProcess's own: probability(condition) and
        // expectation(condition, given_condition)
        "probability" if is_plain(p) => {
            args.bind(["condition"], 1);
            raise(ErrorKind::NotImplementedError, "")
        }
        "expectation" if is_plain(p) => {
            args.bind(["condition", "given_condition"], 2);
            raise(
                ErrorKind::NotImplementedError,
                "Abstract method for expectation queries.",
            )
        }
        "sample" if !st::is_markov_chain(p) && !p.is_cls(C::BernoulliProcess) => {
            args.bind::<0>([], 0);
            raise(
                ErrorKind::NotImplementedError,
                "Abstract method for sampling queries.",
            )
        }
        "probability" | "expectation" => {
            let first = if name == "probability" {
                ["condition", "given_condition", "evaluate"]
            } else {
                ["expr", "condition", "evaluate"]
            };
            let [a, b, evaluate] = args.bind(first, 1);
            if let (Some(a @ (Obj::Int(_) | Obj::Float(_))), true) = (&a, name == "expectation")
                && p.is_cls(C::BernoulliProcess)
                && b.is_none()
            {
                // (without a random symbol the expression is given back)
                return Ok(a.clone());
            }
            let (a, b) = (sympified(a), given(b).as_ref().map(sympify_expr));
            let evaluate = flag(evaluate, true);
            Ok(expr(if name == "probability" {
                st::process_probability(p, &a, b.as_ref(), evaluate)
            } else {
                st::process_expectation(p, &a, b.as_ref(), evaluate)
            }))
        }
        "split" if p.is_cls(C::PoissonProcess) => {
            let [l1, l2] = args
                .bind(["l1", "l2"], 2)
                .map(|l| sympify_strict(&l.expect("required")));
            let (a, b) = st::poisson_split(p, &l1, &l2);
            Ok(pair(a, b))
        }
        _ => Err(args),
    }
}

/// Whether `probability` and `expectation` are those of `StochasticProcess`.
fn is_plain(p: &Expr) -> bool {
    matches!(
        p.cls(),
        C::StochasticProcess
            | C::DiscreteTimeStochasticProcess
            | C::ContinuousTimeStochasticProcess
    )
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = obj.as_expr()?;
    if e.is_cls(C::RandomIndexedSymbol) {
        return match name {
            "key" => Some(expr(st::key(e))),
            "name" => Some(Obj::str(&crate::printing::str::sstr(e.arg(0)))),
            "symbol" => Some(expr(e.arg(0).clone())),
            "pspace" => Some(expr(e.arg(1).clone())),
            "is_commutative" => Some(crate::parsing::routes::fuzzy(e.is_commutative())),
            "is_symbol" => Some(Obj::Bool(true)),
            "free_symbols" => {
                let mut free = st::key(e).free_symbols();
                free.push(e.clone());
                Some(crate::parsing::eval::new_set(exprs(free)))
            }
            _ => None,
        };
    }
    let i = match (e.cls(), name) {
        (C::StochasticPSpace, "symbol") => 0,
        (C::StochasticPSpace, "process") => 1,
        (C::StochasticPSpace, "distribution") => 2,
        (C::TransitionMatrixOf | C::GeneratorMatrixOf, "process") => 0,
        (C::TransitionMatrixOf | C::GeneratorMatrixOf, "matrix") => 1,
        (C::StochasticStateSpaceOf, "process") => 0,
        (C::StochasticStateSpaceOf, "state_index") => 1,
        _ => {
            let p = process(obj)?;
            match (p.cls(), name) {
                (_, "symbol") => 0,
                (C::DiscreteMarkovChain, "transition_probabilities")
                | (C::ContinuousMarkovChain, "generator_matrix") => 2,
                (C::BernoulliProcess, "p") | (C::PoissonProcess | C::GammaProcess, "lamda") => 1,
                (C::BernoulliProcess, "success") | (C::GammaProcess, "gamma") => 2,
                (C::BernoulliProcess, "failure") => 3,
                (_, "index_set") => return Some(expr(st::index_set(p))),
                (_, "state_space") => return Some(expr(st::state_space(p))),
                (C::DiscreteMarkovChain | C::ContinuousMarkovChain, "number_of_states") => {
                    return Some(expr(st::number_of_states(p)));
                }
                (C::MarkovProcess, "number_of_states") => {
                    raise(ErrorKind::IndexError, "tuple index out of range")
                }
                (
                    C::DiscreteMarkovChain | C::ContinuousMarkovChain | C::MarkovProcess,
                    "_state_index",
                ) => 1,
                (C::DiscreteMarkovChain | C::ContinuousMarkovChain, "index_of") => {
                    let d = st::index_of(p);
                    let value = |v: &Expr| Obj::Int(v.as_int().expect("an index").clone());
                    return Some(crate::parsing::routes::dict(
                        d.iter().map(|(k, v)| (k, value(v))),
                        |k| expr(k.clone()),
                    ));
                }
                (C::DiscreteMarkovChain, "limiting_distribution") => {
                    return Some(expr(st::stationary_distribution(p, false)));
                }
                _ => return None,
            }
        }
    };
    Some(expr(e.arg(i).clone()))
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let p = a.as_expr().filter(|p| p.is_cls(C::PoissonProcess))?;
    if op != Kind::Add {
        return None;
    }
    let other = b.as_expr().unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            "Only instances of Poisson Process can be merged",
        )
    });
    Some(expr(st::poisson_add(p, other)))
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let p = process(obj)?;
    Some(expr(st::getitem(p, &sympify_expr(index))))
}

fn call_object(obj: &Obj, mut args: Args) -> Result<Obj, Args> {
    let Some(p) = process(obj) else {
        return Err(args);
    };
    let [time] = args.bind(["time"], 1);
    Ok(expr(st::call(p, &sympified(time))))
}
