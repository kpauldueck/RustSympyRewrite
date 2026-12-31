//! Routes to `sympy.assumptions` and to `sympy.logic` beyond `boolalg`
//! (see [`super::routes`]).

use crate::assumptions::cnf::{Cnf, Composites, to_nnf};
use crate::assumptions::{self as asm, facts, lra_satask, refine, satask};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::logic::{boolalg, dpll, inference};
use crate::numbers::s;

use super::eval::{Args, sympify_expr};
use super::objects::logic as objects;
use super::pyobj::{Obj, PyIter};

fn fuzzy(v: Option<bool>) -> Obj {
    v.map_or(Obj::None, Obj::Bool)
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn expr_objs(v: Vec<Expr>) -> Vec<Obj> {
    v.into_iter().map(Obj::Expr).collect()
}

fn set(v: Vec<Expr>) -> Obj {
    Obj::set(expr_objs(v))
}

fn dict(pairs: impl Iterator<Item = (Obj, Obj)>) -> Obj {
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(pairs.collect())))
}

/// `{predicate: (implied, rejected)}`.
fn facts_dict(v: Vec<(Expr, Vec<Expr>, Vec<Expr>)>) -> Obj {
    dict(v.into_iter().map(|(k, implied, rejected)| {
        (Obj::Expr(k), Obj::tuple(vec![set(implied), set(rejected)]))
    }))
}

/// The assumptions argument, `True` by default.
fn assumed(o: Option<Obj>) -> Expr {
    o.map_or_else(s::true_, |o| sympify_expr(&o))
}

/// `e.refine(assumption=True)`.
pub(super) fn refine_method(e: &Expr, args: &mut Args) -> Expr {
    let [a] = args.bind(["assumption"], 0);
    refine::refine(e, &assumed(a))
}

/// The context argument: the `global_assumptions` by default.
fn context(o: Option<Obj>) -> Vec<Expr> {
    match o {
        None => asm::global_assumptions(),
        Some(o) => super::utilities::items(&o)
            .iter()
            .map(sympify_expr)
            .collect(),
    }
}

/// A model as a dict, `False` for none.
fn model(m: Option<inference::Model>) -> Obj {
    match m {
        None => Obj::Bool(false),
        Some(m) => Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
            m.into_iter()
                .map(|(k, v)| (Obj::Expr(k), Obj::Bool(v)))
                .collect(),
        ))),
    }
}

/// The models of a proposition, one after the other: `False` when there
/// is none.
fn models(mut it: impl Iterator<Item = inference::Model> + 'static) -> Obj {
    let mut any = false;
    let mut done = false;
    Obj::Iter(std::rc::Rc::new(PyIter::new(std::iter::from_fn(
        move || {
            if done {
                return None;
            }
            let m = it.next();
            done = m.is_none();
            if done && any {
                return None;
            }
            any = true;
            Some(model(m))
        },
    ))))
}

fn pairs(d: &Obj) -> Vec<(Obj, Obj)> {
    match d {
        Obj::Dict(d) => d.borrow().to_vec(),
        _ => not_ported("a model that is not a dict"),
    }
}

/// `{k: v for k, v in model.items() if v in (True, False)}`.
fn bool_model(d: Option<Obj>) -> Vec<(Expr, bool)> {
    let Some(d) = given(d) else { return Vec::new() };
    pairs(&d)
        .into_iter()
        .filter_map(|(k, v)| {
            let v = match v {
                Obj::Bool(b) => b,
                Obj::Int(i) if i.is_zero() => false,
                Obj::Int(i) if i.is_one() => true,
                Obj::Expr(e) if boolalg::in_true_false(&e) => e.truthy(),
                _ => return None,
            };
            Some((sympify_expr(&k), v))
        })
        .collect()
}

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.assumptions.") {
        return assumptions(name, args);
    }
    let Some(name) = target.strip_prefix("sympy.logic.") else {
        return Err(args);
    };
    if name.ends_with("satisfiable")
        && let Some(Obj::Dict(_)) = args.pos.first()
    {
        super::eval::type_error("unhashable type: 'dict'");
    }
    Ok(match name {
        "inference.satisfiable" => {
            let [e, algorithm, all_models, _minimal, lra] = args.bind(
                [
                    "expr",
                    "algorithm",
                    "all_models",
                    "minimal",
                    "use_lra_theory",
                ],
                1,
            );
            let lra = lra.is_some_and(|o| o.truthy());
            let all = all_models.is_some_and(|o| o.truthy());
            let algorithm = match given(algorithm) {
                None => None,
                Some(Obj::Str(a)) => Some(a),
                Some(_) => not_ported("an algorithm that is not a string"),
            };
            if lra && algorithm.as_deref().is_some_and(|a| a != "dpll2") {
                crate::error::raise(
                    crate::error::ErrorKind::ValueError,
                    "Currently only dpll2 can handle using lra theory.",
                );
            }
            let e = e.expect("required");
            if let Some(cnf) = super::objects::to_encoded(&e) {
                if algorithm.as_deref() == Some("dpll") {
                    not_ported("dpll of an EncodedCNF");
                }
                let mut found = inference::models_of(cnf, lra);
                return Ok(match all {
                    true => models(found),
                    false => model(found.next()),
                });
            }
            // (`True` itself is then the key of its model)
            let is_true = matches!(e, Obj::Bool(true));
            let e = sympify_expr(&e);
            if is_true {
                let model = Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
                    vec![(Obj::Bool(true), Obj::Bool(true))].into(),
                )));
                return Ok(match all {
                    true => Obj::Iter(std::rc::Rc::new(PyIter::new(std::iter::once(model)))),
                    false => model,
                });
            }
            match algorithm.as_deref() {
                Some("dpll") => model(inference::satisfiable_dpll(&e)),
                // (none of the other solvers is installed)
                None | Some("dpll2" | "minisat22" | "z3") if all => {
                    models(inference::models(&e, lra))
                }
                None | Some("dpll2" | "minisat22" | "z3") => {
                    model(inference::models(&e, lra).next())
                }
                Some("pycosat") => not_ported("ImportError: pycosat module is not present"),
                Some(_) => crate::error::raise(crate::error::ErrorKind::NotImplementedError, ""),
            }
        }
        "algorithms.dpll.dpll_satisfiable" => {
            let [e] = args.bind(["expr"], 1);
            model(inference::satisfiable_dpll(&sympify_expr(
                &e.expect("required"),
            )))
        }
        "algorithms.dpll2.dpll_satisfiable" => {
            let [e, all, lra] = args.bind(["expr", "all_models", "use_lra_theory"], 1);
            let e = sympify_expr(&e.expect("required"));
            let lra = lra.is_some_and(|o| o.truthy());
            if all.is_some_and(|o| o.truthy()) {
                models(inference::models(&e, lra))
            } else {
                model(inference::models(&e, lra).next())
            }
        }
        "inference.valid" => {
            let [e] = args.bind(["expr"], 1);
            Obj::Bool(inference::valid(&sympify_expr(&e.expect("required"))))
        }
        "inference.literal_symbol" => {
            let [e] = args.bind(["literal"], 1);
            match e.expect("required") {
                b @ Obj::Bool(_) => b,
                o => Obj::Expr(inference::literal_symbol(&sympify_expr(&o))),
            }
        }
        "inference.entails" => {
            let [e, set] = args.bind(["expr", "formula_set"], 1);
            let set = given(set).map_or_else(Vec::new, |s| context(Some(s)));
            Obj::Bool(inference::entails(
                &sympify_expr(&e.expect("required")),
                &set,
            ))
        }
        "inference.pl_true" => {
            let [e, m, deep] = args.bind(["expr", "model", "deep"], 1);
            let e = e.expect("required");
            // `if expr in (True, False): return expr`
            if let Obj::Expr(x) = &e
                && boolalg::in_true_false(x)
            {
                return Ok(e);
            }
            fuzzy(inference::pl_true(
                &sympify_expr(&e),
                &bool_model(m),
                deep.is_some_and(|o| o.truthy()),
            ))
        }
        "utilities.dimacs.load" => {
            let [text] = args.bind(["s"], 1);
            let Some(Obj::Str(text)) = text else {
                not_ported("dimacs.load of something else than a string");
            };
            Obj::Expr(load(&text))
        }
        _ => return dpll_parts(name, args),
    })
}

/// The helpers of `sympy.logic.algorithms.dpll`.
fn dpll_parts(name: &str, mut args: Args) -> Result<Obj, Args> {
    use crate::py::PyIntSet;
    let int = |o: &Obj| match o {
        Obj::Int(i) => i.as_i64().unwrap_or_else(|| not_ported("a large literal")),
        _ => not_ported("a literal that is no int"),
    };
    let ints = |o: &Obj| -> PyIntSet {
        super::utilities::items(o)
            .iter()
            .map(|i| int(i).into())
            .collect()
    };
    let clauses =
        |o: &Obj| -> Vec<PyIntSet> { super::utilities::items(o).iter().map(ints).collect() };
    let int_set = |s: PyIntSet| Obj::set(s.iter().cloned().map(Obj::Int).collect());
    let int_model = |o: &Obj| -> Vec<(i64, bool)> {
        pairs(o).iter().map(|(k, v)| (int(k), v.truthy())).collect()
    };
    let exprs = |o: &Obj| -> Vec<Expr> {
        super::utilities::items(o)
            .iter()
            .map(sympify_expr)
            .collect()
    };
    let int_pair = |p: Option<(i64, bool)>| match p {
        None => Obj::tuple(vec![Obj::None, Obj::None]),
        Some((k, v)) => Obj::tuple(vec![Obj::Int(k.into()), Obj::Bool(v)]),
    };
    let pair = |p: Option<(Expr, bool)>| match p {
        None => Obj::tuple(vec![Obj::None, Obj::None]),
        Some((k, v)) => Obj::tuple(vec![Obj::Expr(k), Obj::Bool(v)]),
    };
    let Some(name) = name.strip_prefix("algorithms.dpll.") else {
        return Err(args);
    };
    let two = |args: &mut Args, names: [&'static str; 2]| {
        args.bind(names, 2).map(|o| o.expect("required"))
    };
    Ok(match name {
        "find_unit_clause" => {
            let [c, m] = two(&mut args, ["clauses", "model"]);
            pair(dpll::find_unit_clause(&exprs(&c), &bool_model(Some(m))))
        }
        "find_unit_clause_int_repr" => {
            let [c, m] = two(&mut args, ["clauses", "model"]);
            int_pair(dpll::find_unit_clause_int_repr(
                &clauses(&c),
                &int_model(&m),
            ))
        }
        "find_pure_symbol" => {
            let [s, c] = two(&mut args, ["symbols", "unknown_clauses"]);
            pair(dpll::find_pure_symbol(&exprs(&s), &exprs(&c)))
        }
        "find_pure_symbol_int_repr" => {
            let [s, c] = two(&mut args, ["symbols", "unknown_clauses"]);
            int_pair(dpll::find_pure_symbol_int_repr(&ints(&s), &clauses(&c)))
        }
        "unit_propagate" => {
            let [c, s] = two(&mut args, ["clauses", "symbol"]);
            Obj::list(
                dpll::unit_propagate(&exprs(&c), &sympify_expr(&s))
                    .into_iter()
                    .map(Obj::Expr)
                    .collect(),
            )
        }
        "unit_propagate_int_repr" => {
            let [c, s] = two(&mut args, ["clauses", "s"]);
            Obj::list(
                dpll::unit_propagate_int_repr(&clauses(&c), int(&s))
                    .into_iter()
                    .map(int_set)
                    .collect(),
            )
        }
        "pl_true_int_repr" => {
            let [c, m] = args.bind(["clause", "model"], 1);
            let m = m.map_or_else(Vec::new, |m| int_model(&m));
            fuzzy(dpll::pl_true_int_repr(&ints(&c.expect("required")), &m))
        }
        "dpll" => {
            let [c, s, m] = args
                .bind(["clauses", "symbols", "model"], 3)
                .map(|o| o.expect("required"));
            let mut symbols = exprs(&s);
            let v = dpll::dpll(exprs(&c), &mut symbols, bool_model(Some(m)));
            if let Obj::List(s) = &s {
                *s.borrow_mut() = symbols.into_iter().map(Obj::Expr).collect();
            }
            model(v)
        }
        "dpll_int_repr" => {
            let [c, s, m] = args
                .bind(["clauses", "symbols", "model"], 3)
                .map(|o| o.expect("required"));
            match dpll::dpll_int_repr(clauses(&c), ints(&s), int_model(&m)) {
                None => Obj::Bool(false),
                Some(m) => Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
                    m.into_iter()
                        .map(|(k, v)| (Obj::Int(k.into()), Obj::Bool(v)))
                        .collect(),
                ))),
            }
        }
        _ => return Err(args),
    })
}

/// `dimacs.load(s)`.
fn load(text: &str) -> Expr {
    let mut clauses = Vec::new();
    for line in text.split('\n') {
        // re.compile('c.*').match, re.compile(r'p\s*cnf\s*(\d*)\s*(\d*)').match
        if line.starts_with('c')
            || line
                .strip_prefix('p')
                .is_some_and(|r| r.trim_start().starts_with("cnf"))
        {
            continue;
        }
        let mut lits = Vec::new();
        for lit in line.split(' ').filter(|l| !l.is_empty()) {
            let n = super::calls::int_of_str(lit);
            if n.is_zero() {
                continue;
            }
            let x = crate::symbol::symbol(&format!("cnf_{}", n.abs()));
            lits.push(if n.is_negative() { boolalg::not(&x) } else { x });
        }
        if !lits.is_empty() {
            clauses.push(boolalg::or(lits));
        }
    }
    boolalg::and(clauses)
}

fn assumptions(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "ask.ask" => {
            let [p, a, c] = args.bind(["proposition", "assumptions", "context"], 1);
            fuzzy(asm::ask_in(
                &sympify_expr(&p.expect("required")),
                &assumed(a),
                &context(c),
            ))
        }
        "satask.satask" => {
            let [p, a, c, known, iterations] = args.bind(
                [
                    "proposition",
                    "assumptions",
                    "context",
                    "use_known_facts",
                    "iterations",
                ],
                1,
            );
            fuzzy(satask::satask_in(
                &sympify_expr(&p.expect("required")),
                &assumed(a),
                &context(c),
                known.is_none_or(|k| k.truthy()),
                iteration_limit(iterations),
            ))
        }
        "satask.get_all_relevant_facts" => {
            let names = [
                "proposition",
                "assumptions",
                "context",
                "use_known_facts",
                "iterations",
            ];
            let [p, a, c, known, iterations] = args.bind(names, 3);
            let [p, a, c] = [p, a, c].map(|o| objects::cnf(&o.expect("required")));
            objects::from_encoded(&satask::all_relevant_facts(
                &p,
                &a,
                &c,
                known.is_none_or(|k| k.truthy()),
                iteration_limit(iterations),
            ))
        }
        "satask.get_relevant_clsfacts" => {
            let [exprs, facts] = args.bind(["exprs", "relevant_facts"], 1);
            let exprs = super::utilities::items(&exprs.expect("required"));
            let exprs: Vec<Expr> = exprs.iter().map(sympify_expr).collect();
            let mut facts = given(facts).map_or_else(Cnf::default, |f| objects::cnf(&f));
            let new = satask::relevant_clsfacts(&exprs, &mut facts);
            Obj::tuple(vec![
                Obj::set(new.into_iter().map(Obj::Expr).collect()),
                objects::from_cnf(&facts),
            ])
        }
        "cnf.to_NNF" => {
            let [e, map] = args.bind(["expr", "composite_map"], 1);
            let map: Vec<(Expr, Expr)> = match given(map) {
                None => vec![],
                Some(Obj::Dict(d)) => (d.borrow().iter())
                    .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                    .collect(),
                Some(_) => not_ported("to_NNF with a map that is no dict"),
            };
            let e = sympify_expr(&e.expect("required"));
            super::objects::logic::from_nnf(&to_nnf(&e, Composites::Map(&map)))
        }
        "satask.find_symbols" => {
            // (what has no `atoms` has an own rule for strings and clauses)
            let [p] = args.bind(["pred"], 1);
            match p.expect("required") {
                Obj::Expr(e) => set(satask::find_symbols(&e)),
                o => super::eval::getattr(&o, "atoms"),
            }
        }
        "facts.get_composite_predicates" => {
            args.bind([], 0);
            dict(
                (crate::assumptions::cnf::composites().into_iter())
                    .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v))),
            )
        }
        "handlers.common.test_closed_group" => {
            let [e, a, key] =
                (args.bind(["expr", "assumptions", "key"], 3)).map(|o| o.expect("required"));
            fuzzy(closed_group(
                sympify_expr(&e).args(),
                &sympify_expr(&a),
                &key,
            ))
        }
        "handlers.matrices.MatMul_elements" => {
            let names = [
                "matrix_predicate",
                "scalar_predicate",
                "expr",
                "assumptions",
            ];
            let [matrix, scalar, e, a] = args.bind(names, 4).map(|o| o.expect("required"));
            let (e, a) = (sympify_expr(&e), sympify_expr(&a));
            let (matrices, factors): (Vec<Expr>, Vec<Expr>) =
                (e.args().iter().cloned()).partition(|x| x.is_a(Tag::MatrixExpr));
            // (a list: the second is asked even after a False)
            let first = closed_group(&factors, &a, &scalar);
            let second = closed_group(&matrices, &a, &matrix);
            fuzzy(crate::assume::fuzzy_and([first, second]))
        }
        "ask._extract_all_facts" => {
            let [assump, exprs] = (args.bind(["assump", "exprs"], 2)).map(|o| o.expect("required"));
            let exprs: Vec<Expr> = (super::dispatch::iterate(&exprs).iter())
                .map(sympify_expr)
                .collect();
            objects::from_cnf(&asm::extract_all_facts(&objects::cnf(&assump), &exprs))
        }
        "lra_satask.extract_pred_from_old_assum" => {
            let [exprs] = args.bind(["all_exprs"], 1).map(|o| o.expect("required"));
            // (what has no free_symbols is passed over)
            let exprs: Vec<Expr> = (super::dispatch::iterate(&exprs).iter())
                .filter_map(|o| match o {
                    Obj::Expr(e) => Some(e.clone()),
                    Obj::Int(_) | Obj::Float(_) | Obj::Str(_) | Obj::Bool(_) | Obj::None => None,
                    _ => not_ported("extract_pred_from_old_assum of these objects"),
                })
                .collect();
            Obj::list(expr_objs(lra_satask::old_assumptions(&exprs)))
        }
        "lra_satask.lra_satask" => {
            let [p, a, c] = args.bind(["proposition", "assumptions", "context"], 1);
            fuzzy(lra_satask::lra_satask_in(
                &sympify_expr(&p.expect("required")),
                &assumed(a),
                &context(c),
            ))
        }
        "refine.refine" => {
            let [e, a] = args.bind(["expr", "assumptions"], 1);
            // (what is no Basic is given back)
            match e.expect("required") {
                Obj::Expr(e) => Obj::Expr(refine::refine(&e, &assumed(a))),
                o @ (Obj::Int(_) | Obj::Float(_)) => o,
                o => o,
            }
        }
        "assume.AppliedPredicate" | "relation.binrel.AppliedBinaryRelation" => {
            args.no_more_keywords();
            let cls = if name.starts_with("assume") {
                C::AppliedPredicate
            } else {
                C::AppliedBinaryRelation
            };
            Obj::Expr(asm::new_applied(cls, args.sympify_strict()))
        }
        "assume.Predicate" | "assume.UndefinedPredicate" => {
            let [n, handlers] = args.bind(["name", "handlers"], 1);
            if given(handlers).is_some_and(|h| h.truthy()) {
                not_ported("a Predicate with handlers");
            }
            let n = match n.expect("required") {
                Obj::Str(n) => crate::symbol::str(&n),
                Obj::Expr(e) if e.is_cls(C::Str) => e,
                _ => not_ported("a Predicate whose name is no string"),
            };
            Obj::Expr(crate::construct::raw(C::UndefinedPredicate, vec![n]))
        }
        "wrapper.AssumptionsWrapper" => {
            let [e, a] = args.bind(["expr", "assumptions"], 1);
            let a = given(a).map(|a| sympify_expr(&a));
            Obj::Expr(asm::wrap(&sympify_expr(&e.expect("required")), a.as_ref()))
        }
        "wrapper.is_infinite" | "wrapper.is_extended_real" | "wrapper.is_extended_nonnegative" => {
            let [e, a] = args.bind(["obj", "assumptions"], 1);
            let a = given(a).map(|a| sympify_expr(&a));
            let fact = name.strip_prefix("wrapper.is_").expect("matched");
            let fact = crate::facts::Fact::from_name(fact).expect("a fact");
            fuzzy(asm::is_given(
                &sympify_expr(&e.expect("required")),
                fact,
                a.as_ref(),
            ))
        }
        "sathandlers.allargs" | "sathandlers.anyarg" | "sathandlers.exactlyonearg" => {
            let [x, fact, e] = args
                .bind(["symbol", "fact", "expr"], 3)
                .map(|o| sympify_expr(&o.expect("required")));
            let fact = |a: &Expr| fact.subs(&x, a);
            Obj::Expr(match name {
                "sathandlers.allargs" => satask::allargs(&fact, &e),
                "sathandlers.anyarg" => satask::anyarg(&fact, &e),
                _ => satask::exactlyonearg(&fact, &e),
            })
        }
        "facts.get_known_facts" | "facts.get_number_facts" | "facts.get_matrix_facts" => {
            let [x] = args.bind(["x"], 0);
            let x = given(x).map_or_else(|| crate::symbol::symbol("x"), |x| sympify_expr(&x));
            Obj::Expr(match name {
                "facts.get_known_facts" => facts::known_facts(&x),
                "facts.get_number_facts" => facts::number_facts(&x),
                _ => facts::matrix_facts(&x),
            })
        }
        "facts.get_known_facts_keys" => {
            args.bind([], 0);
            Obj::list(expr_objs(facts::known_facts_keys()))
        }
        "facts.single_fact_lookup" => {
            let [keys, cnf] = args
                .bind(["known_facts_keys", "known_facts_cnf"], 2)
                .map(|o| o.expect("required"));
            let v = facts::single_fact_lookup(&context(Some(keys)), &sympify_expr(&cnf));
            dict(v.into_iter().map(|(k, v)| (Obj::Expr(k), set(v))))
        }
        "facts.ask_full_inference" => {
            let [p, a, cnf] = args
                .bind(["proposition", "assumptions", "known_facts_cnf"], 3)
                .map(|o| sympify_expr(&o.expect("required")));
            fuzzy(facts::ask_full_inference(&p, &a, &cnf))
        }
        "facts.generate_known_facts_dict" => {
            let [keys, fact] = args.bind(["keys", "fact"], 2).map(|o| o.expect("required"));
            let keys = context(Some(keys));
            // (SymPy reads `key.function`)
            if !keys.iter().all(asm::is_applied) {
                not_ported("generate_known_facts_dict of keys that are not applied");
            }
            facts_dict(facts::generate_known_facts_dict(
                &keys,
                &sympify_expr(&fact),
            ))
        }
        "ask_generated.get_known_facts_dict" => {
            args.bind([], 0);
            facts_dict(facts::known_facts_dict())
        }
        "ask_generated.get_all_known_facts"
        | "ask_generated.get_all_known_number_facts"
        | "ask_generated.get_all_known_matrix_facts" => {
            args.bind([], 0);
            let f = name.strip_prefix("ask_generated.").expect("matched");
            super::objects::clauses(&facts::all_known_facts(f).expect("matched"))
        }
        _ => {
            // a predicate class of its own
            let cls = name
                .strip_prefix("predicates.")
                .or_else(|| name.strip_prefix("relation.equality."))
                .and_then(|n| crate::testing::class_by_name(n.rsplit('.').next()?));
            match cls {
                Some(c) if args.pos.is_empty() && args.kw.is_empty() => {
                    Obj::Expr(asm::predicate(c))
                }
                _ => return Err(args),
            }
        }
    })
}

/// `test_closed_group(expr, assumptions, key)` for the args of `expr`.
fn closed_group(args: &[Expr], assumptions: &Expr, key: &Obj) -> Option<bool> {
    let member = |a: &Expr| {
        let p = super::eval::call(key, vec![Obj::Expr(a.clone())], vec![]);
        asm::ask(&sympify_expr(&p), assumptions)
    };
    crate::assume::fuzzy_group(args.iter().map(member), true)
}

/// `predicate.eval(args, assumptions)`.
pub(super) fn eval_predicate(p: &Expr, mut args: Args) -> Obj {
    let [a, given] = args.bind(["args", "assumptions"], 1);
    let a: Vec<Expr> = (super::dispatch::iterate(&a.expect("required")).iter())
        .map(sympify_expr)
        .collect();
    fuzzy(asm::eval(p, &a, &assumed(given)))
}

/// `predicate(*args)`.
pub(super) fn call_predicate(p: &Expr, args: &Args) -> Obj {
    args.no_more_keywords();
    // IsTruePredicate.__call__
    if p.is_cls(C::IsTruePredicate)
        && let [Obj::Expr(arg)] = args.pos.as_slice()
    {
        if asm::is_applied(arg) {
            // No need to wrap another predicate
            return Obj::Expr(arg.clone());
        }
        // Convert relational predicates instead of wrapping them
        if let Some(r) = asm::relation_class(arg.cls()) {
            return Obj::Expr(asm::apply(&asm::predicate(r), arg.args().to_vec()));
        }
    }
    Obj::Expr(asm::apply(p, args.sympify_strict()))
}

/// The attributes of predicates and applied predicates.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let expr = |e: Expr| Some(Obj::Expr(e));
    if e.is_a(Tag::Predicate) {
        let relation = asm::is_binary_relation(e.cls());
        return match name {
            "name" if e.is_cls(C::UndefinedPredicate) => expr(e.arg(0).clone()),
            "handler" if e.is_cls(C::UndefinedPredicate) => Some(Obj::None),
            "handlers" if e.is_cls(C::UndefinedPredicate) => Some(handlers(e)),
            "name" => Some(Obj::str(&asm::name(e))),
            "reversed" if relation => expr(asm::predicate(asm::reversed_predicate(e.cls()))),
            "negated" if relation => expr(asm::predicate(asm::negated_predicate(e.cls()))),
            _ => None,
        };
    }
    if !asm::is_applied(e) {
        return None;
    }
    match name {
        "function" => expr(asm::function(e).clone()),
        "arguments" => Some(Obj::tuple(
            asm::arguments(e).iter().cloned().map(Obj::Expr).collect(),
        )),
        "arg" => match asm::arguments(e) {
            [a] => expr(a.clone()),
            _ => super::eval::type_error("'arg' property is allowed only for unary predicates."),
        },
        "binary_symbols" => Some(Obj::set(
            asm::binary_symbols(e).into_iter().map(Obj::Expr).collect(),
        )),
        _ if !e.is_cls(C::AppliedBinaryRelation) => None,
        "lhs" => expr(e.arg(1).clone()),
        "rhs" => expr(e.arg(2).clone()),
        "reversed" => expr(asm::reversed(e)),
        "reversedsign" => expr(asm::reversedsign(e)),
        "negated" => expr(asm::negated(e)),
        _ => None,
    }
}

/// The `iterations` of `satask`: `None` for `oo`.
fn iteration_limit(iterations: Option<Obj>) -> Option<i64> {
    match iterations {
        None => None,
        Some(Obj::Int(i)) => Some(i.as_i64().expect("a small number")),
        Some(Obj::Expr(e)) if e.is_cls(C::Infinity) => None,
        Some(_) => not_ported("satask with other iterations"),
    }
}

thread_local! {
    /// The `handlers` of the predicates that were asked for them.
    static HANDLERS: std::cell::RefCell<Vec<(Expr, Obj)>> = const { std::cell::RefCell::new(vec![]) };
}

/// `p.handlers` of an `UndefinedPredicate`: a list of its own.
fn handlers(p: &Expr) -> Obj {
    HANDLERS.with_borrow_mut(|all| {
        if let Some((_, l)) = all.iter().find(|(q, _)| q.ptr_eq(p)) {
            return l.clone();
        }
        let l = Obj::list(vec![]);
        all.push((p.clone(), l.clone()));
        l
    })
}
