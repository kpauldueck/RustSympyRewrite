//! `sympy.logic.inference`: satisfiability and validity of propositions.

use std::cell::Cell;

use super::algorithms::{dpll, dpll2};
use super::boolalg::{and, conjuncts, in_true_false, not, to_cnf};
use crate::assumptions::cnf::{EncodedCNF, in_any_order};
use crate::basic::{SubsArgs, atoms, subs};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::{PySet, expr_hash};

/// A model: what each proposition is, in the order of SymPy's dict.
pub type Model = PyDict<Expr, bool>;

/// `literal_symbol(literal)`: the symbol without its negation. (For Python's
/// `True` and `False`, SymPy gives those back.)
pub fn literal_symbol(literal: &Expr) -> Expr {
    if literal.is_Symbol() {
        literal.clone()
    } else if literal.is_cls(crate::ClassId::Not) {
        literal_symbol(literal.arg(0))
    } else {
        raise(ErrorKind::ValueError, "Argument must be a boolean literal.")
    }
}

/// `satisfiable(expr, algorithm)`: a model, or `None` (SymPy: `False`) if
/// there is none.
pub fn satisfiable(expr: &Expr, algorithm: Option<&str>) -> Option<Model> {
    satisfiable_models(expr, algorithm, false).next()
}

/// Whether `expr` has a model.
pub fn is_satisfiable(expr: &Expr) -> bool {
    dpll2::dpll_satisfiable(&encoded(expr), false)
        .next()
        .is_some()
}

/// `satisfiable(expr, algorithm, all_models=True, use_lra_theory)`. With no
/// models at all, SymPy's generator gives one `False`.
pub fn satisfiable_models(
    expr: &Expr,
    algorithm: Option<&str>,
    use_lra_theory: bool,
) -> Box<dyn Iterator<Item = Model>> {
    if use_lra_theory && algorithm.is_some_and(|a| a != "dpll2") {
        raise(
            ErrorKind::ValueError,
            "Currently only dpll2 can handle using lra theory.",
        );
    }
    match algorithm {
        // (pycosat, pysat and z3 are not installed)
        None | Some("dpll2" | "minisat22" | "z3") => {
            let known = Cell::new(true);
            let mut models = in_any_order(|| {
                let cnf = encoded(expr);
                known.set(cnf.symbols.iter().all(|e| expr_hash(e).is_some()));
                dpll2::dpll_satisfiable(&cnf, use_lra_theory)
            });
            Box::new(std::iter::from_fn(move || {
                let model = models[0].next();
                if model.is_some() && !known.get() {
                    not_ported("satisfiable: the order of a set of these propositions");
                }
                let items = |m: &Option<Model>| -> Option<Vec<(Expr, bool)>> {
                    Some(m.as_ref()?.iter().map(|(k, v)| (k.clone(), *v)).collect())
                };
                let first = items(&model);
                if models[1..].iter_mut().any(|m| items(&m.next()) != first) {
                    not_ported("a model that depends on how an And or Or was made");
                }
                model
            }))
        }
        Some("dpll") => Box::new(dpll::dpll_satisfiable(expr).into_iter()),
        Some("pycosat") => raise(ErrorKind::ImportError, "pycosat module is not present"),
        Some(_) => raise(ErrorKind::NotImplementedError, ""),
    }
}

/// `EncodedCNF()` after `add_prop(expr)`.
pub fn encoded(expr: &Expr) -> EncodedCNF {
    let mut exprs = EncodedCNF::default();
    exprs.add_prop(expr);
    exprs
}

/// `valid(expr)`.
pub fn valid(expr: &Expr) -> bool {
    !is_satisfiable(&not(expr))
}

/// What `pl_true(expr, ...)` returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlTrue {
    /// `expr` itself, which equals `True` or `False`.
    Expr,
    Bool(Option<bool>),
}

/// `pl_true(expr, model, deep)`: whether `model` makes `expr` true. A `None`
/// in the model is like no entry.
pub fn pl_true(expr: &Expr, model: &PyDict<Expr, Option<bool>>, deep: bool) -> PlTrue {
    if in_true_false(expr) {
        return PlTrue::Expr;
    }
    if !validate(expr) {
        raise(
            ErrorKind::ValueError,
            format!("{expr} is not a valid boolean expression"),
        );
    }
    let boolean = |b: bool| if b { s::true_() } else { s::false_() };
    let model = model
        .iter()
        .filter_map(|(k, v)| v.map(|v| (k.clone(), boolean(v))));
    let result = subs(expr, SubsArgs::Unordered(model.collect()), false);
    if in_true_false(&result) {
        return PlTrue::Bool(Some(result.truthy()));
    }
    if deep {
        let model = atoms(&result, &[]).into_iter().map(|a| (a, Some(true)));
        if pl_true(&result, &model.collect(), false) == PlTrue::Bool(Some(true)) {
            if valid(&result) {
                return PlTrue::Bool(Some(true));
            }
        } else if !is_satisfiable(&result) {
            return PlTrue::Bool(Some(false));
        }
    }
    PlTrue::Bool(None)
}

fn validate(expr: &Expr) -> bool {
    if expr.is_a(Tag::Symbol) || in_true_false(expr) {
        return true;
    }
    expr.is_a(Tag::BooleanFunction) && expr.args().iter().all(validate)
}

/// `entails(expr, formula_set)`.
pub fn entails(expr: &Expr, formula_set: &[Expr]) -> bool {
    let mut formulas = formula_set.to_vec();
    formulas.push(not(expr));
    !is_satisfiable(&and(formulas))
}

/// `PropKB`: a knowledge base for propositional logic.
#[derive(Clone, Debug, Default)]
pub struct PropKB {
    /// `clauses_`.
    pub clauses: PySet<Expr>,
}

impl PropKB {
    /// `PropKB(sentence)`.
    pub fn new(sentence: Option<&Expr>) -> PropKB {
        let mut kb = PropKB::default();
        if let Some(sentence) = sentence.filter(|e| e.truthy()) {
            kb.tell(sentence);
        }
        kb
    }

    /// `kb.clauses`: the clauses in SymPy's canonical order.
    pub fn ordered_clauses(&self) -> Vec<Expr> {
        crate::compare::ordered(self.clauses.iter().cloned().collect())
    }

    /// `kb.tell(sentence)`: adds the sentence's clauses.
    pub fn tell(&mut self, sentence: &Expr) {
        for c in conjuncts(&to_cnf(sentence, false, false)) {
            self.clauses.add(c);
        }
    }

    /// `kb.ask(query)`: whether the clauses entail the query.
    pub fn ask(&self, query: &Expr) -> bool {
        let clauses: Vec<Expr> = self.clauses.iter().cloned().collect();
        entails(query, &clauses)
    }

    /// `kb.retract(sentence)`: removes the sentence's clauses.
    pub fn retract(&mut self, sentence: &Expr) {
        for c in conjuncts(&to_cnf(sentence, false, false)) {
            self.clauses.discard(&c);
        }
    }
}
