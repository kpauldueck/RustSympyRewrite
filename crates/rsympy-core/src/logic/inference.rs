//! `sympy.logic.inference`: satisfiability and validity of propositions.

use super::algorithms::{dpll, dpll2};
use super::boolalg::{and, conjuncts, in_true_false, not, to_cnf};
use crate::assumptions::cnf::EncodedCNF;
use crate::basic::{SubsArgs, atoms, subs};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::PySet;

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
        raise(
            ErrorKind::ValueError,
            "Argument must be a boolean literal.",
        )
    }
}

/// `satisfiable(expr, algorithm)`: a model, or `None` (SymPy: `False`) if
/// there is none.
pub fn satisfiable(expr: &Expr, algorithm: Option<&str>) -> Option<Model> {
    match solver(algorithm, false) {
        Solver::Dpll => dpll::dpll_satisfiable(expr),
        Solver::Dpll2 => dpll2::dpll_satisfiable(&encoded(expr), false).next(),
    }
}

/// `satisfiable(expr, algorithm, all_models=True)`. With no models at all,
/// SymPy's generator gives one `False`.
pub fn all_models(expr: &Expr, algorithm: Option<&str>) -> dpll2::Models {
    match solver(algorithm, false) {
        Solver::Dpll => crate::error::not_ported("all_models with dpll (SymPy gives one model)"),
        Solver::Dpll2 => dpll2::dpll_satisfiable(&encoded(expr), false),
    }
}

/// `EncodedCNF()` after `add_prop(expr)`.
pub fn encoded(expr: &Expr) -> EncodedCNF {
    let mut exprs = EncodedCNF::default();
    exprs.add_prop(expr);
    exprs
}

/// The solvers there are when pycosat, pysat and z3 are not installed.
pub(crate) enum Solver {
    Dpll,
    Dpll2,
}

/// The solver `satisfiable` takes for `algorithm`.
pub(crate) fn solver(algorithm: Option<&str>, use_lra_theory: bool) -> Solver {
    match algorithm {
        None | Some("dpll2") => Solver::Dpll2,
        Some(_) if use_lra_theory => raise(
            ErrorKind::ValueError,
            "Currently only dpll2 can handle using lra theory.",
        ),
        Some("minisat22" | "z3") => Solver::Dpll2,
        Some("dpll") => Solver::Dpll,
        Some("pycosat") => raise(ErrorKind::ImportError, "pycosat module is not present"),
        Some(_) => raise(ErrorKind::NotImplementedError, ""),
    }
}

/// `valid(expr)`.
pub fn valid(expr: &Expr) -> bool {
    satisfiable(&not(expr), None).is_none()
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
        } else if satisfiable(&result, None).is_none() {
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
    satisfiable(&and(formulas), None).is_none()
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
