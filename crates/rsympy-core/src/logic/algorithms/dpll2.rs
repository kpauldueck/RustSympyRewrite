//! `sympy.logic.algorithms.dpll2`: the DPLL solver with watched literals and
//! the VSIDS heuristic.
//!
//! A literal is an int: `i` for the `i`-th variable (from 1), `-i` for its
//! negation.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use super::lra_theory::LRASolver;
use crate::assumptions::cnf::{EncodedCNF, EncodedClause};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::py::PyDict;
use crate::pyhash::PySet;

/// What a [`SATSolver`] asks of an `LRASolver`.
pub trait Theory {
    /// `lra.assert_lit(lit)`: whether it returned a conflict.
    fn assert_lit(&mut self, lit: i64) -> bool;
    /// `lra.check()`: the conflict clause if there is no assignment.
    fn check(&mut self) -> Option<Vec<i64>>;
    /// `lra.reset_bounds()`.
    fn reset_bounds(&mut self);
}

/// A model: the literals that hold, in the order of SymPy's dict.
pub type Model = Vec<i64>;

/// A single level in the DPLL algorithm.
struct Level {
    decision: i64,
    var_settings: PySet<i64>,
    flipped: bool,
}

impl Level {
    fn new(decision: i64, flipped: bool) -> Level {
        Level {
            decision,
            var_settings: PySet::new(),
            flipped,
        }
    }
}

/// `SATSolver`, with the defaults `heuristic='vsids'` and
/// `clause_learning='none'`. As an iterator it is `_find_model()`.
pub struct SATSolver {
    var_settings: PySet<i64>,
    is_unsatisfied: bool,
    unit_prop_queue: Vec<i64>,
    sentinels: HashMap<i64, PySet<i64>>,
    occurrence_count: HashMap<i64, i64>,
    variable_set: Vec<bool>,
    clauses: Vec<Vec<i64>>,
    /// `(score, literal)`. The scores are whole numbers.
    lit_heap: BinaryHeap<Reverse<(i64, i64)>>,
    lit_scores: HashMap<i64, i64>,
    levels: Vec<Level>,
    lra: Option<Box<dyn Theory>>,
    state: State,
}

/// Where `_find_model` is.
enum State {
    Start,
    /// It has just given a model.
    Yielded,
    Done,
}

impl SATSolver {
    /// `SATSolver(clauses, range(1, variables + 1), set(), ...)`. Each clause
    /// lists its literals in the order of its set.
    pub fn new(
        clauses: Vec<Vec<i64>>,
        variables: usize,
        lra: Option<Box<dyn Theory>>,
    ) -> SATSolver {
        let mut s = SATSolver {
            var_settings: PySet::new(),
            is_unsatisfied: false,
            unit_prop_queue: Vec::new(),
            sentinels: HashMap::new(),
            occurrence_count: HashMap::new(),
            variable_set: vec![false; variables + 1],
            clauses,
            lit_heap: BinaryHeap::new(),
            lit_scores: HashMap::new(),
            levels: vec![Level::new(0, false)],
            lra,
            state: State::Start,
        };
        s.initialize_clauses();
        s.vsids_init();
        s
    }

    fn initialize_clauses(&mut self) {
        for (i, clause) in self.clauses.iter().enumerate() {
            // Handle the unit clauses
            if let [lit] = clause[..] {
                self.unit_prop_queue.push(lit);
                continue;
            }
            let (Some(first), Some(last)) = (clause.first(), clause.last()) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            self.sentinels.entry(*first).or_default().add(i as i64);
            self.sentinels.entry(*last).or_default().add(i as i64);
            for lit in clause {
                *self.occurrence_count.entry(*lit).or_default() += 1;
            }
        }
    }

    fn vsids_init(&mut self) {
        for var in 1..self.variable_set.len() as i64 {
            for lit in [var, -var] {
                let score = -self.occurrence_count.get(&lit).copied().unwrap_or(0);
                self.lit_scores.insert(lit, score);
                self.lit_heap.push(Reverse((score, lit)));
            }
        }
    }

    fn current_level(&self) -> &Level {
        match self.levels.last() {
            Some(l) => l,
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    }

    /// The part of the loop that follows a full assignment: takes back
    /// decisions to look for the next one. `false`: there is none.
    fn next_branch(&mut self) -> bool {
        while self.current_level().flipped {
            self.undo();
        }
        if self.levels.len() == 1 {
            return false;
        }
        self.flip();
        true
    }

    /// Tries the opposite of the most recent decision.
    fn flip(&mut self) {
        let flip_lit = -self.current_level().decision;
        self.undo();
        self.levels.push(Level::new(flip_lit, true));
    }

    /// `next(self._find_model())`; `None`: `StopIteration`.
    fn find_model(&mut self) -> Option<Model> {
        let mut flip_var = match self.state {
            State::Done => return None,
            State::Start => {
                // Check if unit prop says the theory is unsat right off the bat
                self.unit_prop();
                if self.is_unsatisfied {
                    return None;
                }
                false
            }
            State::Yielded => {
                if !self.next_branch() {
                    return None;
                }
                true
            }
        };
        loop {
            let lit = if flip_var {
                self.current_level().decision
            } else {
                // Pick a literal to set
                let lit = self.vsids_calculate();
                // Stopping condition for a satisfying theory
                if lit == 0 {
                    match self.theory_conflict() {
                        None => return Some(self.var_settings.iter().copied().collect()),
                        Some(conflict) => {
                            self.simple_add_learned_clause(&conflict);
                            // backtrack until we unassign one of the literals
                            // causing the conflict
                            while !self
                                .current_level()
                                .var_settings
                                .iter()
                                .any(|lit| conflict.contains(&-lit))
                            {
                                self.undo();
                            }
                            if !self.next_branch() {
                                return None;
                            }
                            flip_var = true;
                            continue;
                        }
                    }
                }
                // Start the new decision level
                self.levels.push(Level::new(lit, false));
                lit
            };
            flip_var = false;

            // Assign the literal, updating the clauses it satisfies
            self.assign_literal(lit);
            // _simplify the theory
            self.unit_prop();

            // Check if we've made the theory unsat
            if self.is_unsatisfied {
                self.is_unsatisfied = false;
                // We unroll all of the decisions until we can flip a literal
                while self.current_level().flipped {
                    self.undo();
                    // If we've unrolled all the way, the theory is unsat
                    if self.levels.len() == 1 {
                        return None;
                    }
                }
                self.flip();
                flip_var = true;
            }
        }
    }

    /// Asks the theory about the full assignment.
    fn theory_conflict(&mut self) -> Option<Vec<i64>> {
        let lra = self.lra.as_mut()?;
        for enc_var in self.var_settings.iter() {
            if lra.assert_lit(*enc_var) {
                break;
            }
        }
        let res = lra.check();
        lra.reset_bounds();
        res
    }

    fn clause_sat(&self, cls: usize) -> bool {
        self.clauses[cls]
            .iter()
            .any(|lit| self.var_settings.contains(lit))
    }

    fn is_sentinel(&self, lit: i64, cls: i64) -> bool {
        self.sentinels.get(&lit).is_some_and(|s| s.contains(&cls))
    }

    /// `_assign_literal(lit)`: records the assignment, and gives each clause
    /// that watched its negation another sentinel or propagates its last
    /// literal.
    fn assign_literal(&mut self, lit: i64) {
        self.var_settings.add(lit);
        self.levels
            .last_mut()
            .expect("the base level")
            .var_settings
            .add(lit);
        self.variable_set[lit.unsigned_abs() as usize] = true;

        let sentinel_list: Vec<i64> = match self.sentinels.get(&-lit) {
            Some(s) => s.iter().copied().collect(),
            None => return,
        };
        for cls in sentinel_list {
            if self.clause_sat(cls as usize) {
                continue;
            }
            let mut other_sentinel = 0;
            for i in 0..self.clauses[cls as usize].len() {
                let newlit = self.clauses[cls as usize][i];
                if newlit == -lit {
                    continue;
                }
                if self.is_sentinel(newlit, cls) {
                    other_sentinel = newlit;
                } else if !self.variable_set[newlit.unsigned_abs() as usize] {
                    self.sentinels.entry(-lit).or_default().discard(&cls);
                    self.sentinels.entry(newlit).or_default().add(cls);
                    other_sentinel = 0;
                    break;
                }
            }
            // Check if no sentinel update exists. (`if other_sentinel:` is
            // false for the literal 0 too.)
            if other_sentinel != 0 {
                self.unit_prop_queue.push(other_sentinel);
            }
        }
    }

    /// `_undo()`: takes back the most recent decision level.
    fn undo(&mut self) {
        let Some(level) = self.levels.pop() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        for lit in level.var_settings.iter() {
            self.var_settings.discard(lit);
            // _vsids_lit_unset
            let var = lit.abs();
            for lit in [var, -var] {
                let Some(score) = self.lit_scores.get(&lit) else {
                    raise(ErrorKind::KeyError, var.to_string());
                };
                self.lit_heap.push(Reverse((*score, lit)));
            }
            self.variable_set[var as usize] = false;
        }
    }

    /// `_simplify()`: only unit propagation does anything.
    fn unit_prop(&mut self) {
        while let Some(next_lit) = self.unit_prop_queue.pop() {
            if self.var_settings.contains(&-next_lit) {
                self.is_unsatisfied = true;
                self.unit_prop_queue.clear();
                return;
            }
            self.assign_literal(next_lit);
        }
    }

    /// `_vsids_calculate()`: the unset literal with the lowest score, or 0.
    fn vsids_calculate(&mut self) -> i64 {
        while let Some(Reverse((_, lit))) = self.lit_heap.pop() {
            if !self.variable_set[lit.unsigned_abs() as usize] {
                return lit;
            }
        }
        0
    }

    fn simple_add_learned_clause(&mut self, cls: &[i64]) {
        let cls_num = self.clauses.len() as i64;
        for lit in cls {
            *self.occurrence_count.entry(*lit).or_default() += 1;
        }
        let (Some(first), Some(last)) = (cls.first(), cls.last()) else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        self.sentinels.entry(*first).or_default().add(cls_num);
        self.sentinels.entry(*last).or_default().add(cls_num);
        // _vsids_clause_added
        for lit in cls {
            match self.lit_scores.get_mut(lit) {
                Some(score) => *score += 1,
                None => raise(ErrorKind::KeyError, lit.to_string()),
            }
        }
        self.clauses.push(cls.to_vec());
    }
}

impl Iterator for SATSolver {
    type Item = Model;

    fn next(&mut self) -> Option<Model> {
        let model = self.find_model();
        self.state = if model.is_some() {
            State::Yielded
        } else {
            State::Done
        };
        model
    }
}

/// `dpll_satisfiable(expr, all_models=True, use_lra_theory)`, without the
/// `False` that SymPy's generator gives when there are no models.
pub fn dpll_satisfiable(expr: &EncodedCNF, use_lra_theory: bool) -> Models {
    let zero =
        |c: &EncodedClause| matches!(c, EncodedClause::Set(s) if s.len() == 1 && s.contains(&0));
    // Return UNSAT when False (encoded as 0) is present in the CNF
    if expr.data.iter().any(zero) {
        return Models {
            symbols: Vec::new(),
            solver: None,
        };
    }
    let mut clauses: Vec<Vec<i64>> = expr.data.iter().map(EncodedClause::literals).collect();
    let mut lra: Option<Box<dyn Theory>> = None;
    if use_lra_theory {
        let (solver, conflicts) = LRASolver::from_encoded_cnf(expr, false);
        clauses.extend(conflicts);
        lra = Some(Box::new(solver));
    }
    Models {
        solver: Some(SATSolver::new(clauses, expr.symbols.len(), lra)),
        symbols: expr.symbols.clone(),
    }
}

/// The models of an [`EncodedCNF`], one after the other.
pub struct Models {
    symbols: Vec<Expr>,
    solver: Option<SATSolver>,
}

impl Iterator for Models {
    type Item = PyDict<Expr, bool>;

    fn next(&mut self) -> Option<Self::Item> {
        let model = self.solver.as_mut()?.next()?;
        // symbols[-1] for the literal 0
        let symbol = |lit: i64| match lit.unsigned_abs() {
            0 => self.symbols.last(),
            i => self.symbols.get(i as usize - 1),
        };
        let item = |lit: i64| match symbol(lit) {
            Some(e) => (e.clone(), lit > 0),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        };
        Some(model.into_iter().map(item).collect())
    }
}
