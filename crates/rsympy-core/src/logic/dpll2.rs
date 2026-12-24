//! `sympy.logic.algorithms.dpll2`: the SAT solver behind `satisfiable`.
//!
//! SymPy keeps the clauses and the literals of each in sets of strings'
//! hashes, so which model it finds first can depend on the hash seed; the
//! literals in a model come in the order of a set of ints.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::assumptions::cnf::EncodedCnf;
use crate::py::PyIntSet;

use super::lra_theory::LraSolver;

struct Level {
    decision: i32,
    var_settings: Vec<i32>,
    flipped: bool,
}

impl Level {
    fn new(decision: i32, flipped: bool) -> Level {
        Level {
            decision,
            var_settings: Vec::new(),
            flipped,
        }
    }
}

/// `SATSolver` with the `vsids` heuristic and no clause learning.
pub struct SatSolver {
    clauses: Vec<Vec<i32>>,
    /// The literals that are set; a model lists them in this set's order.
    var_settings: PyIntSet,
    is_set: Vec<bool>,
    variable_set: Vec<bool>,
    /// The clauses each literal watches. Their order decides what is
    /// propagated first, and is that of SymPy's set of clause numbers.
    sentinels: Vec<PyIntSet>,
    lit_scores: Vec<i64>,
    lit_heap: BinaryHeap<Reverse<(i64, i32)>>,
    unit_prop_queue: Vec<i32>,
    is_unsatisfied: bool,
    levels: Vec<Level>,
    lra: Option<LraSolver>,
    started: bool,
    finished: bool,
    flip_var: bool,
}

/// The place of a literal in the tables.
fn at(lit: i32) -> usize {
    (lit.unsigned_abs() as usize) << 1 | usize::from(lit < 0)
}

fn literals(set: &PyIntSet) -> Vec<i32> {
    set.iter()
        .map(|l| l.as_i64().expect("a literal") as i32)
        .collect()
}

impl SatSolver {
    pub fn new(clauses: Vec<Vec<i32>>, variables: usize, lra: Option<LraSolver>) -> SatSolver {
        let n = 2 * (variables + 1);
        let mut solver = SatSolver {
            clauses,
            var_settings: PyIntSet::new(),
            is_set: vec![false; n],
            variable_set: vec![false; variables + 1],
            sentinels: vec![PyIntSet::new(); n],
            lit_scores: vec![0; n],
            lit_heap: BinaryHeap::with_capacity(n),
            unit_prop_queue: Vec::new(),
            is_unsatisfied: false,
            levels: vec![Level::new(0, false)],
            lra,
            started: false,
            finished: false,
            flip_var: false,
        };
        for (i, clause) in solver.clauses.iter().enumerate() {
            // Handle the unit clauses.
            if let [lit] = clause[..] {
                solver.unit_prop_queue.push(lit);
                continue;
            }
            solver.sentinels[at(clause[0])].add(i.into());
            solver.sentinels[at(clause[clause.len() - 1])].add(i.into());
            for lit in clause {
                solver.lit_scores[at(*lit)] -= 1;
            }
        }
        for var in 1..=variables as i32 {
            solver.push(var);
        }
        solver
    }

    /// Puts both literals of a variable on the heap.
    fn push(&mut self, var: i32) {
        for lit in [var, -var] {
            self.lit_heap.push(Reverse((self.lit_scores[at(lit)], lit)));
        }
    }

    /// The next model: its literals. `None` when there is no other.
    pub fn next_model(&mut self) -> Option<Vec<i32>> {
        if self.finished {
            return None;
        }
        let model = self.find_model();
        self.finished = model.is_none();
        model
    }

    fn find_model(&mut self) -> Option<Vec<i32>> {
        if !self.started {
            self.started = true;
            // Check if unit prop says the theory is unsat right off the bat
            self.unit_prop();
            if self.is_unsatisfied {
                return None;
            }
        } else {
            self.flip_after_model()?;
        }
        // While the theory still has clauses remaining
        loop {
            let lit = if self.flip_var {
                // We have just backtracked and we are trying to opposite literal
                self.flip_var = false;
                self.current().decision
            } else {
                // Pick a literal to set
                let lit = self.vsids_calculate();
                if lit == 0 {
                    // Stopping condition for a satisfying theory
                    let res = match &mut self.lra {
                        Some(lra) => {
                            for l in literals(&self.var_settings) {
                                if lra.assert_lit(l).is_some() {
                                    break;
                                }
                            }
                            let res = lra.check();
                            lra.reset_bounds();
                            res.err()
                        }
                        None => None,
                    };
                    match res {
                        None => return Some(literals(&self.var_settings)),
                        Some(conflict) => {
                            self.simple_add_learned_clause(conflict.clone());
                            // backtrack until we unassign one of the literals causing the conflict
                            while !conflict
                                .iter()
                                .any(|l| self.current().var_settings.contains(&-l))
                            {
                                self.undo();
                            }
                            self.flip_after_model()?;
                        }
                    }
                    continue;
                }
                // Start the new decision level
                self.levels.push(Level::new(lit, false));
                lit
            };
            // Assign the literal, updating the clauses it satisfies
            self.assign_literal(lit);
            // _simplify the theory
            self.unit_prop();
            // Check if we've made the theory unsat
            if self.is_unsatisfied {
                self.is_unsatisfied = false;
                // We unroll all of the decisions until we can flip a literal
                while self.current().flipped {
                    self.undo();
                    // If we've unrolled all the way, the theory is unsat
                    if self.levels.len() == 1 {
                        return None;
                    }
                }
                self.flip();
            }
        }
    }

    /// Flips the last decision that is not flipped yet; `None` when all are.
    fn flip_after_model(&mut self) -> Option<()> {
        while self.current().flipped {
            self.undo();
        }
        if self.levels.len() == 1 {
            return None;
        }
        self.flip();
        Some(())
    }

    fn flip(&mut self) {
        let flip_lit = -self.current().decision;
        self.undo();
        self.levels.push(Level::new(flip_lit, true));
        self.flip_var = true;
    }

    fn current(&self) -> &Level {
        self.levels.last().expect("level 0 stays")
    }

    fn assign_literal(&mut self, lit: i32) {
        if !self.is_set[at(lit)] {
            self.is_set[at(lit)] = true;
            self.var_settings.add(lit.into());
        }
        let level = self.levels.last_mut().expect("level 0 stays");
        if !level.var_settings.contains(&lit) {
            level.var_settings.push(lit);
        }
        self.variable_set[lit.unsigned_abs() as usize] = true;
        let sentinel_list: Vec<usize> = self.sentinels[at(-lit)]
            .iter()
            .map(|c| c.as_i64().expect("a clause number") as usize)
            .collect();
        for cls in sentinel_list {
            if self.clauses[cls].iter().any(|l| self.is_set[at(*l)]) {
                continue;
            }
            let mut other_sentinel = 0;
            for i in 0..self.clauses[cls].len() {
                let newlit = self.clauses[cls][i];
                if newlit == -lit {
                    continue;
                }
                if self.sentinels[at(newlit)].contains(&cls.into()) {
                    other_sentinel = newlit;
                } else if !self.variable_set[newlit.unsigned_abs() as usize] {
                    self.sentinels[at(-lit)].discard(&cls.into());
                    self.sentinels[at(newlit)].add(cls.into());
                    other_sentinel = 0;
                    break;
                }
            }
            // If no sentinel update exists, propagate
            if other_sentinel != 0 {
                self.unit_prop_queue.push(other_sentinel);
            }
        }
    }

    fn undo(&mut self) {
        let level = self.levels.pop().expect("a level");
        for lit in level.var_settings {
            self.is_set[at(lit)] = false;
            self.var_settings.discard(&lit.into());
            self.push(lit.abs());
            self.variable_set[lit.unsigned_abs() as usize] = false;
        }
    }

    fn unit_prop(&mut self) {
        while let Some(next) = self.unit_prop_queue.pop() {
            if self.is_set[at(-next)] {
                self.is_unsatisfied = true;
                self.unit_prop_queue.clear();
                return;
            }
            self.assign_literal(next);
        }
    }

    fn vsids_calculate(&mut self) -> i32 {
        // Clean out the front of the heap as long the variables are set
        while let Some(Reverse((_, lit))) = self.lit_heap.pop() {
            if !self.variable_set[lit.unsigned_abs() as usize] {
                return lit;
            }
        }
        0
    }

    fn simple_add_learned_clause(&mut self, cls: Vec<i32>) {
        let n = self.clauses.len();
        self.sentinels[at(cls[0])].add(n.into());
        self.sentinels[at(cls[cls.len() - 1])].add(n.into());
        for lit in &cls {
            self.lit_scores[at(*lit)] += 1;
        }
        self.clauses.push(cls);
    }
}

/// The solver of `dpll_satisfiable(cnf, use_lra_theory=...)`; `None` when
/// the theory contains a clause that is just false.
pub fn solver(cnf: &EncodedCnf, use_lra_theory: bool) -> Option<SatSolver> {
    if cnf.data.iter().any(|c| c[..] == [0]) {
        return None;
    }
    let mut clauses = cnf.data.clone();
    let mut lra = None;
    if use_lra_theory {
        let (solver, conflicts) = LraSolver::from_encoded_cnf(cnf, false);
        clauses.extend(conflicts);
        lra = Some(solver);
    }
    Some(SatSolver::new(clauses, cnf.symbols.len(), lra))
}

/// `dpll_satisfiable(cnf)`, as a bool.
pub fn is_satisfiable(cnf: &EncodedCnf) -> bool {
    solver(cnf, false).is_some_and(|mut s| s.next_model().is_some())
}
