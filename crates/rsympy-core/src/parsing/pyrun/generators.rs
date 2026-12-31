//! The functions of SymPy that are generator functions. Some routes give the
//! items as a list, which is all that most callers want; code that runs step
//! by step sees the generator.

use std::cell::Cell;
use std::rc::Rc;

use crate::parsing::dispatch;
use crate::parsing::pyobj::{Obj, PyIter};

/// Sorted.
static GENERATORS: [&str; 74] = [
    "sympy.combinatorics.generators.alternating",
    "sympy.combinatorics.generators.cyclic",
    "sympy.combinatorics.generators.dihedral",
    "sympy.combinatorics.generators.symmetric",
    "sympy.combinatorics.graycode.graycode_subsets",
    "sympy.core.sorting.ordered",
    "sympy.core.traversal.iterargs",
    "sympy.core.traversal.iterfreeargs",
    "sympy.core.traversal.postorder_traversal",
    "sympy.core.traversal.walk",
    "sympy.crypto.crypto._random_coprime_stream",
    "sympy.logic.algorithms.dpll2._all_models",
    "sympy.logic.boolalg.truth_table",
    "sympy.matrices.utilities.dotprodsimp",
    "sympy.ntheory.continued_fraction.continued_fraction_convergents",
    "sympy.ntheory.continued_fraction.continued_fraction_iterator",
    "sympy.ntheory.factor_._antidivisors",
    "sympy.ntheory.factor_._divisors",
    "sympy.ntheory.factor_._udivisors",
    "sympy.ntheory.generate.cycle_length",
    "sympy.ntheory.generate.primerange",
    "sympy.ntheory.multinomial.multinomial_coefficients_iterator",
    "sympy.ntheory.qs._find_factor",
    "sympy.ntheory.qs._generate_polynomial",
    "sympy.ntheory.residue_ntheory._primitive_root_prime_iter",
    "sympy.ntheory.residue_ntheory._primitive_root_prime_power2_iter",
    "sympy.ntheory.residue_ntheory._primitive_root_prime_power_iter",
    "sympy.ntheory.residue_ntheory.sqrt_mod_iter",
    "sympy.physics.quantum.qasm.nonblank",
    "sympy.plotting.textplot.textplot_str",
    "sympy.polys.monomials.itermonomials",
    "sympy.polys.numberfields.utilities.coeff_search",
    "sympy.polys.sqfreetools._dmp_sqf_norm_shifts",
    "sympy.series.approximants.approximants",
    "sympy.series.formal.simpleDE",
    "sympy.solvers.diophantine.diophantine.PQa",
    "sympy.solvers.diophantine.diophantine.partition",
    "sympy.solvers.diophantine.diophantine.pow_rep_recursive",
    "sympy.solvers.diophantine.diophantine.power_representation",
    "sympy.solvers.diophantine.diophantine.sum_of_squares",
    "sympy.solvers.solveset._term_factors",
    "sympy.strategies.branch.core.identity",
    "sympy.unify.core.allcombinations",
    "sympy.unify.core.unify",
    "sympy.unify.core.unify_var",
    "sympy.unify.usympy.unify",
    "sympy.utilities.enumerative.multiset_partitions_taocp",
    "sympy.utilities.iterables._iproduct2",
    "sympy.utilities.iterables._set_derangements",
    "sympy.utilities.iterables._set_partitions",
    "sympy.utilities.iterables.binary_partitions",
    "sympy.utilities.iterables.filter_symbols",
    "sympy.utilities.iterables.generate_bell",
    "sympy.utilities.iterables.generate_derangements",
    "sympy.utilities.iterables.generate_involutions",
    "sympy.utilities.iterables.generate_oriented_forest",
    "sympy.utilities.iterables.iproduct",
    "sympy.utilities.iterables.kbins",
    "sympy.utilities.iterables.multiset_combinations",
    "sympy.utilities.iterables.multiset_derangements",
    "sympy.utilities.iterables.multiset_partitions",
    "sympy.utilities.iterables.multiset_permutations",
    "sympy.utilities.iterables.necklaces",
    "sympy.utilities.iterables.numbered_symbols",
    "sympy.utilities.iterables.ordered_partitions",
    "sympy.utilities.iterables.partitions",
    "sympy.utilities.iterables.permute_signs",
    "sympy.utilities.iterables.postfixes",
    "sympy.utilities.iterables.prefixes",
    "sympy.utilities.iterables.rotations",
    "sympy.utilities.iterables.roundrobin",
    "sympy.utilities.iterables.sequence_partitions",
    "sympy.utilities.iterables.sequence_partitions_empty",
    "sympy.utilities.iterables.uniq",
];

/// `preorder_traversal(node, keys)`, given its nodes.
fn preorder(f: &Obj, nodes: Vec<Obj>) -> Obj {
    let flag = Rc::new(Cell::new(false));
    let (skips, f) = (flag.clone(), f.clone());
    let mut left = nodes;
    left.reverse();
    let mut last = None;
    let it = std::iter::from_fn(move || {
        if skips.take()
            && let Some(node) = last.take()
        {
            // (as many as the traversal of that node alone gives)
            let below = dispatch::iterate(&dispatch::call(&f, vec![node], vec![])).len() - 1;
            left.truncate(left.len().saturating_sub(below));
        }
        last = left.pop();
        last.clone()
    });
    Obj::Iter(Rc::new(PyIter::skipping(it, flag)))
}

/// What the call of `f` gives Python code.
pub(super) fn result(f: &Obj, v: Obj) -> Obj {
    match (f, v) {
        (Obj::Entry(e), Obj::List(l)) if e.target.ends_with(".preorder_traversal") => {
            preorder(f, l.borrow().clone())
        }
        (Obj::Entry(e), Obj::List(l)) if GENERATORS.binary_search(&e.target).is_ok() => {
            let items = l.borrow().clone();
            Obj::Iter(Rc::new(PyIter::new(items.into_iter())))
        }
        (Obj::Method(m), Obj::List(l)) if m.1 == "__iter__" => {
            let items = l.borrow().clone();
            Obj::Iter(Rc::new(PyIter::new(items.into_iter())))
        }
        (_, v) => v,
    }
}
