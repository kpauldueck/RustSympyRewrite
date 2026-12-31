//! SymPy's assumption facts and `FactKB` (`sympy.core.facts`), on bitmasks.
//!
//! A knowledge base maps each fact to one of four states: not known yet,
//! asked and found undecidable (`None` stored), `False` or `True`. That is
//! two bits per fact, so a whole `FactKB` is one `u64`.

use std::sync::atomic::{AtomicU64, Ordering};

use crate::error::{ErrorKind, raise};
use crate::generated::{
    ALL_FACTS, BETA_RULES, BETA_TRIGGERS, FACT_NAMES, FULL_IMPLICATIONS, NUM_FACTS,
};

crate::generated::define_facts!();

impl Fact {
    pub fn name(self) -> &'static str {
        FACT_NAMES[self as usize]
    }

    pub fn from_name(name: &str) -> Option<Fact> {
        FACT_NAMES
            .iter()
            .position(|n| *n == name)
            .map(|i| ALL_FACTS[i])
    }

    pub(crate) fn bit(self) -> u64 {
        1 << self as u32
    }

    pub fn all() -> impl Iterator<Item = Fact> {
        ALL_FACTS.into_iter()
    }
}

/// Iterates the facts in a mask in fact order.
pub(crate) fn facts_in(mask: u64) -> impl Iterator<Item = Fact> {
    let mut left = mask & ((1 << NUM_FACTS) - 1);
    std::iter::from_fn(move || {
        if left == 0 {
            return None;
        }
        let i = left.trailing_zeros() as usize;
        left &= left - 1;
        Some(FACTS[i])
    })
}

// The generated tables as statics: indexing a constant copies all of it to
// the stack in a build without optimization.
static FACTS: [Fact; NUM_FACTS] = ALL_FACTS;
/// For each `(fact, value)` the facts that follow as true and as false, and
/// the bits of a `Kb` that holds all of them.
static IMPLICATIONS: [(u64, u64, u64); 2 * NUM_FACTS] = {
    let mut out = [(0, 0, 0); 2 * NUM_FACTS];
    let mut i = 0;
    while i < out.len() {
        let (t, f) = FULL_IMPLICATIONS[i];
        out[i] = (t, f, held(t, f));
        i += 1;
    }
    out
};
static TRIGGERS: [&[u16]; 2 * NUM_FACTS] = BETA_TRIGGERS;
/// For each beta rule the bits of its conditions in a `Kb`, their mask, and
/// what follows.
static RULES: [(u64, u64, Fact, bool); BETA_RULES.len()] = {
    let mut out = [(0, 0, Fact::Zero, false); BETA_RULES.len()];
    let mut i = 0;
    while i < out.len() {
        let (t, f, fact, value) = BETA_RULES[i];
        out[i] = (held(t, f), held(t | f, 0), fact, value);
        i += 1;
    }
    out
};

/// The bits of a `Kb` in which the facts `t` are true and `f` are false.
const fn held(t: u64, f: u64) -> u64 {
    let mut out = 0;
    let mut i = 0;
    while i < NUM_FACTS {
        if t >> i & 1 == 1 {
            out |= STATE_TRUE << (2 * i);
        } else if f >> i & 1 == 1 {
            out |= STATE_FALSE << (2 * i);
        }
        i += 1;
    }
    out
}

/// The low bit of each pair.
const LOW: u64 = 0x5555_5555_5555_5555;
const STATE_NONE: u64 = 1;
const STATE_FALSE: u64 = 2;
const STATE_TRUE: u64 = 3;

/// A `FactKB`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Kb(u64);

impl Kb {
    pub const EMPTY: Kb = Kb(0);

    /// The KB holding exactly `known` (values from `truth`) plus `none`
    /// stored as `None`.
    pub(crate) const fn from_masks(known: u64, truth: u64, none: u64) -> Kb {
        let (mut kb, mut fact) = (0, 0);
        while fact < 32 {
            let state = if none >> fact & 1 != 0 {
                STATE_NONE
            } else if known & truth & 1 << fact != 0 {
                STATE_TRUE
            } else if known >> fact & 1 != 0 {
                STATE_FALSE
            } else {
                0
            };
            kb |= state << (2 * fact);
            fact += 1;
        }
        Kb(kb)
    }

    fn state(self, f: Fact) -> u64 {
        self.0 >> (2 * f as u32) & 3
    }

    fn set(&mut self, f: Fact, v: Option<bool>) {
        let s = match v {
            None => STATE_NONE,
            Some(false) => STATE_FALSE,
            Some(true) => STATE_TRUE,
        };
        let shift = 2 * f as u32;
        self.0 = (self.0 & !(3 << shift)) | s << shift;
    }

    /// `fact in kb`.
    pub fn contains(self, f: Fact) -> bool {
        self.state(f) != 0
    }

    /// `kb.get(fact)`: `None` when absent or stored as `None`.
    pub fn get(self, f: Fact) -> Option<bool> {
        match self.state(f) {
            STATE_TRUE => Some(true),
            STATE_FALSE => Some(false),
            _ => None,
        }
    }

    /// `kb[fact]` when `fact in kb`.
    pub fn lookup(self, f: Fact) -> Option<Option<bool>> {
        match self.state(f) {
            0 => None,
            STATE_NONE => Some(None),
            STATE_FALSE => Some(Some(false)),
            _ => Some(Some(true)),
        }
    }

    /// The `(fact, value)` items, in fact order, skipping stored `None`s
    /// when `with_none` is false.
    pub fn items(self, with_none: bool) -> Vec<(Fact, Option<bool>)> {
        Fact::all()
            .filter_map(|f| self.lookup(f).map(|v| (f, v)))
            .filter(|(_, v)| with_none || v.is_some())
            .collect()
    }

    /// `del kb[fact]`.
    pub fn remove(&mut self, f: Fact) {
        let shift = 2 * f as u32;
        self.0 &= !(3 << shift);
    }

    /// `FactKB._tell(k, v)`: whether the KB changed.
    pub fn tell(&mut self, f: Fact, v: Option<bool>) -> bool {
        match self.lookup(f) {
            Some(Some(old)) => {
                if Some(old) == v {
                    false
                } else {
                    raise(
                        ErrorKind::InconsistentAssumptions,
                        format!("{}={:?}", f.name(), v),
                    )
                }
            }
            _ => {
                self.set(f, v);
                true
            }
        }
    }

    /// `FactKB.deduce_all_facts(facts)`.
    pub fn deduce_all_facts(&mut self, facts: &[(Fact, Option<bool>)]) {
        let mut facts: Vec<(Fact, Option<bool>)> = facts.to_vec();
        while !facts.is_empty() {
            let mut beta_maytrigger: u128 = 0;
            for &(k, v) in &facts {
                if !self.tell(k, v) {
                    continue;
                }
                let Some(v) = v else { continue };
                let idx = 2 * k as usize + v as usize;
                let (t, fl, all) = IMPLICATIONS[idx];
                // (a stored `None` or a contradiction needs the slow way)
                if self.0 & (all | (all >> 1 & LOW)) != all {
                    for f in facts_in(t) {
                        self.tell(f, Some(true));
                    }
                    for f in facts_in(fl) {
                        self.tell(f, Some(false));
                    }
                }
                for &b in TRIGGERS[idx] {
                    beta_maytrigger |= 1 << b;
                }
            }
            facts.clear();
            // SymPy iterates a set of rule indices, whose order can differ
            // from this ascending one. The closure is the same either way;
            // only which contradiction is reported first could differ.
            while beta_maytrigger != 0 {
                let (all, mask, f, v) = RULES[beta_maytrigger.trailing_zeros() as usize];
                beta_maytrigger &= beta_maytrigger - 1;
                if self.0 & mask == all {
                    facts.push((f, Some(v)));
                }
            }
        }
    }

    /// `StdFactKB(facts)`: a KB holding `facts` and all their implications.
    pub fn deduced(facts: &[(Fact, Option<bool>)]) -> Kb {
        let mut kb = Kb::EMPTY;
        kb.deduce_all_facts(facts);
        kb
    }
}

impl std::fmt::Debug for Kb {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut m = f.debug_map();
        for (k, v) in self.items(true) {
            m.entry(&k.name(), &v);
        }
        m.finish()
    }
}

/// A node's `_assumptions`, shared by every handle to the node. Facts are
/// only ever added, so concurrent writers can merge with `fetch_or`.
pub(crate) struct FactCell(AtomicU64);

impl FactCell {
    pub(crate) fn new(kb: Kb) -> FactCell {
        FactCell(AtomicU64::new(kb.0))
    }

    pub(crate) fn load(&self) -> Kb {
        Kb(self.0.load(Ordering::Acquire))
    }

    /// Adds what `kb` knows: a definite value beats a stored `None`, which
    /// beats absence. (`kb` is normally this cell's KB plus deductions.)
    pub(crate) fn merge(&self, kb: Kb) {
        let mut old = self.0.load(Ordering::Acquire);
        loop {
            let merged = merge_states(old, kb.0);
            match self
                .0
                .compare_exchange_weak(old, merged, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => return,
                Err(cur) => old = cur,
            }
        }
    }
}

/// Per 2-bit slot: `new` if definite, else `old` if definite, else
/// whichever of the two is `None`.
fn merge_states(old: u64, new: u64) -> u64 {
    const HI: u64 = 0xAAAA_AAAA_AAAA_AAAA;
    let spread = |x: u64| (x & HI) | ((x & HI) >> 1);
    let nd = spread(new);
    let od = spread(old);
    (new & nd) | (!nd & ((old & od) | (!od & (old | new))))
}

impl Clone for FactCell {
    fn clone(&self) -> FactCell {
        FactCell::new(self.load())
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn positive_implies_the_usual() {
        let kb = Kb::deduced(&[(Fact::Positive, Some(true))]);
        assert_eq!(kb.get(Fact::Real), Some(true));
        assert_eq!(kb.get(Fact::Nonzero), Some(true));
        assert_eq!(kb.get(Fact::Negative), Some(false));
        assert_eq!(kb.get(Fact::Integer), None);
    }

    pub(crate) fn merge_replaces_none_with_a_value() {
        let mut none = Kb::EMPTY;
        none.tell(Fact::Rational, None);
        none.tell(Fact::Real, Some(true));
        let cell = FactCell::new(none);
        let mut deduced = none;
        deduced.tell(Fact::Rational, Some(false));
        deduced.tell(Fact::Odd, None);
        cell.merge(deduced);
        let kb = cell.load();
        assert_eq!(kb.lookup(Fact::Rational), Some(Some(false)));
        assert_eq!(kb.lookup(Fact::Real), Some(Some(true)));
        assert_eq!(kb.lookup(Fact::Odd), Some(None));
        // A stale KB holding None never erases a value.
        cell.merge(none);
        assert_eq!(cell.load().lookup(Fact::Rational), Some(Some(false)));
    }

    pub(crate) fn beta_rule_integer_not_odd_is_even() {
        let kb = Kb::deduced(&[(Fact::Integer, Some(true)), (Fact::Odd, Some(false))]);
        assert_eq!(kb.get(Fact::Even), Some(true));
    }
}
