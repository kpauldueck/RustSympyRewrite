//! `antlr4.PredictionContext`: the stacks of return states that a prediction
//! tracks, as graphs. Equal graphs get the same number, so comparing and
//! hashing them is comparing numbers.

use rsympy_num::HashMap;

pub(super) type CtxId = u32;
/// `PredictionContext.EMPTY`
pub(super) const EMPTY: CtxId = 0;
const EMPTY_RETURN: usize = 0x7FFF_FFFF;

/// Return states in increasing order (`EMPTY_RETURN` last), each with the
/// stack below it: `None` below `EMPTY_RETURN`, and at the bottom of a stack
/// that does not know what called it. One entry is a
/// `SingletonPredictionContext`, more are an `ArrayPredictionContext`.
type Paths = Vec<(usize, Option<CtxId>)>;

pub(super) struct Contexts {
    /// How many states the longest stack of each has.
    heights: Vec<usize>,
    /// The highest that was asked for since this was last set to 0.
    pub tallest: usize,
    all: Vec<Paths>,
    ids: HashMap<Paths, CtxId>,
    merged: HashMap<(CtxId, CtxId, bool), CtxId>,
}

impl Default for Contexts {
    fn default() -> Contexts {
        let mut c = Contexts {
            heights: Vec::new(),
            tallest: 0,
            all: Vec::new(),
            ids: HashMap::default(),
            merged: HashMap::default(),
        };
        c.id(vec![(EMPTY_RETURN, None)]);
        c
    }
}

impl Contexts {
    /// How many there are.
    pub fn count(&self) -> usize {
        self.all.len()
    }

    fn id(&mut self, paths: Paths) -> CtxId {
        if let Some(&i) = self.ids.get(&paths) {
            return i;
        }
        let i = self.all.len() as CtxId;
        let below = |p: &(usize, Option<CtxId>)| p.1.map_or(0, |c| self.heights[c as usize]);
        let height = 1 + paths.iter().map(below).max().unwrap_or(0);
        self.heights.push(height);
        self.all.push(paths.clone());
        self.ids.insert(paths, i);
        i
    }

    /// `SingletonPredictionContext.create`
    pub fn push(&mut self, parent: Option<CtxId>, state: usize) -> CtxId {
        rsympy_num::limit::tick();
        let c = self.id(vec![(state, parent)]);
        self.tallest = self.tallest.max(self.heights[c as usize]);
        c
    }

    pub fn len(&self, c: CtxId) -> usize {
        self.all[c as usize].len()
    }

    /// The `i`th return state and what is below it; `None` for the empty path.
    pub fn path(&self, c: CtxId, i: usize) -> Option<(usize, Option<CtxId>)> {
        let p = self.all[c as usize][i];
        (p.0 != EMPTY_RETURN).then_some(p)
    }

    pub fn has_empty_path(&self, c: CtxId) -> bool {
        self.all[c as usize]
            .last()
            .is_some_and(|p| p.0 == EMPTY_RETURN)
    }

    /// `merge(a, b, rootIsWildcard, mergeCache)`
    pub fn merge(&mut self, a: CtxId, b: CtxId, wildcard: bool) -> CtxId {
        if a == b {
            return a;
        }
        if wildcard && (a == EMPTY || b == EMPTY) {
            return EMPTY;
        }
        if let Some(&m) = self.merged.get(&(a, b, wildcard)) {
            return m;
        }
        rsympy_num::limit::tick();
        let (x, y) = (self.all[a as usize].clone(), self.all[b as usize].clone());
        let mut out: Paths = Vec::with_capacity(x.len() + y.len());
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            if x[i].0 == y[j].0 {
                let parent = match (x[i].1, y[j].1) {
                    (Some(p), Some(q)) => Some(self.merge(p, q, wildcard)),
                    (p, _) => p,
                };
                out.push((x[i].0, parent));
                i += 1;
                j += 1;
            } else if x[i].0 < y[j].0 {
                out.push(x[i]);
                i += 1;
            } else {
                out.push(y[j]);
                j += 1;
            }
        }
        out.extend_from_slice(&x[i..]);
        out.extend_from_slice(&y[j..]);
        let m = self.id(out);
        self.merged.insert((a, b, wildcard), m);
        self.merged.insert((b, a, wildcard), m);
        m
    }
}
