//! `antlr4.atn.ParserATNSimulator`: which alternative of a decision the coming
//! tokens match.
//!
//! First without looking at what called the rule (SLL), and if that finds a
//! conflict, again with the whole stack (full LL).

use rsympy_num::{HashMap, HashSet};
use std::collections::BTreeSet;
use std::rc::Rc;

use super::atn::{Atn, BLOCK_END, EOF, EPSILON, Edge, STAR_LOOP_ENTRY, Transition};
use super::contexts::{CtxId, EMPTY};
use super::parser::{Exception, Parser, Stop};

/// `SemanticContext`. The grammars have no predicates but those that
/// left recursion needs.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Semantic {
    /// `SemanticContext.NONE`: always true.
    None,
    /// `PrecedencePredicate(precedence)`
    Precedence(i32),
    And(BTreeSet<Semantic>),
    Or(BTreeSet<Semantic>),
}

impl Semantic {
    /// `andContext(a, b)`
    fn and(self, b: Semantic) -> Semantic {
        match (self, b) {
            (Semantic::None, x) | (x, Semantic::None) => x,
            (a, b) => {
                let mut all = BTreeSet::new();
                for x in [a, b] {
                    match x {
                        Semantic::And(xs) => all.extend(xs),
                        x => drop(all.insert(x)),
                    }
                }
                Semantic::single(all, Semantic::And)
            }
        }
    }

    /// `orContext(a, b)`
    fn or(self, b: Semantic) -> Semantic {
        match (self, b) {
            (Semantic::None, _) | (_, Semantic::None) => Semantic::None,
            (a, b) => {
                let mut all = BTreeSet::new();
                for x in [a, b] {
                    match x {
                        Semantic::Or(xs) => all.extend(xs),
                        x => drop(all.insert(x)),
                    }
                }
                Semantic::single(all, Semantic::Or)
            }
        }
    }

    fn single(mut all: BTreeSet<Semantic>, many: fn(BTreeSet<Semantic>) -> Semantic) -> Semantic {
        match all.len() {
            1 => all.pop_first().expect("one"),
            _ => many(all),
        }
    }

    /// `eval`, where `level` is the precedence the parser is at.
    fn holds(&self, level: i32) -> bool {
        match self {
            Semantic::None => true,
            Semantic::Precedence(p) => *p >= level,
            Semantic::And(xs) => xs.iter().all(|x| x.holds(level)),
            Semantic::Or(xs) => xs.iter().any(|x| x.holds(level)),
        }
    }
}

/// `ATNConfig`
#[derive(Clone)]
struct Config {
    state: usize,
    alt: u32,
    context: CtxId,
    semantic: Semantic,
    /// `reachesIntoOuterContext`
    outer: u32,
    /// `precedenceFilterSuppressed`
    suppressed: bool,
}

/// What `ATNConfig.__eq__` compares.
type ConfigKey = (usize, u32, CtxId, Semantic, bool);

impl Config {
    fn key(&self) -> ConfigKey {
        (
            self.state,
            self.alt,
            self.context,
            self.semantic.clone(),
            self.suppressed,
        )
    }

    /// `ATNConfig(state=target, config=self)`
    fn at(&self, state: usize) -> Config {
        Config {
            state,
            ..self.clone()
        }
    }
}

/// `ATNConfigSet`
#[derive(Default)]
struct Configs {
    full: bool,
    list: Vec<Config>,
    /// Where the configuration with this state, alternative and predicate is.
    at: HashMap<(usize, u32, Semantic), usize>,
    /// `uniqueAlt`, 0 if there is none.
    unique: u32,
    conflicting: BTreeSet<u32>,
    has_semantic: bool,
    dips: bool,
}

/// What `ATNConfigSet.__eq__` compares, but `fullCtx`.
type SetKey = (Vec<ConfigKey>, u32, BTreeSet<u32>, bool, bool);

impl Configs {
    fn new(full: bool) -> Configs {
        Configs {
            full,
            ..Configs::default()
        }
    }

    fn key(&self) -> SetKey {
        (
            self.list.iter().map(Config::key).collect(),
            self.unique,
            self.conflicting.clone(),
            self.has_semantic,
            self.dips,
        )
    }

    /// `getUniqueAlt`
    fn unique_alt(&self) -> u32 {
        let first = self.list.first().map_or(0, |c| c.alt);
        if self.list.iter().all(|c| c.alt == first) {
            first
        } else {
            0
        }
    }

    /// `PredictionMode.getConflictingAltSubsets`
    fn alt_subsets(&self) -> Vec<BTreeSet<u32>> {
        let mut at = HashMap::default();
        let mut out: Vec<BTreeSet<u32>> = Vec::new();
        for c in &self.list {
            let i = *at.entry((c.state, c.context)).or_insert_with(|| {
                out.push(BTreeSet::new());
                out.len() - 1
            });
            out[i].insert(c.alt);
        }
        out
    }

    /// `hasSLLConflictTerminatingPrediction(PredictionMode.LL, self)`
    fn conflict_ends_sll(&self, atn: &Atn) -> bool {
        if self.list.iter().all(|c| atn.states[c.state].is_stop()) {
            return true;
        }
        let mut alts: HashMap<usize, BTreeSet<u32>> = HashMap::default();
        for c in &self.list {
            alts.entry(c.state).or_default().insert(c.alt);
        }
        self.alt_subsets().iter().any(|s| s.len() > 1) && alts.values().all(|s| s.len() > 1)
    }
}

/// `DFAState`
struct Reached {
    configs: Rc<Configs>,
    accept: bool,
    prediction: u32,
    /// Alternatives with the condition for each.
    predicates: Option<Rc<Vec<(Semantic, u32)>>>,
    needs_full: bool,
    edges: HashMap<i32, Option<usize>>,
}

/// `DFA`: what one decision has seen so far.
#[derive(Default)]
pub(super) struct Dfa {
    reached: Vec<Reached>,
    ids: HashMap<SetKey, usize>,
    /// By precedence for a left-recursive rule's loop.
    starts: HashMap<i32, usize>,
}

/// What stays the same during one `closure`.
struct Closure<'a> {
    configs: &'a mut Configs,
    busy: HashSet<ConfigKey>,
    collect: bool,
    eof_is_epsilon: bool,
    /// The rule of the decision, if it is about going on with left recursion.
    precedence_rule: Option<i32>,
}

impl Parser {
    /// `adaptivePredict(input, decision, outerContext)`
    pub(super) fn predict(&mut self, decision: usize) -> Result<u32, Stop> {
        let start = self.stream.index();
        let out = self.predict_from(decision, start);
        if !matches!(out, Err(Stop::Abort)) {
            self.stream.seek(start)?;
        }
        out
    }

    fn predict_from(&mut self, decision: usize, start: usize) -> Result<u32, Stop> {
        let atn = self.atn;
        let state = atn.decisions[decision];
        let precedence_rule =
            (atn.states[state].precedence_decision).then_some(atn.states[state].rule);
        let key = precedence_rule.map_or(-1, |_| self.precedence());
        let mut previous = match self.dfas[decision].starts.get(&key) {
            Some(&s) => s,
            None => {
                let mut configs = self.start_state(state, EMPTY, false, precedence_rule);
                if precedence_rule.is_some() {
                    configs = self.precedence_filter(configs);
                }
                let s = self.add_dfa_state(decision, configs, None);
                self.dfas[decision].starts.insert(key, s);
                s
            }
        };
        // `execATN`
        let mut t = self.stream.la();
        loop {
            let target = match self.dfas[decision].reached[previous].edges.get(&t) {
                Some(&d) => d,
                None => {
                    let d = self.target_state(decision, previous, t, precedence_rule);
                    self.dfas[decision].reached[previous].edges.insert(t, d);
                    d
                }
            };
            let Some(target) = target else {
                let configs = self.dfas[decision].reached[previous].configs.clone();
                return self.no_viable_alt(&configs, start);
            };
            let d = &self.dfas[decision].reached[target];
            if d.needs_full {
                if let Some(predicates) = &d.predicates {
                    let alts = self.true_alts(predicates);
                    if alts.len() == 1 {
                        return Ok(alts[0]);
                    }
                }
                let context = self.context_of(self.ctx);
                let s0 = self.start_state(state, context, true, precedence_rule);
                return self.predict_full(s0, start, precedence_rule);
            }
            if d.accept {
                let Some(predicates) = &d.predicates else {
                    return Ok(d.prediction);
                };
                return match self.true_alts(predicates).iter().min() {
                    Some(&alt) => Ok(alt),
                    None => {
                        self.stream.seek(start)?;
                        Err(self.no_viable(start))
                    }
                };
            }
            self.check_depth(self.contexts.tallest)?;
            previous = target;
            if t != EOF {
                self.stream.consume()?;
                t = self.stream.la();
            }
        }
    }

    /// `noViableAlt`: the offending token is where the input is now.
    fn no_viable(&self, start: usize) -> Stop {
        self.exception(Exception::NoViableAlt(start))
    }

    /// The end of a failed prediction:
    /// `getSynValidOrSemInvalidAltThatFinishedDecisionEntryRule`, or the error.
    fn no_viable_alt(&mut self, configs: &Configs, start: usize) -> Result<u32, Stop> {
        let level = self.precedence();
        for valid in [true, false] {
            let alt = configs
                .list
                .iter()
                .filter(|c| c.semantic.holds(level) == valid)
                .filter(|c| {
                    c.outer > 0
                        || (self.atn.states[c.state].is_stop()
                            && self.contexts.has_empty_path(c.context))
                })
                .map(|c| c.alt)
                .min();
            if let Some(alt) = alt {
                return Ok(alt);
            }
        }
        Err(self.no_viable(start))
    }

    /// `evalSemanticContext(predictions, outerContext, True)`
    fn true_alts(&self, predicates: &[(Semantic, u32)]) -> Vec<u32> {
        let level = self.precedence();
        predicates
            .iter()
            .filter(|p| p.0.holds(level))
            .map(|p| p.1)
            .collect()
    }

    /// `computeTargetState`
    fn target_state(
        &mut self,
        decision: usize,
        from: usize,
        t: i32,
        precedence_rule: Option<i32>,
    ) -> Option<usize> {
        let previous = self.dfas[decision].reached[from].configs.clone();
        let mut reach = self.reach_set(&previous, t, precedence_rule)?;
        let mut accept = None;
        let alt = reach.unique_alt();
        if alt != 0 {
            reach.unique = alt;
            accept = Some((alt, false));
        } else if reach.conflict_ends_sll(self.atn) {
            reach.conflicting = reach.alt_subsets().into_iter().flatten().collect();
            accept = reach.conflicting.first().map(|&alt| (alt, true));
        }
        Some(self.add_dfa_state(decision, reach, accept))
    }

    /// `addDFAState`, for a new state that accepts an alternative, perhaps
    /// only for now, or none.
    fn add_dfa_state(
        &mut self,
        decision: usize,
        configs: Configs,
        accept: Option<(u32, bool)>,
    ) -> usize {
        let key = configs.key();
        if let Some(&i) = self.dfas[decision].ids.get(&key) {
            return i;
        }
        let mut state = Reached {
            accept: accept.is_some(),
            prediction: accept.map_or(0, |a| a.0),
            predicates: None,
            needs_full: accept.is_some_and(|a| a.1),
            configs: Rc::new(configs),
            edges: HashMap::default(),
        };
        if state.accept && state.configs.has_semantic {
            // `predicateDFAState`
            let c = &state.configs;
            let alts = if c.unique != 0 {
                BTreeSet::from([c.unique])
            } else {
                c.conflicting.clone()
            };
            let mut pairs = Vec::new();
            for &alt in &alts {
                let of_alt = c
                    .list
                    .iter()
                    .filter(|c| c.alt == alt)
                    .map(|c| c.semantic.clone());
                pairs.push((of_alt.reduce(Semantic::or).unwrap_or(Semantic::None), alt));
            }
            if pairs.iter().any(|p| p.0 != Semantic::None) {
                state.predicates = Some(Rc::new(pairs));
            } else {
                state.prediction = *alts.first().expect("an alternative");
            }
        }
        let dfa = &mut self.dfas[decision];
        dfa.reached.push(state);
        dfa.ids.insert(key, dfa.reached.len() - 1);
        dfa.reached.len() - 1
    }

    /// `execATNWithFullContext`
    fn predict_full(
        &mut self,
        mut previous: Configs,
        start: usize,
        precedence_rule: Option<i32>,
    ) -> Result<u32, Stop> {
        self.stream.seek(start)?;
        let mut t = self.stream.la();
        loop {
            let Some(reach) = self.reach_set(&previous, t, precedence_rule) else {
                return self.no_viable_alt(&previous, start);
            };
            let alt = reach.unique_alt();
            if alt != 0 {
                return Ok(alt);
            }
            // `resolvesToJustOneViableAlt`
            let viable: BTreeSet<u32> = reach
                .alt_subsets()
                .iter()
                .filter_map(|s| s.first().copied())
                .collect();
            if viable.len() == 1 {
                return Ok(*viable.first().expect("one"));
            }
            self.check_depth(self.contexts.tallest)?;
            previous = reach;
            if t != EOF {
                self.stream.consume()?;
                t = self.stream.la();
            }
        }
    }

    /// `computeStartState`
    fn start_state(
        &mut self,
        state: usize,
        context: CtxId,
        full: bool,
        precedence_rule: Option<i32>,
    ) -> Configs {
        let atn = self.atn;
        let mut configs = Configs::new(full);
        for (i, t) in atn.states[state].transitions.iter().enumerate() {
            let c = Config {
                state: t.target,
                alt: i as u32 + 1,
                context,
                semantic: Semantic::None,
                outer: 0,
                suppressed: false,
            };
            let mut closure = Closure {
                configs: &mut configs,
                busy: HashSet::default(),
                collect: true,
                eof_is_epsilon: false,
                precedence_rule,
            };
            self.closure_checking_stop(c, &mut closure, true, 0);
        }
        configs
    }

    /// `ATNConfigSet.add`
    fn add(&mut self, set: &mut Configs, c: Config) {
        rsympy_num::limit::tick();
        set.has_semantic |= c.semantic != Semantic::None;
        set.dips |= c.outer > 0;
        match set.at.entry((c.state, c.alt, c.semantic.clone())) {
            std::collections::hash_map::Entry::Vacant(v) => {
                v.insert(set.list.len());
                set.list.push(c);
            }
            std::collections::hash_map::Entry::Occupied(o) => {
                let old = &mut set.list[*o.get()];
                old.context = self.contexts.merge(old.context, c.context, !set.full);
                old.outer = old.outer.max(c.outer);
                old.suppressed |= c.suppressed;
            }
        }
    }

    /// `computeReachSet`
    fn reach_set(
        &mut self,
        from: &Configs,
        t: i32,
        precedence_rule: Option<i32>,
    ) -> Option<Configs> {
        let atn = self.atn;
        let full = from.full;
        let mut intermediate = Configs::new(full);
        let mut skipped = Vec::new();
        for c in &from.list {
            let state = &atn.states[c.state];
            if state.is_stop() {
                if full || t == EOF {
                    skipped.push(c.clone());
                }
                continue;
            }
            for trans in &state.transitions {
                if atn.matches(trans, t, 0, atn.max_token) {
                    self.add(&mut intermediate, c.at(trans.target));
                }
            }
        }
        let trivial = skipped.is_empty() && t != EOF && intermediate.unique_alt() != 0;
        let mut reach = if trivial {
            intermediate
        } else {
            let mut reach = Configs::new(full);
            let mut closure = Closure {
                configs: &mut reach,
                busy: HashSet::default(),
                collect: false,
                eof_is_epsilon: t == EOF,
                precedence_rule,
            };
            for c in intermediate.list {
                self.closure_checking_stop(c, &mut closure, false, 0);
            }
            reach
        };
        if t == EOF {
            // `removeAllConfigsNotInRuleStopState(reach, False)`
            let is_stop = |c: &Config| atn.states[c.state].is_stop();
            if !reach.list.iter().all(is_stop) {
                let mut ended = Configs::new(full);
                for c in reach.list.into_iter().filter(is_stop) {
                    self.add(&mut ended, c);
                }
                reach = ended;
            }
        }
        if !skipped.is_empty()
            && (!full || !reach.list.iter().any(|c| atn.states[c.state].is_stop()))
        {
            for c in skipped {
                self.add(&mut reach, c);
            }
        }
        (!reach.list.is_empty()).then_some(reach)
    }

    /// `applyPrecedenceFilter`
    fn precedence_filter(&mut self, configs: Configs) -> Configs {
        let level = self.precedence();
        let mut from_first = HashMap::default();
        let mut out = Configs::new(configs.full);
        for c in configs.list.iter().filter(|c| c.alt == 1) {
            // `evalPrecedence`: what holds is dropped, what does not makes
            // the alternative impossible
            if c.semantic.holds(level) {
                from_first.insert(c.state, c.context);
                let mut c = c.clone();
                c.semantic = Semantic::None;
                self.add(&mut out, c);
            }
        }
        for c in configs.list.into_iter().filter(|c| c.alt != 1) {
            if c.suppressed || from_first.get(&c.state) != Some(&c.context) {
                self.add(&mut out, c);
            }
        }
        out
    }

    /// `closureCheckingStopState`; `collect` is `collectPredicates`.
    fn closure_checking_stop(
        &mut self,
        c: Config,
        closure: &mut Closure,
        collect: bool,
        depth: i32,
    ) {
        rsympy_num::limit::tick();
        if self.atn.states[c.state].is_stop() {
            let full = closure.configs.full;
            if c.context != EMPTY {
                for i in 0..self.contexts.len(c.context) {
                    match self.contexts.path(c.context, i) {
                        None if full => {
                            let mut c = c.clone();
                            c.context = EMPTY;
                            self.add(closure.configs, c);
                        }
                        None => self.closure(c.clone(), closure, collect, depth),
                        Some((state, below)) => {
                            let popped = Config {
                                state,
                                context: below.expect("a stack that ends in EMPTY"),
                                suppressed: false,
                                ..c.clone()
                            };
                            self.closure_checking_stop(popped, closure, collect, depth - 1);
                        }
                    }
                }
                return;
            }
            if full {
                self.add(closure.configs, c);
                return;
            }
        }
        self.closure(c, closure, collect, depth);
    }

    /// `closure_`
    fn closure(&mut self, c: Config, closure: &mut Closure, collect: bool, depth: i32) {
        let atn = self.atn;
        let state = &atn.states[c.state];
        if !state.epsilon_only {
            self.add(closure.configs, c.clone());
        }
        for (i, t) in state.transitions.iter().enumerate() {
            if i == 0 && self.can_drop_loop_entry(&c) {
                continue;
            }
            let collect = collect && !matches!(t.edge, Edge::Action(_));
            let Some(mut next) = self.epsilon_target(&c, t, closure, collect, depth == 0) else {
                continue;
            };
            let mut new_depth = depth;
            if state.is_stop() {
                if let (Some(rule), Edge::Epsilon(outermost)) = (closure.precedence_rule, &t.edge) {
                    next.suppressed |= *outermost == rule;
                }
                next.outer += 1;
                if !closure.busy.insert(next.key()) {
                    continue;
                }
                closure.configs.dips = true;
                new_depth -= 1;
            } else {
                if !t.is_epsilon() && !closure.busy.insert(next.key()) {
                    continue;
                }
                if matches!(t.edge, Edge::Rule { .. }) && new_depth >= 0 {
                    new_depth += 1;
                }
            }
            self.closure_checking_stop(next, closure, collect, new_depth);
        }
    }

    /// `getEpsilonTarget`; `here` is `inContext`: still in the decision's rule.
    fn epsilon_target(
        &mut self,
        c: &Config,
        t: &Transition,
        closure: &Closure,
        collect: bool,
        here: bool,
    ) -> Option<Config> {
        let mut next = c.at(t.target);
        match t.edge {
            Edge::Rule { follow, .. } => next.context = self.contexts.push(Some(c.context), follow),
            Edge::Precedence(p) if collect && here => {
                let predicate = Semantic::Precedence(p);
                if !closure.configs.full {
                    next.semantic = next.semantic.and(predicate);
                } else if !predicate.holds(self.precedence()) {
                    return None;
                }
            }
            Edge::Epsilon(_) | Edge::Action(_) | Edge::Precedence(_) => {}
            _ if closure.eof_is_epsilon && self.atn.matches_eof(t) => {}
            _ => return None,
        }
        Some(next)
    }

    /// `canDropLoopEntryEdgeInLeftRecursiveRule`
    fn can_drop_loop_entry(&self, c: &Config) -> bool {
        let states = &self.atn.states;
        let p = &states[c.state];
        if p.kind != STAR_LOOP_ENTRY
            || !p.precedence_decision
            || self.contexts.has_empty_path(c.context)
        {
            return false;
        }
        let returns: Vec<usize> = (0..self.contexts.len(c.context))
            .filter_map(|i| self.contexts.path(c.context, i).map(|p| p.0))
            .collect();
        if returns.iter().any(|&r| states[r].rule != p.rule) {
            return false;
        }
        let block_end = states[p.transitions[0].target].end;
        let only_epsilon = |s: usize| match &states[s].transitions[..] {
            [t] if t.is_epsilon() => Some(t.target),
            _ => None,
        };
        returns.iter().all(|&r| {
            only_epsilon(r).is_some_and(|target| {
                (states[r].kind == BLOCK_END && target == c.state)
                    || r == block_end
                    || target == block_end
                    || (states[target].kind == BLOCK_END && only_epsilon(target) == Some(c.state))
            })
        })
    }

    // -- `LL1Analyzer` and `ATN.nextTokens` --

    /// `atn.nextTokens(s)`: the tokens that can come next, with `EPSILON` if
    /// the rule can end first.
    pub(super) fn next_tokens(&mut self, s: usize) -> Rc<BTreeSet<i32>> {
        if let Some(set) = &self.next[s] {
            return set.clone();
        }
        let set = Rc::new(self.look(s, None));
        self.next[s] = Some(set.clone());
        set
    }

    /// `LL1Analyzer.LOOK(s, ctx=ctx)`
    pub(super) fn look(&mut self, s: usize, context: Option<CtxId>) -> BTreeSet<i32> {
        let mut look = BTreeSet::new();
        self.look_from(
            s,
            context,
            &mut look,
            &mut HashSet::default(),
            &mut HashSet::default(),
        );
        look
    }

    fn look_from(
        &mut self,
        s: usize,
        context: Option<CtxId>,
        look: &mut BTreeSet<i32>,
        busy: &mut HashSet<(usize, Option<CtxId>)>,
        called: &mut HashSet<i32>,
    ) {
        if !busy.insert((s, context)) {
            return;
        }
        let atn = self.atn;
        let state = &atn.states[s];
        if state.is_stop() {
            match context {
                None => drop(look.insert(EPSILON)),
                Some(EMPTY) => drop(look.insert(EOF)),
                Some(c) => {
                    let removed = called.remove(&state.rule);
                    for i in 0..self.contexts.len(c) {
                        if let Some((back, below)) = self.contexts.path(c, i) {
                            self.look_from(back, below, look, busy, called);
                        }
                    }
                    if removed {
                        called.insert(state.rule);
                    }
                }
            }
            return;
        }
        for t in &state.transitions {
            match t.edge {
                Edge::Rule { follow, .. } => {
                    let rule = atn.states[t.target].rule;
                    if !called.insert(rule) {
                        continue;
                    }
                    let context = self.contexts.push(context, follow);
                    self.look_from(t.target, Some(context), look, busy, called);
                    called.remove(&rule);
                }
                _ if t.is_epsilon() => self.look_from(t.target, context, look, busy, called),
                _ => {
                    look.extend(
                        (1..=atn.max_token).filter(|&x| atn.matches(t, x, 1, atn.max_token)),
                    );
                    if atn.matches_eof(t) {
                        look.insert(EOF);
                    }
                }
            }
        }
    }
}
