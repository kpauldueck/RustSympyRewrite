//! `antlr4.atn.ATNDeserializer`: the augmented transition network of a
//! grammar, from its version 4 serialization.

pub(super) const EOF: i32 = -1;
/// `Token.EPSILON`, in sets of next tokens: the rule can end here.
pub(super) const EPSILON: i32 = -2;

// `ATNState.stateType`
const LOOP_END: i32 = 12;
pub(super) const BLOCK_START: i32 = 3;
pub(super) const PLUS_BLOCK_START: i32 = 4;
pub(super) const STAR_BLOCK_START: i32 = 5;
const RULE_STOP: i32 = 7;
pub(super) const BLOCK_END: i32 = 8;
pub(super) const STAR_LOOP_BACK: i32 = 9;
pub(super) const STAR_LOOP_ENTRY: i32 = 10;
pub(super) const PLUS_LOOP_BACK: i32 = 11;

pub(super) enum Edge {
    /// With the rule whose outermost precedence return it is, or -1.
    Epsilon(i32),
    Range(i32, i32),
    Rule {
        follow: usize,
        precedence: i32,
    },
    Precedence(i32),
    Atom(i32),
    Action(usize),
    Set(usize),
    NotSet(usize),
    Wildcard,
}

pub(super) struct Transition {
    pub target: usize,
    pub edge: Edge,
}

impl Transition {
    pub fn is_epsilon(&self) -> bool {
        matches!(
            self.edge,
            Edge::Epsilon(_) | Edge::Rule { .. } | Edge::Precedence(_) | Edge::Action(_)
        )
    }
}

pub(super) struct State {
    pub kind: i32,
    pub rule: i32,
    pub transitions: Vec<Transition>,
    /// `epsilonOnlyTransitions`
    pub epsilon_only: bool,
    pub non_greedy: bool,
    /// Of a block start, its end state.
    pub end: usize,
    /// `isPrecedenceDecision`: whether a left-recursive rule goes on.
    pub precedence_decision: bool,
    /// Of a rule start: `isPrecedenceRule`.
    precedence_rule: bool,
}

impl State {
    pub fn is_stop(&self) -> bool {
        self.kind == RULE_STOP
    }

    fn add(&mut self, t: Transition) {
        let e = t.is_epsilon();
        self.epsilon_only = e && (self.transitions.is_empty() || self.epsilon_only);
        self.transitions.push(t);
    }
}

#[derive(Clone, Copy)]
pub(super) enum LexerAction {
    Channel(i32),
    Mode(usize),
    More,
    PopMode,
    PushMode(usize),
    Skip,
    Type(i32),
}

pub(super) struct Atn {
    pub max_token: i32,
    pub states: Vec<State>,
    pub rule_start: Vec<usize>,
    pub rule_stop: Vec<usize>,
    /// Of a lexer: the token type of each rule.
    pub rule_token: Vec<i32>,
    /// Of a lexer: the start state of each mode.
    pub modes: Vec<usize>,
    /// Inclusive ranges.
    sets: Vec<Vec<(i32, i32)>>,
    pub decisions: Vec<usize>,
    pub actions: Vec<LexerAction>,
}

struct Reader<'a>(std::iter::Copied<std::slice::Iter<'a, i32>>);

impl Reader<'_> {
    fn int(&mut self) -> i32 {
        self.0.next().expect("a complete serialized ATN")
    }

    fn index(&mut self) -> usize {
        usize::try_from(self.int()).expect("an index")
    }
}

impl Atn {
    /// `ATNDeserializer.deserialize`. The tables are fixed, so what they
    /// cannot contain (custom actions, predicates written in Python) is an
    /// assertion.
    pub fn read(data: &[i32]) -> Atn {
        let r = &mut Reader(data.iter().copied());
        assert_eq!(r.int(), 4, "ATN version");
        let lexer = r.int() == 0;
        let max_token = r.int();
        let n = r.index();
        let mut states: Vec<State> = Vec::with_capacity(n);
        for _ in 0..n {
            let kind = r.int();
            let rule = if kind == 0 { 0 } else { r.int() };
            let mut end = 0;
            if kind == LOOP_END {
                r.int(); // its loop back state, which nothing asks for
            } else if matches!(kind, BLOCK_START | PLUS_BLOCK_START | STAR_BLOCK_START) {
                end = r.index();
            }
            states.push(State {
                kind,
                rule,
                transitions: Vec::new(),
                epsilon_only: false,
                non_greedy: false,
                end,
                precedence_decision: false,
                precedence_rule: false,
            });
        }
        for _ in 0..r.int() {
            let s = r.index();
            states[s].non_greedy = true;
        }
        for _ in 0..r.int() {
            let s = r.index();
            states[s].precedence_rule = true;
        }
        let (mut rule_start, mut rule_token) = (Vec::new(), Vec::new());
        for _ in 0..r.int() {
            rule_start.push(r.index());
            if lexer {
                rule_token.push(r.int());
            }
        }
        let mut rule_stop = vec![0; rule_start.len()];
        for (i, s) in states.iter().enumerate() {
            if s.is_stop() {
                rule_stop[s.rule as usize] = i;
            }
        }
        let modes = (0..r.int()).map(|_| r.index()).collect();
        let sets = (0..r.int())
            .map(|_| {
                let n = r.int();
                let mut set = Vec::new();
                if r.int() != 0 {
                    set.push((EOF, EOF));
                }
                for _ in 0..n {
                    set.push((r.int(), r.int()));
                }
                set
            })
            .collect();
        for _ in 0..r.int() {
            let (src, trg, kind) = (r.index(), r.index(), r.int());
            let (a, b, c) = (r.int(), r.int(), r.int());
            let edge = match kind {
                1 => Edge::Epsilon(-1),
                2 if c != 0 => Edge::Range(EOF, b),
                2 => Edge::Range(a, b),
                3 => Edge::Rule {
                    follow: trg,
                    precedence: c,
                },
                5 if c != 0 => Edge::Atom(EOF),
                5 => Edge::Atom(a),
                6 => Edge::Action(b as usize),
                7 => Edge::Set(a as usize),
                8 => Edge::NotSet(a as usize),
                9 => Edge::Wildcard,
                10 => Edge::Precedence(a),
                _ => unreachable!("transition type {kind}"),
            };
            // a rule's edge names the state it comes back to
            let target = if kind == 3 { a as usize } else { trg };
            states[src].add(Transition { target, edge });
        }
        // edges out of rule stop states are not serialized
        let mut returns = Vec::new();
        for s in &states {
            for t in &s.transitions {
                if let Edge::Rule { follow, precedence } = t.edge {
                    let rule = states[t.target].rule;
                    let outermost = if states[t.target].precedence_rule && precedence == 0 {
                        rule
                    } else {
                        -1
                    };
                    returns.push((rule as usize, follow, outermost));
                }
            }
        }
        for (rule, target, outermost) in returns {
            states[rule_stop[rule]].add(Transition {
                target,
                edge: Edge::Epsilon(outermost),
            });
        }
        let decisions = (0..r.int()).map(|_| r.index()).collect();
        let mut actions = Vec::new();
        if lexer {
            for _ in 0..r.int() {
                let (kind, a, _) = (r.int(), r.int(), r.int());
                actions.push(match kind {
                    0 => LexerAction::Channel(a),
                    2 => LexerAction::Mode(a as usize),
                    3 => LexerAction::More,
                    4 => LexerAction::PopMode,
                    5 => LexerAction::PushMode(a as usize),
                    6 => LexerAction::Skip,
                    7 => LexerAction::Type(a),
                    _ => unreachable!("lexer action type {kind}"),
                });
            }
        }
        // `markPrecedenceDecisions`
        for i in 0..states.len() {
            let s = &states[i];
            if s.kind != STAR_LOOP_ENTRY || !states[rule_start[s.rule as usize]].precedence_rule {
                continue;
            }
            let last = &states[s.transitions.last().expect("two edges").target];
            states[i].precedence_decision = last.kind == LOOP_END
                && last.epsilon_only
                && states[last.transitions[0].target].is_stop();
        }
        Atn {
            max_token,
            states,
            rule_start,
            rule_stop,
            rule_token,
            modes,
            sets,
            decisions,
            actions,
        }
    }

    /// `trans.matches(symbol, min, max)`.
    pub fn matches(&self, t: &Transition, symbol: i32, min: i32, max: i32) -> bool {
        let within = |set: usize| {
            self.sets[set]
                .iter()
                .any(|&(a, b)| a <= symbol && symbol <= b)
        };
        match t.edge {
            Edge::Atom(a) => a == symbol,
            Edge::Range(a, b) => a <= symbol && symbol <= b,
            Edge::Set(s) => within(s),
            Edge::NotSet(s) => min <= symbol && symbol <= max && !within(s),
            Edge::Wildcard => min <= symbol && symbol <= max,
            _ => false,
        }
    }

    /// `matches`, for the edges that take no symbol unless it is the end of
    /// the input.
    pub fn matches_eof(&self, t: &Transition) -> bool {
        matches!(t.edge, Edge::Atom(_) | Edge::Range(..) | Edge::Set(_))
            && self.matches(t, EOF, 0, 1)
    }
}
