//! `combinatorics.rewritingsystem`: rules that shorten the words of a
//! finitely presented group, and the automaton that applies them.

use crate::error::{ErrorKind, raise};

use super::free::{self, Dict, W};

/// The name of a state of the automaton.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Name {
    Start,
    Word(W),
}

/// A `State`.
#[derive(Clone)]
pub struct State {
    /// `s`, `a` or `d`.
    pub kind: char,
    pub rh_rule: Option<W>,
    pub transitions: Dict<W, Name>,
}

/// A `StateMachine`.
#[derive(Clone)]
pub struct Automaton {
    pub name: String,
    pub alphabet: Vec<W>,
    pub states: Dict<Name, State>,
}

/// A `RewritingSystem`.
#[derive(Clone)]
pub struct Rewriting {
    pub is_confluent: Option<bool>,
    pub maxeqns: usize,
    pub tidyint: usize,
    pub max_exceeded: bool,
    pub automaton: Option<Automaton>,
    pub new_rules: Dict<W, W>,
    pub rules: Dict<W, W>,
    /// The last 50 pairs that became rules.
    pub cache: Vec<(W, W)>,
    /// Whether it changed since this was last set to false.
    pub changed: bool,
}

const CACHE: usize = 50;

fn greater(a: &W, b: &W) -> bool {
    free::less(b, a)
}

fn len(w: &W) -> i64 {
    w.len() as i64
}

impl State {
    fn new(kind: char, rh_rule: Option<W>) -> State {
        State {
            kind,
            rh_rule,
            transitions: Dict::default(),
        }
    }
}

impl Automaton {
    /// `state.add_transition(letter, to)`.
    fn connect(&mut self, state: &Name, letter: &W, to: Name) {
        let state = self.states.get_mut(state).expect("a state");
        state.transitions.set(letter.clone(), to);
    }

    /// Where the word leads: its longest end that is a state.
    fn longest_end(&self, w: &W) -> Name {
        let mut w = w.clone();
        while !w.is_empty() {
            let name = Name::Word(w.clone());
            if self.states.has(&name) {
                return name;
            }
            w = w.subword(1, len(&w), true);
        }
        Name::Start
    }
}

impl Rewriting {
    /// `RewritingSystem(group)`, for a group that prints as `text`.
    pub fn new(generators: &[W], relators: &[W], text: &str) -> Rewriting {
        let mut s = Rewriting {
            is_confluent: None,
            maxeqns: 32767,
            tidyint: 100,
            max_exceeded: false,
            automaton: None,
            new_rules: Dict::default(),
            rules: Dict::default(),
            cache: vec![],
            changed: true,
        };
        let identity = free::identity();
        for r in relators {
            s.add_rule(r, &identity, false)
                .unwrap_or_else(|e| e.raise());
        }
        s.remove_redundancies();
        let mut alphabet = generators.to_vec();
        alphabet.extend(generators.iter().map(free::inv));
        s.automaton = Some(Automaton {
            name: format!("Reduction automaton for {text}"),
            alphabet,
            states: [(Name::Start, State::new('s', None))].into_iter().collect(),
        });
        // (the dict of the rules itself gets the inverse ones)
        let mut rules = std::mem::take(&mut s.rules);
        s.add_to_automaton(&mut rules);
        s.rules = rules;
        s
    }

    pub fn set_max(&mut self, n: usize) {
        if n > self.maxeqns {
            self.max_exceeded = false;
        }
        self.maxeqns = n;
        self.changed = true;
    }

    /// The property `is_confluent`.
    pub fn confluent(&mut self) -> Option<bool> {
        if self.is_confluent.is_none() {
            self.changed = true;
            self.is_confluent = self.make_confluent(true);
        }
        self.is_confluent
    }

    fn put_rule(&mut self, r1: &W, r2: &W) -> Result<(), TooMany> {
        if self.rules.len() + 1 > self.maxeqns {
            self.is_confluent = self.make_confluent(true);
            self.max_exceeded = true;
            return Err(TooMany);
        }
        self.rules.set(r1.clone(), r2.clone());
        if self.automaton.is_some() {
            self.new_rules.set(r1.clone(), r2.clone());
        }
        Ok(())
    }

    /// `add_rule(w1, w2, check)`: the left sides that are new.
    pub fn add_rule(&mut self, w1: &W, w2: &W, check: bool) -> Result<Vec<W>, TooMany> {
        let mut keys: Vec<W> = Vec::new();
        if w1 == w2 {
            return Ok(keys);
        }
        let (mut w1, mut w2) = if free::less(w1, w2) {
            (w2.clone(), w1.clone())
        } else {
            (w1.clone(), w2.clone())
        };
        if self.cache.iter().any(|p| p.0 == w1 && p.1 == w2) {
            return Ok(keys);
        }
        self.changed = true;
        self.cache.push((w1.clone(), w2.clone()));
        if self.cache.len() > CACHE {
            self.cache.remove(0);
        }
        let mut add = |w: W| {
            if !keys.contains(&w) {
                keys.push(w);
            }
        };
        let (mut s1, mut s2) = (w1.clone(), w2.clone());
        if len(&s1) - len(&s2) < 3 {
            if !self.rules.has(&s1) {
                add(s1.clone());
                if !check {
                    self.put_rule(&s1, &s2)?;
                }
            }
            let (i1, i2) = (free::inv(&s1), free::inv(&s2));
            if greater(&i2, &i1) && !self.rules.has(&i2) {
                add(i2.clone());
                if !check {
                    self.put_rule(&i2, &i1)?;
                }
            }
        }
        while len(&s1) - len(&s2) > -1 {
            let g = s1.item(len(&s1) - 1);
            s1 = s1.subword(0, len(&s1) - 1, true);
            s2 = free::mul(&s2, &free::inv(&g));
            let d = len(&s1) - len(&s2);
            if d < 0 {
                if !self.rules.has(&s2) {
                    if !check {
                        self.put_rule(&s2, &s1)?;
                    }
                    add(s2.clone());
                }
            } else if d < 3 {
                self.add_rule(&s1, &s2, check)?
                    .into_iter()
                    .for_each(&mut add);
            }
        }
        while len(&w1) - len(&w2) > -1 {
            let g = w1.item(0);
            w1 = w1.subword(1, len(&w1), true);
            w2 = free::mul(&free::inv(&g), &w2);
            let d = len(&w1) - len(&w2);
            if d < 0 {
                if !self.rules.has(&w2) {
                    if !check {
                        self.put_rule(&w2, &w1)?;
                    }
                    add(w2.clone());
                }
            } else if d < 3 {
                self.add_rule(&w1, &w2, check)?
                    .into_iter()
                    .for_each(&mut add);
            }
        }
        Ok(keys)
    }

    /// `_remove_redundancies(changes=True)`.
    pub fn remove_redundancies(&mut self) -> (Vec<W>, Vec<W>) {
        let (mut removed, mut added) = (Vec::new(), Vec::new());
        let rules: Vec<(W, W)> = self.rules.iter().cloned().collect();
        for (r, by) in &rules {
            let v = self.reduce(r, Some(r));
            let w = self.reduce(by, None);
            if v == *r {
                self.rules.set(v, w);
                continue;
            }
            if self.rules.remove(r).is_none() {
                raise(ErrorKind::KeyError, "a rule that is gone");
            }
            removed.push(r.clone());
            if greater(&v, &w) {
                added.push(v.clone());
                self.rules.set(v, w);
            } else if free::less(&v, &w) {
                added.push(w.clone());
                self.rules.set(w, v);
            }
        }
        (free::distinct(removed), free::distinct(added))
    }

    fn rule(&self, r: &W) -> W {
        match self.rules.get(r) {
            Some(w) => w.clone(),
            None => raise(ErrorKind::KeyError, "a word that is no rule"),
        }
    }

    /// `make_confluent(check)`.
    pub fn make_confluent(&mut self, check: bool) -> Option<bool> {
        if self.max_exceeded {
            return self.is_confluent;
        }
        let mut lhs: Vec<W> = self.rules.keys().cloned().collect();
        let mut added = 0;
        let mut i = 0;
        while i < lhs.len() {
            let r1 = lhs[i].clone();
            i += 1;
            let mut j = 0;
            while j < lhs.len() {
                let r2 = lhs[j].clone();
                j += 1;
                if r1 == r2 {
                    continue;
                }
                let mut all = overlaps(&r1, &r2);
                all.extend(overlaps(&free::inv(&r1), &r2));
                if all.is_empty() {
                    continue;
                }
                for w in &all {
                    let s = free::eliminate_word(w, &r1, &self.rule(&r1), false, true);
                    let s = self.reduce(&s, None);
                    let t = free::eliminate_word(w, &r2, &self.rule(&r2), false, true);
                    let t = self.reduce(&t, None);
                    if s == t {
                        continue;
                    }
                    if check {
                        return Some(false);
                    }
                    match self.add_rule(&t, &s, check) {
                        Ok(keys) => {
                            added += keys.len();
                            lhs.extend(keys);
                        }
                        Err(TooMany) => return self.is_confluent,
                    }
                }
                if added > self.tidyint && !check {
                    let (r, a) = self.remove_redundancies();
                    added = 0;
                    let place = |s: &W| {
                        (lhs.iter().position(|l| l == s))
                            .unwrap_or_else(|| raise(ErrorKind::ValueError, "is not in list"))
                    };
                    if let Some(first) = r.iter().map(place).min() {
                        i = first;
                    }
                    let gone: std::collections::HashSet<&W> = r.iter().collect();
                    lhs.retain(|l| !gone.contains(l));
                    lhs.extend(a);
                    if gone.contains(&r1) {
                        break;
                    }
                }
            }
        }
        self.is_confluent = Some(true);
        self.changed = true;
        if !check {
            self.remove_redundancies();
        }
        Some(true)
    }

    /// `reduce(word, exclude)`.
    pub fn reduce(&self, w: &W, exclude: Option<&W>) -> W {
        let rules: Vec<(&W, &W, bool)> = (self.rules.iter())
            .filter(|p| Some(&p.0) != exclude)
            .map(|(r, by)| (r, by, !greater(&free::inv(by), &free::inv(r))))
            .collect();
        let mut new = w.clone();
        loop {
            let mut again = false;
            for &(r, by, inverse) in &rules {
                let next = free::eliminate_word(&new, r, by, true, inverse);
                again |= next != new;
                new = next;
            }
            if !again {
                return new;
            }
        }
    }

    /// `_add_to_automaton(rules)`: the rules get their inverse ones.
    pub fn add_to_automaton(&mut self, rules: &mut Dict<W, W>) {
        let automaton = self.automaton.as_mut().expect("the automaton");
        let inverse: Vec<(W, W)> = (rules.iter())
            .map(|(r, by)| {
                let (k, v) = (free::inv(r), free::inv(by));
                if free::less(&v, &k) { (k, v) } else { (v, k) }
            })
            .collect();
        let inverse: Dict<W, W> = inverse.into_iter().collect();
        for (k, v) in inverse.iter() {
            rules.set(k.clone(), v.clone());
        }
        let mut alphabet: Vec<W> = Vec::new();
        let mut accept: Vec<W> = Vec::new();
        for (rule, by) in rules.iter() {
            let letters: Vec<W> = rule.letters().iter().map(|&c| free::letter(c)).collect();
            // (letter_form_elm makes new ones each time)
            alphabet.extend(rule.letters().iter().map(|&c| free::letter(c)));
            let mut prefix = letters[0].clone();
            for x in &letters[1..] {
                let name = Name::Word(prefix.clone());
                let next = free::mul(&prefix, x);
                if !automaton.states.has(&name) {
                    automaton.states.set(name, State::new('a', None));
                    accept.push(prefix);
                }
                prefix = next;
            }
            let name = Name::Word(rule.clone());
            if let Some(k) = accept.iter().position(|w| w == rule) {
                let state = automaton.states.get_mut(&name).expect("a state");
                state.kind = 'd';
                state.rh_rule = Some(by.clone());
                accept.remove(k);
            }
            if !automaton.states.has(&name) {
                let state = State::new('d', Some(by.clone()));
                automaton.states.set(name, state);
            }
        }
        let alphabet = free::distinct(alphabet);
        let states: Vec<(Name, char)> = (automaton.states.iter())
            .map(|(k, s)| (k.clone(), s.kind))
            .collect();
        for (name, kind) in &states {
            for letter in &alphabet {
                match name {
                    Name::Start if *kind == 's' => {
                        let to = Name::Word(letter.clone());
                        let to = if automaton.states.has(&to) {
                            to
                        } else {
                            Name::Start
                        };
                        automaton.connect(name, letter, to);
                    }
                    Name::Word(w) if *kind == 'a' => {
                        let to = automaton.longest_end(&free::mul(w, letter));
                        automaton.connect(name, letter, to);
                    }
                    _ => {}
                }
            }
        }
        if automaton.alphabet.len() != alphabet.len() {
            for w in &accept {
                for letter in automaton.alphabet.clone() {
                    let to = automaton.longest_end(&free::mul(w, &letter));
                    automaton.connect(&Name::Word(w.clone()), &letter, to);
                }
            }
        }
    }

    /// `reduce_using_automaton(word)`.
    pub fn reduce_using_automaton(&mut self, w: &W) -> W {
        if !self.new_rules.is_empty() {
            self.changed = true;
            let mut rules = std::mem::take(&mut self.new_rules);
            self.add_to_automaton(&mut rules);
        }
        let states = &self.automaton.as_ref().expect("the automaton").states;
        let mut w = w.clone();
        'word: loop {
            let mut state = states.get(&Name::Start).expect("the start");
            for (i, c) in w.letters().into_iter().enumerate() {
                let Some(name) = state.transitions.get(&free::letter(c)) else {
                    raise(ErrorKind::KeyError, "a letter without a transition");
                };
                state = states.get(name).expect("a state");
                if state.kind == 'd' {
                    let (Some(by), Name::Word(s)) = (&state.rh_rule, name) else {
                        raise(ErrorKind::KeyError, "a dead state without a rule");
                    };
                    let i = i as i64;
                    w = free::substituted_word(&w, i - len(s) + 1, i + 1, by);
                    continue 'word;
                }
            }
            return w;
        }
    }
}

/// The RuntimeError of a system with too many rules.
pub struct TooMany;

impl TooMany {
    pub fn raise(&self) -> ! {
        raise(ErrorKind::RuntimeError, "Too many rules were defined.")
    }
}

/// The words in which `r1` and `r2` overlap.
fn overlaps(r1: &W, r2: &W) -> Vec<W> {
    let (n1, n2) = (len(r1), len(r2));
    let mut out = Vec::new();
    for j in 1..n1 + n2 {
        let sub = |r: &W, a: i64, b: i64| r.subword(a, b, false);
        let b = sub(r2, j - n1, j);
        if sub(r1, n1 - j, n1 + n2 - j) == b {
            let a = free::mul(&sub(r1, 0, n1 - j), &sub(r2, 0, j - n1));
            let c = free::mul(&sub(r2, j, n2), &sub(r1, n1 + n2 - j, n1));
            out.push(free::product(&[&a, &b, &c]));
        }
    }
    out
}
