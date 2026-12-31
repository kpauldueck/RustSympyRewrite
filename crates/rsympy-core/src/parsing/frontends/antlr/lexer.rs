//! `antlr4.Lexer`, `atn.LexerATNSimulator` and `CommonTokenStream`.
//!
//! Tokens are read only when the parser asks for them, as in Python: whether
//! a lexer error comes before a parser error depends on it.

use rsympy_num::HashMap;
use std::rc::Rc;

use super::Syntax;
use super::atn::{Atn, EOF, Edge, LexerAction};
use super::contexts::{Contexts, CtxId, EMPTY};

const SKIP: i32 = -3;
const MORE: i32 = -2;
const MAX_CHAR: i32 = 0x10FFFF;

/// An error, and for a `mismatched input` the tokens expected instead
/// (`e.getExpectedTokens()`).
pub(super) type Report = (Syntax, Vec<i32>);

/// The error listeners raised: stop parsing.
pub(super) struct Abort;

/// `antlr4.Token.CommonToken`
#[derive(Clone, Debug)]
pub(super) struct Tok {
    pub kind: i32,
    pub text: String,
    pub channel: i32,
    pub start: isize,
    pub stop: isize,
    pub index: isize,
    pub line: usize,
    pub column: usize,
}

/// `LexerATNConfig`
#[derive(Clone, PartialEq, Eq, Hash)]
struct Config {
    state: usize,
    alt: usize,
    context: CtxId,
    /// `lexerActionExecutor`: indices into the actions.
    actions: Rc<Vec<usize>>,
    /// `passedThroughNonGreedyDecision`
    non_greedy: bool,
}

/// `DFAState`
struct Reached {
    configs: Rc<Vec<Config>>,
    /// The token type and actions if a rule ends here.
    accept: Option<(i32, Rc<Vec<usize>>)>,
    edges: HashMap<i32, Option<usize>>,
}

/// What the lexer has worked out so far, apart from any input
/// (`decisionToDFA`).
#[derive(Default)]
pub(super) struct LexerMemo {
    contexts: Contexts,
    reached: Vec<Reached>,
    ids: HashMap<Rc<Vec<Config>>, usize>,
    /// By mode.
    starts: HashMap<usize, usize>,
}

pub(super) struct Lexer {
    atn: &'static Atn,
    chars: Vec<char>,
    index: usize,
    line: usize,
    column: usize,
    mode: usize,
    mode_stack: Vec<usize>,
    hit_eof: bool,
    pub memo: LexerMemo,
}

impl Lexer {
    fn new(atn: &'static Atn, memo: LexerMemo, input: &str) -> Lexer {
        Lexer {
            atn,
            chars: input.chars().collect(),
            index: 0,
            line: 1,
            column: 0,
            mode: 0,
            mode_stack: Vec::new(),
            hit_eof: false,
            memo,
        }
    }

    fn la(&self) -> i32 {
        self.chars.get(self.index).map_or(EOF, |&c| c as i32)
    }

    /// `InputStream.getText(start, stop)`
    fn text(&self, start: usize, stop: usize) -> String {
        self.chars.iter().take(stop + 1).skip(start).collect()
    }

    /// `LexerATNSimulator.consume`
    fn consume(&mut self) {
        if self.chars[self.index] == '\n' {
            self.line += 1;
            self.column = 0;
        } else {
            self.column += 1;
        }
        self.index += 1;
    }

    /// `Lexer.nextToken()`. `report` is told of characters that start no
    /// token; they are left out.
    fn next(&mut self, report: &mut dyn FnMut(Report) -> Result<(), Abort>) -> Result<Tok, Abort> {
        'token: loop {
            if self.hit_eof {
                return Ok(Tok {
                    kind: EOF,
                    text: "<EOF>".to_string(),
                    channel: 0,
                    start: self.index as isize,
                    stop: self.index as isize - 1,
                    index: -1,
                    line: self.line,
                    column: self.column,
                });
            }
            let (start, line, column) = (self.index, self.line, self.column);
            let mut channel = 0;
            loop {
                rsympy_num::limit::tick();
                let mut kind = None;
                let found = match self.match_token() {
                    Some((token, actions)) => {
                        for &a in actions.iter() {
                            match self.atn.actions[a] {
                                LexerAction::Channel(c) => channel = c,
                                LexerAction::Mode(m) => self.mode = m,
                                LexerAction::More => kind = Some(MORE),
                                LexerAction::PopMode => {
                                    self.mode = self.mode_stack.pop().expect("a mode to go back to")
                                }
                                LexerAction::PushMode(m) => {
                                    self.mode_stack.push(self.mode);
                                    self.mode = m;
                                }
                                LexerAction::Skip => kind = Some(SKIP),
                                LexerAction::Type(t) => kind = Some(t),
                            }
                        }
                        token
                    }
                    None => {
                        let text = escape(&self.text(start, self.index));
                        let msg = format!("token recognition error at: '{text}'");
                        report((Syntax { line, column, msg }, Vec::new()))?;
                        if self.la() != EOF {
                            self.consume();
                        }
                        SKIP
                    }
                };
                if self.la() == EOF {
                    self.hit_eof = true;
                }
                match kind.unwrap_or(found) {
                    SKIP => continue 'token,
                    MORE => {}
                    kind => {
                        let (n, stop) = (self.chars.len() as isize, self.index as isize - 1);
                        let text = if (start as isize) < n && stop < n {
                            self.chars[start..self.index.max(start)].iter().collect()
                        } else {
                            "<EOF>".to_string()
                        };
                        return Ok(Tok {
                            kind,
                            text,
                            channel,
                            start: start as isize,
                            stop,
                            index: -1,
                            line,
                            column,
                        });
                    }
                }
            }
        }
    }

    /// `LexerATNSimulator.match`: the type of the longest token here and its
    /// actions, or `None` if there is none.
    fn match_token(&mut self) -> Option<(i32, Rc<Vec<usize>>)> {
        let start = self.index;
        let mut state = match self.memo.starts.get(&self.mode) {
            Some(&s) => s,
            None => {
                let configs = self.start_configs();
                let s = self.add_state(configs);
                self.memo.starts.insert(self.mode, s);
                s
            }
        };
        let mut accepted = None;
        let mut capture = |lexer: &Lexer, state: usize| {
            if let Some(a) = &lexer.memo.reached[state].accept {
                accepted = Some((a.clone(), lexer.index, lexer.line, lexer.column));
                return true;
            }
            false
        };
        capture(self, state);
        let mut c = self.la();
        loop {
            let target = match self.memo.reached[state].edges.get(&c) {
                Some(&t) => t,
                None => {
                    let reach = self.reach(state, c);
                    let t = (!reach.is_empty()).then(|| self.add_state(reach));
                    self.memo.reached[state].edges.insert(c, t);
                    t
                }
            };
            let Some(target) = target else { break };
            if c != EOF {
                self.consume();
            }
            if capture(self, target) && c == EOF {
                break;
            }
            c = self.la();
            state = target;
        }
        match accepted {
            Some((a, index, line, column)) => {
                (self.index, self.line, self.column) = (index, line, column);
                Some(a)
            }
            None if c == EOF && self.index == start => Some((EOF, Rc::default())),
            None => None,
        }
    }

    fn add_state(&mut self, configs: Vec<Config>) -> usize {
        let configs = Rc::new(configs);
        if let Some(&i) = self.memo.ids.get(&configs) {
            return i;
        }
        let accept = configs
            .iter()
            .find(|c| self.atn.states[c.state].is_stop())
            .map(|c| {
                let rule = self.atn.states[c.state].rule as usize;
                (self.atn.rule_token[rule], c.actions.clone())
            });
        self.memo.reached.push(Reached {
            configs: configs.clone(),
            accept,
            edges: HashMap::default(),
        });
        self.memo.ids.insert(configs, self.memo.reached.len() - 1);
        self.memo.reached.len() - 1
    }

    /// `computeStartState`
    fn start_configs(&mut self) -> Vec<Config> {
        let mut configs = Vec::new();
        let atn = self.atn;
        for (i, t) in atn.states[atn.modes[self.mode]]
            .transitions
            .iter()
            .enumerate()
        {
            let c = Config {
                state: t.target,
                alt: i + 1,
                context: EMPTY,
                actions: Rc::default(),
                non_greedy: false,
            };
            self.closure(c, &mut configs, false, false);
        }
        configs
    }

    /// `getReachableConfigSet`
    fn reach(&mut self, from: usize, symbol: i32) -> Vec<Config> {
        let atn = self.atn;
        let mut reach = Vec::new();
        let mut skip_alt = 0;
        for c in self.memo.reached[from].configs.clone().iter() {
            let reached_accept = c.alt == skip_alt;
            if reached_accept && c.non_greedy {
                continue;
            }
            for t in &atn.states[c.state].transitions {
                if atn.matches(t, symbol, 0, MAX_CHAR) {
                    let next = self.moved(c, t.target);
                    if self.closure(next, &mut reach, reached_accept, symbol == EOF) {
                        skip_alt = c.alt;
                    }
                }
            }
        }
        reach
    }

    /// `LexerATNConfig(state=target, config=c)`
    fn moved(&self, c: &Config, target: usize) -> Config {
        Config {
            state: target,
            non_greedy: c.non_greedy || self.atn.states[target].non_greedy,
            ..c.clone()
        }
    }

    fn closure(
        &mut self,
        c: Config,
        configs: &mut Vec<Config>,
        mut reached_accept: bool,
        eof_is_epsilon: bool,
    ) -> bool {
        rsympy_num::limit::tick();
        let atn = self.atn;
        let add = |configs: &mut Vec<Config>, c: Config| {
            if !configs.contains(&c) {
                configs.push(c);
            }
        };
        let state = &atn.states[c.state];
        if state.is_stop() {
            if c.context == EMPTY {
                add(configs, c);
                return true;
            }
            if self.memo.contexts.has_empty_path(c.context) {
                let mut c = self.moved(&c, c.state);
                c.context = EMPTY;
                add(configs, c);
                reached_accept = true;
            }
            for i in 0..self.memo.contexts.len(c.context) {
                if let Some((state, below)) = self.memo.contexts.path(c.context, i) {
                    let mut next = self.moved(&c, state);
                    next.context = below.expect("a stack that ends in EMPTY");
                    reached_accept = self.closure(next, configs, reached_accept, eof_is_epsilon);
                }
            }
            return reached_accept;
        }
        if !state.epsilon_only && (!reached_accept || !c.non_greedy) {
            add(configs, c.clone());
        }
        for t in &state.transitions {
            let mut next = self.moved(&c, t.target);
            match t.edge {
                Edge::Rule { follow, .. } => {
                    next.context = self.memo.contexts.push(Some(c.context), follow)
                }
                Edge::Action(a) if self.memo.contexts.has_empty_path(c.context) => {
                    let mut actions = (*c.actions).clone();
                    actions.push(a);
                    next.actions = Rc::new(actions);
                }
                Edge::Epsilon(_) | Edge::Action(_) => {}
                _ if eof_is_epsilon && atn.matches_eof(t) => {}
                _ => continue,
            }
            reached_accept = self.closure(next, configs, reached_accept, eof_is_epsilon);
        }
        reached_accept
    }
}

/// `escapeWSAndQuote` without the quotes, and `getErrorDisplay`.
pub(super) fn escape(s: &str) -> String {
    s.replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('\t', "\\t")
}

/// `CommonTokenStream`
pub(super) struct Stream {
    pub lexer: Lexer,
    pub tokens: Vec<Tok>,
    index: usize,
    fetched_eof: bool,
    pub reports: Vec<Report>,
    /// Stop at the first error.
    raise: bool,
}

impl Stream {
    pub fn new(atn: &'static Atn, memo: LexerMemo, input: &str, raise: bool) -> Stream {
        Stream {
            lexer: Lexer::new(atn, memo, input),
            tokens: Vec::new(),
            index: 0,
            fetched_eof: false,
            reports: Vec::new(),
            raise,
        }
    }

    /// `lazyInit`: read the first token.
    pub fn open(&mut self) -> Result<(), Abort> {
        self.sync(0)?;
        self.seek(0)
    }

    pub fn report(&mut self, r: Report) -> Result<(), Abort> {
        self.reports.push(r);
        if self.raise { Err(Abort) } else { Ok(()) }
    }

    pub fn index(&self) -> usize {
        self.index
    }

    /// Make sure that token `i` is read; whether there is one.
    fn sync(&mut self, i: usize) -> Result<bool, Abort> {
        while self.tokens.len() <= i {
            if self.fetched_eof {
                return Ok(false);
            }
            let (reports, raise) = (&mut self.reports, self.raise);
            let mut t = self.lexer.next(&mut |r| {
                reports.push(r);
                if raise { Err(Abort) } else { Ok(()) }
            })?;
            t.index = self.tokens.len() as isize;
            self.fetched_eof = t.kind == EOF;
            self.tokens.push(t);
        }
        Ok(true)
    }

    /// `nextTokenOnChannel(i, DEFAULT_CHANNEL)`
    fn on_channel(&mut self, mut i: usize) -> Result<usize, Abort> {
        if !self.sync(i)? {
            return Ok(self.tokens.len() - 1);
        }
        while self.tokens[i].channel != 0 && self.tokens[i].kind != EOF {
            i += 1;
            self.sync(i)?;
        }
        Ok(i)
    }

    pub fn seek(&mut self, i: usize) -> Result<(), Abort> {
        self.index = self.on_channel(i)?;
        Ok(())
    }

    pub fn consume(&mut self) -> Result<(), Abort> {
        if self.sync(self.index + 1)? {
            self.seek(self.index + 1)?;
        }
        Ok(())
    }

    /// `LT(k)`, k > 0: the index of that token.
    pub fn ahead(&mut self, k: usize) -> Result<usize, Abort> {
        let mut i = self.index;
        for _ in 1..k {
            if self.sync(i + 1)? {
                i = self.on_channel(i + 1)?;
            }
        }
        Ok(i)
    }

    /// `LA(1)`
    pub fn la(&self) -> i32 {
        self.tokens[self.index].kind
    }

    /// `LT(-1)`
    pub fn previous(&self) -> Option<usize> {
        (0..self.index).rev().find(|&i| self.tokens[i].channel == 0)
    }

    /// `getText(start, stop)`, which first reads the rest of the input.
    pub fn text(&mut self, start: usize, stop: usize) -> Result<String, Abort> {
        while self.sync(self.tokens.len())? {}
        Ok(self
            .tokens
            .iter()
            .take(stop + 1)
            .skip(start)
            .take_while(|t| t.kind != EOF)
            .map(|t| t.text.as_str())
            .collect())
    }
}
