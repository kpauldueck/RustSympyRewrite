//! `antlr4.Parser` with its `DefaultErrorStrategy`, running the generated
//! methods (`grammar::Op`).

use std::collections::HashMap;

use std::collections::BTreeSet;
use std::rc::Rc;

use super::atn::{
    Atn, BLOCK_START, EOF, EPSILON, PLUS_BLOCK_START, PLUS_LOOP_BACK, STAR_BLOCK_START,
    STAR_LOOP_BACK, STAR_LOOP_ENTRY,
};
use super::contexts::{Contexts, CtxId, EMPTY};
use super::grammar::{Grammar, Op};
use super::lexer::{Abort, LexerMemo, Report, Stream, Tok, escape};
use super::predict::Dfa;
use super::{Ctx, Node, Syntax, Token};
use crate::error::{ErrorKind, raise};

/// Python's recursion limit, less what is on its stack anyway. Every rule is
/// a Python call, and so is every step of `PredictionContextFromRuleContext`.
/// (Its predictions nest too, so in some places it gives up earlier.)
const MAX_DEPTH: usize = 990;

/// This many nested rules fit on any thread's stack.
const INLINE_DEPTH: usize = 150;

/// The stack for more, also in an unoptimised build. Only the pages used are
/// ever committed.
pub(super) const STACK_SIZE: usize = 256 << 20;

/// Why a rule did not run to its end.
pub(super) enum Stop {
    /// A listener raised, or this stack is too small.
    Abort,
    /// `RecognitionException`; boxed, because it goes through every `Result`.
    Recognition(Box<Recognition>),
}

impl From<Abort> for Stop {
    fn from(_: Abort) -> Stop {
        Stop::Abort
    }
}

pub(super) struct Recognition {
    kind: Exception,
    /// The index of `offendingToken`.
    offending: usize,
    /// `offendingState`
    state: i32,
    ctx: Option<usize>,
}

pub(super) enum Exception {
    /// With the index of `startToken`.
    NoViableAlt(usize),
    InputMismatch,
    /// With the precedence that was too low.
    FailedPredicate(i32),
}

enum Child {
    Ctx(usize),
    Token(Token),
    Error(Token),
}

/// `ParserRuleContext`
struct Context {
    rule: usize,
    label: &'static str,
    parent: Option<usize>,
    /// `invokingState`
    invoking: i32,
    start: Option<usize>,
    stop: Option<usize>,
    children: Vec<Child>,
    /// Fields such as `localctx.upper`: the child each one is.
    fields: Vec<(&'static str, usize)>,
}

/// What a grammar's predictions have worked out so far, apart from any input:
/// the `decisionsToDFA` and `sharedContextCache` of the generated classes.
#[derive(Default)]
pub(super) struct Memo {
    pub lexer: LexerMemo,
    pub contexts: Contexts,
    pub dfas: Vec<Dfa>,
}

pub(super) struct Parser {
    grammar: &'static Grammar,
    pub atn: &'static Atn,
    pub stream: Stream,
    pub contexts: Contexts,
    pub dfas: Vec<Dfa>,
    /// `nextTokenWithinRule` of each state.
    pub next: Vec<Option<Rc<BTreeSet<i32>>>>,
    state: i32,
    /// `self._ctx`
    pub ctx: Option<usize>,
    tree: Vec<Context>,
    precedences: Vec<i32>,
    depth: usize,
    /// Whether there is a stack of `STACK_SIZE`.
    roomy: bool,
    /// Whether it stopped because there is not.
    pub overflowed: bool,
    // DefaultErrorStrategy
    recovering: bool,
    last_error_index: Option<usize>,
    last_error_states: Vec<i32>,
}

fn too_deep() -> ! {
    raise(
        ErrorKind::RecursionError,
        "maximum recursion depth exceeded",
    )
}

/// The local variables of a generated method.
struct Frame {
    rule: usize,
    localctx: usize,
    parent: Option<usize>,
    parent_state: i32,
}

type Done = Result<(), Stop>;

impl Parser {
    pub fn new(
        grammar: &'static Grammar,
        lexer: &'static Atn,
        atn: &'static Atn,
        mut memo: Memo,
        input: &str,
        raise: bool,
        roomy: bool,
    ) -> Parser {
        memo.contexts.tallest = 0;
        memo.dfas.resize_with(atn.decisions.len(), Dfa::default);
        Parser {
            grammar,
            atn,
            stream: Stream::new(lexer, memo.lexer, input, raise),
            contexts: memo.contexts,
            dfas: memo.dfas,
            next: vec![None; atn.states.len()],
            state: -1,
            ctx: None,
            tree: Vec::new(),
            precedences: vec![0],
            depth: 0,
            roomy,
            overflowed: false,
            recovering: false,
            last_error_index: None,
            last_error_states: Vec::new(),
        }
    }

    /// Call the method of a rule from outside.
    pub fn run(&mut self, rule: usize) -> Result<Ctx, Abort> {
        self.stream.open()?;
        match self.rule(rule, 0) {
            Ok(c) => Ok(self.finish(c)),
            Err(_) => Err(Abort),
        }
    }

    /// What later parses can use.
    pub fn memo(self) -> (Vec<Report>, Memo) {
        let memo = Memo {
            lexer: self.stream.lexer.memo,
            contexts: self.contexts,
            dfas: self.dfas,
        };
        (self.stream.reports, memo)
    }

    /// `getPrecedence()`
    pub fn precedence(&self) -> i32 {
        *self.precedences.last().expect("one at least")
    }

    pub fn exception(&self, kind: Exception) -> Stop {
        Stop::Recognition(Box::new(Recognition {
            kind,
            offending: self.stream.index(),
            state: self.state,
            ctx: self.ctx,
        }))
    }

    fn current(&self) -> &Tok {
        &self.stream.tokens[self.stream.index()]
    }

    fn token(&self, t: &Tok) -> Token {
        let name = usize::try_from(t.kind)
            .ok()
            .and_then(|k| self.grammar.symbolic.get(k));
        Token {
            kind: t.kind,
            name: match name {
                Some(&n) if n != "<INVALID>" => n,
                _ if t.kind == EOF => "EOF",
                _ => "",
            },
            text: t.text.clone(),
            line: t.line,
            column: t.column,
            index: t.index,
            start: t.start,
            stop: t.stop,
        }
    }

    // -- contexts --

    fn new_context(
        &mut self,
        rule: usize,
        label: &'static str,
        parent: Option<usize>,
        invoking: i32,
    ) -> usize {
        self.tree.push(Context {
            rule,
            label,
            parent,
            invoking,
            start: None,
            stop: None,
            children: Vec::new(),
            fields: Vec::new(),
        });
        self.tree.len() - 1
    }

    fn here(&mut self) -> &mut Context {
        &mut self.tree[self.ctx.expect("inside a rule")]
    }

    /// The tree below a context. No recursion: `a + a + a + ...` is as deep
    /// as it is long.
    fn finish(&mut self, root: usize) -> Ctx {
        let mut order = vec![root];
        let mut at = 0;
        while let Some(&c) = order.get(at) {
            for x in &self.tree[c].children {
                if let Child::Ctx(c) = x {
                    order.push(*c);
                }
            }
            at += 1;
        }
        let mut done: HashMap<usize, Ctx> = HashMap::new();
        for i in order.into_iter().rev() {
            let children = std::mem::take(&mut self.tree[i].children);
            let children = children
                .into_iter()
                .map(|x| match x {
                    Child::Ctx(c) => Node::Ctx(done.remove(&c).expect("made before its parent")),
                    Child::Token(t) => Node::Token(t),
                    Child::Error(t) => Node::Error(t),
                })
                .collect();
            let c = &self.tree[i];
            let at = |i: Option<usize>| i.map(|i| self.token(&self.stream.tokens[i]));
            let c = Ctx {
                rule: self.grammar.rules[c.rule].name,
                label: c.label,
                children,
                start: at(c.start),
                stop: at(c.stop),
                fields: c.fields.clone(),
            };
            done.insert(i, c);
        }
        done.remove(&root).expect("the root")
    }

    /// Stop where a recursion as deep as `depth` rules would not fit.
    pub fn check_depth(&mut self, depth: usize) -> Done {
        if depth > MAX_DEPTH {
            too_deep();
        }
        if depth > INLINE_DEPTH && !self.roomy {
            self.overflowed = true;
            return Err(Stop::Abort);
        }
        Ok(())
    }

    // -- the generated methods --

    /// The method of a rule: `self.<rule>(precedence)`.
    fn rule(&mut self, index: usize, precedence: i32) -> Result<usize, Stop> {
        self.depth += 1;
        self.check_depth(self.depth)?;
        let rule = &self.grammar.rules[index];
        let (parent, parent_state) = (self.ctx, self.state);
        let localctx = self.new_context(index, rule.label, parent, parent_state);
        self.tree[localctx].start = Some(self.stream.index());
        self.state = rule.start;
        self.ctx = Some(localctx);
        if rule.recursive {
            self.precedences.push(precedence);
        } else if let Some(p) = parent {
            self.tree[p].children.push(Child::Ctx(localctx));
        }
        let mut frame = Frame {
            rule: index,
            localctx,
            parent,
            parent_state,
        };
        match self.block(rule.body, &mut frame) {
            Err(Stop::Recognition(e)) => {
                self.report_error(&e)?;
                self.recover()?;
            }
            r => r?,
        }
        let previous = self.stream.previous();
        self.here().stop = previous;
        let done = self.ctx.expect("inside a rule");
        if rule.recursive {
            // `unrollRecursionContexts(_parentctx)`
            self.precedences.pop();
            self.tree[done].parent = parent;
            self.ctx = parent;
            if let Some(p) = parent {
                self.tree[p].children.push(Child::Ctx(done));
            }
        } else {
            // `exitRule()`
            self.state = self.tree[done].invoking;
            self.ctx = self.tree[done].parent;
        }
        self.depth -= 1;
        Ok(done)
    }

    fn block(&mut self, ops: &'static [Op], f: &mut Frame) -> Done {
        for op in ops {
            self.op(op, f)?;
        }
        Ok(())
    }

    fn op(&mut self, op: &'static Op, f: &mut Frame) -> Done {
        match *op {
            Op::State(n) => self.state = n,
            Op::Sync => self.sync()?,
            Op::Match(t) => self.match_token(t)?,
            Op::MatchSet(ts) => {
                if ts.contains(&self.stream.la()) {
                    self.end_error();
                    self.consume()?;
                } else {
                    self.recover_inline()?;
                }
            }
            Op::Call(rule, precedence) => drop(self.rule(rule, precedence)?),
            Op::Field(name, op) => {
                self.op(op, f)?;
                let c = &mut self.tree[f.localctx];
                c.fields.push((name, c.children.len() - 1));
            }
            Op::OuterAlt => {
                if self.ctx != Some(f.localctx) {
                    if let Some(p) = self.here().parent {
                        self.tree[p].children.pop();
                        self.tree[p].children.push(Child::Ctx(f.localctx));
                    }
                    self.ctx = Some(f.localctx);
                }
            }
            Op::Relabel(label) => {
                // `copyFrom` takes only the error nodes along
                let old = &mut self.tree[f.localctx];
                let children = std::mem::take(&mut old.children);
                let (parent, invoking) = (old.parent, old.invoking);
                let (start, stop) = (old.start, old.stop);
                let new = self.new_context(f.rule, label, parent, invoking);
                let c = &mut self.tree[new];
                (c.start, c.stop) = (start, stop);
                c.children = children;
                c.children.retain(|x| matches!(x, Child::Error(_)));
                f.localctx = new;
            }
            Op::SetCtx => self.ctx = Some(f.localctx),
            Op::Stop => {
                let previous = self.stream.previous();
                self.here().stop = previous;
            }
            Op::Push(label) => {
                f.localctx = self.new_context(f.rule, label, f.parent, f.parent_state);
                let start_state = self.grammar.rules[f.rule].start;
                let stop = self.stream.previous();
                let previous = self.ctx.expect("inside a rule");
                let p = &mut self.tree[previous];
                p.parent = Some(f.localctx);
                p.invoking = start_state;
                p.stop = stop;
                let start = p.start;
                let c = &mut self.tree[f.localctx];
                c.start = start;
                c.children.push(Child::Ctx(previous));
                self.ctx = Some(f.localctx);
            }
            Op::PrecPred(p) => {
                if p < self.precedence() {
                    return Err(self.exception(Exception::FailedPredicate(p)));
                }
            }
            Op::Switch(rows, strict) => {
                let t = self.stream.la();
                match rows.iter().find(|r| r.0.contains(&t)) {
                    Some(r) => self.block(r.1, f)?,
                    None if strict => {
                        return Err(self.exception(Exception::NoViableAlt(self.stream.index())));
                    }
                    None => {}
                }
            }
            Op::If(ts, body) => {
                if ts.contains(&self.stream.la()) {
                    self.block(body, f)?;
                }
            }
            Op::While(ts, body) => {
                while ts.contains(&self.stream.la()) {
                    self.block(body, f)?;
                }
            }
            Op::DoWhile(ts, body) => loop {
                self.block(body, f)?;
                if !ts.contains(&self.stream.la()) {
                    break;
                }
            },
            Op::Predict(decision, rows) => {
                let alt = self.predict(decision)?;
                if let Some(r) = rows.iter().find(|r| r.0 == alt) {
                    self.block(r.1, f)?;
                }
            }
            Op::Loop {
                decision,
                leave,
                at_least_once,
                body,
                tail,
            } => {
                let mut alt = if at_least_once {
                    1
                } else {
                    self.predict(decision)?
                };
                while alt != leave && alt != 0 {
                    if alt == 1 {
                        self.block(body, f)?;
                    } else if at_least_once {
                        return Err(self.exception(Exception::NoViableAlt(self.stream.index())));
                    }
                    self.block(tail, f)?;
                    alt = self.predict(decision)?;
                }
            }
        }
        Ok(())
    }

    /// `Parser.match(ttype)`
    fn match_token(&mut self, kind: i32) -> Done {
        if self.stream.la() == kind {
            self.end_error();
            self.consume()?;
        } else if let Some(missing) = self.recover_inline()? {
            self.here().children.push(Child::Error(missing));
        }
        Ok(())
    }

    /// `Parser.consume()`
    fn consume(&mut self) -> Done {
        let t = self.token(self.current());
        if t.kind != EOF {
            self.stream.consume()?;
        }
        let node = if self.recovering {
            Child::Error(t)
        } else {
            Child::Token(t)
        };
        self.here().children.push(node);
        Ok(())
    }

    // -- DefaultErrorStrategy --

    /// `endErrorCondition`, also as `reportMatch`.
    fn end_error(&mut self) {
        self.recovering = false;
        self.last_error_states.clear();
        self.last_error_index = None;
    }

    fn report(&mut self, msg: String, offending: usize, expected: Vec<i32>) -> Done {
        let t = &self.stream.tokens[offending];
        let (line, column) = (t.line, t.column);
        let report: Report = (Syntax { line, column, msg }, expected);
        Ok(self.stream.report(report)?)
    }

    /// `reportError`
    fn report_error(&mut self, e: &Recognition) -> Done {
        if self.recovering {
            return Ok(());
        }
        self.recovering = true;
        match e.kind {
            Exception::NoViableAlt(start) => {
                let input = if self.stream.tokens[start].kind == EOF {
                    "<EOF>".to_string()
                } else {
                    self.stream.text(start, e.offending)?
                };
                let msg = format!("no viable alternative at input '{}'", escape(&input));
                self.report(msg, e.offending, Vec::new())
            }
            Exception::InputMismatch => {
                let expected = self.expected_from(e.state, e.ctx);
                let msg = format!(
                    "mismatched input {} expecting {}",
                    self.display(e.offending),
                    self.names(&expected)
                );
                self.report(msg, e.offending, expected.iter().copied().collect())
            }
            Exception::FailedPredicate(p) => {
                let rule = self.here().rule;
                let rule = self.grammar.rules[rule].name;
                let msg =
                    format!("rule {rule} failed predicate: {{self.precpred(self._ctx, {p})}}?");
                self.report(msg, e.offending, Vec::new())
            }
        }
    }

    /// `recover`
    fn recover(&mut self) -> Done {
        if self.last_error_index == Some(self.stream.index())
            && self.last_error_states.contains(&self.state)
        {
            // no token went by since the last error here: skip one
            self.consume()?;
        }
        self.last_error_index = Some(self.stream.index());
        self.last_error_states.push(self.state);
        let follow = self.recovery_set();
        self.consume_until(&follow)
    }

    /// `sync`: whether the next token fits, before a decision.
    fn sync(&mut self) -> Done {
        if self.recovering {
            return Ok(());
        }
        let s = self.state as usize;
        let next = self.next_tokens(s);
        if next.contains(&self.stream.la()) || next.contains(&EPSILON) {
            return Ok(());
        }
        match self.atn.states[s].kind {
            BLOCK_START | STAR_BLOCK_START | PLUS_BLOCK_START | STAR_LOOP_ENTRY => {
                if self.delete_token()? {
                    Ok(())
                } else {
                    Err(self.exception(Exception::InputMismatch))
                }
            }
            PLUS_LOOP_BACK | STAR_LOOP_BACK => {
                self.report_unwanted()?;
                // Python adds the recovery set to the set that `nextTokens`
                // keeps for this state (without EPSILON it is the same object)
                let mut follow = self.next_tokens(s);
                let recovery = self.recovery_set();
                Rc::make_mut(&mut follow).extend(recovery);
                self.next[s] = Some(follow.clone());
                self.consume_until(&follow)
            }
            _ => Ok(()),
        }
    }

    /// `reportUnwantedToken`
    fn report_unwanted(&mut self) -> Done {
        if self.recovering {
            return Ok(());
        }
        self.recovering = true;
        let at = self.stream.index();
        let expected = self.expected();
        let msg = format!(
            "extraneous input {} expecting {}",
            self.display(at),
            self.names(&expected)
        );
        self.report(msg, at, Vec::new())
    }

    /// `reportMissingToken`
    fn report_missing(&mut self) -> Done {
        if self.recovering {
            return Ok(());
        }
        self.recovering = true;
        let at = self.stream.index();
        let expected = self.expected();
        let msg = format!("missing {} at {}", self.names(&expected), self.display(at));
        self.report(msg, at, Vec::new())
    }

    /// `recoverInline`: the token made up for a missing one, or `None` if an
    /// extra one was dropped and the one after it taken.
    fn recover_inline(&mut self) -> Result<Option<Token>, Stop> {
        if self.delete_token()? {
            self.consume()?;
            return Ok(None);
        }
        // `singleTokenInsertion`
        let after = self.atn.states[self.state as usize].transitions[0].target;
        let context = self.context_of(self.ctx);
        if self.look(after, Some(context)).contains(&self.stream.la()) {
            self.report_missing()?;
            return self.missing_token().map(Some);
        }
        Err(self.exception(Exception::InputMismatch))
    }

    /// `singleTokenDeletion`
    fn delete_token(&mut self) -> Result<bool, Stop> {
        let second = self.stream.ahead(2)?;
        let second = self.stream.tokens[second].kind;
        if !self.expected().contains(&second) {
            return Ok(false);
        }
        self.report_unwanted()?;
        self.consume()?;
        self.end_error();
        Ok(true)
    }

    /// `getMissingSymbol`
    fn missing_token(&mut self) -> Result<Token, Stop> {
        let kind = self.expected().first().copied().unwrap_or(0);
        let text = if kind == EOF {
            "<missing EOF>".to_string()
        } else {
            let k = kind as usize;
            // Python's lists have "<INVALID>" where Java's have null, so the
            // symbolic name is only used past the end of the literal ones
            let name = self.grammar.literal.get(k).or(self.grammar.symbolic.get(k));
            format!("<missing {}>", name.copied().unwrap_or("None"))
        };
        let mut at = self.stream.index();
        if self.current().kind == EOF {
            at = self.stream.previous().unwrap_or(at);
        }
        let t = &self.stream.tokens[at];
        Ok(self.token(&Tok {
            kind,
            text,
            channel: 0,
            start: -1,
            stop: -1,
            index: -1,
            line: t.line,
            column: t.column,
        }))
    }

    /// `getErrorRecoverySet`
    fn recovery_set(&mut self) -> BTreeSet<i32> {
        let mut out = BTreeSet::new();
        let mut ctx = self.ctx;
        while let Some(c) = ctx.map(|c| &self.tree[c]).filter(|c| c.invoking >= 0) {
            ctx = c.parent;
            let follow = self.follow(c.invoking);
            out.extend(self.next_tokens(follow).iter().copied());
        }
        out.remove(&EPSILON);
        out
    }

    /// The state after the rule that `state` calls.
    fn follow(&self, state: i32) -> usize {
        match self.atn.states[state as usize].transitions[0].edge {
            super::atn::Edge::Rule { follow, .. } => follow,
            _ => unreachable!("a state that calls a rule"),
        }
    }

    fn consume_until(&mut self, set: &BTreeSet<i32>) -> Done {
        while self.stream.la() != EOF && !set.contains(&self.stream.la()) {
            self.consume()?;
        }
        Ok(())
    }

    /// `getExpectedTokens()`
    fn expected(&mut self) -> BTreeSet<i32> {
        self.expected_from(self.state, self.ctx)
    }

    /// `ATN.getExpectedTokens(stateNumber, ctx)`
    fn expected_from(&mut self, state: i32, mut ctx: Option<usize>) -> BTreeSet<i32> {
        let mut following = self.next_tokens(state as usize);
        let mut out = (*following).clone();
        while following.contains(&EPSILON) {
            out.remove(&EPSILON);
            let Some(c) = ctx.map(|c| &self.tree[c]).filter(|c| c.invoking >= 0) else {
                out.insert(EOF);
                break;
            };
            ctx = c.parent;
            let follow = self.follow(c.invoking);
            following = self.next_tokens(follow);
            out.extend(following.iter().copied());
        }
        out
    }

    /// `PredictionContextFromRuleContext`
    pub fn context_of(&mut self, ctx: Option<usize>) -> CtxId {
        let mut states = Vec::new();
        let mut ctx = ctx.map(|c| &self.tree[c]);
        while let Some(c) = ctx {
            let Some(parent) = c.parent else { break };
            states.push(self.follow(c.invoking));
            ctx = Some(&self.tree[parent]);
        }
        if self.depth + states.len() > MAX_DEPTH {
            too_deep();
        }
        let mut out = EMPTY;
        for s in states.into_iter().rev() {
            out = self.contexts.push(Some(out), s);
        }
        out
    }

    /// `getTokenErrorDisplay`
    fn display(&self, at: usize) -> String {
        format!("'{}'", escape(&self.stream.tokens[at].text))
    }

    /// `IntervalSet.toString(literalNames, symbolicNames)`
    fn names(&self, set: &BTreeSet<i32>) -> String {
        let name = |&t: &i32| {
            let k = t as usize;
            match self.grammar.literal.get(k) {
                _ if t == EOF => "<EOF>",
                Some(&n) if n != "<INVALID>" => n,
                _ => self.grammar.symbolic.get(k).copied().unwrap_or("<UNKNOWN>"),
            }
        };
        let names = set.iter().map(name).collect::<Vec<_>>().join(", ");
        if set.len() == 1 {
            names
        } else {
            format!("{{{names}}}")
        }
    }
}
