//! A small ANTLR 4.11: the parts of the `antlr4` Python runtime that SymPy's
//! LaTeX and Autolev parsers use, with the same trees and error messages.
//!
//! [`parse`] runs a grammar's lexer ([`lexer`]) and one of its parser rules
//! ([`parser`], [`predict`]). The grammars are tables that
//! `oracle/gen_tables_antlr.py` takes from SymPy's generated Python code.

mod atn;
mod contexts;
mod generated_antlr;
mod grammar;
mod lexer;
mod parser;
mod predict;

use std::cell::Cell;
use std::sync::OnceLock;

use crate::error::{ErrorKind, SympyError, SympyResult};
use atn::Atn;
use grammar::Grammar;
use lexer::Report;
use parser::{Memo, Parser, STACK_SIZE};

/// `antlr4.Token`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    /// `type`; -1 at the end of the input.
    pub kind: i32,
    /// The symbolic name (`"ID"`, `"EOF"`), or "" for a token that is only
    /// written literally in the grammar.
    pub name: &'static str,
    pub text: String,
    pub line: usize,
    pub column: usize,
    /// `tokenIndex`; -1 for a token that the parser made up.
    pub index: isize,
    /// The first and last character of it in the input.
    pub start: isize,
    pub stop: isize,
}

/// `ParserRuleContext`: a rule and what it matched.
#[derive(Clone, Debug)]
pub struct Ctx {
    /// The rule's name.
    pub rule: &'static str,
    /// The name of its class without "Context": the label of the alternative
    /// (`"VecAssign"`), or the rule's own (`"Expr"`, `"Func_normal"`).
    pub label: &'static str,
    pub children: Vec<Node>,
    pub start: Option<Token>,
    /// `None` if nothing was matched at the start of the input.
    pub stop: Option<Token>,
    fields: Vec<(&'static str, usize)>,
}

/// A child in the tree.
#[derive(Clone, Debug)]
pub enum Node {
    Ctx(Ctx),
    /// `TerminalNode`
    Token(Token),
    /// `ErrorNode`, which is a `TerminalNode` too.
    Error(Token),
}

/// One call of the error listeners' `syntaxError`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Syntax {
    pub line: usize,
    pub column: usize,
    pub msg: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Language {
    Latex,
    Autolev,
}

impl Ctx {
    /// `getText()`: the text of all tokens in it.
    pub fn text(&self) -> String {
        self.children.iter().map(Node::text).collect()
    }

    /// `getChildCount()`
    pub fn child_count(&self) -> usize {
        self.children.len()
    }

    /// `getChild(i)`
    pub fn child(&self, i: usize) -> Option<&Node> {
        self.children.get(i)
    }

    /// `ctx.<rule>(i)`
    pub fn ctx(&self, rule: &str, i: usize) -> Option<&Ctx> {
        self.contexts(rule).nth(i)
    }

    /// `ctx.<rule>()` of a rule that can occur more than once.
    pub fn ctxs(&self, rule: &str) -> Vec<&Ctx> {
        self.contexts(rule).collect()
    }

    fn contexts<'a>(&'a self, rule: &str) -> impl Iterator<Item = &'a Ctx> {
        self.children.iter().filter_map(move |c| match c {
            Node::Ctx(c) if c.rule == rule => Some(c),
            _ => None,
        })
    }

    /// `ctx.<TOKEN>(i)`, error nodes included.
    pub fn token(&self, name: &str, i: usize) -> Option<&Token> {
        self.children
            .iter()
            .filter_map(|c| match c {
                Node::Token(t) | Node::Error(t) if t.name == name => Some(t),
                _ => None,
            })
            .nth(i)
    }

    /// `ctx.<field>` of an element that the grammar names (`upper=expr`).
    pub fn field(&self, name: &str) -> Option<&Node> {
        let f = self.fields.iter().rev().find(|f| f.0 == name)?;
        self.children.get(f.1)
    }

    /// `toStringTree(recog=parser)`
    pub fn to_string_tree(&self) -> String {
        if self.children.is_empty() {
            return self.rule.to_string();
        }
        let children: Vec<String> = self
            .children
            .iter()
            .map(|c| match c {
                Node::Ctx(c) => c.to_string_tree(),
                Node::Token(t) | Node::Error(t) => lexer::escape(&t.text),
            })
            .collect();
        format!("({} {})", self.rule, children.join(" "))
    }
}

impl Node {
    /// `getText()`
    pub fn text(&self) -> String {
        match self {
            Node::Ctx(c) => c.text(),
            Node::Token(t) | Node::Error(t) => t.text.clone(),
        }
    }
}

impl Language {
    fn grammar(self) -> &'static Grammar {
        match self {
            Language::Latex => &generated_antlr::LATEX,
            Language::Autolev => &generated_antlr::AUTOLEV,
        }
    }

    /// The networks of its lexer and parser.
    fn networks(self) -> &'static (Atn, Atn) {
        static LATEX: OnceLock<(Atn, Atn)> = OnceLock::new();
        static AUTOLEV: OnceLock<(Atn, Atn)> = OnceLock::new();
        let cell = match self {
            Language::Latex => &LATEX,
            Language::Autolev => &AUTOLEV,
        };
        cell.get_or_init(|| {
            let g = self.grammar();
            (Atn::read(g.lexer), Atn::read(g.parser))
        })
    }

    fn rule(self, name: &str) -> SympyResult<usize> {
        let rules = self.grammar().rules;
        rules
            .iter()
            .position(|r| r.name == name)
            .ok_or_else(|| SympyError {
                kind: ErrorKind::AttributeError,
                message: format!("no parser rule '{name}'"),
            })
    }

    /// `parser.<rule>()`, or `None` if a listener raised, and the errors.
    fn run(self, rule: usize, input: &str, raise: bool) -> Outcome {
        self.run_here(rule, input, raise, false).unwrap_or_else(|| {
            let thread = std::thread::Builder::new().stack_size(STACK_SIZE);
            let limits = rsympy_num::limit::here();
            let run = || {
                limits.hold();
                self.run_here(rule, input, raise, true)
                    .expect("room enough")
            };
            let done = std::thread::scope(|scope| {
                let thread = thread.spawn_scoped(scope, run);
                thread.expect("cannot start the parser thread").join()
            });
            done.unwrap_or_else(|error| std::panic::resume_unwind(error))
        })
    }

    /// The same, or `None` if the input nests too deeply for a stack that is
    /// not `roomy`.
    fn run_here(self, rule: usize, input: &str, raise: bool, roomy: bool) -> Option<Outcome> {
        let (lexer, parser) = self.networks();
        let cell = match self {
            Language::Latex => &LATEX_MEMO,
            Language::Autolev => &AUTOLEV_MEMO,
        };
        let memo = cell.take();
        let mut p = Parser::new(self.grammar(), lexer, parser, memo, input, raise, roomy);
        let tree = p.run(rule).ok();
        let overflowed = p.overflowed;
        let (reports, memo) = p.memo();
        if memo.contexts.count() < MAX_MEMO {
            cell.set(memo);
        }
        (!overflowed).then_some((tree, reports))
    }
}

type Outcome = (Option<Ctx>, Vec<Report>);

/// Start again when the memo holds this many stacks.
const MAX_MEMO: usize = 100_000;

thread_local! {
    static LATEX_MEMO: Cell<Memo> = Cell::default();
    static AUTOLEV_MEMO: Cell<Memo> = Cell::default();
}

/// `parser.<rule>()` on the tokens of `input`, with the errors the runtime
/// reports on the way (its console listener prints them) and recovers from.
///
/// The answer does not depend on earlier calls. In Python error recovery
/// changes sets that the parser class keeps (see `Parser::sync`), so SymPy
/// can recover differently after it has parsed other wrong input.
pub fn parse(lang: Language, rule: &str, input: &str) -> SympyResult<(Ctx, Vec<Syntax>)> {
    let rule = lang.rule(rule)?;
    let (tree, reports) = lang.run(rule, input, false);
    let tree = tree.expect("only a listener that raises stops the parser");
    Ok((tree, reports.into_iter().map(|r| r.0).collect()))
}

/// The same with an error listener that raises: the first error, and for
/// "mismatched input" the token types expected (`e.getExpectedTokens()`).
pub(crate) fn parse_or_first_error(
    lang: Language,
    rule: &str,
    input: &str,
) -> Result<Ctx, (Syntax, Vec<i32>)> {
    let rule = lang.rule(rule).expect("a rule of the grammar");
    let (tree, mut reports) = lang.run(rule, input, true);
    tree.ok_or_else(|| reports.pop().expect("what the listener raised"))
}

/// `parser.literalNames[kind]` with Python's index -1, or `None` past the end.
pub(crate) fn literal_name(lang: Language, kind: i32) -> Option<&'static str> {
    let names = lang.grammar().literal;
    if kind < 0 {
        names.last().copied()
    } else {
        names.get(kind as usize).copied()
    }
}
