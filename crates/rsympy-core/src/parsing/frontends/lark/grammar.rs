//! Lark grammars that change SymPy's own (`LarkLaTeXParser(grammar_file=...)`).
//!
//! Lark compiles any grammar; rsympy has only SymPy's, compiled by Lark
//! itself (`generated_lark.rs`). So a grammar has to be SymPy's text with
//! lines `%override NAME: ...` behind it, each of which gives a terminal other
//! texts, or a rule one regular expression.

use rsympy_num::{HashMap, HashSet};

use super::Symbol;
use super::generated_lark::{GRAMMAR, ORIGINS, RULES, TERMINALS};
use super::regex::match_at;
use crate::error::not_ported;
use crate::parsing::pyrun::Regex;

/// What differs from SymPy's grammar.
#[derive(Default)]
pub(crate) struct Changes {
    /// the new patterns of terminals, by their index in `TERMINALS`
    patterns: HashMap<u16, Regex>,
    /// the rules that are gone, by their index in `RULES`
    gone: HashSet<u16>,
}

impl Changes {
    /// The changes that a grammar makes.
    pub(super) fn of(grammar: &str) -> Changes {
        let Some(more) = grammar.strip_prefix(GRAMMAR) else {
            not_ported("a Lark grammar that does not begin with SymPy's");
        };
        let mut changes = Changes::default();
        let mut names = HashSet::default();
        for line in more.lines().map(str::trim) {
            if line.is_empty() || line.starts_with("//") {
                continue;
            }
            let Some((name, body)) = line
                .strip_prefix("%override ")
                .and_then(|l| l.split_once(':'))
            else {
                not_ported(format!("this line of a Lark grammar: {line}"));
            };
            let name = name.trim();
            if !names.insert(name) {
                not_ported("a Lark grammar that overrides a name twice");
            }
            if name.chars().all(|c| c.is_ascii_uppercase() || c == '_') {
                changes.terminal(name, body);
            } else {
                changes.rule(name, body);
            }
        }
        if names.len() > 1 && names.iter().any(|n| mentioned(more, n)) {
            not_ported("overrides in a Lark grammar that use each other");
        }
        changes
    }

    fn terminal(&mut self, name: &str, body: &str) {
        let Some(at) = TERMINALS.iter().position(|t| t.name == name) else {
            not_ported(format!("%override of the terminal {name}"));
        };
        // (Lark puts the pattern of a terminal into those that name it)
        let terminals = GRAMMAR.lines().filter(|l| {
            let head = l.split(':').next().unwrap_or("");
            head != name && head.chars().all(|c| c.is_ascii_uppercase() || c == '_')
        });
        if terminals
            .filter_map(|l| l.split_once(':'))
            .any(|(_, l)| mentioned(l, name))
        {
            not_ported("%override of a terminal that is part of another");
        }
        // `TerminalTreeToPattern.expansions`: the longest first
        let mut texts = texts(body);
        texts.sort_by_key(|t| std::cmp::Reverse(t.chars().count()));
        let escape = |t: &String| {
            let one = |c: char| match c.is_ascii_punctuation() {
                true => format!("\\{c}"),
                false => c.to_string(),
            };
            t.chars().map(one).collect::<String>()
        };
        let pattern = texts.iter().map(escape).collect::<Vec<_>>().join("|");
        self.patterns.insert(at as u16, Regex::new(&pattern, 0));
    }

    /// A rule that is a regular expression alone: it gets the terminal of the
    /// one that its first alternative was.
    fn rule(&mut self, name: &str, body: &str) {
        let pattern = body
            .trim()
            .strip_prefix('/')
            .and_then(|b| b.strip_suffix('/'))
            .filter(|b| !b.replace("\\/", "").contains('/'));
        let (Some(origin), Some(pattern)) = (ORIGINS.iter().position(|o| *o == name), pattern)
        else {
            not_ported(format!("%override {name}:{body} in a Lark grammar"));
        };
        let of_name = |r: &usize| RULES[*r].origin as usize == origin;
        let rules: Vec<usize> = (0..RULES.len()).filter(of_name).collect();
        let first = match RULES[rules[0]].expansion {
            [Symbol::Terminal(t)] if TERMINALS[*t as usize].name.starts_with("__") => *t,
            _ => not_ported(format!("%override of the rule {name}")),
        };
        let uses = RULES.iter().flat_map(|r| r.expansion);
        if uses.filter(|s| **s == Symbol::Terminal(first)).count() != 1 {
            not_ported(format!("%override of the rule {name}"));
        }
        self.patterns.insert(first, Regex::new(pattern, 0));
        self.gone.extend(rules[1..].iter().map(|r| *r as u16));
    }

    pub(super) fn has(&self, rule: u16) -> bool {
        !self.gone.contains(&rule)
    }

    /// Where the terminal ends that starts at `at`. (`all` is `text` as a str.)
    pub(super) fn end(&self, terminal: u16, text: &[char], all: &str, at: usize) -> Option<usize> {
        match self.patterns.get(&terminal) {
            None => match_at(TERMINALS[terminal as usize].pattern, text, at),
            Some(own) => own.spans(all, at, 1)?[0].map(|(_, end)| end),
        }
    }
}

/// Whether `name` is a word of a line's right side.
fn mentioned(text: &str, name: &str) -> bool {
    let word = |c: char| c == '_' || c.is_alphanumeric();
    let bodies = text.lines().map(|l| match l.split_once(':') {
        Some((head, body)) if !head.contains('"') => body,
        _ => l,
    });
    let mut words = bodies.flat_map(|b| b.split(|c| !word(c)));
    words.any(|w| w == name)
}

/// The texts of `"a" | NAME | ...`.
fn texts(body: &str) -> Vec<String> {
    let mut out = vec![];
    for part in body.split(" | ").map(str::trim) {
        if let Some(text) = part.strip_prefix('"').and_then(|p| p.strip_suffix('"')) {
            let text = text.replace("\\\\", "\0");
            if text.is_empty() || text.contains(['\\', '"']) {
                not_ported(format!("{part} in a Lark grammar"));
            }
            out.push(text.replace('\0', "\\"));
            continue;
        }
        let body = GRAMMAR.lines().find_map(|l| {
            l.strip_prefix(part)
                .filter(|_| !part.is_empty())
                .and_then(|l| l.strip_prefix(':'))
        });
        match body {
            Some(body) if part.chars().all(|c| c.is_ascii_uppercase() || c == '_') => {
                out.extend(texts(body));
            }
            _ => not_ported(format!("{part} in a Lark grammar")),
        }
    }
    out
}
