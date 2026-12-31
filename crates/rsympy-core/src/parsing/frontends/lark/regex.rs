//! Python's `re` for the patterns of the generated tables: backtracking, the
//! first alternative that leads to a match wins.

use crate::generated_printing::PY_DECIMAL;
use crate::parsing::pyrepr::isspace;

/// A part of a regular expression.
#[derive(Debug)]
pub enum Node {
    /// These characters.
    Text(&'static str),
    /// `.`
    Any,
    /// `[...]`, or `[^...]` if the flag is set.
    Set(bool, &'static [Class]),
    /// `(a|b|...)`
    Either(&'static [&'static [Node]]),
    /// `a{min,max}`; the flag is false for `a{min,max}?`. The body never
    /// matches the empty string.
    Repeat(usize, usize, bool, &'static [Node]),
    /// `(?<!text)`
    NotAfter(&'static str),
}

/// A member of a character set.
#[derive(Debug)]
pub enum Class {
    Range(char, char),
    /// `\d`
    Digit,
    /// `\s`
    Space,
}

/// `c.isdecimal()`.
fn is_decimal(c: char) -> bool {
    let c = c as u32;
    let i = PY_DECIMAL.partition_point(|&(_, last)| last < c);
    PY_DECIMAL.get(i).is_some_and(|&(first, _)| first <= c)
}

impl Class {
    fn has(&self, c: char) -> bool {
        match *self {
            Class::Range(a, b) => (a..=b).contains(&c),
            Class::Digit => is_decimal(c),
            Class::Space => isspace(c),
        }
    }
}

/// The test of a node that matches one character.
fn one(node: &Node) -> Option<impl Fn(char) -> bool> {
    let node = match node {
        Node::Any | Node::Set(..) => node,
        Node::Text(t) if t.chars().count() == 1 => node,
        _ => return None,
    };
    Some(move |c| match node {
        Node::Set(negated, classes) => classes.iter().any(|k| k.has(c)) != *negated,
        Node::Text(t) => t.starts_with(c),
        _ => c != '\n',
    })
}

/// Matches `pattern` at `at` and then asks `then` about the end; goes back to
/// the next way to match until `then` agrees.
fn run(pattern: &[Node], text: &[char], at: usize, then: &mut dyn FnMut(usize) -> bool) -> bool {
    let Some((node, rest)) = pattern.split_first() else {
        return then(at);
    };
    match node {
        Node::Text(t) => {
            let end = at + t.chars().count();
            end <= text.len()
                && text[at..end].iter().copied().eq(t.chars())
                && run(rest, text, end, then)
        }
        Node::Any | Node::Set(..) => {
            text.get(at)
                .is_some_and(|&c| one(node).is_some_and(|is| is(c)))
                && run(rest, text, at + 1, then)
        }
        Node::NotAfter(t) => {
            let n = t.chars().count();
            let found = at >= n && text[at - n..at].iter().copied().eq(t.chars());
            !found && run(rest, text, at, then)
        }
        Node::Either(ways) => ways
            .iter()
            .any(|w| run(w, text, at, &mut |end| run(rest, text, end, then))),
        &Node::Repeat(min, max, greedy, body) => {
            let mut then = |end| run(rest, text, end, then);
            repeat((min, max, greedy), body, text, at, &mut then)
        }
    }
}

/// `body{min,max}` (greedy or not) and then `then`.
fn repeat(
    (min, max, greedy): (usize, usize, bool),
    body: &[Node],
    text: &[char],
    at: usize,
    then: &mut dyn FnMut(usize) -> bool,
) -> bool {
    // the usual case, without recursion
    if let [single] = body
        && let Some(is) = one(single)
    {
        let most = text[at..].iter().take(max).take_while(|&&c| is(c)).count();
        let mut counts = min..most + 1;
        return if greedy {
            counts.rev().any(|n| then(at + n))
        } else {
            counts.any(|n| then(at + n))
        };
    }
    let again = |then: &mut dyn FnMut(usize) -> bool| {
        let left = (min.saturating_sub(1), max.wrapping_sub(1), greedy);
        max > 0
            && run(body, text, at, &mut |end| {
                repeat(left, body, text, end, then)
            })
    };
    if min > 0 {
        again(then)
    } else if greedy {
        again(then) || then(at)
    } else {
        then(at) || again(then)
    }
}

/// `re.match` at `at`: where the match ends.
pub fn match_at(pattern: &[Node], text: &[char], at: usize) -> Option<usize> {
    let mut found = None;
    run(pattern, text, at, &mut |end| {
        found = Some(end);
        true
    });
    found
}

/// `re.finditer`: where each match starts, for a pattern that never matches
/// the empty string.
pub fn find_all(pattern: &[Node], text: &[char]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut at = 0;
    while at < text.len() {
        if let Some(end) = match_at(pattern, text, at) {
            starts.push(at);
            at = end;
        } else {
            at += 1;
        }
    }
    starts
}
