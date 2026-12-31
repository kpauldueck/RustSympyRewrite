//! Python's `textwrap`: `dedent` and `fill` with its default settings.

use super::*;
use crate::parsing::pyrepr::strip;

/// `string.whitespace` without what Unicode adds (`textwrap._whitespace`).
fn is_ws(c: char) -> bool {
    matches!(c, '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' ')
}

/// `\w`
fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// `[^\d\W]`
fn is_letter(c: char) -> bool {
    if !c.is_ascii() && c.is_numeric() {
        not_ported("textwrap of numeric characters past ASCII");
    }
    is_word(c) && !c.is_numeric()
}

/// `dedent(text)`.
pub fn dedent(text: &str) -> String {
    let blank = |l: &str| l.chars().all(|c| matches!(c, ' ' | '\t'));
    let lines: Vec<&str> = text
        .split('\n')
        .map(|l| if blank(l) { "" } else { l })
        .collect();
    let mut margin: Option<&str> = None;
    for line in lines.iter().filter(|l| !l.is_empty()) {
        let indent = &line[..line.len() - line.trim_start_matches([' ', '\t']).len()];
        margin = Some(match margin {
            None => indent,
            Some(m) => {
                let same = m.bytes().zip(indent.bytes()).take_while(|(x, y)| x == y);
                &m[..same.count()]
            }
        });
    }
    let margin = margin.unwrap_or("");
    let lines = lines.iter().map(|l| l.strip_prefix(margin).unwrap_or(l));
    lines.collect::<Vec<_>>().join("\n")
}

/// `text.expandtabs(8)`, then white space as spaces.
fn munge_whitespace(text: &str) -> Vec<char> {
    let mut out = Vec::new();
    let mut column = 0;
    for c in text.chars() {
        match c {
            '\t' => {
                let n = 8 - column % 8;
                out.extend(std::iter::repeat_n(' ', n));
                column += n;
            }
            c => {
                column = if matches!(c, '\n' | '\r') {
                    0
                } else {
                    column + 1
                };
                out.push(if is_ws(c) { ' ' } else { c });
            }
        }
    }
    out
}

/// `TextWrapper._split(text)`: `wordsep_re.split(text)`.
fn split(t: &[char]) -> Vec<Vec<char>> {
    let punct = |c: char| is_word(c) || "!\"'&.,?".contains(c);
    let at = |i: usize, f: &dyn Fn(char) -> bool| t.get(i).is_some_and(|c| f(*c));
    let before = |i: usize, n: usize, f: &dyn Fn(char) -> bool| i >= n && f(t[i - n]);
    let dash = |c: char| c == '-';
    // `(?<=wp) -{2,} (?=\w)` at i: where it ends
    let em_dash = |i: usize| -> Option<usize> {
        let n = t[i..].iter().take_while(|c| **c == '-').count();
        (before(i, 1, &punct) && n >= 2 && at(i + n, &is_word)).then_some(i + n)
    };
    let word_end = |start: usize| -> usize {
        let mut j = start + 1;
        loop {
            // a hyphenated word
            if at(j, &dash)
                && before(j, 1, &is_letter)
                && (before(j, 2, &is_letter) || before(j, 2, &dash) && before(j, 3, &is_letter))
                && at(j + 1, &is_letter)
                && (at(j + 2, &is_letter) || at(j + 2, &dash) && at(j + 3, &is_letter))
            {
                return j + 1;
            }
            // the end of a word, or an em-dash
            if j >= t.len() || is_ws(t[j]) || em_dash(j).is_some() {
                return j;
            }
            j += 1;
        }
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < t.len() {
        let end = if is_ws(t[i]) {
            i + t[i..].iter().take_while(|c| is_ws(**c)).count()
        } else {
            em_dash(i).unwrap_or_else(|| word_end(i))
        };
        out.push(t[i..end].to_vec());
        i = end;
    }
    out
}

/// `fill(text, width=width)`.
pub fn fill(text: &str, width: usize) -> String {
    fill_indented(text, width, 0)
}

/// `fill(text, width=width, subsequent_indent=' '*indent)`.
pub fn fill_indented(text: &str, width: usize, indent: usize) -> String {
    let full = width;
    if width == 0 {
        value_error("invalid width 0 (must be > 0)");
    }
    let blank = |c: &[char]| strip(&c.iter().collect::<String>()).is_empty();
    let mut lines: Vec<String> = Vec::new();
    let mut chunks = split(&munge_whitespace(text));
    chunks.reverse();
    while let Some(last) = chunks.last() {
        rsympy_num::limit::steps(last.len());
        let mut line: Vec<Vec<char>> = Vec::new();
        let mut len = 0;
        let indent = if lines.is_empty() { 0 } else { indent };
        let width = full - indent;
        if !lines.is_empty() && chunks.last().is_some_and(|c| blank(c)) {
            chunks.pop();
        }
        while let Some(c) = chunks.pop_if(|c| len + c.len() <= width) {
            len += c.len();
            line.push(c);
        }
        // _handle_long_word
        if let Some(chunk) = chunks.last_mut()
            && chunk.len() > width
            && width > len
        {
            let left = width - len;
            let mut end = left;
            if let Some(hyphen) = chunk[..left].iter().rposition(|c| *c == '-')
                && chunk[..hyphen].iter().any(|c| *c != '-')
            {
                end = hyphen + 1;
            }
            let rest = chunk.split_off(end);
            line.push(std::mem::replace(chunk, rest));
        }
        line.pop_if(|c| blank(c));
        if !line.is_empty() {
            let blank = std::iter::repeat_n(' ', indent);
            lines.push(blank.chain(line.into_iter().flatten()).collect());
        }
    }
    lines.join("\n")
}
