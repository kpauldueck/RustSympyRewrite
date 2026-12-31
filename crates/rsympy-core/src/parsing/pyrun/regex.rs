//! Python's `re`, as far as code around SymPy uses it: a backtracking matcher.
//!
//! The classes `Pattern` and `Match` are Python code ([`SOURCE`]); they ask
//! `re._spans`, which is [`spans`].

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval;
use crate::parsing::pyobj::Obj;

pub(super) static SOURCE: &str = "
import re
class Match:
    def __init__(self, re, string, spans, names):
        self.re, self.string, self._spans, self._names = re, string, spans, names

    def _index(self, group):
        if isinstance(group, str):
            if group not in self._names:
                raise IndexError('no such group')
            return self._names[group]
        if not 0 <= group < len(self._spans):
            raise IndexError('no such group')
        return group

    def span(self, group=0):
        return self._spans[self._index(group)]

    def start(self, group=0):
        return self.span(group)[0]

    def end(self, group=0):
        return self.span(group)[1]

    def _text(self, group, default=None):
        a, b = self.span(group)
        return default if a < 0 else self.string[a:b]

    def group(self, *groups):
        if len(groups) == 0:
            return self._text(0)
        if len(groups) == 1:
            return self._text(groups[0])
        return tuple([self._text(g) for g in groups])

    def __getitem__(self, group):
        return self._text(group)

    def groups(self, default=None):
        return tuple([self._text(i, default) for i in range(1, len(self._spans))])

    def groupdict(self, default=None):
        return {n: self._text(i, default) for n, i in self._names.items()}

    @property
    def lastindex(self):
        # the group that was closed last: where two end alike the outer one
        found = None
        for i in range(1, len(self._spans)):
            a, b = self._spans[i]
            if found is not None and a == b == self._spans[found][1]:
                raise NotImplementedError('which of two groups ended last')
            if a >= 0 and (found is None or b > self._spans[found][1] or a >= self._spans[found][1]):
                found = i
        return found

    @property
    def lastgroup(self):
        for n, i in self._names.items():
            if i == self.lastindex:
                return n

    def __repr__(self):
        return '<re.Match object; span=%r, match=%r>' % (self.span(), self.group())

class Pattern:
    def __init__(self, pattern, flags):
        self.pattern, self.flags = pattern, flags
        self.groupindex, self.groups = re._names(pattern, flags)

    def _at(self, string, pos, mode):
        spans = re._spans(self.pattern, self.flags, string, pos, mode)
        return None if spans is None else Match(self, string, spans, self.groupindex)

    def search(self, string, pos=0):
        return self._at(string, pos, 0)

    def match(self, string, pos=0):
        return self._at(string, pos, 1)

    def fullmatch(self, string, pos=0):
        return self._at(string, pos, 2)

    def finditer(self, string):
        found = re._all(self.pattern, self.flags, string)
        return iter([Match(self, string, spans, self.groupindex) for spans in found])

    def findall(self, string):
        return re._findall(self.pattern, self.flags, string)

    def sub(self, repl, string, count=0):
        if isinstance(repl, str):
            return re._sub(self.pattern, self.flags, repl, string, count)
        out, last, done = '', 0, 0
        for m in self.finditer(string):
            if count and done == count:
                break
            out += string[last:m.start()]
            out += repl(m)
            last, done = m.end(), done + 1
        return out + string[last:]

    def split(self, string, maxsplit=0):
        out, last, done = [], 0, 0
        for m in self.finditer(string):
            if maxsplit and done == maxsplit:
                break
            out.append(string[last:m.start()])
            out.extend(m.groups())
            last, done = m.end(), done + 1
        out.append(string[last:])
        return out

    def __repr__(self):
        return 're.compile(%r)' % self.pattern

def escape(pattern):
    special = '()[]{}?*+-|^$\\\\.&~# \\t\\n\\r\\v\\f'
    return ''.join('\\\\' + c if c in special else c for c in pattern)

def compile(pattern, flags=0):
    return pattern if isinstance(pattern, Pattern) else Pattern(pattern, re._flag(flags))

def search(pattern, string, flags=0):
    return compile(pattern, flags).search(string)

def match(pattern, string, flags=0):
    return compile(pattern, flags).match(string)

def fullmatch(pattern, string, flags=0):
    return compile(pattern, flags).fullmatch(string)

def finditer(pattern, string, flags=0):
    return compile(pattern, flags).finditer(string)

def findall(pattern, string, flags=0):
    return compile(pattern, flags).findall(string)

def sub(pattern, repl, string, count=0, flags=0):
    return compile(pattern, flags).sub(repl, string, count)

def split(pattern, string, maxsplit=0, flags=0):
    return compile(pattern, flags).split(string, maxsplit)
";

const IGNORECASE: i64 = 2;
const MULTILINE: i64 = 8;
const DOTALL: i64 = 16;
const VERBOSE: i64 = 64;
const UNICODE: i64 = 32;

/// Part of a set of characters.
#[derive(Clone, Debug)]
enum Item {
    Range(char, char),
    /// `\d`, `\w` or `\s`; whether it is the capital letter's.
    Class(char, bool),
}

#[derive(Clone, Debug)]
enum Node {
    Char(char),
    Any,
    Set(Vec<Item>, bool),
    /// `^`, `$`, `\A`, `\Z`, `\b`, `\B`
    At(char),
    Group(Option<usize>, Box<Node>),
    Back(usize),
    /// `(?=...)`, `(?!...)`
    Ahead(Box<Node>, bool),
    /// `(?<=...)`, `(?<!...)`
    Behind(Box<Node>, bool),
    Repeat(Box<Node>, usize, usize, bool),
    Seq(Vec<Node>),
    Or(Vec<Node>),
}

pub(in crate::parsing) struct Regex {
    root: Node,
    pub groups: usize,
    pub names: Vec<(String, usize)>,
    flags: i64,
}

struct Reader<'a> {
    text: &'a [char],
    at: usize,
    groups: usize,
    names: Vec<(String, usize)>,
    flags: i64,
}

fn wrong(why: &str) -> ! {
    raise(ErrorKind::ValueError, format!("re.error: {why}"))
}

impl Reader<'_> {
    fn peek(&self) -> Option<char> {
        self.text.get(self.at).copied()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek();
        self.at += usize::from(c.is_some());
        c
    }

    fn eat(&mut self, text: &str) -> bool {
        let there = (text.chars().enumerate()).all(|(i, c)| self.text.get(self.at + i) == Some(&c));
        if there {
            self.at += text.chars().count();
        }
        there
    }

    fn until(&mut self, end: char) -> String {
        let mut out = String::new();
        loop {
            match self.next() {
                Some(c) if c == end => return out,
                Some(c) => out.push(c),
                None => wrong("missing end of a name"),
            }
        }
    }

    fn either(&mut self) -> Node {
        let mut many = vec![self.sequence()];
        while self.eat("|") {
            many.push(self.sequence());
        }
        match many.len() {
            1 => many.pop().expect("one"),
            _ => Node::Or(many),
        }
    }

    fn sequence(&mut self) -> Node {
        let mut out = vec![];
        loop {
            if self.flags & VERBOSE != 0 {
                match self.peek() {
                    Some(c) if c.is_whitespace() => {
                        self.at += 1;
                        continue;
                    }
                    Some('#') => {
                        while self.next().is_some_and(|c| c != '\n') {}
                        continue;
                    }
                    _ => {}
                }
            }
            match self.peek() {
                None | Some('|' | ')') => return Node::Seq(out),
                Some(_) => {}
            }
            if let Some(atom) = self.atom() {
                out.push(self.repeated(atom));
            }
        }
    }

    fn repeated(&mut self, mut atom: Node) -> Node {
        loop {
            let start = self.at;
            let (low, high) = match self.next() {
                Some('*') => (0, usize::MAX),
                Some('+') => (1, usize::MAX),
                Some('?') => (0, 1),
                Some('{') => match self.bounds() {
                    Some(b) => b,
                    None => {
                        self.at = start;
                        return atom;
                    }
                },
                _ => {
                    self.at = start;
                    return atom;
                }
            };
            if self.eat("+") {
                not_ported("a possessive quantifier of re");
            }
            let lazy = self.eat("?");
            atom = Node::Repeat(Box::new(atom), low, high, !lazy);
        }
    }

    /// `m,n}`; `None` if the brace stands for itself.
    fn bounds(&mut self) -> Option<(usize, usize)> {
        let end = self.text[self.at..].iter().position(|c| *c == '}')?;
        let inside: String = self.text[self.at..self.at + end].iter().collect();
        let number = |t: &str, or: usize| match t {
            "" => Some(or),
            t => t.parse().ok(),
        };
        let bounds = match inside.split_once(',') {
            None => inside.parse().ok().map(|n| (n, n))?,
            Some((a, b)) => (number(a, 0)?, number(b, usize::MAX)?),
        };
        self.at += end + 1;
        Some(bounds)
    }

    fn atom(&mut self) -> Option<Node> {
        Some(match self.next().expect("there is one") {
            '.' => Node::Any,
            '^' => Node::At('^'),
            '$' => Node::At('$'),
            '[' => self.set(),
            '(' => return self.group(),
            '\\' => match self.next() {
                None => wrong("bad escape (end of pattern)"),
                Some(c @ ('A' | 'Z' | 'b' | 'B')) => Node::At(c),
                Some(c @ '1'..='9') => {
                    let mut n = c as usize - '0' as usize;
                    if let Some(d) = self.peek().and_then(|d| d.to_digit(10)) {
                        self.at += 1;
                        n = n * 10 + d as usize;
                    }
                    Node::Back(n)
                }
                Some(c) => match self.escape(c) {
                    Item::Range(a, _) => Node::Char(a),
                    class => Node::Set(vec![class], false),
                },
            },
            c @ ('*' | '+' | '?') => wrong(&format!("nothing to repeat: {c}")),
            c => Node::Char(c),
        })
    }

    fn escape(&mut self, c: char) -> Item {
        let mut code = |n: usize| {
            let digits: String = self.text.iter().skip(self.at).take(n).collect();
            self.at += n;
            match u32::from_str_radix(&digits, 16)
                .ok()
                .and_then(char::from_u32)
            {
                Some(c) => c,
                None => wrong("incomplete escape"),
            }
        };
        let c = match c {
            'd' | 'w' | 's' => return Item::Class(c, false),
            'D' | 'W' | 'S' => return Item::Class(c.to_ascii_lowercase(), true),
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            'f' => '\u{c}',
            'v' => '\u{b}',
            'a' => '\u{7}',
            '0' => '\0',
            'x' => code(2),
            'u' => code(4),
            'U' => code(8),
            c if c.is_ascii_alphanumeric() => wrong(&format!("bad escape \\{c}")),
            c => c,
        };
        Item::Range(c, c)
    }

    fn set(&mut self) -> Node {
        let not = self.eat("^");
        let mut items = vec![];
        loop {
            let one = |r: &mut Self, c: char| match c {
                '\\' => match r.next() {
                    Some('b') => Item::Range('\u{8}', '\u{8}'),
                    Some(c) => r.escape(c),
                    None => wrong("unterminated character set"),
                },
                c => Item::Range(c, c),
            };
            let first = match self.next() {
                None => wrong("unterminated character set"),
                Some(']') if !items.is_empty() => return Node::Set(items, not),
                Some(c) => one(self, c),
            };
            let ranged =
                self.peek() == Some('-') && self.text.get(self.at + 1).is_some_and(|c| *c != ']');
            if let (true, Item::Range(a, _)) = (ranged, &first) {
                self.at += 1;
                let c = self.next().expect("just seen");
                match one(self, c) {
                    Item::Range(b, _) if *a <= b => items.push(Item::Range(*a, b)),
                    _ => wrong("bad character range"),
                }
            } else {
                items.push(first);
            }
        }
    }

    fn group(&mut self) -> Option<Node> {
        let mut number = None;
        let mut around: Option<(bool, bool)> = None;
        if self.eat("?") {
            if self.eat("P<") {
                self.groups += 1;
                number = Some(self.groups);
                let name = self.until('>');
                self.names.push((name, self.groups));
            } else if self.eat("P=") {
                let name = self.until(')');
                return match self.names.iter().find(|(n, _)| *n == name) {
                    Some((_, i)) => Some(Node::Back(*i)),
                    None => wrong(&format!("unknown group name '{name}'")),
                };
            } else if self.eat("#") {
                self.until(')');
                return None;
            } else if self.eat("=") {
                around = Some((true, true));
            } else if self.eat("!") {
                around = Some((true, false));
            } else if self.eat("<=") {
                around = Some((false, true));
            } else if self.eat("<!") {
                around = Some((false, false));
            } else if !self.eat(":") {
                let start = self.at;
                while let Some(c) = self.next() {
                    self.flags |= match c {
                        'i' => IGNORECASE,
                        'm' => MULTILINE,
                        's' => DOTALL,
                        'x' => VERBOSE,
                        'u' => UNICODE,
                        ')' if start == 2 => return None,
                        _ => not_ported("this group of re"),
                    };
                }
            }
        } else {
            self.groups += 1;
            number = Some(self.groups);
        }
        let inside = Box::new(self.either());
        if !self.eat(")") {
            wrong("missing ), unterminated subpattern");
        }
        Some(match around {
            None => Node::Group(number, inside),
            Some((true, yes)) => Node::Ahead(inside, yes),
            Some((false, yes)) => Node::Behind(inside, yes),
        })
    }
}

/// The number of characters that `n` matches, if it is always the same.
fn width(n: &Node) -> Option<usize> {
    Some(match n {
        Node::Char(_) | Node::Any | Node::Set(..) => 1,
        Node::At(_) | Node::Ahead(..) | Node::Behind(..) => 0,
        Node::Group(_, n) => width(n)?,
        Node::Back(_) => return None,
        Node::Repeat(n, a, b, _) if a == b => width(n)? * a,
        Node::Repeat(..) => return None,
        Node::Seq(v) => v.iter().map(width).sum::<Option<usize>>()?,
        Node::Or(v) => {
            let first = width(&v[0])?;
            v.iter().all(|n| width(n) == Some(first)).then_some(first)?
        }
    })
}

type Spans = Vec<Option<(usize, usize)>>;

/// The text, and what to do with a place that was reached.
struct Matcher<'a> {
    text: &'a [char],
    flags: i64,
}

type Then<'t> = &'t mut dyn FnMut(usize, &mut Spans) -> bool;

impl Matcher<'_> {
    fn same(&self, a: char, b: char) -> bool {
        a == b || self.flags & IGNORECASE != 0 && a.to_lowercase().eq(b.to_lowercase())
    }

    fn within(&self, items: &[Item], c: char) -> bool {
        let one = |c: char| {
            items.iter().any(|i| match i {
                Item::Range(a, b) => (*a..=*b).contains(&c),
                Item::Class('d', not) => c.is_numeric() != *not,
                Item::Class('w', not) => word(c) != *not,
                Item::Class(_, not) => c.is_whitespace() != *not,
            })
        };
        one(c)
            || self.flags & IGNORECASE != 0
                && (c.to_lowercase().any(one) || c.to_uppercase().any(one))
    }

    fn at(&self, what: char, i: usize) -> bool {
        let n = self.text.len();
        let many = self.flags & MULTILINE != 0;
        let edge = || {
            let left = i > 0 && word(self.text[i - 1]);
            left != (i < n && word(self.text[i]))
        };
        match what {
            '^' => i == 0 || many && self.text[i - 1] == '\n',
            'A' => i == 0,
            '$' => i == n || self.text[i] == '\n' && (many || i + 1 == n),
            'Z' => i == n,
            'b' => edge(),
            _ => !edge(),
        }
    }

    /// Whether `node` matches at `i` so that `then` takes the rest.
    fn go(&self, node: &Node, i: usize, spans: &mut Spans, then: Then) -> bool {
        rsympy_num::limit::tick();
        // (Python's own does this without recursion)
        if crate::stack::is_full() {
            not_ported("a pattern that repeats a group so often");
        }
        let next = self.text.get(i).copied();
        match node {
            Node::Char(c) => next.is_some_and(|n| self.same(*c, n)) && then(i + 1, spans),
            Node::Any => {
                next.is_some_and(|n| n != '\n' || self.flags & DOTALL != 0) && then(i + 1, spans)
            }
            Node::Set(items, not) => {
                next.is_some_and(|n| self.within(items, n) != *not) && then(i + 1, spans)
            }
            Node::At(what) => self.at(*what, i) && then(i, spans),
            Node::Seq(v) => self.all(v, i, spans, then),
            Node::Or(v) => v.iter().any(|n| self.go(n, i, spans, then)),
            Node::Group(None, n) => self.go(n, i, spans, then),
            Node::Group(Some(k), n) => {
                let before = spans[*k];
                let found = self.go(n, i, spans, &mut |j, spans| {
                    let inside = spans[*k];
                    spans[*k] = Some((i, j));
                    let ok = then(j, spans);
                    if !ok {
                        spans[*k] = inside;
                    }
                    ok
                });
                if !found {
                    spans[*k] = before;
                }
                found
            }
            Node::Back(k) => {
                let Some(Some((a, b))) = spans.get(*k).copied() else {
                    return false;
                };
                let end = i + (b - a);
                end <= self.text.len()
                    && (a..b)
                        .zip(i..end)
                        .all(|(p, q)| self.same(self.text[p], self.text[q]))
                    && then(end, spans)
            }
            Node::Ahead(n, yes) => {
                let mut inner = spans.clone();
                let found = self.go(n, i, &mut inner, &mut |_, _| true);
                if found && *yes {
                    *spans = inner;
                }
                found == *yes && then(i, spans)
            }
            Node::Behind(n, yes) => {
                let Some(w) = width(n) else {
                    wrong("look-behind requires fixed-width pattern");
                };
                let found = i >= w && self.go(n, i - w, spans, &mut |_, _| true);
                found == *yes && then(i, spans)
            }
            Node::Repeat(n, low, high, greedy) => {
                self.repeat(n, (*low, *high, *greedy), i, spans, then)
            }
        }
    }

    fn all(&self, v: &[Node], i: usize, spans: &mut Spans, then: Then) -> bool {
        match v {
            [] => then(i, spans),
            [first, rest @ ..] => self.go(first, i, spans, &mut |j, spans| {
                self.all(rest, j, spans, then)
            }),
        }
    }

    fn repeat(
        &self,
        n: &Node,
        (low, high, greedy): (usize, usize, bool),
        i: usize,
        spans: &mut Spans,
        then: Then,
    ) -> bool {
        if matches!(n, Node::Char(_) | Node::Any | Node::Set(..)) {
            // (each is one character: no need to go down for each)
            let most = high.min(self.text.len() - i);
            let fits = |k: &usize| self.go(n, i + k, &mut vec![], &mut |_, _| true);
            if greedy {
                let end = (0..most).take_while(fits).count();
                return low <= end && (low..=end).rev().any(|k| then(i + k, spans));
            }
            let mut k = 0;
            loop {
                if k >= low && then(i + k, spans) {
                    return true;
                }
                if k == most || !fits(&k) {
                    return false;
                }
                k += 1;
            }
        }
        if low == 0 && !greedy && then(i, spans) {
            return true;
        }
        let less = (low.saturating_sub(1), high.saturating_sub(1), greedy);
        let more = high > 0
            && self.go(n, i, spans, &mut |j, spans| {
                (j > i || low > 0) && self.repeat(n, less, j, spans, then)
            });
        more || low == 0 && greedy && then(i, spans)
    }
}

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

impl Regex {
    pub fn new(pattern: &str, flags: i64) -> Regex {
        if flags & !(IGNORECASE | MULTILINE | DOTALL | VERBOSE | UNICODE) != 0 {
            not_ported("this flag of re");
        }
        let text: Vec<char> = pattern.chars().collect();
        let mut r = Reader {
            text: &text,
            at: 0,
            groups: 0,
            names: vec![],
            flags,
        };
        let root = r.either();
        if r.at < text.len() {
            wrong("unbalanced parenthesis");
        }
        Regex {
            root,
            groups: r.groups,
            names: r.names,
            flags: r.flags,
        }
    }

    /// The first match from `from` on, and its groups. `mode` 1 is for one
    /// that begins there, 2 for one that takes all of the rest too.
    pub fn spans(&self, text: &str, from: usize, mode: i64) -> Option<Spans> {
        let text: Vec<char> = text.chars().collect();
        self.spans_of(&text, from, mode)
    }

    fn spans_of(&self, text: &[char], from: usize, mode: i64) -> Option<Spans> {
        self.next(text, from, mode, false)
    }

    /// `not_empty`: an empty match at `from` does not count.
    fn next(&self, text: &[char], from: usize, mode: i64, not_empty: bool) -> Option<Spans> {
        let m = Matcher {
            text,
            flags: self.flags,
        };
        let last = if mode == 0 { text.len() } else { from };
        (from..=last).find_map(|start| {
            let mut spans = vec![None; self.groups + 1];
            let mut end = 0;
            let found = start <= text.len()
                && m.go(&self.root, start, &mut spans, &mut |j, _| {
                    end = j;
                    (mode != 2 || j == text.len()) && !(not_empty && start == from && j == from)
                });
            spans[0] = Some((start, end));
            found.then_some(spans)
        })
    }
}

/// The patterns and the text of the last searches: a loop asks for the same
/// ones again and again.
#[derive(Default)]
struct Last {
    /// The last one used is the last.
    regexes: Vec<(Rc<str>, i64, Rc<Regex>)>,
    text: Option<(Rc<str>, Rc<[char]>)>,
}

/// How many patterns are kept.
const KEPT: usize = 16;

thread_local! {
    static LAST: RefCell<Last> = RefCell::default();
}

/// Forgets the last search, whose text can be large.
pub(super) fn forget() {
    LAST.take();
}

impl Last {
    fn regex(&mut self, pattern: &Rc<str>, flags: i64) -> Rc<Regex> {
        let known = |(p, f, _): &(Rc<str>, i64, Rc<Regex>)| *f == flags && p == pattern;
        let found = match self.regexes.iter().position(known) {
            Some(i) => self.regexes.remove(i),
            None => {
                if self.regexes.len() == KEPT {
                    self.regexes.remove(0);
                }
                (pattern.clone(), flags, Rc::new(Regex::new(pattern, flags)))
            }
        };
        let regex = found.2.clone();
        self.regexes.push(found);
        regex
    }

    fn text(&mut self, text: &Rc<str>) -> Rc<[char]> {
        match &self.text {
            Some((t, chars)) if Rc::ptr_eq(t, text) => chars.clone(),
            _ => {
                let chars: Rc<[char]> = text.chars().collect();
                self.text = Some((text.clone(), chars.clone()));
                chars
            }
        }
    }
}

/// The compiled pattern and the characters of the text.
fn ready(pattern: &Rc<str>, flags: i64, text: &Rc<str>) -> (Rc<Regex>, Rc<[char]>) {
    LAST.with_borrow_mut(|last| (last.regex(pattern, flags), last.text(text)))
}

/// All matches one after the other, at most `most`, as `finditer` gives them:
/// after an empty one the next is not an empty one at the same place.
fn all(regex: &Regex, text: &[char], most: usize) -> Vec<Spans> {
    let mut found: Vec<Spans> = Vec::new();
    let (mut pos, mut was_empty) = (0, false);
    while found.len() < most {
        let Some(m) = regex.next(text, pos, 0, was_empty) else {
            break;
        };
        let (start, end) = m[0].expect("a match has a place");
        (pos, was_empty) = (end, start == end);
        found.push(m);
    }
    found
}

/// The text of a group; empty if it took no part.
fn part(text: &[char], span: Option<(usize, usize)>) -> String {
    span.map_or(String::new(), |(a, b)| text[a..b].iter().collect())
}

/// `re.findall(pattern, text, flags)`.
fn findall(pattern: &Rc<str>, flags: i64, text: &Rc<str>) -> Obj {
    let (regex, text) = ready(pattern, flags, text);
    let item = |m: Spans| match &m[..] {
        [one] | [_, one] => Obj::str(&part(&text, *one)),
        m => Obj::tuple(m[1..].iter().map(|s| Obj::str(&part(&text, *s))).collect()),
    };
    Obj::list(
        all(&regex, &text, usize::MAX)
            .into_iter()
            .map(item)
            .collect(),
    )
}

/// `re.sub(pattern, repl, text, count, flags)` of a `str` to put in.
fn sub(pattern: &Rc<str>, flags: i64, repl: &str, text: &Rc<str>, count: i64) -> Obj {
    let (regex, chars) = ready(pattern, flags, text);
    let most = usize::try_from(count).ok().filter(|n| *n > 0);
    let found = all(&regex, &chars, most.unwrap_or(usize::MAX));
    if found.is_empty() {
        return Obj::Str(text.clone());
    }
    let (mut out, mut last) = (String::new(), 0);
    for m in found {
        let (start, end) = m[0].expect("a match has a place");
        out.extend(&chars[last..start]);
        if repl.contains('\\') {
            let groups: Vec<String> = m[1..].iter().map(|s| part(&chars, *s)).collect();
            out.push_str(&expand(repl, &part(&chars, m[0]), &groups));
        } else {
            out.push_str(repl);
        }
        last = end;
    }
    out.extend(&chars[last..]);
    Obj::str(&out)
}

/// `re.<name>(*args)` for the calls that need no object of a class.
pub(super) fn direct(name: &str, args: &[Obj]) -> Option<Obj> {
    match (name, args) {
        ("findall", [Obj::Str(p), Obj::Str(t)]) => Some(findall(p, 0, t)),
        ("sub", [Obj::Str(p), Obj::Str(r), Obj::Str(t)]) => Some(sub(p, 0, r, t, 0)),
        _ => None,
    }
}

/// The places of a match as Python's `Match.span` gives them.
fn places(spans: Spans) -> Obj {
    let int = |n: usize| Obj::Int(Int::from(n as i64));
    let pair = |s: Option<(usize, usize)>| match s {
        Some((a, b)) => Obj::tuple(vec![int(a), int(b)]),
        None => Obj::tuple(vec![Obj::Int(Int::from(-1)), Obj::Int(Int::from(-1))]),
    };
    Obj::list(spans.into_iter().map(pair).collect())
}

/// `re._flag(flags)` and the others that [`SOURCE`] calls.
pub(super) fn call(name: &str, args: &[Obj]) -> Option<Obj> {
    let int = |n: usize| Obj::Int(Int::from(n as i64));
    let number = |o: &Obj| match o {
        Obj::Int(i) => i.as_i64(),
        Obj::Entry(e) => Some(match e.target.strip_prefix("re.RegexFlag.")? {
            "NOFLAG" => 0,
            "IGNORECASE" => IGNORECASE,
            "MULTILINE" => MULTILINE,
            "DOTALL" => DOTALL,
            "VERBOSE" => VERBOSE,
            "UNICODE" => UNICODE,
            _ => not_ported("this flag of re"),
        }),
        _ => None,
    };
    Some(match (name, args) {
        ("_flag", [f]) => Obj::Int(Int::from(number(f)?)),
        ("_names", [Obj::Str(p), f]) => {
            let r = Regex::new(p, number(f)?);
            let names = r.names.iter().map(|(n, i)| (Obj::str(n), int(*i)));
            Obj::tuple(vec![eval::new_dict(names.collect()), int(r.groups)])
        }
        ("_spans", [Obj::Str(p), f, Obj::Str(t), at, mode]) => {
            let from = usize::try_from(number(at)?).unwrap_or(0);
            let (f, mode) = (number(f)?, number(mode)?);
            let (regex, text) = ready(p, f, t);
            (regex.spans_of(&text, from, mode)).map_or(Obj::None, places)
        }
        ("_all", [Obj::Str(p), f, Obj::Str(t)]) => {
            let (regex, text) = ready(p, number(f)?, t);
            let found = all(&regex, &text, usize::MAX);
            Obj::list(found.into_iter().map(places).collect())
        }
        ("_findall", [Obj::Str(p), f, Obj::Str(t)]) => findall(p, number(f)?, t),
        ("_sub", [Obj::Str(p), f, Obj::Str(r), Obj::Str(t), n]) => {
            sub(p, number(f)?, r, t, number(n)?)
        }
        _ => return None,
    })
}

/// `m.expand(template)`.
pub(super) fn expand(template: &str, whole: &str, groups: &[String]) -> String {
    let mut out = String::new();
    let mut c = template.chars().peekable();
    while let Some(x) = c.next() {
        if x != '\\' {
            out.push(x);
            continue;
        }
        let number = match c.next() {
            Some('g') => {
                let name: String = c.by_ref().skip(1).take_while(|c| *c != '>').collect();
                match name.parse::<usize>() {
                    Ok(n) => n,
                    Err(_) => not_ported("a group's name in what re.sub puts in"),
                }
            }
            Some(d) if d.is_ascii_digit() => d as usize - '0' as usize,
            Some('n') => {
                out.push('\n');
                continue;
            }
            Some('t') => {
                out.push('\t');
                continue;
            }
            Some('\\') => {
                out.push('\\');
                continue;
            }
            _ => wrong("bad escape"),
        };
        match number {
            0 => out.push_str(whole),
            n => match groups.get(n - 1) {
                Some(g) => out.push_str(g),
                None => wrong("invalid group reference"),
            },
        }
    }
    out
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    fn found(pattern: &str, flags: i64, text: &str) -> Option<Spans> {
        Regex::new(pattern, flags).spans(text, 0, 0)
    }

    pub(crate) fn as_python() {
        assert_eq!(found("a+?b", 0, "xaab"), Some(vec![Some((1, 4))]));
        assert_eq!(
            found(r"(\d+)(\.)?\d*[eE]-?\d+", 0, "x 12.5e-3"),
            Some(vec![Some((2, 9)), Some((2, 4)), Some((4, 5))])
        );
        assert_eq!(found(r"\d+\.\d*(?!\d*d)", 0, "1.50d0"), None);
        assert_eq!(
            found(r"^class (\w*)\s*\(", MULTILINE, "x\nclass A(B):"),
            Some(vec![Some((2, 10)), Some((8, 9))])
        );
        assert_eq!(
            found("(a|ab)(c|bcd)(d*)", 0, "abcd"),
            Some(vec![Some((0, 4)), Some((0, 1)), Some((1, 4)), Some((4, 4))])
        );
        assert_eq!(found("(?:a*)*b", 0, "aaaaac"), None);
        assert_eq!(
            found("(?<=x)HI", IGNORECASE, "hi xhi"),
            Some(vec![Some((4, 6))])
        );
        assert_eq!(expand(r"<\1\g<0>>", "ab", &["a".to_string()]), "<aab>");
    }
}
