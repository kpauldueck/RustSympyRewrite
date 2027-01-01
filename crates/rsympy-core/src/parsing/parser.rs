//! CPython 3.13's PEG parser: the runtime of `Parser/pegen.c`,
//! `action_helpers.c`, `pegen_errors.c` and `string_parser.c`.
//!
//! The rules themselves are [`super::generated_grammar`], translated from
//! `Grammar/python.gram` by `oracle/pegen_rs/gen_rs.py` with the control
//! flow of the C that CPython's own generator writes. Together they are
//! `ast.parse(s)` ([`parse_module`]) and the parsing half of `eval(s)`
//! ([`parse_eval`]).
//!
//! What is left out: error messages and positions (only the exception's
//! class is kept), warnings, type comments and interactive input.
//!
//! The parser is as recursive as CPython's (its own limit is
//! [`MAXSTACK`] rule calls), so deeply nested code is parsed on a thread
//! with a large stack, which hands back an owned tree.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;

use crate::error::{ErrorKind, raise};

use super::ast::{Const, FieldKind, Kind, N, ONode, OV, V, from_owned};
use super::generated_grammar::{KEYWORDS, SOFT_KEYWORDS};
use super::lexer::{self as tok, Done, Input, Lexer};
use super::pyrepr::nfkc_unchanged;

/// `MAXSTACK` in the generated C parser (a release build).
const MAXSTACK: usize = 6000;

/// The parser thread's stack: room for [`MAXSTACK`] nested rule calls,
/// also in an unoptimised build. Only the pages used are ever committed.
const STACK_SIZE: usize = 512 << 20;

/// Most code nests only a few brackets. It is parsed on the caller's
/// stack, up to this many nested rule calls, because starting a thread
/// costs more than parsing a short text; what needs more is parsed again
/// on the parser thread. (500 calls take about 150 kB.)
const INLINE_MAXSTACK: usize = 500;

/// How deep a tree may be before it is handed over. CPython's limits
/// (`Py_C_RECURSION_LIMIT` and the compiler's) are higher; deeper trees
/// are not ported, because the code that walks them here recurses on the
/// caller's stack.
const MAX_TREE_DEPTH: usize = 1000;

/// How many operations `a + b + ..` may have: these trees are walked
/// without recursion ([`super::ast::chain`]). CPython compiles 9,000 terms
/// and not many more.
const MAX_CHAIN: usize = 7000;

/// The rule a parse starts from (`p->start_rule`).
#[derive(Clone, Copy)]
enum Start {
    File,
    Eval,
}

/// A failed parse: the pending Python exception, or something this port
/// cannot do.
#[derive(Clone, Debug)]
pub(super) enum Fail {
    Py(ErrorKind, &'static str),
    NotPorted(&'static str),
}

/// What a rule or an action returns (C's `void *`).
#[derive(Clone, Debug)]
pub(super) enum Val {
    /// `NULL`.
    Null,
    /// A `Token *`, by its index.
    Tok(usize),
    Node(Rc<PNode>),
    /// An `asdl_seq *`.
    Seq(Rc<Vec<Val>>),
    /// An identifier.
    Str(Arc<str>),
    /// An operator or an expression context.
    Kind(Kind),
    Const(Const),
    Int(i64),
    /// One of pegen's helper structs (`KeyValuePair`, `StarEtc`, ...), its
    /// members in their C order.
    Rec(Rc<Vec<Val>>),
}

#[derive(Debug)]
pub(super) struct PNode {
    kind: Kind,
    fields: Vec<Val>,
}

impl Drop for PNode {
    /// Frees the nodes of a long sum one after the other, not each inside of
    /// the one before.
    fn drop(&mut self) {
        if self.kind != Kind::BinOp {
            return;
        }
        let mut next = std::mem::replace(&mut self.fields[0], Val::Null);
        while let Val::Node(n) = next {
            let Some(mut n) = Rc::into_inner(n) else {
                return;
            };
            if n.kind != Kind::BinOp {
                return;
            }
            next = std::mem::replace(&mut n.fields[0], Val::Null);
        }
    }
}

/// `TARGETS_TYPE`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Targets {
    Star,
    Del,
    For,
}

fn rec(members: Vec<Val>) -> Val {
    Val::Rec(Rc::new(members))
}

fn new_node(kind: Kind, fields: Vec<Val>) -> Val {
    debug_assert_eq!(kind.fields().len(), fields.len(), "{}", kind.name());
    Val::Node(Rc::new(PNode { kind, fields }))
}

/// `_PyAST_Constant(value, kind)`.
fn constant(value: Const, kind: Val) -> Val {
    new_node(Kind::Constant, vec![Val::Const(value), kind])
}

impl Val {
    pub(super) fn seq(items: Vec<Val>) -> Val {
        Val::Seq(Rc::new(items))
    }

    /// A C pointer as an `Option`.
    pub(super) fn opt(self) -> Option<Val> {
        match self {
            Val::Null => None,
            v => Some(v),
        }
    }

    pub(super) fn truthy(&self) -> bool {
        match self {
            Val::Null => false,
            Val::Int(i) => *i != 0,
            _ => true,
        }
    }

    fn is_null(&self) -> bool {
        matches!(self, Val::Null)
    }

    fn node(&self) -> &PNode {
        match self {
            Val::Node(n) => n,
            other => panic!("expected a node, got {other:?}"),
        }
    }

    fn node_kind(&self) -> Option<Kind> {
        match self {
            Val::Node(n) => Some(n.kind),
            _ => None,
        }
    }

    /// `x->v.Kind.name`.
    pub(super) fn field(&self, kind: Kind, name: &str) -> Val {
        let n = self.node();
        debug_assert_eq!(n.kind, kind);
        n.fields[n.kind.field_index(name)].clone()
    }

    fn get(&self, name: &str) -> Val {
        let n = self.node();
        n.fields[n.kind.field_index(name)].clone()
    }

    /// The items of an `asdl_seq *` (none for `NULL`, as `asdl_seq_LEN`).
    fn items(&self) -> &[Val] {
        match self {
            Val::Null => &[],
            Val::Seq(s) => s,
            other => panic!("expected a sequence, got {other:?}"),
        }
    }

    fn member(&self, i: usize) -> Val {
        match self {
            Val::Rec(r) => r[i].clone(),
            other => panic!("expected a record, got {other:?}"),
        }
    }

    /// `AugOperator.kind`.
    pub(super) fn aug_kind(&self) -> Val {
        self.member(0)
    }

    /// `KeyValuePair.key`.
    pub(super) fn kv_key(&self) -> Val {
        self.member(0)
    }

    /// `KeyValuePair.value`.
    pub(super) fn kv_value(&self) -> Val {
        self.member(1)
    }

    pub(super) fn seq_len(&self) -> usize {
        self.items().len()
    }

    pub(super) fn seq_get(&self, i: usize) -> Val {
        self.items()[i].clone()
    }

    fn token(&self) -> usize {
        match self {
            Val::Tok(i) => *i,
            other => panic!("expected a token, got {other:?}"),
        }
    }

    /// A `Constant` node's value.
    fn const_value(&self) -> Option<Const> {
        match self {
            Val::Node(n) if n.kind == Kind::Constant => match &n.fields[0] {
                Val::Const(c) => Some(c.clone()),
                other => panic!("Constant.value is {other:?}"),
            },
            _ => None,
        }
    }

    /// A `Constant` holding the empty `str`.
    fn is_empty_str(&self) -> bool {
        matches!(self.const_value(), Some(Const::Str(s)) if s.is_empty())
    }
}

/// `Token`, with its memo list.
pub(super) struct Tok {
    typ: i32,
    span: Option<(usize, usize)>,
    pub(super) level: usize,
    lineno: i32,
    end_lineno: i32,
    metadata: Option<String>,
    /// The newest of its entries in [`Parser::memo`], or [`NO_MEMO`].
    memo: u32,
    /// The `Name` it is, once it was asked for.
    name: Option<Val>,
}

/// The length of `continue` and `nonlocal`.
const LONGEST_KEYWORD: usize = 8;

const NO_MEMO: u32 = u32::MAX;

/// What a rule gave at a token.
struct Memo {
    rule: i32,
    /// The next older one of the same token.
    older: u32,
    node: Option<Val>,
    end: usize,
}

/// `Parser`.
pub(super) struct Parser {
    lx: Lexer,
    pub(super) toks: Vec<Tok>,
    memo: Vec<Memo>,
    pub(super) mark: usize,
    pub(super) level: usize,
    /// [`MAXSTACK`] or [`INLINE_MAXSTACK`].
    max_level: usize,
    /// Whether `max_level` was reached.
    overflowed: bool,
    pub(super) error_indicator: bool,
    /// The pending exception (`PyErr_Occurred()`).
    pub(super) err: Option<Fail>,
    pub(super) call_invalid_rules: bool,
    /// Whether the shortcuts of `gen_rs.py` are left out: in the second pass.
    pub(super) every_rule: bool,
    /// `flags & PyPARSE_BARRY_AS_BDFL`.
    barry_as_bdfl: bool,
    /// `_PyRuntime.parser.dummy_name`: a `Name` with an empty `id`.
    dummy_name: Val,
}

// ---------------------------------------------------------------------------
// pegen.c

impl Parser {
    fn new(text: &str, start: Start, max_level: usize) -> Parser {
        let exec_input = matches!(start, Start::File);
        Parser {
            lx: Lexer::new(text, Input::Str { exec_input }),
            toks: Vec::new(),
            memo: Vec::new(),
            mark: 0,
            level: 0,
            max_level,
            overflowed: false,
            error_indicator: false,
            err: None,
            call_invalid_rules: false,
            every_rule: false,
            barry_as_bdfl: false,
            dummy_name: new_node(
                Kind::Name,
                vec![Val::Str(Arc::from("")), Val::Kind(Kind::Load)],
            ),
        }
    }

    /// `p->fill`.
    pub(super) fn fill(&self) -> usize {
        self.toks.len()
    }

    /// `if (p->level++ == MAXSTACK) _Pypegen_stack_overflow(p);`
    pub(super) fn add_level(&mut self) {
        rsympy_num::limit::tick();
        if self.level == self.max_level {
            self.overflowed = true;
            self.error_indicator = true;
            self.err = Some(Fail::Py(ErrorKind::MemoryError, "Parser stack overflowed"));
        }
        self.level += 1;
    }

    pub(super) fn insert_memo(&mut self, mark: usize, rule: i32, node: Option<Val>) {
        let memo = Memo {
            rule,
            older: self.toks[mark].memo,
            node,
            end: self.mark,
        };
        self.toks[mark].memo = self.memo.len() as u32;
        self.memo.push(memo);
    }

    /// The place of what a rule gave at a token.
    fn find_memo(&self, mark: usize, rule: i32) -> Option<usize> {
        let mut at = self.toks[mark].memo;
        while at != NO_MEMO {
            let m = &self.memo[at as usize];
            if m.rule == rule {
                return Some(at as usize);
            }
            at = m.older;
        }
        None
    }

    pub(super) fn update_memo(&mut self, mark: usize, rule: i32, node: Option<Val>) {
        match self.find_memo(mark, rule) {
            Some(at) => {
                let m = &mut self.memo[at];
                m.node = node;
                m.end = self.mark;
            }
            None => self.insert_memo(mark, rule, node),
        }
    }

    /// `_PyPegen_is_memoized`: `Some(result)` when the caller is to return
    /// it (which includes the C function's -1, an error).
    pub(super) fn is_memoized(&mut self, rule: i32) -> Option<Option<Val>> {
        if self.mark == self.fill() && self.fill_token().is_err() {
            self.error_indicator = true;
            return Some(None);
        }
        let m = &self.memo[self.find_memo(self.mark, rule)?];
        self.mark = m.end;
        Some(m.node.clone())
    }

    /// Whether the next token has one of these types (a bit for each).
    pub(super) fn starts_with(&mut self, types: &[u64]) -> bool {
        let Some(typ) = self.peek() else {
            return false;
        };
        let word = types.get(typ as usize / 64);
        word.is_some_and(|w| w >> (typ % 64) & 1 == 1)
    }

    /// `_PyPegen_fill_token` and `initialize_token`.
    pub(super) fn fill_token(&mut self) -> Result<(), ()> {
        let t = self.lx.get();
        let mut typ = t.typ;
        if typ == tok::NAME {
            // _get_keyword_or_name_type
            let text = self.lx.text(t.span);
            if text.len() <= LONGEST_KEYWORD
                && let Some((_, k)) = KEYWORDS.iter().find(|(s, _)| s.as_bytes() == text)
            {
                typ = *k;
            }
        }
        rsympy_num::limit::tick();
        self.toks.push(Tok {
            typ,
            span: t.span,
            level: t.level,
            lineno: t.lineno,
            end_lineno: t.end_lineno,
            metadata: t.metadata,
            memo: NO_MEMO,
            name: None,
        });
        if typ == tok::ERRORTOKEN {
            self.tokenizer_error();
            return Err(());
        }
        Ok(())
    }

    /// The type of the next token, reading it if need be.
    fn peek(&mut self) -> Option<i32> {
        if self.mark == self.fill() && self.fill_token().is_err() {
            self.error_indicator = true;
            return None;
        }
        Some(self.toks[self.mark].typ)
    }

    pub(super) fn lookahead(
        &mut self,
        positive: bool,
        f: impl FnOnce(&mut Parser) -> Option<Val>,
    ) -> bool {
        let mark = self.mark;
        let res = f(self);
        self.mark = mark;
        res.is_some() == positive
    }

    pub(super) fn expect_token(&mut self, typ: i32) -> Option<Val> {
        if self.peek()? != typ {
            return None;
        }
        self.mark += 1;
        Some(Val::Tok(self.mark - 1))
    }

    pub(super) fn expect_forced_result(
        &mut self,
        result: Option<Val>,
        _expected: &str,
    ) -> Option<Val> {
        if self.error_indicator {
            return None;
        }
        if result.is_none() {
            self.raise_error(ErrorKind::SyntaxError, false, "expected (...)");
        }
        result
    }

    pub(super) fn expect_forced_token(&mut self, typ: i32, _expected: &str) -> Option<Val> {
        if self.error_indicator {
            return None;
        }
        if self.peek()? != typ {
            self.raise_error_known_location(ErrorKind::SyntaxError, "expected another token");
            return None;
        }
        self.mark += 1;
        Some(Val::Tok(self.mark - 1))
    }

    /// The bytes of a token.
    fn text(&self, t: usize) -> &[u8] {
        self.lx.text(self.toks[t].span)
    }

    pub(super) fn expect_soft_keyword(&mut self, keyword: &str) -> Option<Val> {
        if self.peek()? != tok::NAME || self.text(self.mark) != keyword.as_bytes() {
            return None;
        }
        self.name_token()
    }

    pub(super) fn soft_keyword_token(&mut self) -> Option<Val> {
        let t = self.expect_token(tok::NAME)?.token();
        if SOFT_KEYWORDS.iter().any(|k| k.as_bytes() == self.text(t)) {
            return self.name_from_token(t);
        }
        None
    }

    /// `PyUnicode_DecodeUTF8(bytes)`, or the pending `UnicodeDecodeError`.
    fn decode_utf8(&mut self, bytes: &[u8]) -> Option<String> {
        match std::str::from_utf8(bytes) {
            Ok(s) => Some(s.to_string()),
            Err(_) => {
                self.err = Some(Fail::Py(ErrorKind::UnicodeDecodeError, "invalid UTF-8"));
                None
            }
        }
    }

    /// `_PyPegen_new_identifier`.
    fn new_identifier(&mut self, bytes: &[u8]) -> Option<Val> {
        let Some(id) = self.decode_utf8(bytes) else {
            self.error_indicator = true;
            return None;
        };
        if !nfkc_unchanged(&id) {
            self.error_indicator = true;
            self.err = Some(Fail::NotPorted(
                "NFKC normalization of an identifier in Python code",
            ));
            return None;
        }
        // The identifiers it forbids (None, True, False) are keywords.
        Some(Val::Str(Arc::from(id)))
    }

    fn name_from_token(&mut self, t: usize) -> Option<Val> {
        // (many rules try the same one)
        if let Some(name) = &self.toks[t].name {
            return Some(name.clone());
        }
        let bytes = self.text(t).to_vec();
        let id = self.new_identifier(&bytes)?;
        let name = new_node(Kind::Name, vec![id, Val::Kind(Kind::Load)]);
        self.toks[t].name = Some(name.clone());
        Some(name)
    }

    pub(super) fn name_token(&mut self) -> Option<Val> {
        let t = self.expect_token(tok::NAME)?.token();
        self.name_from_token(t)
    }

    pub(super) fn string_token(&mut self) -> Option<Val> {
        self.expect_token(tok::STRING)
    }

    pub(super) fn number_token(&mut self) -> Option<Val> {
        let t = self.expect_token(tok::NUMBER)?.token();
        let raw: String = self
            .text(t)
            .iter()
            .filter(|&&b| b != b'_')
            .map(|&b| b as char)
            .collect();
        match parsenumber_raw(&raw) {
            Some(c) => Some(constant(c, Val::Null)),
            None => {
                self.raise_error_known_location(
                    ErrorKind::SyntaxError,
                    "Exceeds the limit for integer string conversion",
                );
                self.error_indicator = true;
                None
            }
        }
    }

    /// `reset_parser_state_for_error_pass`.
    fn reset_for_error_pass(&mut self) {
        for t in &mut self.toks {
            t.memo = NO_MEMO;
        }
        self.mark = 0;
        self.call_invalid_rules = true;
        self.every_rule = true;
    }

    /// `_PyPegen_parse`.
    fn parse(&mut self, start: Start) -> Option<Val> {
        match start {
            Start::File => self.r_file(),
            Start::Eval => self.r_eval(),
        }
    }

    /// `_PyPegen_run_parser`.
    fn run(&mut self, start: Start) -> Result<Val, Fail> {
        let res = self.parse(start);
        debug_assert_eq!(self.level, 0);
        match (res, &self.err) {
            (_, Some(e @ Fail::NotPorted(_))) => return Err(e.clone()),
            (Some(_), Some(e)) => return Err(e.clone()),
            (Some(v), None) => return Ok(v),
            (None, Some(e @ Fail::Py(kind, _))) if !kind.is_subclass_of(ErrorKind::SyntaxError) => {
                return Err(e.clone());
            }
            (None, _) => {}
        }
        // A second pass with the invalid_* rules, for better messages (and
        // sometimes another exception class).
        let last_token = self.fill().checked_sub(1);
        self.reset_for_error_pass();
        self.parse(start);
        self.set_syntax_error(last_token);
        Err(self.err.clone().expect("a failed parse sets an error"))
    }
}

/// `parsenumber_raw`; `None` when an integer has too many digits.
fn parsenumber_raw(s: &str) -> Option<Const> {
    let b = s.as_bytes();
    if b[0] == b'0' && b.len() > 1 {
        let radix = match b[1] {
            b'x' | b'X' => 16,
            b'o' | b'O' => 8,
            b'b' | b'B' => 2,
            _ => 0,
        };
        if radix != 0 {
            let mut n = Int::from(0);
            // Chunks that fit an i64 keep this from being one bigint
            // operation per digit.
            for chunk in b[2..].chunks(8) {
                let text = std::str::from_utf8(chunk).expect("ASCII digits");
                let v = i64::from_str_radix(text, radix).expect("the tokenizer checked it");
                let scale = i64::from(radix).pow(chunk.len() as u32);
                n = n * Int::from(scale) + Int::from(v);
            }
            return Some(Const::Int(n));
        }
    }
    if b.iter().all(u8::is_ascii_digit) {
        // PyLong_FromString: sys.get_int_max_str_digits()
        if b.len() > 4300 {
            return None;
        }
        return Some(Const::Int(s.parse().expect("decimal digits")));
    }
    let (digits, imaginary) = match s.strip_suffix(['j', 'J']) {
        Some(d) => (d, true),
        None => (s, false),
    };
    let x: f64 = digits.parse().expect("the tokenizer checked it");
    Some(if imaginary {
        Const::Complex(0.0, x)
    } else {
        Const::Float(x)
    })
}

// ---------------------------------------------------------------------------
// pegen_errors.c and the RAISE_*/CHECK* macros

impl Parser {
    fn has_err(&self) -> bool {
        self.err.is_some()
    }

    /// `_Pypegen_tokenizer_error`.
    fn tokenizer_error(&mut self) {
        if self.has_err() {
            return;
        }
        if let Some(kind) = self.lx.pyerr {
            self.err = Some(Fail::Py(kind, "tokenizer error"));
            return;
        }
        self.error_indicator = true;
        let kind = match self.lx.done {
            Done::Dedent | Done::TooDeep => ErrorKind::IndentationError,
            Done::TabSpace => ErrorKind::TabError,
            _ => ErrorKind::SyntaxError,
        };
        self.err = Some(Fail::Py(kind, "tokenizer error"));
    }

    /// `_PyPegen_raise_error`.
    pub(super) fn raise_error(
        &mut self,
        kind: ErrorKind,
        use_mark: bool,
        msg: &'static str,
    ) -> Val {
        if self.error_indicator && self.has_err() {
            return Val::Null;
        }
        if use_mark && self.fill() != 0 && self.mark == self.fill() && self.fill_token().is_err() {
            self.error_indicator = true;
            return Val::Null;
        }
        self.raise_error_known_location(kind, msg)
    }

    /// `RAISE_ERROR_KNOWN_LOCATION` (the location is not kept).
    pub(super) fn raise_error_known_location(&mut self, kind: ErrorKind, msg: &'static str) -> Val {
        if self.error_indicator && self.has_err() {
            return Val::Null;
        }
        self.error_indicator = true;
        self.err = Some(Fail::Py(kind, msg));
        Val::Null
    }

    /// `_Pypegen_raise_decode_error`: a decoding error becomes a
    /// `SyntaxError`.
    fn raise_decode_error(&mut self) {
        if let Some(Fail::Py(kind, _)) = self.err
            && kind.is_subclass_of(ErrorKind::ValueError)
        {
            self.err = None;
            self.raise_error(ErrorKind::SyntaxError, false, "(unicode error)");
        }
    }

    /// `_PyPegen_tokenize_full_source_to_check_for_errors`.
    fn tokenize_full_source_to_check_for_errors(&mut self) {
        let current_err_line = self.toks.last().map_or(0, |t| t.lineno);
        let mut found = None;
        loop {
            match self.lx.get().typ {
                tok::ERRORTOKEN => {
                    if let Some(kind) = self.lx.pyerr {
                        found = Some(kind);
                    } else if self.lx.level != 0
                        && current_err_line > self.lx.paren_lineno(self.lx.level - 1)
                    {
                        found = Some(ErrorKind::SyntaxError);
                    }
                    break;
                }
                tok::ENDMARKER => break,
                _ => {}
            }
        }
        // In an f-string, the expression's own error wins.
        if let Some(kind) = found
            && !self.lx.in_fstring()
        {
            self.err = Some(Fail::Py(kind, "tokenizer error"));
        }
    }

    /// `_Pypegen_set_syntax_error`.
    fn set_syntax_error(&mut self, last_token: Option<usize>) {
        match &self.err {
            Some(Fail::Py(kind, _)) => {
                if self.lx.done == Done::Ok && kind.is_subclass_of(ErrorKind::SyntaxError) {
                    self.tokenize_full_source_to_check_for_errors();
                }
                return;
            }
            Some(Fail::NotPorted(_)) => return,
            None => {}
        }
        let last = last_token.map(|t| self.toks[t].typ);
        if last.is_none() || (last == Some(tok::ERRORTOKEN) && self.lx.done == Done::Eof) {
            self.raise_error(
                ErrorKind::SyntaxError,
                false,
                "unexpected EOF while parsing",
            );
            return;
        }
        if matches!(last, Some(tok::INDENT | tok::DEDENT)) {
            self.raise_error(ErrorKind::IndentationError, false, "unexpected indent");
            return;
        }
        self.raise_error_known_location(ErrorKind::SyntaxError, "invalid syntax");
        self.tokenize_full_source_to_check_for_errors();
    }

    /// `CHECK(type, result)`.
    pub(super) fn check(&mut self, v: Val) -> Val {
        if v.is_null() {
            self.error_indicator = true;
        }
        v
    }

    /// `CHECK_NULL_ALLOWED(type, result)`.
    pub(super) fn check_null_allowed(&mut self, v: Val) -> Val {
        if v.is_null() && self.has_err() {
            self.error_indicator = true;
        }
        v
    }

    /// `CHECK_VERSION(type, version, msg, node)`: the feature version is
    /// always 13, which every version in the grammar is at most.
    pub(super) fn check_version(&mut self, _version: i32, v: Val) -> Val {
        self.check(v)
    }

    /// `NEW_TYPE_COMMENT(p, tc)`: type comments are never tokenized.
    pub(super) fn new_type_comment(&mut self, tc: Val) -> Val {
        debug_assert!(tc.is_null());
        Val::Null
    }

    /// `RAISE_SYNTAX_ERROR_INVALID_TARGET(type, e)`.
    pub(super) fn raise_invalid_target(&mut self, targets: Targets, e: Val) -> Val {
        if get_invalid_target(&e, targets).is_some() {
            return self.raise_error_known_location(ErrorKind::SyntaxError, "cannot assign to it");
        }
        Val::Null
    }
}

/// `_PyPegen_get_invalid_target`.
fn get_invalid_target(e: &Val, targets: Targets) -> Option<Val> {
    match e.node_kind()? {
        Kind::List | Kind::Tuple => e
            .get("elts")
            .items()
            .iter()
            .find_map(|other| get_invalid_target(other, targets)),
        Kind::Starred => {
            if targets == Targets::Del {
                return Some(e.clone());
            }
            get_invalid_target(&e.get("value"), targets)
        }
        Kind::Compare => {
            if targets == Targets::For {
                if matches!(e.get("ops").items()[0], Val::Kind(Kind::In)) {
                    return get_invalid_target(&e.get("left"), targets);
                }
                return None;
            }
            Some(e.clone())
        }
        Kind::Name | Kind::Subscript | Kind::Attribute => None,
        _ => Some(e.clone()),
    }
}

// ---------------------------------------------------------------------------
// action_helpers.c

impl Parser {
    /// `_PyAST_<Kind>(fields)`.
    pub(super) fn ast(&mut self, kind: Kind, fields: Vec<Val>) -> Val {
        new_node(kind, fields)
    }

    pub(super) fn dummy_name(&mut self) -> Val {
        self.dummy_name.clone()
    }

    /// Only reached in interactive mode.
    pub(super) fn interactive_exit(&mut self) -> Val {
        Val::Null
    }

    pub(super) fn singleton_seq(&mut self, a: Val) -> Val {
        Val::seq(vec![a])
    }

    pub(super) fn seq_insert_in_front(&mut self, a: Val, seq: Val) -> Val {
        let mut out = Vec::with_capacity(seq.seq_len() + 1);
        out.push(a);
        out.extend_from_slice(seq.items());
        Val::seq(out)
    }

    pub(super) fn seq_append_to_end(&mut self, seq: Val, a: Val) -> Val {
        let mut out = seq.items().to_vec();
        out.push(a);
        Val::seq(out)
    }

    pub(super) fn seq_flatten(&mut self, seqs: Val) -> Val {
        let inner = seqs.items().iter();
        Val::seq(inner.flat_map(|s| s.items().iter().cloned()).collect())
    }

    pub(super) fn join_sequences(&mut self, a: Val, b: Val) -> Val {
        let mut out = a.items().to_vec();
        out.extend_from_slice(b.items());
        Val::seq(out)
    }

    pub(super) fn join_names_with_dot(&mut self, first: Val, second: Val) -> Val {
        let (Val::Str(a), Val::Str(b)) = (first.get("id"), second.get("id")) else {
            panic!("Name.id is an identifier");
        };
        let id = Val::Str(Arc::from(format!("{a}.{b}")));
        new_node(Kind::Name, vec![id, Val::Kind(Kind::Load)])
    }

    pub(super) fn seq_count_dots(&mut self, seq: Val) -> Val {
        let dots = seq.items().iter().map(|t| {
            if self.toks[t.token()].typ == tok::ELLIPSIS {
                3
            } else {
                1
            }
        });
        Val::Int(dots.sum())
    }

    pub(super) fn alias_for_star(&mut self) -> Val {
        new_node(Kind::Alias, vec![Val::Str(Arc::from("*")), Val::Null])
    }

    pub(super) fn map_names_to_ids(&mut self, seq: Val) -> Val {
        Val::seq(seq.items().iter().map(|e| e.get("id")).collect())
    }

    /// The `i`th member of each struct in `seq`.
    fn members(seq: &Val, i: usize) -> Val {
        Val::seq(seq.items().iter().map(|p| p.member(i)).collect())
    }

    pub(super) fn cmpop_expr_pair(&mut self, cmpop: Val, expr: Val) -> Val {
        rec(vec![cmpop, expr])
    }

    pub(super) fn get_cmpops(&mut self, seq: Val) -> Val {
        Self::members(&seq, 0)
    }

    pub(super) fn get_exprs(&mut self, seq: Val) -> Val {
        Self::members(&seq, 1)
    }

    pub(super) fn key_value_pair(&mut self, key: Val, value: Val) -> Val {
        rec(vec![key, value])
    }

    pub(super) fn get_keys(&mut self, seq: Val) -> Val {
        Self::members(&seq, 0)
    }

    pub(super) fn get_values(&mut self, seq: Val) -> Val {
        Self::members(&seq, 1)
    }

    pub(super) fn key_pattern_pair(&mut self, key: Val, pattern: Val) -> Val {
        rec(vec![key, pattern])
    }

    pub(super) fn get_pattern_keys(&mut self, seq: Val) -> Val {
        Self::members(&seq, 0)
    }

    pub(super) fn get_patterns(&mut self, seq: Val) -> Val {
        Self::members(&seq, 1)
    }

    /// `_PyPegen_set_expr_context`.
    pub(super) fn set_expr_context(&mut self, expr: Val, ctx: Val) -> Val {
        let n = expr.node();
        let mut fields = n.fields.clone();
        match n.kind {
            Kind::Name | Kind::Subscript | Kind::Attribute => {}
            Kind::Tuple | Kind::List => {
                let elts = fields[0].items().iter();
                let elts = elts.map(|e| self.set_expr_context(e.clone(), ctx.clone()));
                fields[0] = Val::seq(elts.collect());
            }
            Kind::Starred => {
                fields[0] = self.set_expr_context(fields[0].clone(), ctx.clone());
            }
            _ => return expr,
        }
        *fields.last_mut().expect("ctx") = ctx;
        new_node(n.kind, fields)
    }

    pub(super) fn add_type_comment_to_arg(&mut self, arg: Val, tc: Val) -> Val {
        debug_assert!(tc.is_null());
        arg
    }

    pub(super) fn name_default_pair(&mut self, arg: Val, value: Val, tc: Val) -> Val {
        let arg = self.add_type_comment_to_arg(arg, tc);
        rec(vec![arg, value])
    }

    pub(super) fn slash_with_default(&mut self, plain: Val, with_defaults: Val) -> Val {
        rec(vec![plain, with_defaults])
    }

    pub(super) fn star_etc(&mut self, vararg: Val, kwonlyargs: Val, kwarg: Val) -> Val {
        rec(vec![vararg, kwonlyargs, kwarg])
    }

    /// `_PyPegen_make_arguments`.
    pub(super) fn make_arguments(
        &mut self,
        slash_without_default: Val,
        slash_with_default: Val,
        plain_names: Val,
        names_with_default: Val,
        star_etc: Val,
    ) -> Val {
        let mut posonlyargs = slash_without_default;
        let mut defaults = Val::Null;
        if !slash_with_default.is_null() {
            let pairs = slash_with_default.member(1);
            if posonlyargs.is_null() {
                posonlyargs =
                    self.join_sequences(slash_with_default.member(0), Self::members(&pairs, 0));
            }
            defaults = Self::members(&pairs, 1);
        }
        let args = self.join_sequences(plain_names, Self::members(&names_with_default, 0));
        let defaults = self.join_sequences(defaults, Self::members(&names_with_default, 1));
        let (vararg, kwonly, kwarg) = if star_etc.is_null() {
            (Val::Null, Val::Null, Val::Null)
        } else {
            (star_etc.member(0), star_etc.member(1), star_etc.member(2))
        };
        new_node(
            Kind::Arguments,
            vec![
                posonlyargs,
                args,
                vararg,
                Self::members(&kwonly, 0),
                Self::members(&kwonly, 1),
                kwarg,
                defaults,
            ],
        )
    }

    pub(super) fn empty_arguments(&mut self) -> Val {
        new_node(Kind::Arguments, vec![Val::Null; 7])
    }

    pub(super) fn augoperator(&mut self, kind: Val) -> Val {
        rec(vec![kind])
    }

    fn with_decorators(decorators: Val, def: &Val) -> Val {
        let n = def.node();
        if n.kind == Kind::Name {
            // The dummy name an `invalid_*` rule matched, in the error
            // pass, whose tree is thrown away.
            return def.clone();
        }
        let mut fields = n.fields.clone();
        fields[n.kind.field_index("decorator_list")] = decorators;
        new_node(n.kind, fields)
    }

    pub(super) fn function_def_decorators(&mut self, decorators: Val, def: Val) -> Val {
        Self::with_decorators(decorators, &def)
    }

    pub(super) fn class_def_decorators(&mut self, decorators: Val, def: Val) -> Val {
        Self::with_decorators(decorators, &def)
    }

    pub(super) fn keyword_or_starred(&mut self, element: Val, is_keyword: Val) -> Val {
        rec(vec![element, is_keyword])
    }

    /// The elements of `kwargs` that are keywords (or are not), `NULL` for
    /// none.
    fn select_keywords(kwargs: &Val, keywords: bool) -> Val {
        let picked: Vec<Val> = kwargs
            .items()
            .iter()
            .filter(|k| k.member(1).truthy() == keywords)
            .map(|k| k.member(0))
            .collect();
        if picked.is_empty() {
            Val::Null
        } else {
            Val::seq(picked)
        }
    }

    pub(super) fn seq_extract_starred_exprs(&mut self, kwargs: Val) -> Val {
        Self::select_keywords(&kwargs, false)
    }

    pub(super) fn seq_delete_starred_exprs(&mut self, kwargs: Val) -> Val {
        Self::select_keywords(&kwargs, true)
    }

    pub(super) fn collect_call_seqs(&mut self, a: Val, b: Val) -> Val {
        let keywords = Self::select_keywords(&b, true);
        let args = self.join_sequences(a, Self::select_keywords(&b, false));
        let func = self.dummy_name();
        new_node(Kind::Call, vec![func, args, keywords])
    }

    pub(super) fn ensure_imaginary(&mut self, exp: Val) -> Val {
        if !matches!(exp.const_value(), Some(Const::Complex(..))) {
            return self
                .raise_error_known_location(ErrorKind::SyntaxError, "imaginary number required");
        }
        exp
    }

    pub(super) fn ensure_real(&mut self, exp: Val) -> Val {
        if matches!(exp.const_value(), None | Some(Const::Complex(..))) {
            return self.raise_error_known_location(ErrorKind::SyntaxError, "real number required");
        }
        exp
    }

    pub(super) fn make_module(&mut self, body: Val) -> Val {
        new_node(Kind::Module, vec![body, Val::Null])
    }

    /// `_PyPegen_check_barry_as_flufl`: true for a `!=`/`<>` spelling that
    /// is not valid now.
    pub(super) fn check_barry_as_flufl(&mut self, t: &Val) -> bool {
        let spelled_ne = self.text(t.token()) == b"!=";
        if self.barry_as_bdfl && spelled_ne {
            self.raise_error(
                ErrorKind::SyntaxError,
                false,
                "with Barry as BDFL, use '<>'",
            );
            return true;
        }
        !self.barry_as_bdfl && !spelled_ne
    }

    pub(super) fn check_legacy_stmt(&mut self, name: &Val) -> bool {
        name.node_kind() == Some(Kind::Name)
            && matches!(name.get("id"), Val::Str(s) if &*s == "print" || &*s == "exec")
    }

    pub(super) fn tokens_are_adjacent(&self, a: &Val, b: &Val) -> bool {
        let (a, b) = (&self.toks[a.token()], &self.toks[b.token()]);
        a.end_lineno == b.lineno && a.span.map(|s| s.1) == b.span.map(|s| s.0)
    }

    fn metadata(&self, t: &Val) -> Val {
        match &self.toks[t.token()].metadata {
            Some(m) => Val::Str(Arc::from(m.as_str())),
            None => Val::Null,
        }
    }

    pub(super) fn check_fstring_conversion(&mut self, conv_token: Val, conv: Val) -> Val {
        // `conv` is the name right after the `!`.
        let name = Val::Tok(conv_token.token() + 1);
        if !self.tokens_are_adjacent(&conv_token, &name) {
            return self.raise_error_known_location(
                ErrorKind::SyntaxError,
                "f-string: conversion type must come right after the exclamation mark",
            );
        }
        rec(vec![conv, self.metadata(&conv_token)])
    }

    pub(super) fn setup_full_format_spec(&mut self, colon: Val, spec: Val) -> Val {
        if spec.is_null() {
            return Val::Null;
        }
        let items: Vec<Val> = spec
            .items()
            .iter()
            .filter(|i| !i.is_empty_str())
            .cloned()
            .collect();
        let alone = items.len() == 1 && items[0].node_kind() == Some(Kind::Constant);
        let res = if items.is_empty() || alone {
            new_node(Kind::JoinedStr, vec![Val::seq(items)])
        } else {
            self.concatenate_strings(Val::seq(items))
        };
        if res.is_null() {
            return Val::Null;
        }
        rec(vec![res, self.metadata(&colon)])
    }

    pub(super) fn arguments_parsing_error(&mut self, _e: Val) -> Val {
        self.raise_error(
            ErrorKind::SyntaxError,
            false,
            "positional argument follows keyword argument",
        )
    }

    pub(super) fn nonparen_genexp_in_call(&mut self, args: Val, _comprehensions: Val) -> Val {
        if args.get("args").seq_len() <= 1 {
            return Val::Null;
        }
        self.raise_error_known_location(
            ErrorKind::SyntaxError,
            "Generator expression must be parenthesized",
        )
    }

    pub(super) fn checked_future_import(&mut self, module: Val, names: Val, level: Val) -> Val {
        let named = |v: &Val, name: &str| matches!(v, Val::Str(s) if &**s == name);
        if !level.truthy()
            && named(&module, "__future__")
            && names
                .items()
                .iter()
                .any(|a| named(&a.get("name"), "barry_as_FLUFL"))
        {
            self.barry_as_bdfl = true;
            self.lx.barry_as_bdfl = true;
        }
        new_node(Kind::ImportFrom, vec![module, names, level])
    }
}

// ---------------------------------------------------------------------------
// Strings and f-strings

impl Parser {
    /// `_PyPegen_decode_fstring_part`.
    fn decode_fstring_part(&mut self, is_raw: bool, constant_node: &Val) -> Val {
        let Some(Const::Str(s)) = constant_node.const_value() else {
            panic!("an f-string part is a str");
        };
        let text = match &*s {
            "{{" => "{",
            "}}" => "}",
            other => other,
        };
        match self.decode_string(is_raw || !s.contains('\\'), text) {
            Some(d) => constant(Const::Str(Arc::from(d)), Val::Null),
            None => {
                self.raise_decode_error();
                Val::Null
            }
        }
    }

    pub(super) fn joined_str(&mut self, a: Val, expr: Val, _b: Val) -> Val {
        let is_raw = self.text(a.token()).iter().any(|c| b"rR".contains(c));
        let mut seq = Vec::with_capacity(expr.seq_len());
        for item in expr.items() {
            // A debug expression's text and value (`_PyPegen_formatted_value`).
            if item.node_kind() == Some(Kind::JoinedStr) {
                seq.extend_from_slice(item.get("values").items());
                continue;
            }
            if item.node_kind() == Some(Kind::Constant) {
                let item = self.decode_fstring_part(is_raw, item);
                if item.is_null() {
                    return Val::Null;
                }
                if !item.is_empty_str() {
                    seq.push(item);
                }
                continue;
            }
            seq.push(item.clone());
        }
        new_node(Kind::JoinedStr, vec![Val::seq(seq)])
    }

    pub(super) fn decoded_constant_from_token(&mut self, t: Val) -> Val {
        let is_raw = self.lx.fstring_raw().unwrap_or(false);
        let bytes = self.text(t.token()).to_vec();
        let decoded = self
            .decode_utf8(&bytes)
            .and_then(|s| self.decode_string(is_raw, &s));
        match decoded {
            Some(d) => constant(Const::Str(Arc::from(d)), Val::Null),
            None => Val::Null,
        }
    }

    pub(super) fn constant_from_token(&mut self, t: Val) -> Val {
        let bytes = self.text(t.token()).to_vec();
        match self.decode_utf8(&bytes) {
            Some(s) => constant(Const::Str(Arc::from(s)), Val::Null),
            None => Val::Null,
        }
    }

    pub(super) fn constant_from_string(&mut self, t: Val) -> Val {
        let bytes = self.text(t.token()).to_vec();
        let Some(value) = self.parse_string(&bytes) else {
            self.raise_decode_error();
            return Val::Null;
        };
        let kind = if bytes[0] == b'u' {
            Val::Str(Arc::from("u"))
        } else {
            Val::Null
        };
        constant(value, kind)
    }

    pub(super) fn formatted_value(
        &mut self,
        expression: Val,
        debug: Val,
        conversion: Val,
        format: Val,
        closing_brace: Val,
    ) -> Val {
        let mut conversion_val = -1;
        if !conversion.is_null() {
            let Val::Str(id) = conversion.member(0).get("id") else {
                panic!("Name.id is an identifier");
            };
            conversion_val = match &*id {
                "s" => i64::from(b's'),
                "r" => i64::from(b'r'),
                "a" => i64::from(b'a'),
                _ => {
                    return self.raise_error_known_location(
                        ErrorKind::SyntaxError,
                        "f-string: invalid conversion character",
                    );
                }
            };
        } else if !debug.is_null() && format.is_null() {
            conversion_val = i64::from(b'r');
        }
        let spec = if format.is_null() {
            Val::Null
        } else {
            format.member(0)
        };
        let formatted = new_node(
            Kind::FormattedValue,
            vec![expression, Val::Int(conversion_val), spec],
        );
        if debug.is_null() {
            return formatted;
        }
        let metadata = if !conversion.is_null() {
            conversion.member(1)
        } else if !format.is_null() {
            format.member(1)
        } else {
            self.metadata(&closing_brace)
        };
        let Val::Str(text) = metadata else {
            // _PyAST_Constant: "field 'value' is required for Constant"
            self.err = Some(Fail::Py(
                ErrorKind::ValueError,
                "Constant.value is required",
            ));
            return Val::Null;
        };
        let text = constant(Const::Str(text), Val::Null);
        new_node(Kind::JoinedStr, vec![Val::seq(vec![text, formatted])])
    }

    /// `_PyPegen_concatenate_strings`.
    pub(super) fn concatenate_strings(&mut self, strings: Val) -> Val {
        let strings = strings.items();
        let is_bytes = |e: &Val| matches!(e.const_value(), Some(Const::Bytes(_)));
        let bytes_found = strings.iter().any(is_bytes);
        if bytes_found && !strings.iter().all(is_bytes) {
            return self.raise_error(
                ErrorKind::SyntaxError,
                false,
                "cannot mix bytes and nonbytes literals",
            );
        }
        if bytes_found {
            let mut all: Vec<u8> = Vec::new();
            for e in strings {
                if let Some(Const::Bytes(b)) = e.const_value() {
                    all.extend_from_slice(&b);
                }
            }
            return constant(Const::Bytes(Arc::from(all)), strings[0].get("kind"));
        }
        let f_string_found = strings
            .iter()
            .any(|e| e.node_kind() != Some(Kind::Constant));
        if !f_string_found && strings.len() == 1 {
            return strings[0].clone();
        }

        let mut values: Vec<Val> = Vec::new();
        // The run of constants being folded: its text and its first
        // string's kind.
        let mut run: Option<(String, Val)> = None;
        let flush = |run: &mut Option<(String, Val)>, values: &mut Vec<Val>| {
            if let Some((text, kind)) = run.take()
                && !(f_string_found && text.is_empty())
            {
                values.push(constant(Const::Str(Arc::from(text)), kind));
            }
        };
        for e in strings {
            let nested;
            let parts = if e.node_kind() == Some(Kind::JoinedStr) {
                nested = e.get("values");
                nested.items()
            } else {
                std::slice::from_ref(e)
            };
            for part in parts {
                if let Some(Const::Str(s)) = part.const_value() {
                    match &mut run {
                        Some((text, _)) => text.push_str(&s),
                        None => run = Some((s.to_string(), part.get("kind"))),
                    }
                } else {
                    flush(&mut run, &mut values);
                    values.push(part.clone());
                }
            }
        }
        flush(&mut run, &mut values);
        if !f_string_found {
            return values.swap_remove(0);
        }
        new_node(Kind::JoinedStr, vec![Val::seq(values)])
    }

    /// `_PyPegen_decode_string`.
    fn decode_string(&mut self, raw: bool, s: &str) -> Option<String> {
        if raw {
            return Some(s.to_string());
        }
        match decode_unicode_escape(s) {
            Ok(d) => Some(d),
            Err(e) => {
                if matches!(e, Fail::NotPorted(_)) {
                    self.error_indicator = true;
                }
                self.err = Some(e);
                None
            }
        }
    }

    /// `_PyPegen_parse_string`.
    fn parse_string(&mut self, token: &[u8]) -> Option<Const> {
        let quote_at = token
            .iter()
            .position(|c| matches!(c, b'\'' | b'"'))
            .expect("a string token has a quote");
        let (prefix, s) = token.split_at(quote_at);
        let bytesmode = prefix.iter().any(|c| b"bB".contains(c));
        let quote = s[0];
        let mut body = &s[1..s.len() - 1];
        if body.len() >= 4 && body[0] == quote && body[1] == quote {
            body = &body[2..body.len() - 2];
        }
        let rawmode = prefix.iter().any(|c| b"rR".contains(c)) || !body.contains(&b'\\');
        if bytesmode {
            if !body.is_ascii() {
                self.raise_error_known_location(
                    ErrorKind::SyntaxError,
                    "bytes can only contain ASCII literal characters",
                );
                return None;
            }
            if rawmode {
                return Some(Const::Bytes(Arc::from(body)));
            }
            let Some(b) = decode_bytes_escape(body) else {
                self.err = Some(Fail::Py(ErrorKind::ValueError, "invalid \\x escape"));
                return None;
            };
            return Some(Const::Bytes(Arc::from(b)));
        }
        let text = self.decode_utf8(body)?;
        let decoded = self.decode_string(rawmode, &text)?;
        Some(Const::Str(Arc::from(decoded)))
    }
}

/// The escapes `str` and `bytes` literals share: a single character's
/// value, for the character after the backslash.
fn simple_escape(c: char) -> Option<u8> {
    Some(match c {
        '\\' => b'\\',
        '\'' => b'\'',
        '"' => b'"',
        'b' => 8,
        'f' => 12,
        't' => b'\t',
        'n' => b'\n',
        'r' => b'\r',
        'v' => 11,
        'a' => 7,
        _ => return None,
    })
}

/// `decode_unicode_with_escapes` (`_PyUnicode_DecodeUnicodeEscapeInternal2`).
/// Unknown escapes keep their backslash (CPython also warns).
fn decode_unicode_escape(s: &str) -> Result<String, Fail> {
    let bad = |msg| Err(Fail::Py(ErrorKind::UnicodeDecodeError, msg));
    let mut out = String::with_capacity(s.len());
    let mut rest = s.chars().peekable();
    while let Some(c) = rest.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        let Some(c) = rest.next() else {
            // A trailing backslash is escaped first.
            out.push('\\');
            break;
        };
        if let Some(b) = simple_escape(c) {
            out.push(b as char);
            continue;
        }
        match c {
            '\n' => {}
            '0'..='7' => {
                let mut v = c.to_digit(8).expect("octal");
                for _ in 0..2 {
                    let Some(d) = rest.peek().and_then(|d| d.to_digit(8)) else {
                        break;
                    };
                    v = v * 8 + d;
                    rest.next();
                }
                out.push(char::from_u32(v).expect("at most 0o777"));
            }
            'x' | 'u' | 'U' => {
                let digits = match c {
                    'x' => 2,
                    'u' => 4,
                    _ => 8,
                };
                let mut v = 0u32;
                for _ in 0..digits {
                    let Some(d) = rest.peek().and_then(|d| d.to_digit(16)) else {
                        return bad("truncated escape");
                    };
                    v = v.wrapping_shl(4) | d;
                    rest.next();
                }
                match char::from_u32(v) {
                    Some(ch) => out.push(ch),
                    None if v > 0x10_ffff => return bad("illegal Unicode character"),
                    None => {
                        return Err(Fail::NotPorted(
                            "a lone surrogate escape in a Python string",
                        ));
                    }
                }
            }
            'N' => {
                // `\N{name}`; without a `{...}` it is malformed.
                let after: String = rest.clone().collect();
                match after.strip_prefix('{').and_then(|a| a.find('}')) {
                    None | Some(0) => return bad("malformed \\N character escape"),
                    Some(_) => {
                        return Err(Fail::NotPorted("\\N{...} in a Python string"));
                    }
                }
            }
            _ => {
                out.push('\\');
                out.push(c);
            }
        }
    }
    Ok(out)
}

/// `_PyBytes_DecodeEscape2`; `None` for an invalid `\x`.
fn decode_bytes_escape(s: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i] != b'\\' {
            out.push(s[i]);
            i += 1;
            continue;
        }
        let c = *s.get(i + 1)?;
        i += 2;
        if let Some(b) = simple_escape(c as char) {
            out.push(b);
            continue;
        }
        match c {
            b'\n' => {}
            b'0'..=b'7' => {
                let mut v = u32::from(c - b'0');
                for _ in 0..2 {
                    match s.get(i) {
                        Some(d @ b'0'..=b'7') => v = v * 8 + u32::from(d - b'0'),
                        _ => break,
                    }
                    i += 1;
                }
                out.push(v as u8);
            }
            b'x' => {
                let digit = |k: usize| s.get(k).and_then(|&d| (d as char).to_digit(16));
                out.push((digit(i)? * 16 + digit(i + 1)?) as u8);
                i += 2;
            }
            _ => {
                out.push(b'\\');
                out.push(c);
            }
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// The finished tree

const TOO_DEEP: Fail = Fail::NotPorted("a very deeply nested Python syntax tree");

fn to_owned_node(v: &Val, depth: usize) -> Result<ONode, Fail> {
    if depth > MAX_TREE_DEPTH {
        return Err(TOO_DEEP);
    }
    match v {
        Val::Kind(kind) => Ok(ONode {
            kind: *kind,
            fields: Vec::new(),
        }),
        Val::Node(n) => {
            let owned = |n: &PNode, skip: usize| {
                let fields = n.kind.fields().iter().zip(&n.fields).skip(skip);
                let fields = fields.map(|((_, fk), v)| to_owned_value(*fk, v, depth + 1));
                fields.collect::<Result<Vec<_>, _>>()
            };
            // (from the first operand of a chain outwards)
            let mut chain = vec![];
            let mut first = &**n;
            while first.kind == Kind::BinOp
                && let Val::Node(left) = &first.fields[0]
            {
                chain.push(first);
                first = left;
            }
            if chain.len() > MAX_CHAIN {
                return Err(TOO_DEEP);
            }
            let mut done = ONode {
                kind: first.kind,
                fields: owned(first, 0)?,
            };
            for n in chain.into_iter().rev() {
                let mut fields = vec![OV::Node(Box::new(done))];
                fields.extend(owned(n, 1)?);
                done = ONode {
                    kind: n.kind,
                    fields,
                };
            }
            Ok(done)
        }
        other => panic!("not a node: {other:?}"),
    }
}

fn to_owned_value(fk: FieldKind, v: &Val, depth: usize) -> Result<OV, Fail> {
    Ok(match (fk, v) {
        (FieldKind::Nodes | FieldKind::Idents, v) => {
            let items = v.items().iter();
            let items = items.map(|i| to_owned_value(FieldKind::OptNode, i, depth));
            OV::List(items.collect::<Result<_, _>>()?)
        }
        (_, Val::Null) => OV::None,
        (_, Val::Str(s)) => OV::Str(s.clone()),
        (_, Val::Int(i)) => OV::Int(*i),
        (_, Val::Const(c)) => OV::Const(c.clone()),
        (_, v) => OV::Node(Box::new(to_owned_node(v, depth)?)),
    })
}

/// `from_owned(to_owned_node(v, depth)?)`, for a tree of this thread.
fn to_node(v: &Val, depth: usize) -> Result<N, Fail> {
    if depth > MAX_TREE_DEPTH {
        return Err(TOO_DEEP);
    }
    let n = match v {
        Val::Kind(kind) => return Ok(super::ast::node(*kind, Vec::new())),
        Val::Node(n) => n,
        other => panic!("not a node: {other:?}"),
    };
    let mut chain = vec![];
    let mut first = &**n;
    while first.kind == Kind::BinOp
        && let Val::Node(left) = &first.fields[0]
    {
        chain.push(first);
        first = left;
    }
    if chain.len() > MAX_CHAIN {
        return Err(TOO_DEEP);
    }
    let fields = |n: &PNode, left: Option<N>| {
        let mut made = Vec::with_capacity(n.fields.len());
        let skip = usize::from(left.is_some());
        made.extend(left.map(V::Node));
        for ((_, fk), v) in n.kind.fields().iter().zip(&n.fields).skip(skip) {
            made.push(to_value(*fk, v, depth + 1)?);
        }
        Ok(super::ast::node(n.kind, made))
    };
    let mut done = fields(first, None)?;
    for n in chain.into_iter().rev() {
        done = fields(n, Some(done))?;
    }
    Ok(done)
}

fn to_value(fk: FieldKind, v: &Val, depth: usize) -> Result<V, Fail> {
    Ok(match (fk, v) {
        (FieldKind::Nodes | FieldKind::Idents, v) => {
            let items = v.items().iter();
            let items = items.map(|i| to_value(FieldKind::OptNode, i, depth));
            V::List(items.collect::<Result<_, _>>()?)
        }
        (_, Val::Null) => V::None,
        (_, Val::Str(s)) => V::Str(Rc::from(&**s)),
        (_, Val::Int(i)) => V::Int(*i),
        (_, Val::Const(c)) => V::Const(c.clone()),
        (_, v) => V::Node(to_node(v, depth)?),
    })
}

/// Runs the parser and returns the tree's Python nodes, or raises.
fn parse(text: &str, start: Start) -> N {
    let mut p = Parser::new(text, start, INLINE_MAXSTACK);
    let result = p.run(start);
    let result = if p.overflowed {
        crate::stack::with_room(STACK_SIZE, || {
            let mut p = Parser::new(text, start, MAXSTACK);
            p.run(start).and_then(|v| to_owned_node(&v, 0))
        })
        .map(from_owned)
    } else {
        result.and_then(|v| to_node(&v, 0))
    };
    match result {
        Ok(tree) => tree,
        Err(Fail::Py(kind, msg)) => raise(kind, msg),
        Err(Fail::NotPorted(what)) => crate::error::not_ported(what),
    }
}

/// `_Py_SourceAsString`'s check.
fn check_source(s: &str) {
    if s.contains('\0') {
        raise(
            ErrorKind::SyntaxError,
            "source code string cannot contain null bytes",
        );
    }
}

/// `ast.parse(s)`: a `Module`.
pub fn parse_module(s: &str) -> N {
    check_source(s);
    parse(s, Start::File)
}

/// The tree `eval(s)` compiles: an `Expression`.
pub fn parse_eval(s: &str) -> N {
    super::quick::parse(s).unwrap_or_else(|| parse_eval_fully(s))
}

/// [`parse_eval`] by CPython's grammar.
pub(super) fn parse_eval_fully(s: &str) -> N {
    check_source(s);
    // builtin_eval_impl skips leading spaces and tabs.
    parse(s.trim_start_matches([' ', '\t']), Start::Eval)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The tree, or the error's class and text, with or without the shortcuts.
    fn read(text: &str, start: Start, short: bool) -> String {
        let mut p = Parser::new(text, start, MAXSTACK);
        p.every_rule = !short;
        let r = p.run(start);
        match r.and_then(|v| to_node(&v, 0)) {
            Ok(n) => format!("{n:?}"),
            Err(e) => format!("{e:?}"),
        }
    }

    fn files(at: &std::path::Path, found: &mut Vec<std::path::PathBuf>) {
        if at.is_dir() {
            for e in std::fs::read_dir(at).expect("a directory") {
                files(&e.expect("an entry").path(), found);
            }
        } else if at.extension().is_some_and(|e| e == "py") {
            found.push(at.to_path_buf());
        }
    }

    /// The files of Python code in this crate.
    pub(in crate::parsing) fn files_of_python() -> Vec<std::path::PathBuf> {
        let mut found = vec![];
        let here = concat!(env!("CARGO_MANIFEST_DIR"), "/src/parsing");
        files(here.as_ref(), &mut found);
        found
    }

    /// The shortcuts of the generated rules change no tree and no error:
    /// every file of Python in this crate, its lines one by one, and lines
    /// with a part taken out. (More files: `PYTHON_FILES=path:path`.)
    pub(crate) fn shortcuts_change_nothing() {
        let mut found = files_of_python();
        let more = std::env::var("PYTHON_FILES").unwrap_or_default();
        for f in more.split(':').filter(|f| !f.is_empty()) {
            files(f.as_ref(), &mut found);
        }
        assert!(found.len() > 20);
        let same = |text: &str, start: Start| {
            assert_eq!(read(text, start, true), read(text, start, false), "{text}");
        };
        let mut n = 0usize;
        for f in found {
            let text = std::fs::read_to_string(&f).expect("a file");
            if text.len() < 200_000 {
                same(&text, Start::File);
            }
            for line in text.lines().map(str::trim) {
                n += 1;
                // (one line of five as it is, one with a part taken out)
                let cuts: Vec<usize> = line.char_indices().map(|(i, _)| i).collect();
                if n % 5 > 1 || cuts.len() < 2 {
                    continue;
                }
                let line = match n % 5 {
                    0 => line.to_string(),
                    _ => {
                        let from = cuts[n * 7 % cuts.len()];
                        let to = cuts[(n * 7 % cuts.len() + 1 + n % 4).min(cuts.len() - 1)];
                        format!("{}{}", &line[..from], &line[to.max(from)..])
                    }
                };
                same(&line, Start::File);
                same(&line, Start::Eval);
            }
        }
    }
}
