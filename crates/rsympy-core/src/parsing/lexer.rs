//! CPython 3.13's tokenizer (`Parser/lexer/lexer.c`), which both
//! `tokenize.generate_tokens` (through `_tokenize.TokenizerIter` with
//! `extra_tokens=True`) and the compiler's parser drive.
//!
//! The port works on the UTF-8 bytes of the source, as the C code does,
//! and keeps its control flow (`goto`s become loops and small state
//! enums). Two input modes are modelled:
//!
//! - [`Input::Readline`]: `StringIO(s).readline`, as `generate_tokens`
//!   reads it (`Parser/tokenizer/readline_tokenizer.c`): lines are split
//!   after each `\n`, and a last line without one gets an implicit `\n`;
//! - [`Input::Str`]: a `str` given to `compile`/`eval`/`ast.parse`
//!   (`utf8_tokenizer.c`): newlines translated, and a final `\n` added for
//!   exec input.
//!
//! Positions (columns) are not tracked: SymPy only uses token types and
//! strings, and the compiler's error positions never change the class of
//! the exception raised.

use crate::error::ErrorKind;

use super::pyrepr::{is_xid_continue, is_xid_start};

// Token numbers, as in CPython 3.13's `token` module.
pub const ENDMARKER: i32 = 0;
pub const NAME: i32 = 1;
pub const NUMBER: i32 = 2;
pub const STRING: i32 = 3;
pub const NEWLINE: i32 = 4;
pub const INDENT: i32 = 5;
pub const DEDENT: i32 = 6;
pub const LPAR: i32 = 7;
pub const RPAR: i32 = 8;
pub const LSQB: i32 = 9;
pub const RSQB: i32 = 10;
pub const COLON: i32 = 11;
pub const COMMA: i32 = 12;
pub const SEMI: i32 = 13;
pub const PLUS: i32 = 14;
pub const MINUS: i32 = 15;
pub const STAR: i32 = 16;
pub const SLASH: i32 = 17;
pub const VBAR: i32 = 18;
pub const AMPER: i32 = 19;
pub const LESS: i32 = 20;
pub const GREATER: i32 = 21;
pub const EQUAL: i32 = 22;
pub const DOT: i32 = 23;
pub const PERCENT: i32 = 24;
pub const LBRACE: i32 = 25;
pub const RBRACE: i32 = 26;
pub const EQEQUAL: i32 = 27;
pub const NOTEQUAL: i32 = 28;
pub const LESSEQUAL: i32 = 29;
pub const GREATEREQUAL: i32 = 30;
pub const TILDE: i32 = 31;
pub const CIRCUMFLEX: i32 = 32;
pub const LEFTSHIFT: i32 = 33;
pub const RIGHTSHIFT: i32 = 34;
pub const DOUBLESTAR: i32 = 35;
pub const PLUSEQUAL: i32 = 36;
pub const MINEQUAL: i32 = 37;
pub const STAREQUAL: i32 = 38;
pub const SLASHEQUAL: i32 = 39;
pub const PERCENTEQUAL: i32 = 40;
pub const AMPEREQUAL: i32 = 41;
pub const VBAREQUAL: i32 = 42;
pub const CIRCUMFLEXEQUAL: i32 = 43;
pub const LEFTSHIFTEQUAL: i32 = 44;
pub const RIGHTSHIFTEQUAL: i32 = 45;
pub const DOUBLESTAREQUAL: i32 = 46;
pub const DOUBLESLASH: i32 = 47;
pub const DOUBLESLASHEQUAL: i32 = 48;
pub const AT: i32 = 49;
pub const ATEQUAL: i32 = 50;
pub const RARROW: i32 = 51;
pub const ELLIPSIS: i32 = 52;
pub const COLONEQUAL: i32 = 53;
pub const EXCLAMATION: i32 = 54;
pub const OP: i32 = 55;
pub const TYPE_COMMENT: i32 = 57;
pub const FSTRING_START: i32 = 59;
pub const FSTRING_MIDDLE: i32 = 60;
pub const FSTRING_END: i32 = 61;
pub const COMMENT: i32 = 62;
pub const NL: i32 = 63;
pub const ERRORTOKEN: i32 = 64;

const EOF: i32 = -1;
const TABSIZE: i32 = 8;
const ALTTABSIZE: i32 = 1;
const MAXINDENT: usize = 100;
const MAXLEVEL: usize = 200;
const MAXFSTRINGLEVEL: usize = 150;
const MAX_EXPR_NESTING: i32 = 3;

/// `tok->done`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Done {
    Ok,
    Eof,
    Error,
    TabSpace,
    TooDeep,
    Dedent,
    Eofs,
    Eols,
    LineCont,
}

/// Where the source comes from (the tokenizer's `underflow`).
pub enum Input {
    /// `StringIO(text).readline`.
    Readline,
    /// A `str` handed to the compiler; `exec_input` is true for
    /// `Py_file_input`.
    Str { exec_input: bool },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ModeKind {
    Regular,
    FString,
}

/// `tokenizer_mode`.
#[derive(Clone, Copy)]
struct TokMode {
    kind: ModeKind,
    curly_bracket_depth: i32,
    curly_bracket_expr_start_depth: i32,
    f_string_quote: u8,
    f_string_quote_size: i32,
    f_string_raw: bool,
    f_string_start: usize,
    f_string_multi_line_start: usize,
    f_string_line_start: i32,
    last_expr_start: Option<usize>,
    f_string_debug: bool,
    in_format_spec: bool,
}

impl TokMode {
    /// The zero-initialized mode at the bottom of the stack.
    fn regular() -> TokMode {
        TokMode {
            kind: ModeKind::Regular,
            curly_bracket_depth: 0,
            curly_bracket_expr_start_depth: 0,
            f_string_quote: 0,
            f_string_quote_size: 0,
            f_string_raw: false,
            f_string_start: 0,
            f_string_multi_line_start: 0,
            f_string_line_start: 0,
            last_expr_start: None,
            f_string_debug: false,
            in_format_spec: false,
        }
    }

    /// `INSIDE_FSTRING_EXPR(tok)`.
    fn inside_expr(&self) -> bool {
        self.curly_bracket_expr_start_depth >= 0
    }

    /// `INSIDE_FSTRING_EXPR_AT_TOP(tok)`.
    fn inside_expr_at_top(&self) -> bool {
        self.curly_bracket_depth - self.curly_bracket_expr_start_depth == 1
    }
}

/// One token as `_PyTokenizer_Get` returns it (`struct token`): its exact
/// type, the byte range of its text in [`Lexer::text`]'s buffer (`None`
/// for `p_start == NULL`), and what `token_setup` records with it.
#[derive(Clone, Debug)]
pub struct RawToken {
    pub typ: i32,
    pub span: Option<(usize, usize)>,
    /// `token->level`: the parenthesis nesting level after the token.
    pub level: usize,
    /// `token->lineno` (the first line of a string literal).
    pub lineno: i32,
    pub end_lineno: i32,
    /// `token->metadata`: an f-string debug expression's text, on the
    /// `}`, `:` or `!` that ends it.
    pub metadata: Option<String>,
}

/// `struct tok_state`.
pub struct Lexer {
    /// The source lines still to be read.
    src: Vec<u8>,
    /// Read position in `src` (the next line starts here).
    src_pos: usize,
    input: Input,
    /// Everything read so far; `buf`, `cur`, `inp` index into it.
    data: Vec<u8>,
    buf: usize,
    cur: usize,
    inp: usize,
    start: Option<usize>,
    pub done: Done,
    /// The Python exception set by `_PyTokenizer_syntaxerror`
    /// (`PyErr_Occurred()`).
    pub pyerr: Option<ErrorKind>,
    indent: usize,
    indstack: [i32; MAXINDENT],
    altindstack: [i32; MAXINDENT],
    atbol: bool,
    pendin: i32,
    pub lineno: i32,
    first_lineno: i32,
    pub level: usize,
    parenstack: [u8; MAXLEVEL],
    parenlinenostack: [i32; MAXLEVEL],
    cont_line: bool,
    line_start: usize,
    multi_line_start: usize,
    modes: Vec<TokMode>,
    pub extra_tokens: bool,
    comment_newline: bool,
    pub implicit_newline: bool,
    /// `tok->barry_as_bdfl` (`from __future__ import barry_as_FLUFL`).
    pub barry_as_bdfl: bool,
    /// The `metadata` of the token being made (`set_fstring_expr`).
    metadata: Option<String>,
}

#[inline]
fn is_potential_identifier_start(c: i32) -> bool {
    (b'a' as i32..=b'z' as i32).contains(&c)
        || (b'A' as i32..=b'Z' as i32).contains(&c)
        || c == b'_' as i32
        || c >= 128
}

#[inline]
fn is_potential_identifier_char(c: i32) -> bool {
    is_potential_identifier_start(c) || (b'0' as i32..=b'9' as i32).contains(&c)
}

#[inline]
fn is_digit(c: i32) -> bool {
    (b'0' as i32..=b'9' as i32).contains(&c)
}

#[inline]
fn is_xdigit(c: i32) -> bool {
    is_digit(c)
        || (b'a' as i32..=b'f' as i32).contains(&c)
        || (b'A' as i32..=b'F' as i32).contains(&c)
}

#[inline]
fn ch(c: u8) -> i32 {
    c as i32
}

/// `_PyToken_OneChar`.
fn one_char(c1: i32) -> i32 {
    match c1 as u8 {
        b'!' => EXCLAMATION,
        b'%' => PERCENT,
        b'&' => AMPER,
        b'(' => LPAR,
        b')' => RPAR,
        b'*' => STAR,
        b'+' => PLUS,
        b',' => COMMA,
        b'-' => MINUS,
        b'.' => DOT,
        b'/' => SLASH,
        b':' => COLON,
        b';' => SEMI,
        b'<' => LESS,
        b'=' => EQUAL,
        b'>' => GREATER,
        b'@' => AT,
        b'[' => LSQB,
        b']' => RSQB,
        b'^' => CIRCUMFLEX,
        b'{' => LBRACE,
        b'|' => VBAR,
        b'}' => RBRACE,
        b'~' => TILDE,
        _ => OP,
    }
}

/// `_PyToken_TwoChars`.
fn two_chars(c1: i32, c2: i32) -> i32 {
    if c2 < 0 {
        return OP;
    }
    match (c1 as u8, c2 as u8) {
        (b'!', b'=') => NOTEQUAL,
        (b'%', b'=') => PERCENTEQUAL,
        (b'&', b'=') => AMPEREQUAL,
        (b'*', b'*') => DOUBLESTAR,
        (b'*', b'=') => STAREQUAL,
        (b'+', b'=') => PLUSEQUAL,
        (b'-', b'=') => MINEQUAL,
        (b'-', b'>') => RARROW,
        (b'/', b'/') => DOUBLESLASH,
        (b'/', b'=') => SLASHEQUAL,
        (b':', b'=') => COLONEQUAL,
        (b'<', b'<') => LEFTSHIFT,
        (b'<', b'=') => LESSEQUAL,
        (b'<', b'>') => NOTEQUAL,
        (b'=', b'=') => EQEQUAL,
        (b'>', b'=') => GREATEREQUAL,
        (b'>', b'>') => RIGHTSHIFT,
        (b'@', b'=') => ATEQUAL,
        (b'^', b'=') => CIRCUMFLEXEQUAL,
        (b'|', b'=') => VBAREQUAL,
        _ => OP,
    }
}

/// `_PyToken_ThreeChars`.
fn three_chars(c1: i32, c2: i32, c3: i32) -> i32 {
    if c2 < 0 || c3 < 0 {
        return OP;
    }
    match (c1 as u8, c2 as u8, c3 as u8) {
        (b'*', b'*', b'=') => DOUBLESTAREQUAL,
        (b'.', b'.', b'.') => ELLIPSIS,
        (b'/', b'/', b'=') => DOUBLESLASHEQUAL,
        (b'<', b'<', b'=') => LEFTSHIFTEQUAL,
        (b'>', b'>', b'=') => RIGHTSHIFTEQUAL,
        _ => OP,
    }
}

/// `Py_UNICODE_ISPRINTABLE(c)` for a byte value, which the C code reads
/// as a Latin-1 code point. A byte >= 128 only gets here after a `\r`
/// (everywhere else it starts an identifier); the printable ones are then
/// cut out of their UTF-8 sequence.
fn is_printable_byte(c: i32) -> bool {
    (0x20..0x7f).contains(&c) || (0xa1..=0xff).contains(&c) && c != 0xad
}

/// The labels `tok_get_normal_mode` jumps to after the identifier/number
/// sections.
enum After {
    FStringQuote,
    LetterQuote,
}

impl Lexer {
    pub fn new(text: &str, input: Input) -> Lexer {
        let src = match input {
            Input::Readline => text.as_bytes().to_vec(),
            Input::Str { exec_input } => translate_newlines(text.as_bytes(), exec_input),
        };
        Lexer {
            src,
            src_pos: 0,
            input,
            data: Vec::new(),
            buf: 0,
            cur: 0,
            inp: 0,
            start: None,
            done: Done::Ok,
            pyerr: None,
            indent: 0,
            indstack: [0; MAXINDENT],
            altindstack: [0; MAXINDENT],
            atbol: true,
            pendin: 0,
            lineno: 0,
            first_lineno: 0,
            level: 0,
            parenstack: [0; MAXLEVEL],
            parenlinenostack: [0; MAXLEVEL],
            cont_line: false,
            line_start: 0,
            multi_line_start: 0,
            modes: vec![TokMode::regular()],
            extra_tokens: false,
            comment_newline: false,
            implicit_newline: false,
            barry_as_bdfl: false,
            metadata: None,
        }
    }

    /// The bytes of a token.
    pub fn text(&self, span: Option<(usize, usize)>) -> &[u8] {
        match span {
            Some((a, b)) => &self.data[a..b],
            None => b"",
        }
    }

    /// The first byte of the current token (`tok->start[0]`).
    pub fn start_byte(&self) -> Option<u8> {
        self.start.and_then(|s| self.data.get(s).copied())
    }

    fn mode(&self) -> &TokMode {
        self.modes.last().expect("mode stack is never empty")
    }

    fn mode_mut(&mut self) -> &mut TokMode {
        self.modes.last_mut().expect("mode stack is never empty")
    }

    /// `INSIDE_FSTRING(tok)`.
    fn inside_fstring(&self) -> bool {
        self.modes.len() > 1
    }

    // ----- input -----

    /// `tok->underflow(tok)`: makes the next line available, or returns
    /// false at the end of the input (or on an error).
    fn underflow(&mut self) -> bool {
        match self.input {
            Input::Readline => {
                // tok_underflow_readline
                if self.start.is_none() && !self.inside_fstring() {
                    self.buf = self.inp;
                    self.cur = self.inp;
                }
                // StringIO.readline: up to and including the next '\n'.
                let rest = &self.src[self.src_pos..];
                let n = match rest.iter().position(|&b| b == b'\n') {
                    Some(i) => i + 1,
                    None => rest.len(),
                };
                let line = rest[..n].to_vec();
                self.src_pos += n;
                self.data.truncate(self.inp);
                self.data.extend_from_slice(&line);
                self.inp += n;
                self.line_start = self.cur;
                if self.inp == self.cur {
                    self.done = Done::Eof;
                    return false;
                }
                self.implicit_newline = false;
                if self.data[self.inp - 1] != b'\n' {
                    // Last line does not end in \n, fake one
                    self.data.push(b'\n');
                    self.inp += 1;
                    self.implicit_newline = true;
                }
                self.lineno += 1;
                true
            }
            Input::Str { .. } => {
                // tok_underflow_string: the whole input is the buffer.
                let rest = &self.src[self.src_pos..];
                let n = match rest.iter().position(|&b| b == b'\n') {
                    Some(i) => i + 1,
                    None => {
                        // strchr(inp, '\0'): stops at a NUL byte.
                        let len = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
                        if len == 0 {
                            self.done = Done::Eof;
                            return false;
                        }
                        len
                    }
                };
                let line = rest[..n].to_vec();
                self.src_pos += n;
                self.data.truncate(self.inp);
                self.data.extend_from_slice(&line);
                if self.start.is_none() {
                    self.buf = self.cur;
                }
                self.line_start = self.cur;
                self.lineno += 1;
                self.inp += n;
                true
            }
        }
    }

    /// `tok_nextc`.
    fn nextc(&mut self) -> i32 {
        loop {
            if self.cur != self.inp {
                let c = self.data[self.cur];
                self.cur += 1;
                return c as i32;
            }
            if self.done != Done::Ok {
                return EOF;
            }
            if !self.underflow() {
                self.cur = self.inp;
                return EOF;
            }
            self.line_start = self.cur;
            if self.data[self.line_start..self.inp].contains(&0) {
                self.syntaxerror();
                self.cur = self.inp;
                return EOF;
            }
        }
    }

    /// `tok_backup`.
    fn backup(&mut self, c: i32) {
        if c != EOF {
            self.cur -= 1;
            debug_assert_eq!(self.data[self.cur] as i32, c, "tok_backup: wrong character");
        }
    }

    // ----- errors -----

    /// `_PyTokenizer_syntaxerror`: sets a `SyntaxError` and `E_ERROR`.
    fn syntaxerror(&mut self) -> i32 {
        if self.done == Done::Error {
            return ERRORTOKEN;
        }
        self.pyerr = Some(ErrorKind::SyntaxError);
        self.done = Done::Error;
        ERRORTOKEN
    }

    /// `_PyTokenizer_indenterror`.
    fn indenterror(&mut self) -> i32 {
        self.done = Done::TabSpace;
        self.cur = self.inp;
        ERRORTOKEN
    }

    // ----- helpers -----

    /// `lookahead(tok, test)`.
    fn lookahead(&mut self, test: &[u8]) -> bool {
        let mut i = 0;
        let res;
        loop {
            let c = self.nextc();
            if i == test.len() {
                res = !is_potential_identifier_char(c);
            } else if c == test[i] as i32 {
                i += 1;
                continue;
            } else {
                res = false;
            }
            self.backup(c);
            while i > 0 {
                i -= 1;
                self.backup(test[i] as i32);
            }
            return res;
        }
    }

    /// `verify_end_of_number`.
    fn verify_end_of_number(&mut self, c: i32) -> bool {
        if self.extra_tokens {
            return true;
        }
        let r = if c == ch(b'a') {
            self.lookahead(b"nd")
        } else if c == ch(b'e') {
            self.lookahead(b"lse")
        } else if c == ch(b'f') {
            self.lookahead(b"or")
        } else if c == ch(b'i') {
            let c2 = self.nextc();
            let r = c2 == ch(b'f') || c2 == ch(b'n') || c2 == ch(b's');
            self.backup(c2);
            r
        } else if c == ch(b'o') {
            self.lookahead(b"r")
        } else if c == ch(b'n') {
            self.lookahead(b"ot")
        } else {
            false
        };
        if r {
            // A SyntaxWarning ("invalid ... literal"), which the default
            // warning filters only print.
            self.backup(c);
            self.nextc();
        } else if c < 128 && is_potential_identifier_char(c) {
            self.backup(c);
            self.syntaxerror();
            return false;
        }
        true
    }

    /// `verify_identifier` (only called for names with non-ASCII bytes):
    /// `_PyUnicode_ScanIdentifier` of the name.
    fn verify_identifier(&mut self) -> bool {
        if self.extra_tokens {
            return true;
        }
        let start = self.start.expect("token start");
        // A name's bytes are whole UTF-8 sequences of the (valid) source.
        let s = std::str::from_utf8(&self.data[start..self.cur]).expect("UTF-8 name");
        let chars: Vec<char> = s.chars().collect();
        let invalid = scan_identifier(&chars);
        if invalid < chars.len() {
            if invalid + 1 < chars.len() {
                // Determine the offset in UTF-8 of the character following
                // the invalid character.
                let off: usize = chars[..=invalid].iter().map(|c| c.len_utf8()).sum();
                self.cur = start + off;
            }
            // "invalid character" / "invalid non-printable character"
            self.syntaxerror();
            return false;
        }
        true
    }

    /// `tok_decimal_tail`: returns the next character, or 0 on error.
    fn decimal_tail(&mut self) -> i32 {
        let mut c;
        loop {
            loop {
                c = self.nextc();
                if !is_digit(c) {
                    break;
                }
            }
            if c != ch(b'_') {
                break;
            }
            c = self.nextc();
            if !is_digit(c) {
                self.backup(c);
                self.syntaxerror();
                return 0;
            }
        }
        c
    }

    /// `tok_continuation_line`.
    fn continuation_line(&mut self) -> i32 {
        let mut c = self.nextc();
        if c == ch(b'\r') {
            c = self.nextc();
        }
        if c != ch(b'\n') {
            self.done = Done::LineCont;
            return -1;
        }
        c = self.nextc();
        if c == EOF {
            self.done = Done::Eof;
            self.cur = self.inp;
            return -1;
        }
        self.backup(c);
        c
    }

    /// `token_setup` (`MAKE_TOKEN`).
    fn make(&mut self, typ: i32, span: Option<(usize, usize)>) -> RawToken {
        // ISSTRINGLIT(type)
        let lineno = if typ == STRING || typ == FSTRING_MIDDLE {
            self.first_lineno
        } else {
            self.lineno
        };
        RawToken {
            typ,
            span,
            level: self.level,
            lineno,
            end_lineno: self.lineno,
            metadata: self.metadata.take(),
        }
    }

    /// `INSIDE_FSTRING(tok)` and, if so, the innermost f-string's
    /// `f_string_raw` (what `_PyPegen_decoded_constant_from_token` reads).
    pub fn fstring_raw(&self) -> Option<bool> {
        if self.inside_fstring() {
            Some(self.mode().f_string_raw)
        } else {
            None
        }
    }

    /// `tok->tok_mode_stack_index > 0`.
    pub fn in_fstring(&self) -> bool {
        self.inside_fstring()
    }

    /// `tok->parenlinenostack[i]`.
    pub fn paren_lineno(&self, i: usize) -> i32 {
        self.parenlinenostack[i]
    }

    /// `set_fstring_expr(tok, token, c)`: records the text of a debug
    /// expression (`f"{x=}"`) as the token's metadata. Returns false on an
    /// error.
    fn set_fstring_expr(&mut self) -> bool {
        let m = *self.mode();
        if !m.f_string_debug || self.metadata.is_some() {
            return true;
        }
        let expression = m.last_expr_start.expect("last_expr_start");
        let start = self.start.expect("token start");
        let bytes = &self.data[expression..start];

        // Look for a # character outside of string literals
        let mut hash_detected = false;
        let mut in_string = false;
        let mut quote_char = 0u8;
        let mut i = 0;
        while i < bytes.len() {
            let ch = bytes[i];
            // Skip escaped characters
            if ch == b'\\' {
                i += 2;
                continue;
            }
            // Handle quotes
            if ch == b'"' || ch == b'\'' {
                if !in_string {
                    in_string = true;
                    quote_char = ch;
                } else if ch == quote_char {
                    in_string = false;
                }
                i += 1;
                continue;
            }
            // Check for # outside strings
            if ch == b'#' && !in_string {
                hash_detected = true;
                break;
            }
            i += 1;
        }
        let text: Vec<u8> = if hash_detected {
            let mut result = Vec::with_capacity(bytes.len());
            let mut i = 0;
            in_string = false;
            quote_char = 0;
            while i < bytes.len() {
                let ch = bytes[i];
                // Copy escaped characters as-is.
                if ch == b'\\' {
                    result.push(ch);
                    i += 1;
                    if i < bytes.len() {
                        result.push(bytes[i]);
                        i += 1;
                    }
                    continue;
                }
                if ch == b'"' || ch == b'\'' {
                    if !in_string {
                        in_string = true;
                        quote_char = ch;
                    } else if ch == quote_char {
                        in_string = false;
                    }
                    result.push(ch);
                } else if ch == b'#' && !in_string {
                    // Skip comments
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                    if i < bytes.len() {
                        result.push(b'\n');
                    }
                } else {
                    result.push(ch);
                }
                i += 1;
            }
            result
        } else {
            bytes.to_vec()
        };
        match String::from_utf8(text) {
            Ok(t) => {
                self.metadata = Some(t);
                true
            }
            Err(_) => {
                // PyUnicode_DecodeUTF8 failed
                self.pyerr = Some(ErrorKind::UnicodeDecodeError);
                false
            }
        }
    }

    fn here(&self) -> Option<(usize, usize)> {
        Some((self.start.expect("token start"), self.cur))
    }

    // ----- the lexer -----

    /// `_PyTokenizer_Get`.
    pub fn get(&mut self) -> RawToken {
        self.metadata = None;
        if self.mode().kind == ModeKind::Regular {
            self.get_normal_mode()
        } else {
            self.get_fstring_mode()
        }
    }

    /// `tok_get_normal_mode`.
    fn get_normal_mode(&mut self) -> RawToken {
        let mut c: i32;
        'nextline: loop {
            self.start = None;
            let mut blankline = false;

            // Get indentation level
            if self.atbol {
                let mut col: i32 = 0;
                let mut altcol: i32 = 0;
                self.atbol = false;
                let mut cont_line_col: i32 = 0;
                loop {
                    c = self.nextc();
                    if c == ch(b' ') {
                        col += 1;
                        altcol += 1;
                    } else if c == ch(b'\t') {
                        col = (col / TABSIZE + 1) * TABSIZE;
                        altcol = (altcol / ALTTABSIZE + 1) * ALTTABSIZE;
                    } else if c == 0x0c {
                        col = 0;
                        altcol = 0;
                    } else if c == ch(b'\\') {
                        cont_line_col = if cont_line_col != 0 {
                            cont_line_col
                        } else {
                            col
                        };
                        c = self.continuation_line();
                        if c == -1 {
                            return self.make(ERRORTOKEN, None);
                        }
                    } else if c == EOF && self.pyerr.is_some() {
                        return self.make(ERRORTOKEN, None);
                    } else {
                        break;
                    }
                }
                self.backup(c);
                if c == ch(b'#') || c == ch(b'\n') || c == ch(b'\r') {
                    // Lines with only whitespace and/or comments shouldn't
                    // affect the indentation (no interactive prompt here).
                    blankline = true;
                }
                if !blankline && self.level == 0 {
                    if cont_line_col != 0 {
                        col = cont_line_col;
                        altcol = cont_line_col;
                    }
                    if col == self.indstack[self.indent] {
                        // No change
                        if altcol != self.altindstack[self.indent] {
                            let t = self.indenterror();
                            return self.make(t, None);
                        }
                    } else if col > self.indstack[self.indent] {
                        // Indent -- always one
                        if self.indent + 1 >= MAXINDENT {
                            self.done = Done::TooDeep;
                            self.cur = self.inp;
                            return self.make(ERRORTOKEN, None);
                        }
                        if altcol <= self.altindstack[self.indent] {
                            let t = self.indenterror();
                            return self.make(t, None);
                        }
                        self.pendin += 1;
                        self.indent += 1;
                        self.indstack[self.indent] = col;
                        self.altindstack[self.indent] = altcol;
                    } else {
                        // Dedent -- any number, must be consistent
                        while self.indent > 0 && col < self.indstack[self.indent] {
                            self.pendin -= 1;
                            self.indent -= 1;
                        }
                        if col != self.indstack[self.indent] {
                            self.done = Done::Dedent;
                            self.cur = self.inp;
                            return self.make(ERRORTOKEN, None);
                        }
                        if altcol != self.altindstack[self.indent] {
                            let t = self.indenterror();
                            return self.make(t, None);
                        }
                    }
                }
            }

            self.start = Some(self.cur);

            // Return pending indents/dedents
            if self.pendin != 0 {
                if self.pendin < 0 {
                    let span = if self.extra_tokens {
                        Some((self.cur, self.cur))
                    } else {
                        None
                    };
                    self.pendin += 1;
                    return self.make(DEDENT, span);
                } else {
                    let span = if self.extra_tokens {
                        Some((self.buf, self.cur))
                    } else {
                        None
                    };
                    self.pendin -= 1;
                    return self.make(INDENT, span);
                }
            }

            // Peek ahead at the next character
            c = self.nextc();
            self.backup(c);

            'again: loop {
                self.start = None;
                // Skip spaces
                loop {
                    c = self.nextc();
                    if !(c == ch(b' ') || c == ch(b'\t') || c == 0x0c) {
                        break;
                    }
                }

                // Set start of current token
                self.start = Some(self.cur.saturating_sub(1));

                // Skip comment, unless it's a type comment
                if c == ch(b'#') {
                    while c != EOF && c != ch(b'\n') && c != ch(b'\r') {
                        c = self.nextc();
                    }
                    if self.extra_tokens {
                        let p = self.start.expect("comment start");
                        self.backup(c); // don't eat the newline or EOF
                        self.comment_newline = blankline;
                        return self.make(COMMENT, Some((p, self.cur)));
                    }
                }

                // Check for EOF and errors now
                if c == EOF {
                    if self.level != 0 {
                        return self.make(ERRORTOKEN, None);
                    }
                    let t = if self.done == Done::Eof {
                        ENDMARKER
                    } else {
                        ERRORTOKEN
                    };
                    return self.make(t, None);
                }

                // Identifier (most frequent token!)
                let mut after: Option<After> = None;
                if is_potential_identifier_start(c) {
                    // Process the various legal combinations of b"", r"",
                    // u"", and f"".
                    let (mut saw_b, mut saw_r, mut saw_u, mut saw_f) = (false, false, false, false);
                    loop {
                        if !(saw_b || saw_u || saw_f) && (c == ch(b'b') || c == ch(b'B')) {
                            saw_b = true;
                        } else if !(saw_b || saw_u || saw_r || saw_f)
                            && (c == ch(b'u') || c == ch(b'U'))
                        {
                            saw_u = true;
                        } else if !(saw_r || saw_u) && (c == ch(b'r') || c == ch(b'R')) {
                            saw_r = true;
                        } else if !(saw_f || saw_b || saw_u) && (c == ch(b'f') || c == ch(b'F')) {
                            saw_f = true;
                        } else {
                            break;
                        }
                        c = self.nextc();
                        if c == ch(b'"') || c == ch(b'\'') {
                            after = Some(if saw_f {
                                After::FStringQuote
                            } else {
                                After::LetterQuote
                            });
                            break;
                        }
                    }
                    if after.is_none() {
                        let mut nonascii = false;
                        while is_potential_identifier_char(c) {
                            if c >= 128 {
                                nonascii = true;
                            }
                            c = self.nextc();
                        }
                        self.backup(c);
                        if nonascii && !self.verify_identifier() {
                            return self.make(ERRORTOKEN, None);
                        }
                        let span = self.here();
                        return self.make(NAME, span);
                    }
                }

                if after.is_none() {
                    if c == ch(b'\r') {
                        c = self.nextc();
                    }

                    // Newline
                    if c == ch(b'\n') {
                        self.atbol = true;
                        if blankline || self.level > 0 {
                            if self.extra_tokens {
                                if self.comment_newline {
                                    self.comment_newline = false;
                                }
                                let span = self.here();
                                return self.make(NL, span);
                            }
                            continue 'nextline;
                        }
                        if self.comment_newline && self.extra_tokens {
                            self.comment_newline = false;
                            let span = self.here();
                            return self.make(NL, span);
                        }
                        let span = Some((self.start.expect("start"), self.cur - 1));
                        self.cont_line = false;
                        return self.make(NEWLINE, span);
                    }

                    // Period or number starting with period?
                    let mut number: Option<NumState> = None;
                    if c == ch(b'.') {
                        c = self.nextc();
                        if is_digit(c) {
                            number = Some(NumState::Fraction);
                        } else if c == ch(b'.') {
                            c = self.nextc();
                            if c == ch(b'.') {
                                let span = self.here();
                                return self.make(ELLIPSIS, span);
                            } else {
                                self.backup(c);
                            }
                            self.backup(ch(b'.'));
                        } else {
                            self.backup(c);
                        }
                        if number.is_none() {
                            let span = self.here();
                            return self.make(DOT, span);
                        }
                    }

                    // Number
                    if number.is_some() || is_digit(c) {
                        return self.number(c, number);
                    }
                }

                // f_string_quote:
                if !matches!(after, Some(After::LetterQuote)) {
                    let s0 = self.data[self.start.expect("start")].to_ascii_lowercase();
                    if (s0 == b'f' || s0 == b'r') && (c == ch(b'\'') || c == ch(b'"')) {
                        return self.fstring_start(c);
                    }
                }

                // letter_quote: String
                if c == ch(b'\'') || c == ch(b'"') {
                    return self.string(c);
                }

                // Line continuation
                if c == ch(b'\\') {
                    if self.continuation_line() == -1 {
                        return self.make(ERRORTOKEN, None);
                    }
                    self.cont_line = true;
                    continue 'again; // Read next line
                }

                return self.punctuation(c);
            }
        }
    }

    /// The number section of `tok_get_normal_mode`; `state` is where a
    /// `goto` entered it (`fraction` for `.5`).
    fn number(&mut self, c0: i32, state: Option<NumState>) -> RawToken {
        let mut c = c0;
        let mut state = state.unwrap_or(NumState::Start);
        loop {
            match state {
                NumState::Start => {
                    if c == ch(b'0') {
                        // Hex, octal or binary -- maybe.
                        c = self.nextc();
                        if c == ch(b'x') || c == ch(b'X') {
                            // Hex
                            c = self.nextc();
                            loop {
                                if c == ch(b'_') {
                                    c = self.nextc();
                                }
                                if !is_xdigit(c) {
                                    self.backup(c);
                                    let t = self.syntaxerror();
                                    return self.make(t, None);
                                }
                                loop {
                                    c = self.nextc();
                                    if !is_xdigit(c) {
                                        break;
                                    }
                                }
                                if c != ch(b'_') {
                                    break;
                                }
                            }
                            if !self.verify_end_of_number(c) {
                                return self.make(ERRORTOKEN, None);
                            }
                        } else if c == ch(b'o') || c == ch(b'O') {
                            // Octal
                            c = self.nextc();
                            loop {
                                if c == ch(b'_') {
                                    c = self.nextc();
                                }
                                if c < ch(b'0') || c >= ch(b'8') {
                                    if is_digit(c) {
                                        let t = self.syntaxerror();
                                        return self.make(t, None);
                                    } else {
                                        self.backup(c);
                                        let t = self.syntaxerror();
                                        return self.make(t, None);
                                    }
                                }
                                loop {
                                    c = self.nextc();
                                    if !(ch(b'0') <= c && c < ch(b'8')) {
                                        break;
                                    }
                                }
                                if c != ch(b'_') {
                                    break;
                                }
                            }
                            if is_digit(c) {
                                let t = self.syntaxerror();
                                return self.make(t, None);
                            }
                            if !self.verify_end_of_number(c) {
                                return self.make(ERRORTOKEN, None);
                            }
                        } else if c == ch(b'b') || c == ch(b'B') {
                            // Binary
                            c = self.nextc();
                            loop {
                                if c == ch(b'_') {
                                    c = self.nextc();
                                }
                                if c != ch(b'0') && c != ch(b'1') {
                                    if is_digit(c) {
                                        let t = self.syntaxerror();
                                        return self.make(t, None);
                                    } else {
                                        self.backup(c);
                                        let t = self.syntaxerror();
                                        return self.make(t, None);
                                    }
                                }
                                loop {
                                    c = self.nextc();
                                    if !(c == ch(b'0') || c == ch(b'1')) {
                                        break;
                                    }
                                }
                                if c != ch(b'_') {
                                    break;
                                }
                            }
                            if is_digit(c) {
                                let t = self.syntaxerror();
                                return self.make(t, None);
                            }
                            if !self.verify_end_of_number(c) {
                                return self.make(ERRORTOKEN, None);
                            }
                        } else {
                            let mut nonzero = false;
                            // maybe old-style octal; c is first char of it
                            // in any case, allow '0' as a literal
                            loop {
                                if c == ch(b'_') {
                                    c = self.nextc();
                                    if !is_digit(c) {
                                        self.backup(c);
                                        let t = self.syntaxerror();
                                        return self.make(t, None);
                                    }
                                }
                                if c != ch(b'0') {
                                    break;
                                }
                                c = self.nextc();
                            }
                            if is_digit(c) {
                                nonzero = true;
                                c = self.decimal_tail();
                                if c == 0 {
                                    return self.make(ERRORTOKEN, None);
                                }
                            }
                            if c == ch(b'.') {
                                c = self.nextc();
                                state = NumState::Fraction;
                                continue;
                            } else if c == ch(b'e') || c == ch(b'E') {
                                state = NumState::Exponent;
                                continue;
                            } else if c == ch(b'j') || c == ch(b'J') {
                                state = NumState::Imaginary;
                                continue;
                            } else if nonzero && !self.extra_tokens {
                                // Old-style octal: now disallowed.
                                self.backup(c);
                                let t = self.syntaxerror();
                                return self.make(t, None);
                            }
                            if !self.verify_end_of_number(c) {
                                return self.make(ERRORTOKEN, None);
                            }
                        }
                        state = NumState::Done;
                        continue;
                    }
                    // Decimal
                    c = self.decimal_tail();
                    if c == 0 {
                        return self.make(ERRORTOKEN, None);
                    }
                    // Accept floating-point numbers.
                    if c == ch(b'.') {
                        c = self.nextc();
                        state = NumState::Fraction;
                    } else {
                        state = NumState::AfterFraction;
                    }
                }
                NumState::Fraction => {
                    // Fraction
                    if is_digit(c) {
                        c = self.decimal_tail();
                        if c == 0 {
                            return self.make(ERRORTOKEN, None);
                        }
                    }
                    state = NumState::AfterFraction;
                }
                NumState::AfterFraction => {
                    if c == ch(b'e') || c == ch(b'E') {
                        state = NumState::Exponent;
                    } else {
                        state = NumState::AfterExponent;
                    }
                }
                NumState::Exponent => {
                    let e = c;
                    // Exponent part
                    c = self.nextc();
                    if c == ch(b'+') || c == ch(b'-') {
                        c = self.nextc();
                        if !is_digit(c) {
                            self.backup(c);
                            let t = self.syntaxerror();
                            return self.make(t, None);
                        }
                    } else if !is_digit(c) {
                        self.backup(c);
                        if !self.verify_end_of_number(e) {
                            return self.make(ERRORTOKEN, None);
                        }
                        self.backup(e);
                        let span = self.here();
                        return self.make(NUMBER, span);
                    }
                    c = self.decimal_tail();
                    if c == 0 {
                        return self.make(ERRORTOKEN, None);
                    }
                    state = NumState::AfterExponent;
                }
                NumState::AfterExponent => {
                    if c == ch(b'j') || c == ch(b'J') {
                        state = NumState::Imaginary;
                    } else {
                        if !self.verify_end_of_number(c) {
                            return self.make(ERRORTOKEN, None);
                        }
                        state = NumState::Done;
                    }
                }
                NumState::Imaginary => {
                    // Imaginary part
                    c = self.nextc();
                    if !self.verify_end_of_number(c) {
                        return self.make(ERRORTOKEN, None);
                    }
                    state = NumState::Done;
                }
                NumState::Done => {
                    self.backup(c);
                    let span = self.here();
                    return self.make(NUMBER, span);
                }
            }
        }
    }

    /// The `f_string_quote:` section: an f-string's opening quote.
    fn fstring_start(&mut self, c: i32) -> RawToken {
        let quote = c as u8;
        let mut quote_size = 1;
        self.first_lineno = self.lineno;
        self.multi_line_start = self.line_start;

        // Find the quote size and start of string
        let after_quote = self.nextc();
        if after_quote == quote as i32 {
            let after_after_quote = self.nextc();
            if after_after_quote == quote as i32 {
                quote_size = 3;
            } else {
                self.backup(after_after_quote);
                self.backup(after_quote);
            }
        }
        if after_quote != quote as i32 {
            self.backup(after_quote);
        }

        let span = self.here();
        if self.modes.len() >= MAXFSTRINGLEVEL {
            let t = self.syntaxerror();
            return self.make(t, None);
        }
        let start = self.start.expect("start");
        let first = self.data[start];
        let raw = match first {
            b'F' | b'f' => self.data[start + 1].eq_ignore_ascii_case(&b'r'),
            b'R' | b'r' => true,
            _ => unreachable!("f-string prefix"),
        };
        self.modes.push(TokMode {
            kind: ModeKind::FString,
            curly_bracket_depth: 0,
            curly_bracket_expr_start_depth: -1,
            f_string_quote: quote,
            f_string_quote_size: quote_size,
            f_string_raw: raw,
            f_string_start: start,
            f_string_multi_line_start: self.line_start,
            f_string_line_start: self.lineno,
            last_expr_start: None,
            f_string_debug: false,
            in_format_spec: false,
        });
        self.make(FSTRING_START, span)
    }

    /// The `letter_quote:` section: a string literal.
    fn string(&mut self, c0: i32) -> RawToken {
        let quote = c0;
        let mut quote_size = 1;
        let mut end_quote_size = 0;
        self.first_lineno = self.lineno;
        self.multi_line_start = self.line_start;

        // Find the quote size and start of string
        let mut c = self.nextc();
        if c == quote {
            c = self.nextc();
            if c == quote {
                quote_size = 3;
            } else {
                end_quote_size = 1; // empty string found
            }
        }
        if c != quote {
            self.backup(c);
        }

        // Get rest of string
        while end_quote_size != quote_size {
            c = self.nextc();
            if self.done == Done::Error {
                return self.make(ERRORTOKEN, None);
            }
            if c == EOF || (quote_size == 1 && c == ch(b'\n')) {
                // shift the tok_state's location into the start of string,
                // and report the error from the initial quote character
                self.cur = self.start.expect("start") + 1;
                self.line_start = self.multi_line_start;
                self.lineno = self.first_lineno;
                if self.inside_fstring() {
                    let m = self.mode();
                    if m.f_string_quote as i32 == quote && m.f_string_quote_size == quote_size {
                        let t = self.syntaxerror();
                        return self.make(t, None);
                    }
                }
                self.syntaxerror();
                if c != ch(b'\n') {
                    self.done = if quote_size == 3 {
                        Done::Eofs
                    } else {
                        Done::Eols
                    };
                }
                return self.make(ERRORTOKEN, None);
            }
            if c == quote {
                end_quote_size += 1;
            } else {
                end_quote_size = 0;
                if c == ch(b'\\') {
                    c = self.nextc(); // skip escaped char
                    if c == ch(b'\r') {
                        self.nextc();
                    }
                }
            }
        }
        let span = self.here();
        self.make(STRING, span)
    }

    /// From the f-string punctuation check to the end of
    /// `tok_get_normal_mode`.
    fn punctuation(&mut self, c: i32) -> RawToken {
        // Punctuation character
        let is_punctuation = c == ch(b':') || c == ch(b'}') || c == ch(b'!') || c == ch(b'{');
        if is_punctuation && self.inside_fstring() && self.mode().inside_expr() {
            let m = *self.mode();
            // This code block gets executed before the curly_bracket_depth
            // is incremented by the `{` case, so for ensuring that we are
            // on the 0th level, we need to adjust it manually
            let cursor = m.curly_bracket_depth - i32::from(c != ch(b'{'));
            let in_format_spec = m.in_format_spec;
            let cursor_in_format_with_debug = cursor == 1 && (m.f_string_debug || in_format_spec);
            let cursor_valid = cursor == 0 || cursor_in_format_with_debug;
            if cursor_valid && c != ch(b'{') && !self.set_fstring_expr() {
                return self.make(ERRORTOKEN, None);
            }
            if c == ch(b':') && cursor == m.curly_bracket_expr_start_depth {
                let mm = self.mode_mut();
                mm.kind = ModeKind::FString;
                mm.in_format_spec = true;
                let span = self.here();
                return self.make(one_char(c), span);
            }
        }

        // Check for two-character token
        {
            let c2 = self.nextc();
            let mut current_token = two_chars(c, c2);
            if c == ch(b'<') && c2 == ch(b'>') && !self.barry_as_bdfl {
                current_token = OP;
            }
            if current_token != OP {
                let c3 = self.nextc();
                let current_token3 = three_chars(c, c2, c3);
                if current_token3 != OP {
                    current_token = current_token3;
                } else {
                    self.backup(c3);
                }
                let span = self.here();
                return self.make(current_token, span);
            }
            self.backup(c2);
        }

        // Keep track of parentheses nesting level
        let inside = self.inside_fstring();
        if c == ch(b'(') || c == ch(b'[') || c == ch(b'{') {
            if self.level >= MAXLEVEL {
                let t = self.syntaxerror();
                return self.make(t, None);
            }
            self.parenstack[self.level] = c as u8;
            self.parenlinenostack[self.level] = self.lineno;
            self.level += 1;
            if inside {
                self.mode_mut().curly_bracket_depth += 1;
            }
        } else if c == ch(b')') || c == ch(b']') || c == ch(b'}') {
            if inside && self.mode().curly_bracket_depth == 0 && c == ch(b'}') {
                let t = self.syntaxerror();
                return self.make(t, None);
            }
            if !self.extra_tokens && self.level == 0 {
                let t = self.syntaxerror();
                return self.make(t, None);
            }
            if self.level > 0 {
                self.level -= 1;
                let opening = self.parenstack[self.level] as i32;
                if !self.extra_tokens
                    && !((opening == ch(b'(') && c == ch(b')'))
                        || (opening == ch(b'[') && c == ch(b']'))
                        || (opening == ch(b'{') && c == ch(b'}')))
                {
                    let t = self.syntaxerror();
                    return self.make(t, None);
                }
            }
            if inside {
                let m = self.mode_mut();
                m.curly_bracket_depth -= 1;
                if m.curly_bracket_depth < 0 {
                    let t = self.syntaxerror();
                    return self.make(t, None);
                }
                let m = self.mode_mut();
                if c == ch(b'}') && m.curly_bracket_depth == m.curly_bracket_expr_start_depth {
                    m.curly_bracket_expr_start_depth -= 1;
                    m.kind = ModeKind::FString;
                    m.in_format_spec = false;
                    m.f_string_debug = false;
                }
            }
        }

        if !is_printable_byte(c) {
            let t = self.syntaxerror();
            return self.make(t, None);
        }

        if c == ch(b'=') && self.mode().inside_expr_at_top() {
            self.mode_mut().f_string_debug = true;
        }

        // Punctuation character
        let span = self.here();
        self.make(one_char(c), span)
    }

    /// `tok_get_fstring_mode`.
    fn get_fstring_mode(&mut self) -> RawToken {
        let mut end_quote_size = 0;
        let mut unicode_escape = false;

        self.start = Some(self.cur);
        self.first_lineno = self.lineno;

        // If we start with a bracket, we defer to the normal mode as there
        // is nothing for us to tokenize before it.
        let start_char = self.nextc();
        if start_char == ch(b'{') {
            let peek1 = self.nextc();
            self.backup(peek1);
            if peek1 != ch(b'{') {
                let cur = self.cur;
                self.mode_mut().last_expr_start = Some(cur);
            }
            self.backup(start_char);
            if peek1 != ch(b'{') {
                let m = self.mode_mut();
                m.curly_bracket_expr_start_depth += 1;
                if m.curly_bracket_expr_start_depth >= MAX_EXPR_NESTING {
                    let t = self.syntaxerror();
                    return self.make(t, None);
                }
                self.mode_mut().kind = ModeKind::Regular;
                return self.get_normal_mode();
            }
        } else {
            self.backup(start_char);
        }

        // Check if we are at the end of the string
        let m = *self.mode();
        let mut at_end = true;
        for _ in 0..m.f_string_quote_size {
            let quote = self.nextc();
            if quote != m.f_string_quote as i32 {
                self.backup(quote);
                at_end = false;
                break;
            }
        }
        if at_end {
            let span = self.here();
            self.modes.pop();
            return self.make(FSTRING_END, span);
        }

        // f_string_middle:
        self.multi_line_start = self.line_start;
        while end_quote_size != self.mode().f_string_quote_size {
            let c = self.nextc();
            if self.done == Done::Error {
                return self.make(ERRORTOKEN, None);
            }
            let m = *self.mode();
            let in_format_spec = m.in_format_spec && m.inside_expr();

            if c == EOF || (m.f_string_quote_size == 1 && c == ch(b'\n')) {
                // If we are in a format spec and we found a newline, it
                // means that the format spec ends here and we should return
                // to the regular mode.
                if in_format_spec && c == ch(b'\n') {
                    if m.f_string_quote_size == 1 {
                        let t = self.syntaxerror();
                        return self.make(t, None);
                    }
                    self.backup(c);
                    let mm = self.mode_mut();
                    mm.kind = ModeKind::Regular;
                    mm.in_format_spec = false;
                    let span = self.here();
                    return self.make(FSTRING_MIDDLE, span);
                }

                // shift the tok_state's location into the start of string,
                // and report the error from the initial quote character
                self.cur = m.f_string_start + 1;
                self.line_start = m.f_string_multi_line_start;
                self.lineno = m.f_string_line_start;
                self.syntaxerror();
                if m.f_string_quote_size == 3 && c != ch(b'\n') {
                    self.done = Done::Eofs;
                }
                return self.make(ERRORTOKEN, None);
            }

            if c == m.f_string_quote as i32 {
                end_quote_size += 1;
                continue;
            } else {
                end_quote_size = 0;
            }

            if c == ch(b'{') {
                let peek = self.nextc();
                let span;
                if peek != ch(b'{') || in_format_spec {
                    self.backup(peek);
                    let cur = self.cur;
                    self.backup(c);
                    let mm = self.mode_mut();
                    mm.last_expr_start = Some(cur);
                    mm.curly_bracket_expr_start_depth += 1;
                    if mm.curly_bracket_expr_start_depth >= MAX_EXPR_NESTING {
                        let t = self.syntaxerror();
                        return self.make(t, None);
                    }
                    let mm = self.mode_mut();
                    mm.kind = ModeKind::Regular;
                    mm.in_format_spec = false;
                    span = self.here();
                } else {
                    span = Some((self.start.expect("start"), self.cur - 1));
                }
                return self.make(FSTRING_MIDDLE, span);
            } else if c == ch(b'}') {
                if unicode_escape {
                    let span = self.here();
                    return self.make(FSTRING_MIDDLE, span);
                }
                let peek = self.nextc();

                // The tokenizer can only be in the format spec if we have
                // already completed the expression scanning (indicated by
                // the end of the expression being set) and we are not at
                // the top level of the bracket stack (-1 is the top level).
                // Since format specifiers can't legally use double
                // brackets, we can bypass it here.
                let cursor = m.curly_bracket_depth;
                let span;
                if peek == ch(b'}') && !in_format_spec && cursor == 0 {
                    span = Some((self.start.expect("start"), self.cur - 1));
                } else {
                    self.backup(peek);
                    self.backup(c);
                    let mm = self.mode_mut();
                    mm.kind = ModeKind::Regular;
                    mm.in_format_spec = false;
                    span = self.here();
                }
                return self.make(FSTRING_MIDDLE, span);
            } else if c == ch(b'\\') {
                let mut peek = self.nextc();
                if peek == ch(b'\r') {
                    peek = self.nextc();
                }
                // Special case when the backslash is right before a curly
                // brace. We have to restore and return the control back to
                // the loop for the next iteration.
                if peek == ch(b'{') || peek == ch(b'}') {
                    // (a SyntaxWarning for a non-raw f-string, only printed)
                    self.backup(peek);
                    continue;
                }

                if !m.f_string_raw && peek == ch(b'N') {
                    // Handle named unicode escapes (\N{BULLET})
                    peek = self.nextc();
                    if peek == ch(b'{') {
                        unicode_escape = true;
                    } else {
                        self.backup(peek);
                    }
                }
                // else: skip the escaped character
            }
        }

        // Backup the f-string quotes to emit a final FSTRING_MIDDLE and add
        // the quotes to the FSTRING_END in the next tokenizer iteration.
        let m = *self.mode();
        for _ in 0..m.f_string_quote_size {
            self.backup(m.f_string_quote as i32);
        }
        let span = self.here();
        self.make(FSTRING_MIDDLE, span)
    }
}

/// `_PyUnicode_ScanIdentifier`: the index of the first character that
/// cannot be part of an identifier (the length if there is none).
pub(crate) fn scan_identifier(chars: &[char]) -> usize {
    let Some(&first) = chars.first() else {
        return 0;
    };
    if !is_xid_start(first) && first != '_' {
        return 0;
    }
    for (i, &c) in chars.iter().enumerate().skip(1) {
        if !is_xid_continue(c) {
            return i;
        }
    }
    chars.len()
}

/// Where the number section of `tok_get_normal_mode` is (its labels).
#[derive(Clone, Copy)]
enum NumState {
    Start,
    Fraction,
    AfterFraction,
    Exponent,
    AfterExponent,
    Imaginary,
    Done,
}

/// `_PyTokenizer_translate_newlines(s, exec_input, preserve_crlf=0)`.
fn translate_newlines(s: &[u8], exec_input: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len() + 1);
    let mut skip_next_lf = false;
    let mut i = 0;
    let mut c = 0u8;
    // strlen(s): the C loop stops at a NUL byte.
    let s = match s.iter().position(|&b| b == 0) {
        Some(n) => &s[..n],
        None => s,
    };
    while i < s.len() {
        c = s[i];
        if skip_next_lf {
            skip_next_lf = false;
            if c == b'\n' {
                i += 1;
                if i >= s.len() {
                    c = 0;
                    break;
                }
                c = s[i];
            }
        }
        if c == b'\r' {
            skip_next_lf = true;
            c = b'\n';
        }
        out.push(c);
        i += 1;
    }
    // If this is exec input, add a newline to the end of the string if
    // there isn't one already.
    if exec_input && c != b'\n' && c != 0 {
        out.push(b'\n');
    }
    out
}
