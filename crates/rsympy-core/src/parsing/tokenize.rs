//! Python 3.13's `tokenize` module as `sympy_parser` uses it:
//! `generate_tokens(StringIO(s).readline)` and `untokenize` of
//! `(type, string)` pairs.

use crate::error::{ErrorKind, raise};

use super::lexer::{self, Done, Input, Lexer};

pub use super::lexer::{
    COMMENT, DEDENT, ENDMARKER, ERRORTOKEN, FSTRING_END, FSTRING_MIDDLE, FSTRING_START, INDENT,
    NAME, NEWLINE, NL, NUMBER, OP, STRING,
};

/// `tokenize.ENCODING`.
pub const ENCODING: i32 = 65;

/// A token as SymPy keeps it: `(toknum, tokval)`.
pub type Token = (i32, String);

/// The token's text as a `str` (`PyUnicode_FromStringAndSize`, which
/// raises `UnicodeDecodeError` for a token cut out of a UTF-8 sequence).
pub(crate) fn decode(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(s) => s.to_string(),
        Err(_) => raise(
            ErrorKind::UnicodeDecodeError,
            "'utf-8' codec can't decode token bytes",
        ),
    }
}

/// `tokenize.generate_tokens(StringIO(s).readline)`, collected into a
/// list as `stringify_expr` does: the `_tokenize.TokenizerIter` with
/// `extra_tokens=True`, and `_generate_tokens_from_c_tokenizer`'s
/// conversion of a plain `SyntaxError` into `TokenError`.
pub fn generate_tokens(s: &str) -> Vec<Token> {
    let mut lx = Lexer::new(s, Input::Readline);
    lx.extra_tokens = true;
    let mut out = Vec::new();
    loop {
        let t = lx.get();
        if t.typ == ERRORTOKEN {
            raise(tokenizer_error(&lx), "tokenize error");
        }
        let mut typ = t.typ;
        let mut text = decode(lx.text(t.span));
        // tokenizeriter_next: adjustments to match the original Python
        // tokenize implementation.
        if typ > DEDENT && typ < OP {
            typ = OP;
        } else if typ == NEWLINE {
            if !lx.implicit_newline {
                text = if lx.start_byte() == Some(b'\r') {
                    "\r\n".to_string()
                } else {
                    "\n".to_string()
                };
            }
        } else if typ == NL && lx.implicit_newline {
            text = String::new();
        }
        out.push((typ, text));
        if typ == lexer::ENDMARKER {
            return out;
        }
    }
}

/// The exception `generate_tokens` raises for an `ERRORTOKEN`
/// (`_tokenizer_error`, then `TokenError` for a plain `SyntaxError`).
fn tokenizer_error(lx: &Lexer) -> ErrorKind {
    if let Some(kind) = lx.pyerr {
        return if kind == ErrorKind::SyntaxError {
            ErrorKind::TokenError
        } else {
            kind
        };
    }
    match lx.done {
        Done::Dedent | Done::TooDeep => ErrorKind::IndentationError,
        Done::TabSpace => ErrorKind::TabError,
        // E_EOF, E_LINECONT and the rest are SyntaxErrors.
        _ => ErrorKind::TokenError,
    }
}

/// `tokenize.untokenize(tokens)` for 2-tuples (`Untokenizer.compat`).
pub fn untokenize(tokens: &[Token]) -> String {
    let mut out: Vec<String> = Vec::new();
    let Some(first) = tokens.first() else {
        return String::new();
    };
    let mut indents: Vec<String> = Vec::new();
    let mut startline = first.0 == NEWLINE || first.0 == NL;
    let mut prevstring = false;
    let mut in_fstring = 0i64;
    let mut prev_type: Option<i32> = None;

    for (toknum, tokval) in tokens {
        let toknum = *toknum;
        let mut tokval = tokval.clone();
        if toknum == ENCODING {
            // self.encoding = tokval: untokenize would then return bytes.
            crate::error::not_ported("untokenize with an ENCODING token");
        }

        if toknum == NAME || toknum == NUMBER {
            tokval.push(' ');
        }

        // Insert a space between two consecutive strings
        if toknum == STRING {
            if prevstring {
                tokval.insert(0, ' ');
            }
            prevstring = true;
        } else {
            prevstring = false;
        }

        if toknum == FSTRING_START {
            in_fstring += 1;
        } else if toknum == FSTRING_END {
            in_fstring -= 1;
        }
        if toknum == INDENT {
            indents.push(tokval);
            continue;
        } else if toknum == DEDENT {
            if indents.pop().is_none() {
                raise(ErrorKind::IndexError, "pop from empty list");
            }
            continue;
        } else if toknum == NEWLINE || toknum == NL {
            startline = true;
        } else if startline && !indents.is_empty() {
            out.push(indents.last().expect("non-empty").clone());
            startline = false;
        } else if toknum == FSTRING_MIDDLE {
            tokval = escape_brackets(&tokval);
        }

        // Insert a space between two consecutive brackets if we are in an
        // f-string
        if (tokval == "{" || tokval == "}")
            && out.last().is_some_and(|l| *l == tokval)
            && in_fstring != 0
        {
            tokval.insert(0, ' ');
        }

        // Insert a space between two consecutive f-strings
        if (toknum == STRING || toknum == FSTRING_START)
            && matches!(prev_type, Some(STRING) | Some(FSTRING_END))
        {
            out.push(" ".to_string());
        }

        out.push(tokval);
        prev_type = Some(toknum);
    }
    out.concat()
}

/// `Untokenizer.escape_brackets`.
fn escape_brackets(token: &str) -> String {
    let mut characters: Vec<char> = Vec::new();
    let mut consume_until_next_bracket = false;
    for character in token.chars() {
        if character == '}' {
            if consume_until_next_bracket {
                consume_until_next_bracket = false;
            } else {
                characters.push(character);
            }
        }
        if character == '{' {
            // characters[-2::-1]: from the second-to-last backwards.
            let n_backslashes = if characters.len() >= 2 {
                characters[..characters.len() - 1]
                    .iter()
                    .rev()
                    .take_while(|&&c| c == '\\')
                    .count()
            } else {
                0
            };
            // An odd count means at least two characters, so
            // characters[-1] exists.
            if n_backslashes % 2 == 0 || *characters.last().expect("non-empty") != 'N' {
                characters.push(character);
            } else {
                consume_until_next_bracket = true;
            }
        }
        characters.push(character);
    }
    characters.into_iter().collect()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn simple_stream() {
        let t = generate_tokens("2x");
        assert_eq!(
            t,
            vec![
                (NUMBER, "2".to_string()),
                (NAME, "x".to_string()),
                (NEWLINE, String::new()),
                (ENDMARKER, String::new())
            ]
        );
        assert_eq!(untokenize(&t), "2 x ");
    }
}
