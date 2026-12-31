//! What is wrong with a text that SymPy could not read, in words for the
//! person who typed it. SymPy's messages are for programmers ("TokenError").
//!
//! This runs only after SymPy has refused the text, so it decides nothing: it
//! looks for the first thing that nobody could read.

/// What is wrong, and at which character of the text it is.
pub(crate) type Problem = (String, Option<usize>);

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Number,
    /// A variable or a function.
    Name,
    /// Something complete, or of which we know nothing.
    Thing,
    /// Needs something on both sides.
    Between,
    /// `^` and `_` in LaTeX: may also follow a function.
    Raise,
    /// `+` and `-`: may stand at the beginning.
    Sign,
    /// Needs something after it: `\sin`.
    Before,
    /// `\frac`.
    Fraction,
    /// `!`
    After,
    Comma,
    Open,
    Close,
    /// `=` alone.
    Equals,
    /// Python's own signs and words: anything may stand beside it.
    Python,
}

struct Token {
    kind: Kind,
    text: String,
    at: usize,
}

/// Looks for the mistake in a text; `implicit` if `2x` is a product.
pub(crate) fn plain(text: &str, implicit: bool) -> Option<Problem> {
    match plain_tokens(text) {
        Ok(tokens) => brackets(&tokens).or_else(|| order(&tokens, implicit, false)),
        Err(problem) => Some(problem),
    }
}

/// The same for LaTeX.
pub(crate) fn latex(text: &str) -> Option<Problem> {
    let tokens = latex_tokens(text);
    let bars = || {
        let bars: Vec<usize> = (text.chars().enumerate())
            .filter(|(_, c)| *c == '|')
            .map(|(i, _)| i)
            .collect();
        (bars.len() % 2 == 1).then(|| ("a bar | is missing".into(), bars.last().copied()))
    };
    (brackets(&tokens).or_else(|| order(&tokens, true, true))).or_else(bars)
}

/// The two sides of an equation.
pub(crate) fn sides(text: &str) -> Result<(&str, &str), Problem> {
    let Some((left, right)) = text.split_once('=') else {
        return Err(("there is no = in this equation".into(), None));
    };
    let at = Some(left.chars().count());
    if left.ends_with(['<', '>', '!']) {
        return Err(("it is no equation".into(), at));
    }
    if let Some(i) = right.find('=') {
        let second = left.chars().count() + 1 + right[..i].chars().count();
        return Err(("there is a second = in this equation".into(), Some(second)));
    }
    Ok((left, right))
}

/// What SymPy's message says to somebody who knows no Python.
pub(crate) fn message(message: &str) -> Problem {
    if message.contains("object is not callable") {
        let what = "there is a bracket after something that is no function; a product needs a *";
        return (what.into(), None);
    }
    // (the last two lines of the LaTeX reader are the text and `~~~^`)
    let lines: Vec<&str> = message.lines().collect();
    if let [_, .., text, mark] = lines[..]
        && let Some(tildes) = mark.strip_suffix('^')
        && tildes.chars().all(|c| c == '~')
    {
        let mut signs = text.chars().skip(tildes.len());
        let mut sign: String = signs.next().into_iter().collect();
        if sign == "\\" {
            let name: String = signs.clone().take_while(|c| c.is_alphabetic()).collect();
            sign += &if name.is_empty() {
                signs.take(1).collect()
            } else {
                name
            };
        }
        if !sign.is_empty() {
            return (format!("{sign} cannot stand here"), Some(tildes.len()));
        }
    }
    let programmers = [
        "SyntaxError",
        "TokenError",
        "could not parse",
        "Unexpected",
        "Invalid LaTeX",
    ];
    if message.is_empty() || lines.len() > 1 || programmers.iter().any(|p| message.contains(p)) {
        return ("it is no complete formula".into(), None);
    }
    (message.into(), None)
}

fn plain_tokens(text: &str) -> Result<Vec<Token>, Problem> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let (at, c) = (i, chars[i]);
        let next = chars.get(i + 1).copied().unwrap_or(' ');
        i += 1;
        let kind = match c {
            _ if c.is_whitespace() => continue,
            _ if c.is_ascii_digit() || c == '.' && next.is_ascii_digit() => {
                i = end_of_number(&chars, at);
                Kind::Number
            }
            _ if c.is_alphabetic() || c == '_' => {
                let more = |c: &char| c.is_alphabetic() || c.is_ascii_digit() || *c == '_';
                i += chars[i..].iter().take_while(|c| more(c)).count();
                let name: String = chars[at..i].iter().collect();
                let words = [
                    "and", "for", "if", "else", "in", "is", "lambda", "not", "or",
                ];
                if words.contains(&name.as_str()) {
                    Kind::Python
                } else {
                    Kind::Name
                }
            }
            '"' | '\'' => {
                let Some(n) = chars[i..].iter().position(|q| *q == c) else {
                    return Err((
                        format!("the quotation mark {c} has no second one"),
                        Some(at),
                    ));
                };
                i += n + 1;
                Kind::Python
            }
            '(' | '[' | '{' => Kind::Open,
            ')' | ']' | '}' => Kind::Close,
            ',' => Kind::Comma,
            '+' | '-' => Kind::Sign,
            '!' if next != '=' => Kind::After,
            '*' | '/' | '<' | '>' | '=' | '!' => {
                if next == '=' || next == c && "*/<>".contains(c) {
                    i += 1;
                    Kind::Between
                } else if c == '=' {
                    Kind::Equals
                } else {
                    Kind::Between
                }
            }
            '^' | '%' | '|' | '&' => Kind::Between,
            '~' | '.' | ':' | ';' | '@' | '#' | '\\' => Kind::Python,
            _ => {
                return Err((
                    format!("the character {c} cannot be read{}", instead(c)),
                    Some(at),
                ));
            }
        };
        let text = chars[at..i].iter().collect();
        tokens.push(Token { kind, text, at });
    }
    Ok(tokens)
}

/// What to type for a sign that keyboards for texts make.
pub(crate) fn instead(c: char) -> &'static str {
    match c {
        '×' | '·' | '⋅' | '∙' | '•' => "; write * for a product",
        '÷' => "; write / for a quotient",
        '−' | '–' | '—' => "; write the minus sign of the keyboard, -",
        '√' => "; write sqrt(...) for a root",
        '²' => "; write ^2",
        '³' => "; write ^3",
        '≤' => "; write <=",
        '≥' => "; write >=",
        '∞' => "; write oo",
        '°' => "; write *pi/180 for degrees",
        _ => "",
    }
}

/// Where the number that begins at `from` ends.
fn end_of_number(chars: &[char], from: usize) -> usize {
    let digits = |from: usize| {
        let more = chars[from..].iter().take_while(|c| c.is_ascii_digit());
        from + more.count()
    };
    let mut end = digits(from);
    if chars.get(end) == Some(&'.') {
        end = digits(end + 1);
    }
    if matches!(chars.get(end), Some('e' | 'E')) {
        let sign = usize::from(matches!(chars.get(end + 1), Some('+' | '-')));
        let digit = chars.get(end + 1 + sign);
        if digit.is_some_and(char::is_ascii_digit) {
            end = digits(end + 1 + sign);
        }
    }
    end
}

fn latex_tokens(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let (at, c) = (i, chars[i]);
        i += 1;
        let kind = match c {
            _ if c.is_whitespace() || c == '~' => continue,
            '\\' => {
                let letters = chars[i..].iter().take_while(|c| c.is_ascii_alphabetic());
                i = (i + letters.count().max(1)).min(chars.len());
                let name: String = chars[at + 1..i].iter().collect();
                match name.as_str() {
                    "," | ";" | ":" | "!" | " " | "quad" | "qquad" | "displaystyle" => continue,
                    // (the bracket is the next one; a point stands for none)
                    "left" | "right" | "big" | "Big" | "bigl" | "bigr" => {
                        i += usize::from(chars.get(i) == Some(&'.'));
                        continue;
                    }
                    "{" => Kind::Open,
                    "}" => Kind::Close,
                    "frac" | "dfrac" | "tfrac" => Kind::Fraction,
                    "cdot" | "times" | "div" | "le" | "leq" | "ge" | "geq" | "lt" | "gt" | "ne"
                    | "neq" => Kind::Between,
                    "sqrt" | "sin" | "cos" | "tan" | "cot" | "sec" | "csc" | "ln" | "log"
                    | "arcsin" | "arccos" | "arctan" | "sinh" | "cosh" | "tanh" => Kind::Before,
                    _ => Kind::Thing,
                }
            }
            _ if c.is_ascii_digit() => {
                i = end_of_number(&chars, at);
                Kind::Number
            }
            '(' | '[' | '{' => Kind::Open,
            ')' | ']' | '}' => Kind::Close,
            ',' => Kind::Comma,
            '+' | '-' => Kind::Sign,
            '*' | '/' | '<' | '>' | '=' => Kind::Between,
            '^' | '_' => Kind::Raise,
            '!' => Kind::After,
            _ => Kind::Thing,
        };
        let text = chars[at..i].iter().collect();
        tokens.push(Token { kind, text, at });
    }
    tokens
}

fn brackets(tokens: &[Token]) -> Option<Problem> {
    let mut open: Vec<&Token> = Vec::new();
    for t in tokens {
        match t.kind {
            Kind::Open => open.push(t),
            Kind::Close => {
                let Some(o) = open.pop() else {
                    return Some((
                        format!("the bracket {} was never opened", t.text),
                        Some(t.at),
                    ));
                };
                let pairs = ["()", "[]", "{}", r"\{\}"];
                if !pairs.contains(&format!("{}{}", o.text, t.text).as_str()) {
                    let what = format!("the bracket {} is closed by {}", o.text, t.text);
                    return Some((what, Some(o.at)));
                }
            }
            _ => {}
        }
    }
    let o = open.pop()?;
    Some((format!("the bracket {} is not closed", o.text), Some(o.at)))
}

/// Looks for two neighbours that cannot stand beside each other. The brackets
/// are in order.
fn order(tokens: &[Token], implicit: bool, latex: bool) -> Option<Problem> {
    use Kind::*;
    let Some(last) = tokens.last() else {
        return Some(("there is nothing to read".into(), None));
    };
    if tokens.iter().any(|t| t.kind == Python) {
        return None;
    }
    let missing = |place: &str, t: &Token| {
        let what = match (t.text.as_str(), latex) {
            ("|", false) => "write abs(x) for the absolute value |x|".into(),
            (sign, _) => format!("something is missing {place} {sign}"),
        };
        Some((what, Some(t.at)))
    };
    let needs_more = |k: Kind| matches!(k, Between | Raise | Sign | Before | Fraction | Equals);
    let mut depth = 0;
    let mut before: Option<&Token> = None;
    for (i, t) in tokens.iter().enumerate() {
        let left = before.map(|b| b.kind);
        let nothing = left.is_none_or(|k| needs_more(k) || matches!(k, Open | Comma));
        match t.kind {
            Between | Equals | After if nothing => return missing("before", t),
            Raise if nothing && left != Some(Before) => return missing("before", t),
            Comma if nothing => match before {
                Some(b) if needs_more(b.kind) => return missing("after", b),
                _ => return missing("before", t),
            },
            Close => match before {
                Some(b) if needs_more(b.kind) => return missing("after", b),
                // (`f()` has its own message)
                Some(b) if b.kind == Open => {
                    let of = i.checked_sub(2).map(|j| tokens[j].kind);
                    if latex || of != Some(Name) {
                        return Some(("there is nothing in the brackets".into(), Some(b.at)));
                    }
                }
                _ => {}
            },
            Equals if depth == 0 => {
                let what = "it is an equation, where an expression is expected";
                return Some((what.into(), Some(t.at)));
            }
            Number | Name | Open if !implicit => {
                let call = left == Some(Name) && t.kind == Open;
                let ends = matches!(left, Some(Number | Name | Close | After));
                if let Some(b) = before.filter(|_| ends && !call) {
                    let what = format!(
                        "a sign such as * is missing between {} and {}",
                        b.text, t.text
                    );
                    return Some((what, Some(t.at)));
                }
            }
            _ => {}
        }
        depth += i32::from(t.kind == Open) - i32::from(t.kind == Close);
        before = Some(t);
    }
    if needs_more(last.kind) {
        return missing("after", last);
    }
    let fraction = |i: usize| {
        let after = end_of_part(tokens, i + 1).and_then(|j| end_of_part(tokens, j));
        tokens[i].kind == Fraction && after.is_none()
    };
    let i = (0..tokens.len()).find(|i| fraction(*i))?;
    let what = format!("{} needs two parts in braces", tokens[i].text);
    Some((what, Some(tokens[i].at)))
}

/// Where the argument of a command that begins at `i` ends, if there is one.
fn end_of_part(tokens: &[Token], i: usize) -> Option<usize> {
    let mut depth = 0;
    for (j, t) in tokens.iter().enumerate().skip(i) {
        depth += i32::from(t.kind == Kind::Open) - i32::from(t.kind == Kind::Close);
        if depth <= 0 {
            return (depth == 0).then_some(j + 1);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::{Error, Parser};

    fn why(got: crate::Result<crate::Expr>) -> String {
        match got {
            Err(e @ Error::Unreadable { .. }) => {
                e.to_string().replacen("cannot read this: ", "", 1)
            }
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn mistakes_are_named() {
        for (text, says) in [
            ("(x + 1", "the bracket ( is not closed (character 1)"),
            ("x + 1)", "the bracket ) was never opened (character 6)"),
            ("(x + 1]", "the bracket ( is closed by ] (character 1)"),
            ("", "there is nothing to read"),
            ("x + ", "something is missing after + (character 3)"),
            ("3 * / x", "something is missing before / (character 5)"),
            ("sin(x*)", "something is missing after * (character 6)"),
            (
                "2x + 1",
                "a sign such as * is missing between 2 and x (character 2)",
            ),
            (
                "2(x + 1)",
                "a sign such as * is missing between 2 and ( (character 2)",
            ),
            (
                "y = 3*x",
                "it is an equation, where an expression is expected (character 3)",
            ),
            (
                "3 × 4",
                "the character × cannot be read; write * for a product (character 3)",
            ),
            (
                "|x|",
                "write abs(x) for the absolute value |x| (character 1)",
            ),
            ("x*()+", "there is nothing in the brackets (character 3)"),
            ("sin(1, 2, 3)", "sin takes exactly 1 argument (3 given)"),
        ] {
            assert_eq!(why(Parser::new().parse(text)), says, "{text}");
        }
        let implicit = Parser::new().implicit_multiplication();
        assert_eq!(
            why(implicit.parse("2x (")),
            "the bracket ( is not closed (character 4)"
        );
    }

    #[test]
    fn mistakes_in_equations_are_named() {
        for (text, says) in [
            ("2x + 1", "there is no = in this equation"),
            ("2x <= 1", "it is no equation (character 5)"),
            (
                "x = 2 = 3",
                "there is a second = in this equation (character 7)",
            ),
            ("x = 2*(3", "the bracket ( is not closed (character 7)"),
            ("(x = 2", "the bracket ( is not closed (character 1)"),
            ("x =", "there is nothing to read"),
        ] {
            let reader = Parser::new().implicit_multiplication();
            let sides = reader.parse_equation(text).map(|(left, _)| left);
            assert_eq!(why(sides), says, "{text}");
        }
    }

    #[test]
    fn mistakes_in_latex_are_named() {
        let reader = Parser::new().strict();
        for (text, says) in [
            (r"x^", "something is missing after ^ (character 2)"),
            (r"x + 1)", "the bracket ) was never opened (character 6)"),
            (r"2\left|x", "a bar | is missing (character 7)"),
            (r"5\%", r"\% cannot stand here (character 2)"),
            (r"\frac{x}{2", "the bracket { is not closed (character 9)"),
            (r"\left(x + 1", "the bracket ( is not closed (character 6)"),
            (
                r"\frac{x}",
                r"\frac needs two parts in braces (character 1)",
            ),
            (r"x^{2^}", "something is missing after ^ (character 5)"),
            (r"\sqrt{}", "there is nothing in the brackets (character 6)"),
            (
                r"3 \cdot",
                r"something is missing after \cdot (character 3)",
            ),
            (r"\sin", r"something is missing after \sin (character 1)"),
        ] {
            assert_eq!(why(reader.parse_latex(text)), says, "{text}");
        }
    }
}
