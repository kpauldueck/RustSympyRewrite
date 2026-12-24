//! `sympy_parser`'s token transformations and `stringify_expr`.
//!
//! Each transformation takes the token list and the namespace
//! (`local_dict`, `global_dict`) and returns a new token list; some read
//! the namespace (`_token_callable`) and `auto_symbol` writes `local_dict`.

use crate::error::{ErrorKind, raise};
use crate::symbol::symbol;

use super::Transformation;
use super::generated_namespace::GREEK_SMALL_LETTERS;
use super::namespace::{Namespace, function_class};
use super::pyobj::Obj;
use super::pyrepr::{isdigit, iskeyword, str_repr, strip};
use super::tokenize::{
    ENDMARKER, ERRORTOKEN, NAME, NEWLINE, NUMBER, OP, STRING, Token, generate_tokens, untokenize,
};

fn tok(num: i32, val: &str) -> Token {
    (num, val.to_string())
}

fn op(val: &str) -> Token {
    tok(OP, val)
}

fn token_error(msg: &str) -> ! {
    raise(ErrorKind::TokenError, msg)
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

/// `_token_splittable(token_name)`.
pub fn token_splittable(token_name: &str) -> bool {
    if token_name.contains('_') {
        return false;
    }
    // unicodedata.lookup('GREEK SMALL LETTER ' + token_name), which
    // compares names ASCII-case-insensitively; a found letter is a
    // non-empty str, so `not` it is False.
    let upper = token_name.to_ascii_uppercase();
    if GREEK_SMALL_LETTERS.binary_search(&upper.as_str()).is_ok() {
        return false;
    }
    token_name.chars().count() > 1
}

/// `_token_callable(token, local_dict, global_dict)`.
fn token_callable(token: &Token, ns: &Namespace) -> bool {
    let mut func = ns.local_get(&token.1);
    if !func.as_ref().is_some_and(Obj::truthy) {
        func = ns.global_get(&token.1);
    }
    match func {
        Some(f) => f.callable() && !f.is_symbol_instance(),
        None => false,
    }
}

/// `_add_factorial_tokens(name, result)`.
fn add_factorial_tokens(name: &str, result: Vec<Token>) -> Vec<Token> {
    if result.is_empty() || result[result.len() - 1].1 == "(" {
        token_error("");
    }
    let beginning = [tok(NAME, name), op("(")];
    let end = [op(")")];
    let mut diff = 0i64;
    let length = result.len();
    for index in 0..length {
        let i = length - index - 1;
        let tokval = &result[i].1;
        if tokval == ")" {
            diff += 1;
        } else if tokval == "(" {
            diff -= 1;
        }
        if diff == 0 {
            let at = if i >= 1 && result[i - 1].0 == NAME {
                i - 1
            } else {
                i
            };
            let mut out = result[..at].to_vec();
            out.extend(beginning.iter().cloned());
            out.extend(result[at..].iter().cloned());
            out.extend(end.iter().cloned());
            return out;
        }
    }
    result
}

/// An element of the lists `_group_parentheses`, `_apply_functions` and
/// their consumers pass around: a token, a `ParenthesisGroup` or an
/// `AppliedFunction`.
#[derive(Clone, Debug)]
enum Item {
    Tok(Token),
    Group(Vec<Token>),
    /// `AppliedFunction(function, args)`.
    App(Token, Vec<Token>),
}

impl Item {
    /// `tok[0] == num`, false for a group or an applied function (their
    /// `[0]` is a token or a token tuple, never an int).
    fn is(&self, num: i32) -> bool {
        matches!(self, Item::Tok(t) if t.0 == num)
    }

    /// `tok == (num, val)` (an `AppliedFunction` equals no tuple).
    fn eq(&self, num: i32, val: &str) -> bool {
        matches!(self, Item::Tok(t) if t.0 == num && t.1 == val)
    }

    fn is_app(&self) -> bool {
        matches!(self, Item::App(..))
    }
}

/// `_flatten(result)`.
fn flatten(result: Vec<Item>) -> Vec<Token> {
    let mut result2 = Vec::new();
    for t in result {
        match t {
            // AppliedFunction.expand()
            Item::App(function, args) => {
                result2.push(function);
                result2.extend(args);
            }
            Item::Tok(t) => result2.push(t),
            Item::Group(_) => unreachable!("groups are resolved by _apply_functions"),
        }
    }
    result2
}

/// `_group_parentheses(recursor)(tokens, local_dict, global_dict)`.
fn group_parentheses(
    recursor: fn(Vec<Token>, &mut Namespace) -> Vec<Token>,
    tokens: Vec<Token>,
    ns: &mut Namespace,
) -> Vec<Item> {
    let mut result: Vec<Item> = Vec::new();
    let mut stacks: Vec<Vec<Token>> = Vec::new();
    let mut stacklevel = 0usize;
    for token in tokens {
        if token.0 == OP {
            if token.1 == "(" {
                stacks.push(Vec::new());
                stacklevel += 1;
            } else if token.1 == ")" {
                match stacks.last_mut() {
                    Some(s) => s.push(token),
                    None => index_error(),
                }
                let stack = stacks.pop().expect("non-empty");
                if let Some(top) = stacks.last_mut() {
                    // We don't recurse here since the upper-level stack
                    // would reprocess these tokens
                    top.extend(stack);
                } else {
                    // Recurse here to handle nested parentheses
                    // Strip off the outer parentheses to avoid an infinite
                    // loop
                    let inner = stack[1..stack.len() - 1].to_vec();
                    let inner = recursor(inner, ns);
                    let mut paren_group = vec![stack[0].clone()];
                    paren_group.extend(inner);
                    paren_group.push(stack[stack.len() - 1].clone());
                    result.push(Item::Group(paren_group));
                }
                stacklevel -= 1;
                continue;
            }
        }
        if stacklevel != 0 {
            stacks.last_mut().expect("open group").push(token);
        } else {
            result.push(Item::Tok(token));
        }
    }
    if stacklevel != 0 {
        token_error("Mismatched parentheses");
    }
    result
}

/// `_apply_functions(tokens, local_dict, global_dict)`.
fn apply_functions(tokens: Vec<Item>, ns: &Namespace) -> Vec<Item> {
    let mut result: Vec<Item> = Vec::new();
    let mut sym: Option<Token> = None;
    for t in tokens {
        match t {
            Item::Group(group) => {
                if let Some(s) = sym.as_ref().filter(|s| token_callable(s, ns)) {
                    let n = result.len();
                    result[n - 1] = Item::App(s.clone(), group);
                    sym = None;
                } else {
                    result.extend(group.into_iter().map(Item::Tok));
                }
            }
            Item::Tok(t) if t.0 == NAME => {
                sym = Some(t.clone());
                result.push(Item::Tok(t));
            }
            other => {
                sym = None;
                result.push(other);
            }
        }
    }
    result
}

/// `_implicit_multiplication(tokens, local_dict, global_dict)`.
fn implicit_multiplication_items(tokens: Vec<Item>, ns: &Namespace) -> Vec<Item> {
    let mut result: Vec<Item> = Vec::new();
    let mut skip = false;
    for w in tokens.windows(2) {
        let (t, next_tok) = (&w[0], &w[1]);
        result.push(t.clone());
        if skip {
            skip = false;
            continue;
        }
        if t.eq(OP, ".") && next_tok.is(NAME) {
            // Dotted name. Do not do implicit multiplication
            skip = true;
            continue;
        }
        if let Item::App(function, _) = t {
            if next_tok.is_app() {
                result.push(Item::Tok(op("*")));
            } else if next_tok.eq(OP, "(") {
                // Applied function followed by an open parenthesis
                if function.1 == "Function" {
                    let n = result.len();
                    if let Item::App(f, _) = &mut result[n - 1] {
                        *f = (f.0, "Symbol".to_string());
                    }
                }
                result.push(Item::Tok(op("*")));
            } else if next_tok.is(NAME) {
                // Applied function followed by implicitly applied function
                result.push(Item::Tok(op("*")));
            }
        } else if t.eq(OP, ")") {
            if next_tok.is_app() || next_tok.is(NAME) || next_tok.eq(OP, "(") {
                // Close parenthesis followed by an applied function, an
                // implicitly applied function or an open parenthesis
                result.push(Item::Tok(op("*")));
            }
        } else if let Item::Tok(tk) = t
            && tk.0 == NAME
            && !token_callable(tk, ns)
        {
            let next_callable = match next_tok {
                Item::Tok(n) if n.0 == NAME => token_callable(n, ns),
                _ => false,
            };
            if next_tok.is_app() || next_callable {
                // Constant followed by (implicitly applied) function
                result.push(Item::Tok(op("*")));
            } else if next_tok.eq(OP, "(") {
                // Constant followed by parenthesis
                result.push(Item::Tok(op("*")));
            } else if next_tok.is(NAME) {
                // Constant followed by constant
                result.push(Item::Tok(op("*")));
            }
        }
    }
    if let Some(last) = tokens.last() {
        result.push(last.clone());
    }
    result
}

/// `_implicit_application(tokens, local_dict, global_dict)`.
fn implicit_application_items(tokens: Vec<Item>, ns: &Namespace) -> Vec<Item> {
    let mut result: Vec<Item> = Vec::new();
    // number of closing parentheses to add
    let mut append_paren = 0usize;
    // number of tokens to delay before adding a ')' (to capture **, ^,
    // etc.)
    let mut skip = 0usize;
    // skipping tokens before inserting parentheses to work with function
    // exponentiation
    let mut exponent_skip = false;
    for w in tokens.windows(2) {
        let (t, next_tok) = (&w[0], &w[1]);
        result.push(t.clone());
        // nextTok[0] not in [OP, ENDMARKER, NEWLINE]: an AppliedFunction's
        // [0] is a tuple, in none of them.
        let next_not_op = !(next_tok.is(OP) || next_tok.is(ENDMARKER) || next_tok.is(NEWLINE));
        if t.is(NAME) && next_not_op {
            let Item::Tok(tk) = t else { unreachable!() };
            if token_callable(tk, ns) {
                result.push(Item::Tok(op("(")));
                append_paren += 1;
            }
        }
        // name followed by exponent - function exponentiation
        else if t.is(NAME) && next_tok.eq(OP, "**") {
            let Item::Tok(tk) = t else { unreachable!() };
            if token_callable(tk, ns) {
                exponent_skip = true;
            }
        } else if exponent_skip {
            // if the last token added was an applied function (i.e. the
            // power of the function exponent) OR a multiplication (as
            // implicit multiplication would have added an extraneous
            // multiplication)
            if t.is_app() || t.eq(OP, "*") {
                // don't add anything if the next token is a multiplication
                // or if there's already a parenthesis (if parenthesis,
                // still stop skipping tokens)
                if !next_tok.eq(OP, "*") {
                    if !next_tok.eq(OP, "(") {
                        result.push(Item::Tok(op("(")));
                        append_paren += 1;
                    }
                    exponent_skip = false;
                }
            }
        } else if append_paren != 0 {
            if next_tok.eq(OP, "^") || next_tok.eq(OP, "**") || next_tok.eq(OP, "*") {
                skip = 1;
                continue;
            }
            if skip != 0 {
                skip -= 1;
                continue;
            }
            result.push(Item::Tok(op(")")));
            append_paren -= 1;
        }
    }
    if let Some(last) = tokens.last() {
        result.push(last.clone());
    }
    for _ in 0..append_paren {
        result.push(Item::Tok(op(")")));
    }
    result
}

/// `function_exponentiation(tokens, local_dict, global_dict)`.
fn function_exponentiation(tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut exponent: Vec<Token> = Vec::new();
    let mut consuming_exponent = false;
    let mut level = 0i64;
    for w in tokens.windows(2) {
        let (mut t, next_tok) = (w[0].clone(), &w[1]);
        if t.0 == NAME && next_tok.0 == OP && next_tok.1 == "**" {
            if token_callable(&t, ns) {
                consuming_exponent = true;
            }
        } else if consuming_exponent {
            if t.0 == NAME && t.1 == "Function" {
                t = tok(NAME, "Symbol");
            }
            exponent.push(t.clone());

            // only want to stop after hitting )
            if t.0 == next_tok.0 && next_tok.0 == OP && t.1 == ")" && next_tok.1 == "(" {
                consuming_exponent = false;
            }
            // if implicit multiplication was used, we may have )*( instead
            if t.0 == next_tok.0 && next_tok.0 == OP && t.1 == "*" && next_tok.1 == "(" {
                consuming_exponent = false;
                exponent.pop();
            }
            continue;
        } else if !exponent.is_empty() && !consuming_exponent {
            if t.0 == OP {
                if t.1 == "(" {
                    level += 1;
                } else if t.1 == ")" {
                    level -= 1;
                }
            }
            if level == 0 {
                result.push(t);
                result.append(&mut exponent);
                continue;
            }
        }
        result.push(t);
    }
    if let Some(last) = tokens.last() {
        result.push(last.clone());
    }
    result.append(&mut exponent);
    result
}

/// `split_symbols_custom(predicate)(tokens, local_dict, global_dict)`.
pub(super) fn split_symbols_custom(
    predicate: &dyn Fn(&str) -> bool,
    tokens: Vec<Token>,
    ns: &mut Namespace,
) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut split = false;
    let mut split_previous = false;
    for t in tokens {
        if split_previous {
            // throw out closing parenthesis of Symbol that was split
            split_previous = false;
            continue;
        }
        split_previous = false;

        if t.0 == NAME && (t.1 == "Symbol" || t.1 == "Function") {
            split = true;
        } else if split && t.0 == NAME {
            // tok[1][1:-1]
            let chars: Vec<char> = t.1.chars().collect();
            let sym: String = if chars.len() >= 2 {
                chars[1..chars.len() - 1].iter().collect()
            } else {
                String::new()
            };
            if predicate(&sym) {
                // Symbol or Function
                if result.len() < 2 {
                    index_error();
                }
                let tok_type = result[result.len() - 2].1.clone();
                // Get rid of the call to Symbol
                result.truncate(result.len() - 2);

                let symbol: Vec<char> = sym.chars().collect();
                let mut i = 0usize;
                while i < symbol.len() {
                    let ch = symbol[i];
                    let ch_s = ch.to_string();
                    if ns.local_contains(&ch_s) || ns.global_contains(&ch_s) {
                        result.push(tok(NAME, &ch_s));
                    } else if isdigit(ch) {
                        let mut chars = vec![ch];
                        // for i in range(i + 1, len(symbol)): ... a loop
                        // that runs to the end leaves i at its last value.
                        let mut j = i + 1;
                        while j < symbol.len() {
                            i = j;
                            if !isdigit(symbol[j]) {
                                i -= 1;
                                break;
                            }
                            chars.push(symbol[j]);
                            j += 1;
                        }
                        let ch: String = chars.into_iter().collect();
                        result.extend([
                            tok(NAME, "Number"),
                            op("("),
                            tok(NAME, &format!("'{ch}'")),
                            op(")"),
                        ]);
                    } else {
                        let use_ = if i == symbol.len() {
                            tok_type.as_str()
                        } else {
                            "Symbol"
                        };
                        result.extend([
                            tok(NAME, use_),
                            op("("),
                            tok(NAME, &format!("'{ch}'")),
                            op(")"),
                        ]);
                    }
                    i += 1;
                }

                // Set split_previous=True so will skip the closing
                // parenthesis of the original Symbol
                split = false;
                split_previous = true;
                continue;
            } else {
                split = false;
            }
        }
        result.push(t);
    }
    result
}

/// `implicit_multiplication(tokens, local_dict, global_dict)`.
fn implicit_multiplication(tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    // These are interdependent steps, so we don't expose them separately
    let res1 = group_parentheses(implicit_multiplication, tokens, ns);
    let res2 = apply_functions(res1, ns);
    let res3 = implicit_multiplication_items(res2, ns);
    flatten(res3)
}

/// `implicit_application(tokens, local_dict, global_dict)`.
fn implicit_application(tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    let res1 = group_parentheses(implicit_application, tokens, ns);
    let res2 = apply_functions(res1, ns);
    let res3 = implicit_application_items(res2, ns);
    flatten(res3)
}

/// `implicit_multiplication_application(result, local_dict, global_dict)`.
fn implicit_multiplication_application(tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    let mut result = split_symbols_custom(&token_splittable, tokens, ns);
    result = implicit_multiplication(result, ns);
    result = implicit_application(result, ns);
    function_exponentiation(result, ns)
}

/// `auto_symbol(tokens, local_dict, global_dict)`.
fn auto_symbol(mut tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut prev_tok: Token = tok(-1, "");

    // so zip traverses all tokens
    tokens.push(tok(-1, ""));
    for w in tokens.windows(2) {
        let (tok_num, tok_val) = (w[0].0, &w[0].1);
        let (next_tok_num, next_tok_val) = (w[1].0, &w[1].1);
        if tok_num == NAME {
            let name = tok_val.as_str();
            let keep = name == "True"
                || name == "False"
                || name == "None"
                || iskeyword(name)
                // Don't convert attribute access
                || (prev_tok.0 == OP && prev_tok.1 == ".")
                // Don't convert keyword arguments
                || (prev_tok.0 == OP
                    && (prev_tok.1 == "(" || prev_tok.1 == ",")
                    && next_tok_num == OP
                    && next_tok_val == "=")
                // the name has already been defined
                || ns.local_get(name).is_some_and(|v| !v.is_null());
            if keep {
                result.push(tok(NAME, name));
                continue;
            } else if ns.local_contains(name) {
                ns.add_null_name(name);
                if next_tok_val == "(" {
                    ns.local_set(name, Obj::UndefFunction(function_class(name)));
                } else {
                    ns.local_set(name, Obj::Expr(symbol(name)));
                }
                result.push(tok(NAME, name));
                continue;
            } else if let Some(obj) = ns.global_get(name)
                && obj.defined_for_auto_symbol()
            {
                result.push(tok(NAME, name));
                continue;
            }

            result.extend([
                tok(
                    NAME,
                    if next_tok_val != "(" {
                        "Symbol"
                    } else {
                        "Function"
                    },
                ),
                op("("),
                tok(NAME, &str_repr(name)),
                op(")"),
            ]);
        } else {
            result.push((tok_num, tok_val.clone()));
        }
        prev_tok = (tok_num, tok_val.clone());
    }
    result
}

/// `lambda_notation(tokens, local_dict, global_dict)`.
fn lambda_notation(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut flag = false;
    let Some((toknum, tokval)) = tokens.first() else {
        index_error()
    };
    let tok_len = tokens.len();

    if *toknum == NAME && tokval == "lambda" {
        if tok_len == 2 || tok_len == 3 && tokens[1].0 == NEWLINE {
            // In Python 3.6.7+, inputs without a newline get NEWLINE added
            // to the tokens
            result.extend(tokens);
        } else if tok_len > 2 {
            result.extend([tok(NAME, "Lambda"), op("("), op("("), op(")"), op(")")]);
            for (tok_num, tok_val) in tokens.into_iter().skip(1) {
                let mut tok_val = tok_val;
                if tok_num == OP && tok_val == ":" {
                    tok_val = ",".to_string();
                    flag = true;
                }
                if !flag && tok_num == OP && (tok_val == "*" || tok_val == "**") {
                    token_error("Starred arguments in lambda not supported");
                }
                let n = result.len();
                if flag {
                    result.insert(n - 1, (tok_num, tok_val));
                } else {
                    result.insert(n - 2, (tok_num, tok_val));
                }
            }
        }
    } else {
        result.extend(tokens);
    }
    result
}

/// `factorial_notation(tokens, local_dict, global_dict)`.
fn factorial_notation(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut nfactorial = 0usize;
    for (toknum, tokval) in tokens {
        if toknum == OP && tokval == "!" {
            // In Python 3.12 "!" are OP instead of ERRORTOKEN
            nfactorial += 1;
        } else if toknum == ERRORTOKEN {
            if tokval == "!" {
                nfactorial += 1;
            } else {
                nfactorial = 0;
                result.push((OP, tokval));
            }
        } else {
            if nfactorial == 1 {
                result = add_factorial_tokens("factorial", result);
            } else if nfactorial == 2 {
                result = add_factorial_tokens("factorial2", result);
            } else if nfactorial > 2 {
                token_error("");
            }
            nfactorial = 0;
            result.push((toknum, tokval));
        }
    }
    result
}

/// `convert_xor(tokens, local_dict, global_dict)`.
fn convert_xor(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    tokens
        .into_iter()
        .map(|(toknum, tokval)| {
            if toknum == OP && tokval == "^" {
                op("**")
            } else {
                (toknum, tokval)
            }
        })
        .collect()
}

/// `repeated_decimals(tokens, local_dict, global_dict)`.
fn repeated_decimals(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();

    fn is_digit(s: &str) -> bool {
        s.chars().all(|i| "0123456789_".contains(i))
    }

    // num will running match any DECIMAL [ INTEGER ]
    let mut num: Vec<Token> = Vec::new();
    for (toknum, tokval) in tokens {
        if toknum == NUMBER {
            let lower = tokval.to_lowercase();
            if num.is_empty()
                && tokval.contains('.')
                && !lower.contains('e')
                && !lower.contains('j')
            {
                num.push((toknum, tokval.clone()));
            } else if is_digit(&tokval)
                && (num.len() == 2 || num.len() == 3 && is_digit(&num[num.len() - 1].1))
            {
                num.push((toknum, tokval.clone()));
            } else {
                num.clear();
            }
        } else if toknum == OP {
            if tokval == "[" && num.len() == 1 {
                num.push((OP, tokval.clone()));
            } else if tokval == "]" && num.len() >= 3 {
                num.push((OP, tokval.clone()));
            } else if tokval == "." && num.is_empty() {
                // handle .[1]
                num.push(tok(NUMBER, "0."));
            } else {
                num.clear();
            }
        } else {
            num.clear();
        }

        result.push((toknum, tokval));

        if num.last().is_some_and(|t| t.1 == "]") {
            // pre.post[repetend] = a + b/c + d/e where a = pre, b/c = post,
            // and d/e = repetend
            result.truncate(result.len() - num.len());
            let parts: Vec<&str> = num[0].1.split('.').collect();
            if parts.len() != 2 {
                raise(ErrorKind::ValueError, "not enough values to unpack");
            }
            let (pre, post) = (parts[0], parts[1]);
            let mut repetend = num[2].1.clone();
            if num.len() == 5 {
                repetend.push_str(&num[3].1);
            }

            let pre = pre.replace('_', "");
            let post = post.replace('_', "");
            let repetend = repetend.replace('_', "");

            let zeros = "0".repeat(post.chars().count());
            // or else interpreted as octal
            let post = post.trim_start_matches('0');
            let repetends = repetend.trim_start_matches('0');

            let a = if pre.is_empty() { "0" } else { pre.as_str() };
            let (b, c) = (
                if post.is_empty() { "0" } else { post },
                format!("1{zeros}"),
            );
            let (d, e) = (
                repetends,
                format!("{}{zeros}", "9".repeat(repetend.chars().count())),
            );

            result.extend([
                op("("),
                tok(NAME, "Integer"),
                op("("),
                tok(NUMBER, a),
                op(")"),
                op("+"),
                tok(NAME, "Rational"),
                op("("),
                tok(NUMBER, b),
                op(","),
                tok(NUMBER, &c),
                op(")"),
                op("+"),
                tok(NAME, "Rational"),
                op("("),
                tok(NUMBER, d),
                op(","),
                tok(NUMBER, &e),
                op(")"),
                op(")"),
            ]);
            num.clear();
        }
    }
    result
}

/// `auto_number(tokens, local_dict, global_dict)`.
fn auto_number(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    for (toknum, tokval) in tokens {
        if toknum == NUMBER {
            let mut number = tokval.as_str();
            let mut postfix: Vec<Token> = Vec::new();

            if number.ends_with(['j', 'J']) {
                number = &number[..number.len() - 1];
                postfix = vec![op("*"), tok(NAME, "I")];
            }

            let seq = if number.contains('.')
                || ((number.contains('e') || number.contains('E'))
                    && !number.starts_with("0x")
                    && !number.starts_with("0X"))
            {
                vec![
                    tok(NAME, "Float"),
                    op("("),
                    tok(NUMBER, &str_repr(number)),
                    op(")"),
                ]
            } else {
                vec![tok(NAME, "Integer"), op("("), tok(NUMBER, number), op(")")]
            };
            result.extend(seq);
            result.extend(postfix);
        } else {
            result.push((toknum, tokval));
        }
    }
    result
}

/// `rationalize(tokens, local_dict, global_dict)`.
fn rationalize(tokens: Vec<Token>, _ns: &mut Namespace) -> Vec<Token> {
    let mut result: Vec<Token> = Vec::new();
    let mut passed_float = false;
    for (toknum, tokval) in tokens {
        if toknum == NAME {
            let mut tokval = tokval;
            if tokval == "Float" {
                passed_float = true;
                tokval = "Rational".to_string();
            }
            result.push((toknum, tokval));
        } else if passed_float && toknum == NUMBER {
            passed_float = false;
            result.push((STRING, tokval));
        } else {
            result.push((toknum, tokval));
        }
    }
    result
}

/// `_transform_equals_sign(tokens, local_dict, global_dict)`.
fn transform_equals_sign(tokens: Vec<Item>) -> Vec<Item> {
    if tokens.iter().any(|t| t.eq(OP, "=")) {
        let mut result = vec![Item::Tok(tok(NAME, "Eq")), Item::Tok(op("("))];
        for token in tokens {
            if token.eq(OP, "=") {
                result.push(Item::Tok(op(",")));
                continue;
            }
            result.push(token);
        }
        result.push(Item::Tok(op(")")));
        result
    } else {
        tokens
    }
}

/// `convert_equals_signs(tokens, local_dict, global_dict)`.
fn convert_equals_signs(tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    let res1 = group_parentheses(convert_equals_signs, tokens, ns);
    let res2 = apply_functions(res1, ns);
    let res3 = transform_equals_sign(res2);
    flatten(res3)
}

/// Applies one transformation.
pub fn apply(t: Transformation, tokens: Vec<Token>, ns: &mut Namespace) -> Vec<Token> {
    use Transformation as T;
    match t {
        T::LambdaNotation => lambda_notation(tokens, ns),
        T::AutoSymbol => auto_symbol(tokens, ns),
        T::RepeatedDecimals => repeated_decimals(tokens, ns),
        T::AutoNumber => auto_number(tokens, ns),
        T::FactorialNotation => factorial_notation(tokens, ns),
        T::ImplicitMultiplicationApplication => implicit_multiplication_application(tokens, ns),
        T::ImplicitMultiplication => implicit_multiplication(tokens, ns),
        T::ImplicitApplication => implicit_application(tokens, ns),
        T::SplitSymbols => split_symbols_custom(&token_splittable, tokens, ns),
        T::SplitSymbolsCustom(unsplittable) => split_symbols_custom(
            &|symbol: &str| {
                if !unsplittable.contains(&symbol) {
                    return token_splittable(symbol);
                }
                false
            },
            tokens,
            ns,
        ),
        T::ConvertXor => convert_xor(tokens, ns),
        T::ConvertEqualsSigns => convert_equals_signs(tokens, ns),
        T::Rationalize => rationalize(tokens, ns),
        T::FunctionExponentiation => function_exponentiation(tokens, ns),
    }
}

/// `generate_tokens(StringIO(s.strip()).readline)`, as `(type, string)`
/// pairs: the tokens `stringify_expr` starts from.
pub fn tokens_of(s: &str) -> Vec<Token> {
    generate_tokens(strip(s))
}

/// `stringify_expr(s, local_dict, global_dict, transformations)`.
pub fn stringify_expr(s: &str, ns: &mut Namespace, transformations: &[Transformation]) -> String {
    let mut tokens = tokens_of(s);
    for &t in transformations {
        tokens = apply(t, tokens, ns);
    }
    untokenize(&tokens)
}
