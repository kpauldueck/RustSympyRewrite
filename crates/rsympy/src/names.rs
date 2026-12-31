//! Names in LaTeX that SymPy takes apart: `\Delta x` is a product for it,
//! `\overline{AB}` a conjugate and `\vec{v}` a variable `vec` times `v`.
//!
//! What the application declares as one name gets a letter of its own before
//! SymPy reads the text, and its meaning afterwards.

use rsympy_core::Expr;
use rsympy_core::symbol::symbol;

/// The letters that stand for names; both readers of SymPy know them.
const LETTERS: &[&str] = &[
    "iota", "upsilon", "xi", "zeta", "kappa", "eta", "chi", "psi", "tau", "nu", "rho", "sigma",
    "gamma", "delta", "lambda", "mu", "omega", "beta", "alpha", "phi", "theta",
];

/// Commands with one argument, which may stand without braces: `\vec v`.
const ACCENTS: &[&str] = &[
    r"\vec",
    r"\hat",
    r"\bar",
    r"\overline",
    r"\overrightarrow",
    r"\mathbf",
    r"\mathrm",
    r"\mathit",
    r"\text",
    r"\dot",
    r"\ddot",
    r"\tilde",
];

/// Commands that SymPy's reader understands. It takes the others for
/// variables of that name.
const COMMANDS: &[&str] = &[
    "frac",
    "dfrac",
    "tfrac",
    "sqrt",
    "cdot",
    "times",
    "div",
    "left",
    "right",
    "sin",
    "cos",
    "tan",
    "cot",
    "sec",
    "csc",
    "arcsin",
    "arccos",
    "arctan",
    "arccot",
    "arcsec",
    "arccsc",
    "sinh",
    "cosh",
    "tanh",
    "arsinh",
    "arcosh",
    "artanh",
    "ln",
    "log",
    "exp",
    "lg",
    "lt",
    "gt",
    "le",
    "leq",
    "leqslant",
    "leqq",
    "ge",
    "geq",
    "geqslant",
    "geqq",
    "ne",
    "neq",
    "infty",
    "int",
    "sum",
    "prod",
    "lim",
    "to",
    "rightarrow",
    "overline",
    "binom",
    "dbinom",
    "tbinom",
    "lfloor",
    "rfloor",
    "lceil",
    "rceil",
    "langle",
    "rangle",
    "lvert",
    "rvert",
    "limits",
    "quad",
    "qquad",
    "bigl",
    "bigr",
    "Bigl",
    "Bigr",
    "big",
    "Big",
    "displaystyle",
];

/// A sign or a command, and where it is in the text.
#[derive(Clone, Debug)]
struct Token<'a> {
    text: &'a str,
    from: usize,
    to: usize,
}

impl Token<'_> {
    fn is_letter(&self) -> bool {
        self.text.chars().all(char::is_alphabetic)
    }

    fn takes_argument(&self) -> bool {
        ["_", "^"].contains(&self.text) || ACCENTS.contains(&self.text)
    }
}

fn split(text: &str) -> Vec<Token<'_>> {
    let mut tokens = Vec::new();
    let mut from = 0;
    while let Some(c) = text[from..].chars().next() {
        let mut to = from + c.len_utf8();
        if c == '\\' {
            let rest = &text[to..];
            let name = rest.find(|c: char| !c.is_ascii_alphabetic());
            to += match name.unwrap_or(rest.len()) {
                0 => rest.chars().next().map_or(0, char::len_utf8),
                n => n,
            };
        }
        let sign = &text[from..to];
        if !c.is_whitespace() && ![r"\,", r"\;", r"\:", r"\!", r"\ "].contains(&sign) {
            tokens.push(Token {
                text: sign,
                from,
                to,
            });
        }
        from = to;
    }
    tokens
}

/// The tokens without braces around a single one after `_`, `^` or an accent:
/// `x_{1}` is `x_1`.
fn tokens(text: &str) -> Vec<Token<'_>> {
    let all = split(text);
    let mut kept: Vec<Token> = Vec::new();
    let mut i = 0;
    while i < all.len() {
        if let [open, one, close, ..] = &all[i..]
            && (open.text, close.text) == ("{", "}")
            && !["{", "}"].contains(&one.text)
            && kept.last().is_some_and(Token::takes_argument)
        {
            kept.push(Token {
                text: one.text,
                from: open.from,
                to: close.to,
            });
            i += 3;
        } else {
            kept.push(all[i].clone());
            i += 1;
        }
    }
    kept
}

/// Whether LaTeX would take this name apart, or write it with a command.
pub(crate) fn is_latex(name: &str) -> bool {
    name.starts_with('\\') || tokens(name).len() > 1
}

/// What the symbol for a name is called: `\theta` is `theta`, all others are
/// called as they are written.
pub(crate) fn called(name: &str) -> &str {
    match (name.strip_prefix('\\'), tokens(name).len()) {
        (Some(letter), 1) => letter,
        _ => name,
    }
}

/// A text with letters for the names in it, and what each letter stands for.
#[derive(Clone, Debug)]
pub(crate) struct Prepared {
    pub(crate) text: String,
    pub(crate) letters: Vec<(Expr, Expr)>,
    /// How many characters before the text went away.
    pub(crate) start: usize,
}

impl Prepared {
    pub(crate) fn new(text: &str) -> Prepared {
        Prepared {
            text: text.into(),
            letters: vec![],
            start: 0,
        }
    }

    /// Takes out `\left` and `\right`, which SymPy's strict reader refuses at
    /// the start of a text, and writes `\left|x\right|`, which it doesn't
    /// know, as `(|x|)`. What stays keeps its place. Gives how many characters
    /// went away at the start.
    pub(crate) fn brackets(&mut self) -> usize {
        let whole = |rest: &str| !rest.starts_with(|c: char| c.is_ascii_alphabetic());
        let open = |rest: &str| {
            let bar = rest.trim_start().starts_with('|');
            (bar, if bar { "(|" } else { "" })
        };
        let (mut bars, mut parts) = (0usize, vec![]);
        for (i, _) in self.text.match_indices('\\') {
            let rest = &self.text[i..];
            let (word, shown, bar) = if let Some(after) = rest.strip_prefix(r"\left")
                && whole(after)
            {
                let (bar, shown) = open(after);
                (r"\left", shown, i32::from(bar))
            } else if let Some(after) = rest.strip_prefix(r"\right")
                && whole(after)
            {
                let bar = open(after).0;
                (r"\right", if bar { "|)" } else { "" }, -i32::from(bar))
            } else if rest.strip_prefix(r"\lvert").is_some_and(whole) {
                (r"\lvert", "(|", 1)
            } else if rest.strip_prefix(r"\rvert").is_some_and(whole) {
                (r"\rvert", "|)", -1)
            } else {
                continue;
            };
            match (bar, bars) {
                // (`\left. x \right|_{0}` is no absolute value)
                (-1, 0) => continue,
                (-1, _) => bars -= 1,
                (1, _) => bars += 1,
                _ => {}
            }
            let bar_after = bar != 0 && !word.ends_with("vert");
            let gap = rest[word.len()..].find('|').filter(|_| bar_after);
            let end = i + word.len() + gap.map_or(0, |n| n + 1);
            parts.push((i, end, shown));
        }
        if bars != 0 {
            parts.retain(|(.., shown)| shown.is_empty());
        }
        for (i, end, shown) in parts.into_iter().rev() {
            let shown = format!("{shown:0$}", end - i);
            self.text.replace_range(i..end, &shown);
        }
        // (blanks at the end are refused too, but SymPy strips them)
        let all = self.text.chars().count();
        self.text = self.text.trim_start().to_string();
        all - self.text.chars().count()
    }

    /// A letter that the text doesn't have.
    fn letter(&mut self, means: Expr) -> Result<&'static str, String> {
        if let Some((letter, _)) = self.letters.iter().find(|(_, m)| *m == means) {
            let known = LETTERS.iter().find(|l| letter.name() == Some(**l));
            return Ok(known.expect("letters come from there"));
        }
        let used = |l: &&&str| {
            let command = format!("\\{l}");
            self.letters.iter().any(|(e, _)| e.name() == Some(**l))
                || split(&self.text).iter().any(|t| t.text == command)
        };
        let free = LETTERS.iter().find(|l| !used(l));
        let letter = free.ok_or("too many names in one text")?;
        self.letters.push((symbol(letter), means));
        Ok(letter)
    }

    /// Puts letters for these names, the longest first.
    pub(crate) fn names(&mut self, names: &[(&str, Expr)]) -> Result<(), String> {
        let mut names: Vec<_> = names.iter().map(|(n, e)| (tokens(n), e)).collect();
        names.sort_by_key(|(tokens, _)| std::cmp::Reverse(tokens.len()));
        for (name, means) in names {
            let mut from = 0;
            while let Some((at, to)) = find(&self.text, &name, from) {
                let put = format!("{{\\{}}}", self.letter(means.clone())?);
                self.text.replace_range(at..to, &put);
                from = at + put.len();
            }
        }
        Ok(())
    }

    /// Puts `(30 u)` for `30^{\circ}`, `30\degree` and `30°`.
    pub(crate) fn degrees(&mut self, unit: &Expr) -> Result<(), String> {
        loop {
            let all = tokens(&self.text);
            let circle = |i: usize| match all[i].text {
                r"\degree" | "°" => Some(i),
                r"\circ" if i > 0 && all[i - 1].text == "^" => Some(i - 1),
                _ => None,
            };
            let Some((i, sign)) = (0..all.len()).find_map(|i| Some((i, circle(i)?))) else {
                return Ok(());
            };
            let Some(first) = sign.checked_sub(1).map(|last| start(&all, last)) else {
                return Err("degrees without a number".into());
            };
            let (from, end, to) = (all[first].from, all[sign].from, all[i].to);
            let number = self.text[from..end].to_string();
            let letter = self.letter(unit.clone())?;
            let put = format!("({number} \\{letter})");
            self.text.replace_range(from..to, &put);
        }
    }

    /// The first command that means nothing to SymPy's reader and isn't
    /// `known` as the name of a variable.
    pub(crate) fn unknown_command(&self, known: impl Fn(&str) -> bool) -> Option<String> {
        let commands = split(&self.text).into_iter().filter_map(|t| {
            let name = t.text.strip_prefix('\\')?;
            let ours = self.letters.iter().any(|(e, _)| e.name() == Some(name));
            let word = name.starts_with(|c: char| c.is_ascii_alphabetic());
            let fine = !word || ours || COMMANDS.contains(&name) || known(name);
            (!fine).then(|| t.text.to_string())
        });
        commands.into_iter().next()
    }
}

/// Where a name is in the text, from a place on.
fn find(text: &str, name: &[Token], from: usize) -> Option<(usize, usize)> {
    let all = tokens(text);
    let is_word = name.iter().all(Token::is_letter);
    let is_letter = |i: Option<usize>| i.and_then(|i| all.get(i)).is_some_and(Token::is_letter);
    (0..all.len()).find_map(|i| {
        let part = all.get(i..i + name.len())?;
        let same = part.iter().zip(name).all(|(a, b)| a.text == b.text);
        // (not the A of `\vec A`, nor the x of `x_1`)
        let inside = i > 0 && all[i - 1].takes_argument()
            || all.get(i + name.len()).is_some_and(|t| t.text == "_");
        let in_word = is_word && (is_letter(i.checked_sub(1)) || is_letter(Some(i + name.len())));
        let last = part.last()?;
        (same && part[0].from >= from && !inside && !in_word).then_some((part[0].from, last.to))
    })
}

/// Where the number, variable or bracket begins that ends with `last`.
fn start(all: &[Token], last: usize) -> usize {
    let is_digit = |t: &Token| t.text.chars().all(|c| c.is_ascii_digit() || c == '.');
    let mut i = last;
    if [")", "}", "]"].contains(&all[last].text) {
        let mut depth = 0;
        for (j, t) in all[..=last].iter().enumerate().rev() {
            depth += i32::from([")", "}", "]"].contains(&t.text));
            depth -= i32::from(["(", "{", "["].contains(&t.text));
            i = j;
            if depth == 0 {
                break;
            }
        }
        if i > 0 && all[i - 1].text == r"\left" {
            i -= 1;
        }
    } else {
        while i > 0 && is_digit(&all[i]) && is_digit(&all[i - 1]) {
            i -= 1;
        }
    }
    // (`x_1` is one variable, `\frac{1}{2}` one number)
    match i.checked_sub(1).map(|j| all[j].text) {
        Some("_") if i > 1 => start(all, i - 2),
        Some("}") if all[i].text == "{" => start(all, i - 1),
        Some(r"\frac" | r"\sqrt") => i - 1,
        _ => i,
    }
}

/// Puts `(30*u)` for `30°` in a text that is no LaTeX.
pub(crate) fn plain_degrees(text: &str, unit: &str) -> String {
    let mut text = text.to_string();
    while let Some(sign) = text.find('°') {
        let before = text[..sign].trim_end();
        let from = if before.ends_with(')') {
            let mut depth = 0;
            let open = before.char_indices().rev().find(|(_, c)| {
                depth += i32::from(*c == ')') - i32::from(*c == '(');
                depth == 0
            });
            open.map_or(0, |(i, _)| i)
        } else {
            let of_number = |c: char| c.is_alphanumeric() || c == '.' || c == '_';
            before.trim_end_matches(of_number).len()
        };
        let put = format!("({}*{unit})", before[from..].trim());
        text.replace_range(from..sign + '°'.len_utf8(), &put);
    }
    text
}
