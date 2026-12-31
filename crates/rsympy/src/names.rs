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

/// Those of [`COMMANDS`] that take an argument without brackets.
const FUNCTIONS: &[&str] = &[
    "sin", "cos", "tan", "cot", "sec", "csc", "arcsin", "arccos", "arctan", "arccot", "arcsec",
    "arccsc", "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh", "ln", "log", "exp", "lg",
];

const RELATIONS: &[&str] = &[
    "lt", "gt", "le", "leq", "leqslant", "leqq", "ge", "geq", "geqslant", "geqq", "ne", "neq",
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
    /// Whether places in this text are places in the typed one.
    pub(crate) as_typed: bool,
}

impl Prepared {
    pub(crate) fn new(text: &str) -> Prepared {
        Prepared {
            text: text.into(),
            letters: vec![],
            start: 0,
            as_typed: true,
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
        self.as_typed = false;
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

    /// Writes the braces that TeX lets one leave out, because SymPy's reader
    /// takes digits together before it looks at `^` and `_`: `\sin^2 5` is
    /// `sin()**25` for it, `\log_2 12` is the logarithm of 2 to the base 21, and `x^23` is no
    /// `x^2` times 3. It doesn't read `\sqrt5`, `\frac1x` and `.5` at all.
    ///
    /// A `variable` before a bracket is a factor: `x(x + 1)` is the function
    /// `x` of `x + 1` for SymPy. Gives whether the text changed.
    pub(crate) fn braces(&mut self, variable: impl Fn(&str) -> bool, log: Option<u32>) -> bool {
        let all = split(&self.text);
        let is = |i: usize, s: &str| all.get(i).is_some_and(|t| t.text == s);
        let is_digit = |s: &str| s.len() == 1 && s.as_bytes()[0].is_ascii_digit();
        let mut out = String::with_capacity(self.text.len() + 16);
        let mut open: Vec<Open> = vec![];
        let square = square_groups(&all);
        let (mut i, mut end) = (0, 0);
        while i < all.len() {
            let t = &all[i];
            // (what is between the tokens is blank or a command for a blank)
            out.extend(self.text[end..t.from].chars().map(|_| ' '));
            end = t.to;
            let needed = open.pop_if(|o| *o == Open::Argument).is_some();
            let name = t.text.strip_prefix('\\');
            let arguments = match name {
                Some("frac" | "dfrac" | "tfrac" | "binom" | "dbinom" | "tbinom") => 2,
                Some("sqrt") => 1,
                _ => 0,
            };
            if arguments > 0 {
                if needed {
                    out.push('{');
                    open.push(Open::Written);
                }
                out.push_str(t.text);
                open.extend(std::iter::repeat_n(Open::Argument, arguments));
                if name == Some("sqrt") && is(i + 1, "[") {
                    out.push('[');
                    end = all[i + 1].to;
                    open.push(Open::Index);
                    i += 1;
                }
                i += 1;
                continue;
            }
            let word = name.is_none_or(|n| n.starts_with(|c: char| c.is_ascii_alphabetic()));
            match t.text {
                "{" => {
                    out.push('{');
                    open.push(Open::Group);
                    i += 1;
                    continue;
                }
                "}" => {
                    out.push('}');
                    open.pop_if(|o| *o == Open::Group);
                }
                "]" if open.pop_if(|o| *o == Open::Index).is_some() => {
                    out.push(']');
                    i += 1;
                    continue;
                }
                // (`\sin[x]y` is the sine of `[x]y` for SymPy)
                "[" | "]" if square => out.push(if t.text == "[" { '(' } else { ')' }),
                "^" | "_" => {
                    out.push_str(t.text);
                    open.push(Open::Argument);
                    i += 1;
                    continue;
                }
                one if needed && word && (is_digit(one) || t.is_letter() || name.is_some()) => {
                    // (`x^\sin x` has no braces to add)
                    let functions = name.is_some_and(|n| COMMANDS.contains(&n));
                    if functions {
                        out.push_str(one);
                    } else {
                        out.extend(["{", one, "}"]);
                    }
                }
                "." if all.get(i + 1).is_some_and(|n| is_digit(n.text))
                    && !(i > 0 && is_digit(all[i - 1].text)) =>
                {
                    out.push_str("0.");
                }
                r"\log" => {
                    out.push_str(t.text);
                    let power = i + 1 < all.len() && is(i + 1, "^");
                    let base = is(i + 1, "_") || power && after_power(&all, i + 1, "_");
                    if let Some(base) = log.filter(|_| !base) {
                        out.push_str(&format!("_{{{base}}}"));
                    }
                }
                one => {
                    let to = factor(&all, i, &variable);
                    match to {
                        Some(to) => {
                            out.extend(["{", &self.text[t.from..all[to - 1].to], "}"]);
                            end = all[to - 1].to;
                            i = to - 1;
                        }
                        None => out.push_str(one),
                    }
                }
            }
            while open.pop_if(|o| *o == Open::Written).is_some() {
                out.push('}');
            }
            i += 1;
        }
        // (a command without its argument is SymPy's to refuse)
        let changed = out.trim_end() != self.text.trim_end();
        self.text = out;
        changed
    }

    /// Writes what fields for formulas write in a way that SymPy knows:
    /// `\exponentialE`, `\operatorname{sin}`, and `\ne`, of which it makes a
    /// variable.
    pub(crate) fn commands(&mut self) {
        let all = split(&self.text);
        let mut parts: Vec<(usize, usize, String)> = vec![];
        for (i, t) in all.iter().enumerate() {
            match t.text {
                r"\exponentialE" => parts.push((t.from, t.to, "e".into())),
                r"\ne" => parts.push((t.from, t.to, r"\neq ".into())),
                r"\operatorname" if all.get(i + 1).is_some_and(|t| t.text == "{") => {
                    let end = all[i + 2..].iter().position(|t| t.text == "}");
                    let Some(end) = end.map(|n| i + 2 + n) else {
                        continue;
                    };
                    let name = self.text[all[i + 1].to..all[end].from].trim();
                    if FUNCTIONS.contains(&name) {
                        parts.push((t.from, all[end].to, format!("\\{name} ")));
                    }
                }
                _ => {}
            }
        }
        self.as_typed &= parts.is_empty();
        for (from, to, new) in parts.into_iter().rev() {
            self.text.replace_range(from..to, &new);
        }
    }

    /// A function without brackets whose argument may end in two places:
    /// `\sin x \cdot 2`, `\ln x(x + 1)`, `\cos 2\sqrt{x}`. SymPy takes all of the
    /// first two and the 2 of the last one, and even all of `\sin x \cdot \cos x`:
    /// that one gets its brackets here. Gives the function if it isn't clear.
    pub(crate) fn arguments(&mut self) -> Option<String> {
        let all = split(&self.text);
        // (one for each bracket that is open)
        let mut levels: Vec<Option<Bare>> = vec![None];
        let mut brackets: Vec<(usize, char)> = vec![];
        let mut i = 0;
        while i < all.len() {
            let text = all[i].text;
            let name = text.strip_prefix('\\');
            let bare = levels.last_mut().expect("the outermost stays");
            if name.is_some_and(|n| FUNCTIONS.contains(&n)) {
                let function = i;
                i += 1;
                while all.get(i).is_some_and(|t| ["^", "_"].contains(&t.text)) {
                    i = after_argument(&all, i + 1)?;
                }
                let bracket = all.get(i).is_some_and(|t| t.text == "(");
                let outer = bare.take_if(|b| b.has == 0);
                *bare = match bracket {
                    // (`\sin\cos(x) \cdot 2`)
                    true => outer,
                    false => Some(Bare {
                        function,
                        from: i,
                        has: 0,
                        nested: outer.is_some(),
                    }),
                };
                continue;
            }
            let has = bare.map_or(0, |b| b.has);
            let ends = match text {
                r"\cdot" | r"\times" | "*" | "/" | r"\div" | ":" => {
                    let next = all.get(i + 1).and_then(|t| t.text.strip_prefix('\\'));
                    let clear = next.is_some_and(|n| FUNCTIONS.contains(&n));
                    if clear && let Some(b) = bare.take_if(|b| b.has > 0 && !b.nested) {
                        brackets.push((all[b.from].from, '('));
                        brackets.push((all[i].from, ')'));
                    }
                    has > 0
                }
                "(" | "[" | r"\frac" | r"\dfrac" | r"\tfrac" => has > 1,
                r"\sqrt" => has > 0,
                _ => false,
            };
            if ends && let Some(b) = *bare {
                return Some(all[b.function].text.trim_start_matches('\\').into());
            }
            match text {
                "(" | "[" | "{" => {
                    if let Some(b) = bare {
                        b.has = 2;
                    }
                    levels.push(None);
                }
                ")" | "]" | "}" => {
                    levels.pop();
                    if levels.is_empty() {
                        return None;
                    }
                }
                "+" | "-" | "=" | "<" | ">" | "," if has > 0 => *bare = None,
                _ if name.is_some_and(|n| RELATIONS.contains(&n)) => *bare = None,
                // (`x^2` goes on, and so does `2x`)
                _ => {
                    if let Some(b) = bare {
                        b.has = b
                            .has
                            .max(1 + u8::from(!text.as_bytes()[0].is_ascii_digit()));
                    }
                }
            }
            i += 1;
        }
        self.as_typed &= brackets.is_empty();
        brackets.sort();
        for (at, bracket) in brackets.into_iter().rev() {
            self.text.insert(at, bracket);
        }
        None
    }

    /// A quotient such as `1/2x`: SymPy divides by all of `2x` in LaTeX, but
    /// not in other texts. Gives what was typed.
    pub(crate) fn open_quotient(&self) -> Option<String> {
        let all = split(&self.text);
        let ends = closing(&all);
        let is_digit = |i: usize| {
            let c = all.get(i).map_or(b' ', |t| t.text.as_bytes()[0]);
            c.is_ascii_digit() || c == b'.'
        };
        let command = |i: usize| all.get(i).and_then(|t| t.text.strip_prefix('\\'));
        // (the token after an argument, a group or one factor)
        let group = |i: usize| ends.get(i).copied().flatten().unwrap_or(i) + 1;
        let factor = |i: usize| -> Option<usize> {
            let mut to = match command(i) {
                Some("frac" | "dfrac" | "tfrac") => group(group(i + 1)),
                Some("sqrt") => match all.get(i + 1)?.text {
                    "[" => group(group(i + 1)),
                    _ => group(i + 1),
                },
                Some(n) if COMMANDS.contains(&n) => return None,
                _ if is_digit(i) => (i..).find(|&j| !is_digit(j))?,
                _ if ["|", "+", "-"].contains(&all.get(i)?.text) => return None,
                _ => group(i),
            };
            while all
                .get(to)
                .is_some_and(|t| ["^", "_", "!"].contains(&t.text))
            {
                to = if all[to].text == "!" {
                    to + 1
                } else {
                    group(to + 1)
                };
            }
            Some(to)
        };
        (1..all.len()).find_map(|i| {
            if !["/", r"\div"].contains(&all[i].text) {
                return None;
            }
            let to = factor(i + 1)?;
            let next = all.get(to)?;
            let more = match command(to) {
                Some("frac" | "dfrac" | "tfrac" | "sqrt") => true,
                Some(n) => !COMMANDS.contains(&n) || FUNCTIONS.contains(&n),
                None => next.is_letter() || is_digit(to) || ["(", "[", "{"].contains(&next.text),
            };
            more.then(|| self.text[all[i].from..next.to].trim().to_string())
        })
    }

    /// A number before a fraction of numbers, `3\frac{1}{2}`: three and a half
    /// for a student, 3/2 for SymPy.
    pub(crate) fn mixed_number(&self) -> Option<String> {
        let all = split(&self.text);
        let digit = |i: usize| {
            all.get(i)
                .is_some_and(|t| t.text.as_bytes()[0].is_ascii_digit())
        };
        let whole = |i: usize| {
            // (not the 2 of `x_2` or `x^2`: no power has this fraction beside it)
            let mut from = i;
            while from > 0 && (digit(from - 1) || all[from - 1].text == ".") {
                from -= 1;
            }
            digit(i) && !(from > 0 && ["^", "_"].contains(&all[from - 1].text)) && {
                !all[from..i].iter().any(|t| t.text == ".")
            }
        };
        (1..all.len()).find_map(|i| {
            if ![r"\frac", r"\dfrac", r"\tfrac"].contains(&all[i].text) || !whole(i - 1) {
                return None;
            }
            let mut to = i + 1;
            let mut parts = [None, None];
            for part in &mut parts {
                let from = to;
                to = after_argument(&all, from)?;
                let inner = all[from..to]
                    .iter()
                    .filter(|t| !["{", "}"].contains(&t.text));
                if !inner.clone().all(|t| t.text.as_bytes()[0].is_ascii_digit()) {
                    return None;
                }
                *part = inner
                    .map(|t| t.text)
                    .collect::<String>()
                    .parse::<u64>()
                    .ok();
            }
            // (`4\frac{8}{3}` is no mixed number)
            if let [Some(a), Some(b)] = parts
                && a >= b
            {
                return None;
            }
            Some(self.text[all[i - 1].from..all[to - 1].to].to_string())
        })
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

/// What a token of [`Prepared::braces`] is inside of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Open {
    /// Next comes the argument of `^`, `_`, `\frac` or `\sqrt`.
    Argument,
    /// Braces in the text.
    Group,
    /// Braces that were left out: `x^\frac12`.
    Written,
    /// The `[3]` of a root.
    Index,
}

/// A function without brackets around its argument.
#[derive(Clone, Copy)]
struct Bare {
    function: usize,
    /// The first token of the argument.
    from: usize,
    /// What the argument has so far: 0 for nothing, 1 for a number, 2 for more.
    has: u8,
    /// Whether it is the argument of another one: `\sin\cos x`.
    nested: bool,
}

/// How many tokens an index such as `{0x}` may have before a bracket.
const LONGEST_INDEX: usize = 40;

/// For each bracket that opens, the token that closes it.
fn closing(all: &[Token]) -> Vec<Option<usize>> {
    let (mut ends, mut open) = (vec![None; all.len()], vec![]);
    for (i, t) in all.iter().enumerate() {
        match t.text {
            "(" | "[" | "{" => open.push(i),
            ")" | "]" | "}" => {
                if let Some(from) = open.pop() {
                    ends[from] = Some(i);
                }
            }
            _ => {}
        }
    }
    ends
}

/// Whether every `[`, but for the index of a root, is a bracket that a `]`
/// closes: no interval such as `[0, 1)`.
fn square_groups(all: &[Token]) -> bool {
    let mut open = vec![];
    for (i, t) in all.iter().enumerate() {
        match t.text {
            "[" | "(" | "{" => open.push((t.text, i > 0 && all[i - 1].text == r"\sqrt")),
            "]" | ")" | "}" => {
                let from = open.pop().map(|(from, _)| from);
                if !matches!(
                    (from, t.text),
                    (Some("["), "]") | (Some("("), ")") | (Some("{"), "}")
                ) {
                    return false;
                }
            }
            "," if open
                .last()
                .is_some_and(|(from, root)| *from == "[" && !root) =>
            {
                return false;
            }
            _ => {}
        }
    }
    open.is_empty()
}

/// The end of the variable at `i`, with its index, if a bracket follows.
fn factor(all: &[Token], i: usize, variable: impl Fn(&str) -> bool) -> Option<usize> {
    let name = all[i].text.strip_prefix('\\').unwrap_or(all[i].text);
    if !name.chars().all(char::is_alphabetic) || !variable(name) {
        return None;
    }
    let mut to = i + 1;
    if all.get(to)?.text == "_" {
        to = after_argument(all, to + 1)?;
    }
    let next = all.get(to)?;
    // (`dx` is a differential for SymPy)
    let bracket = ["(", "["].contains(&next.text);
    (bracket || name == "d" && next.text.chars().all(char::is_alphabetic)).then_some(to)
}

/// The token after an argument in braces or of one token.
fn after_argument(all: &[Token], from: usize) -> Option<usize> {
    let mut depth = 0;
    for (n, t) in all[from.min(all.len())..]
        .iter()
        .take(LONGEST_INDEX)
        .enumerate()
    {
        depth += i32::from(t.text == "{") - i32::from(t.text == "}");
        if depth == 0 {
            return Some(from + n + 1);
        }
    }
    None
}

/// Whether this sign follows the power at `i`: `\log^2_3 x`.
fn after_power(all: &[Token], i: usize, sign: &str) -> bool {
    after_argument(all, i + 1).is_some_and(|to| all.get(to).is_some_and(|t| t.text == sign))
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

/// Functions whose power stands before the bracket, and the inverse if `-1`
/// there means that.
const POWERS: &[(&str, &str)] = &[
    ("sin", "asin"),
    ("cos", "acos"),
    ("tan", "atan"),
    ("cot", "acot"),
    ("sec", "asec"),
    ("csc", "acsc"),
    ("sinh", "asinh"),
    ("cosh", "acosh"),
    ("tanh", "atanh"),
    ("ln", ""),
    ("log", ""),
];

/// Puts `((sin(x))**(2))` for `sin^2(x)` in a text that is no LaTeX: SymPy
/// gives the inner one of `sin^2(cos^3(x))` no power and the outer one both.
/// `sin^-1(x)` is `asin(x)`, as in LaTeX.
pub(crate) fn plain_powers(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    // (for each bracket that is open, what follows its end)
    let mut open: Vec<Option<&str>> = vec![];
    let mut rest = text;
    let mut after_word = false;
    while let Some(c) = rest.chars().next() {
        if !after_word && let Some((name, inverse, power, length)) = power_before_bracket(rest) {
            let bare = power.trim_matches(['(', ')', ' ']);
            if bare == "-1" && !inverse.is_empty() {
                out.extend([inverse, "("]);
                open.push(None);
            } else {
                out.extend(["((", name, "("]);
                open.push(Some(power));
            }
            rest = &rest[length..];
            continue;
        }
        out.push(c);
        match c {
            '(' => open.push(None),
            ')' => {
                if let Some(Some(power)) = open.pop() {
                    out.extend([")**(", power, "))"]);
                }
            }
            _ => {}
        }
        after_word = c.is_alphanumeric() && !c.is_ascii_digit() || c == '_';
        rest = &rest[c.len_utf8()..];
    }
    // (a bracket that is not closed is for SymPy to refuse, as it was typed)
    if open.is_empty() { out } else { text.into() }
}

/// `sin^2(`: the function, its inverse, the power, and how long that is.
fn power_before_bracket(text: &str) -> Option<(&str, &str, &str, usize)> {
    let word = text.find(|c: char| !c.is_ascii_alphabetic())?;
    let &(name, inverse) = POWERS.iter().find(|(n, _)| *n == &text[..word])?;
    let rest = text[word..].trim_start();
    let rest = rest
        .strip_prefix("**")
        .or(rest.strip_prefix('^'))?
        .trim_start();
    let length = number_before(rest)?;
    let after = rest[length..].trim_start().strip_prefix('(')?;
    Some((name, inverse, &rest[..length], text.len() - after.len()))
}

/// Whether a function of [`SCHOOL_NAMES`](crate::SCHOOL_NAMES) with one argument
/// has this name.
pub(crate) fn is_function(name: &str) -> bool {
    POWERS
        .iter()
        .any(|(n, inverse)| [*n, *inverse].contains(&name))
        || [
            "abs", "Abs", "sqrt", "cbrt", "exp", "asech", "acoth", "coth", "sech", "csch",
        ]
        .contains(&name)
}

/// Puts the brackets that a function may stand without: `sin x cos x` is
/// `sin(x)cos(x)`, as in LaTeX, where SymPy takes the second function into the
/// argument of the first, and `sin x^2` is `sin(x^2)`, which it doesn't read.
/// The argument ends at `+`, `-`, `*`, `/` or the next function.
///
/// An error where it may end in two places, `sin x*2` and `ln x(x + 1)`: the
/// function.
pub(crate) fn plain_arguments(
    text: &str,
    is_function: impl Fn(&str) -> bool,
) -> Result<String, String> {
    /// Between two brackets: how many arguments without brackets have begun,
    /// and whether the last one has anything in it yet.
    #[derive(Default)]
    struct Level {
        begun: usize,
        full: bool,
        /// More than a number.
        more: bool,
        function: String,
    }
    let mut out = String::with_capacity(text.len() + 8);
    let mut levels = vec![Level::default()];
    let mut rest = text;
    let mut after_power = false;
    while let Some(c) = rest.chars().next() {
        let level = levels.last_mut().expect("the outermost stays");
        let was_power = std::mem::take(&mut after_power);
        let word = c.is_alphabetic() || c == '_' || c.is_ascii_digit() || c == '.';
        if c.is_whitespace() {
            out.push(c);
            rest = &rest[c.len_utf8()..];
            after_power = was_power;
            continue;
        }
        if word {
            let first = c.is_ascii_digit() || c == '.';
            let more = |c: char| match first {
                true => c.is_ascii_digit() || c == '.',
                false => c.is_alphanumeric() || c == '_',
            };
            let length = rest.find(|c| !more(c)).unwrap_or(rest.len());
            let name = &rest[..length];
            rest = &rest[length..];
            if first || !is_function(name) {
                out.push_str(name);
                level.more |= !first;
                level.full = true;
                continue;
            }
            if level.full && !was_power {
                out.extend(std::iter::repeat_n(')', std::mem::take(&mut level.begun)));
                // (`sin(x)cos` is two words, `x sin` too)
                out.push(' ');
            }
            (level.full, level.more) = (false, false);
            level.function = name.into();
            out.push_str(name);
            let to = rest.len() - power(rest).trim_start().len();
            out.push_str(&rest[..to]);
            rest = &rest[to..];
            match rest.chars().next() {
                Some(c) if c.is_alphanumeric() || c == '.' || c == '_' => {
                    out.push('(');
                    level.begun += 1;
                }
                _ => {}
            }
            continue;
        }
        let two = rest.starts_with("**");
        if two || c == '^' {
            let sign = if two { "**" } else { "^" };
            out.push_str(sign);
            rest = &rest[sign.len()..];
            after_power = true;
            continue;
        }
        let next = rest[c.len_utf8()..].trim_start();
        let word = next.find(|c: char| !c.is_alphanumeric() && c != '_');
        let two_ends = match c {
            '*' | '/' => !is_function(&next[..word.unwrap_or(next.len())]),
            '(' => level.more && !was_power,
            _ => false,
        };
        if two_ends && level.begun > 0 && level.full {
            return Err(std::mem::take(&mut level.function));
        }
        match c {
            '(' => {
                levels.push(Level::default());
                out.push('(');
            }
            ')' => {
                out.extend(std::iter::repeat_n(')', level.begun));
                level.begun = 0;
                if levels.len() > 1 {
                    levels.pop();
                }
                levels.last_mut().expect("the outermost stays").full = true;
                out.push(')');
            }
            '!' if !rest.starts_with("!=") => out.push('!'),
            '-' | '+' if was_power => {
                out.push(c);
                after_power = true;
            }
            _ => {
                out.extend(std::iter::repeat_n(')', std::mem::take(&mut level.begun)));
                level.full = false;
                out.push(c);
            }
        }
        rest = &rest[c.len_utf8()..];
    }
    let begun = levels.iter().map(|l| l.begun).sum();
    out.extend(std::iter::repeat_n(')', begun));
    Ok(out)
}

/// What follows a power of a function: ` x` in `^2 x`.
fn power(text: &str) -> &str {
    let after = text.trim_start();
    let Some(after) = after.strip_prefix("**").or(after.strip_prefix('^')) else {
        return text;
    };
    let after = after.trim_start();
    number_before(after).map_or(text, |n| &after[n..])
}

/// The length of `2`, `-1` or `(-1)`.
fn number_before(text: &str) -> Option<usize> {
    let number = |t: &str| {
        let sign = usize::from(t.starts_with('-'));
        let digits = t[sign..].bytes().take_while(u8::is_ascii_digit).count();
        (digits > 0).then_some(sign + digits)
    };
    match text.strip_prefix('(') {
        Some(inner) => {
            let n = number(inner)?;
            inner[n..].starts_with(')').then_some(n + 2)
        }
        None => number(text),
    }
}

/// A number, then a fraction of numbers or another number: `3 1/2` is three
/// and a half for a student, and `3*1/2` for SymPy. Gives what was typed.
pub(crate) fn mixed_number(text: &str) -> Option<&str> {
    let is_number = |c: char| c.is_ascii_digit() || c == '.';
    let mut from = 0;
    while let Some(start) = text[from..].find(is_number).map(|n| from + n) {
        let end = text[start..]
            .find(|c| !is_number(c))
            .map_or(text.len(), |n| start + n);
        let next = text[end..].trim_start();
        let to = text.len() - next.len();
        // (`cos^2 3x` is fine)
        let before = text[..start].trim_end_matches([' ', '-']);
        let in_name = text[..start].ends_with(|c: char| c.is_alphabetic() || c == '_')
            || before.ends_with("**")
            || before.ends_with('^');
        if !in_name && to > end && next.starts_with(is_number) {
            let more = next.find(|c| !is_number(c)).unwrap_or(next.len());
            return Some(&text[start..to + more]);
        }
        from = end;
    }
    None
}
