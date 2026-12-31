//! Reading what people type.

use rsympy_core::parsing::frontends::latex;
use rsympy_core::parsing::{
    Obj, STANDARD_TRANSFORMATIONS, Transformation, dispatch, eval, parse_expr_with,
};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::symbol;
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};
use rsympy_core::{Expr, Tag};

use crate::error::{Error, Result};
use crate::explain;
use crate::functions;
use crate::names::{self, Prepared};
use crate::value::{Value, call_objects, expr_of};
use crate::worker::run;

/// The names that [`Parser::only`] allows besides the variables.
pub const SCHOOL_NAMES: &[&str] = &[
    "Abs",
    "E",
    "I",
    "Max",
    "Min",
    "abs",
    "acos",
    "acosh",
    "acot",
    "acoth",
    "acsc",
    "asec",
    "asin",
    "asinh",
    "atan",
    "atan2",
    "atanh",
    "binomial",
    "cbrt",
    "ceiling",
    "cos",
    "cosh",
    "cot",
    "coth",
    "csc",
    "csch",
    "exp",
    "factorial",
    "floor",
    "ln",
    "log",
    "oo",
    "pi",
    "root",
    "sec",
    "sech",
    "sign",
    "sin",
    "sinh",
    "sqrt",
    "tan",
    "tanh",
];

/// Reads an expression as `sympify` does: `x**2` or `x^2`, `2*x`, `sqrt(x)`,
/// `Integral(x, x)`. Every name of SymPy means what it means there, so `E` is
/// Euler's number; [`Parser`] reads otherwise. The error says what is wrong
/// with a text, and where.
///
/// ```
/// use rsympy::parse;
///
/// assert_eq!(parse("(x^2 - 1)/2")?.to_string(), "x**2/2 - 1/2");
/// let error = parse("2*(x + 1").unwrap_err();
/// assert_eq!(error.to_string(), "cannot read this: the bracket ( is not closed (character 3)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn parse(text: &str) -> Result<Expr> {
    Parser::new().parse(text)
}

/// Reads LaTeX as `parse_latex` does, which leaves out what comes after a
/// mistake; see [`Parser::strict`].
///
/// ```
/// use rsympy::parse_latex;
///
/// assert_eq!(parse_latex(r"\frac{x^2}{2}")?.to_string(), "x**2/2");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn parse_latex(text: &str) -> Result<Expr> {
    Parser::new().parse_latex(text)
}

/// The value of a text in Python with SymPy's names: `sympify(text)`, for
/// answers of every kind. The text can call all of SymPy (but reach no
/// files), so it should be yours, not a stranger's.
///
/// ```
/// use rsympy::evaluate;
///
/// let point = evaluate("Triangle((0, 0), (3, 0), (0, 3)).centroid.x")?;
/// assert_eq!(point.into_expr()?.to_string(), "1");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn evaluate(text: &str) -> Result<Value> {
    let text = text.to_string();
    run(move || {
        let read = sympify_str_with(&text, SympifyOptions::default());
        Ok(Value::from_obj(&read))
    })
}

/// Which of SymPy's two readers of LaTeX.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum LatexBackend {
    /// `parse_latex(text)`. It reads as people do, so take this one if you
    /// can choose. (In Python it needs the package `antlr4`, here nothing.)
    #[default]
    Antlr,
    /// `parse_latex(text, backend="lark")`. It sees two meanings in many
    /// ordinary texts, such as `\sin(x) + 1` and `\sec(x)^{2}`; see
    /// [`Parser::latex_readings`].
    Lark,
}

/// How to read a text, for more than [`parse`].
///
/// ```
/// use rsympy::Parser;
///
/// let answers = Parser::new().implicit_multiplication().only(["x", "y"]);
/// assert_eq!(answers.parse("2x y + sin x")?.to_string(), "2*x*y + sin(x)");
/// // Neither other variables nor the rest of SymPy or Python:
/// assert!(answers.parse("2z").unwrap_err().is_unreadable());
/// assert!(answers.parse("solve(x)").is_err());
/// assert!(answers.parse("x.func").is_err());
/// # Ok::<(), rsympy::Error>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Parser {
    implicit: bool,
    exact: bool,
    as_written: bool,
    strict: bool,
    degrees: bool,
    log_base: Option<u32>,
    latex: LatexBackend,
    names: Vec<(String, Expr)>,
    /// The variables and functions of [`Parser::only`].
    only: Option<(Vec<String>, Vec<String>)>,
}

impl Parser {
    /// Reads as SymPy does until told otherwise.
    pub fn new() -> Parser {
        Parser::default()
    }

    /// Also reads `2x`, `x y`, `(x + 1)(x - 1)` and `sin x`
    /// (`implicit_multiplication_application`): `xy` is `x*y`.
    pub fn implicit_multiplication(mut self) -> Parser {
        self.implicit = true;
        self
    }

    /// Reads decimals as fractions: `0.5` is `1/2`, not a float.
    ///
    /// ```
    /// # use rsympy::Parser;
    /// assert_eq!(Parser::new().exact_decimals().parse("0.1 + 0.2")?.to_string(), "3/10");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn exact_decimals(mut self) -> Parser {
        self.exact = true;
        self
    }

    /// Leaves the expression as it is written (`evaluate=False`), to see
    /// whether an answer is simplified. It holds for texts, not for LaTeX.
    ///
    /// ```
    /// # use rsympy::Parser;
    /// assert_eq!(Parser::new().as_written().parse("x + x")?.to_string(), "x + x");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn as_written(mut self) -> Parser {
        self.as_written = true;
        self
    }

    /// Refuses LaTeX of which SymPy's usual reader understands only the
    /// beginning. SymPy leaves the rest out without a word, so that it reads
    /// `x + 1)` as `x + 1`, unless `strict=True`.
    ///
    /// SymPy then also refuses what begins with `\left(`, and always
    /// `\left|x\right|`. Fields for formulas write both, so they are read here.
    ///
    /// ```
    /// # use rsympy::{Parser, parse_latex};
    /// assert_eq!(parse_latex(r"x + 3 \cdot")?.to_string(), "x + 3");
    /// assert!(Parser::new().strict().parse_latex(r"x + 3 \cdot").is_err());
    /// let e = Parser::new().strict().parse_latex(r"\left|x + 3\right|")?;
    /// assert_eq!(e.to_string(), "Abs(x + 3)");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn strict(mut self) -> Parser {
        self.strict = true;
        self
    }

    /// Which of SymPy's two readers of LaTeX to take.
    pub fn latex_backend(mut self, backend: LatexBackend) -> Parser {
        self.latex = backend;
        self
    }

    /// Reads `30°`, `30^{\circ}` and `30\degree` as `30*pi/180`. SymPy reads the
    /// second as 30 to the power of a variable `circ`.
    ///
    /// ```
    /// # use rsympy::Parser;
    /// let reader = Parser::new().degrees();
    /// assert_eq!(reader.parse("sin(30°)")?.to_string(), "1/2");
    /// assert_eq!(reader.parse_latex(r"\sin 30^{\circ}")?.to_string(), "1/2");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn degrees(mut self) -> Parser {
        self.degrees = true;
        self
    }

    /// What `\log` without a base means in the LaTeX of [`strict`](Parser::strict)
    /// and [`only`](Parser::only). SymPy takes it for the natural logarithm; in
    /// a school that writes `\ln` for that one, it is `log_base(10)`.
    ///
    /// ```
    /// # use rsympy::Parser;
    /// let reader = Parser::new().only(["x"]);
    /// assert_eq!(reader.parse_latex(r"\log x")?.to_string(), "log(x)");
    /// assert_eq!(reader.log_base(10).parse_latex(r"\log x")?.to_string(), "log(x)/log(10)");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn log_base(mut self, base: u32) -> Parser {
        self.log_base = Some(base);
        self
    }

    /// What a name in the text means: a symbol with assumptions, a unit, ...
    ///
    /// ```
    /// use rsympy::{Parser, units::unit};
    ///
    /// let reads = Parser::new().name("m", unit("meter")?);
    /// assert_eq!(reads.parse("3*m")?.to_string(), "3*meter");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    ///
    /// In LaTeX a name can be anything that is written as one: `\Delta x`,
    /// `v_{0x}`, `\overline{AB}`, `AB`, `\mathrm{m/s}`. Without it SymPy reads
    /// `\Delta x` as a product and `\overline{AB}` as a conjugate.
    ///
    /// ```
    /// use rsympy::{Parser, symbol};
    ///
    /// let reader = Parser::new().name(r"\Delta x", symbol("Delta_x")).only(["t"]);
    /// assert_eq!(reader.parse_latex(r"\frac{\Delta x}{t}")?.to_string(), "Delta_x/t");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    ///
    /// SymPy's readers of LaTeX take `\pi` and `e` for variables, too.
    /// `Parser::only` reads `\pi` as the number; for the others say
    /// `.name("pi", pi())` and `.name("e", e())`, with [`functions`](crate::functions).
    pub fn name(mut self, name: &str, means: impl Into<Expr>) -> Parser {
        self.names.retain(|(n, _)| n != name);
        self.names.push((name.into(), means.into()));
        self
    }

    /// Reads nothing but plain formulas with these variables, numbers and
    /// [`SCHOOL_NAMES`]: use it for every text of a stranger. All else is
    /// [`Error::NotAllowed`], before any of it is evaluated.
    ///
    /// In LaTeX it refuses functions, derivatives and integrals by the name of
    /// their class: `\overline{AB}`, which SymPy reads as `conjugate(A*B)`. It
    /// also reads as [`strict`](Parser::strict) does, and refuses commands
    /// that it doesn't know by name (`\vec`), of which SymPy makes variables.
    ///
    /// It reads as a person does where SymPy doesn't: `x(x + 1)` is a product
    /// (SymPy: a function `x`), `4x\sqrt{2}` keeps its `x`, `x^23` is `x^2` times
    /// 3. What has two meanings is an error that says so: `3\frac{1}{2}`,
    /// `\sin x \cdot 2`. The list is in `docs/API.md`.
    ///
    /// A variable can be any piece of LaTeX that is one name: `only(["x",
    /// r"\Delta x", "a_{n-1}", r"\overline{AB}"])`.
    ///
    /// The variables are symbols even where SymPy has another meaning for the
    /// name:
    ///
    /// ```
    /// # use rsympy::Parser;
    /// let charge = Parser::new().only(["Q", "E"]).parse("Q*E")?;
    /// assert_eq!(charge.to_string(), "E*Q");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn only<'a>(mut self, variables: impl IntoIterator<Item = &'a str>) -> Parser {
        let functions = match self.only {
            Some((_, functions)) => functions,
            None => SCHOOL_NAMES.iter().map(|s| s.to_string()).collect(),
        };
        let variables = variables.into_iter().map(str::to_string).collect();
        self.only = Some((variables, functions));
        self
    }

    /// The functions and constants that [`Parser::only`] allows, in place of
    /// [`SCHOOL_NAMES`].
    pub fn functions<'a>(mut self, names: impl IntoIterator<Item = &'a str>) -> Parser {
        let variables = self
            .only
            .map(|(variables, _)| variables)
            .unwrap_or_default();
        self.only = Some((variables, names.into_iter().map(str::to_string).collect()));
        self
    }

    /// Reads a text.
    pub fn parse(&self, text: &str) -> Result<Expr> {
        self.check(text)?;
        let typed = match self.degrees {
            true => names::plain_degrees(text, DEGREE),
            false => text.to_string(),
        };
        let reader = self.clone();
        let read = run(move || {
            let read = reader.read(&typed);
            let e = expr_of(&read)?;
            reader.check_symbols(&e, &[], false)?;
            Ok(e)
        });
        read.map_err(|e| e.while_reading(|| explain::plain(text, self.implicit)))
    }

    /// Reads LaTeX.
    ///
    /// The answer may be an equation. Operators panic with one, so put them
    /// into [`run`](crate::run) if somebody else typed the text:
    ///
    /// ```
    /// # use rsympy::{Parser, run, symbol};
    /// let answer = Parser::new().only(["x", "y"]).parse_latex("y = x")?;
    /// assert_eq!(answer.class_name(), "Equality");
    /// assert!(run(move || Ok(&answer - &symbol("x"))).is_err());
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn parse_latex(&self, text: &str) -> Result<Expr> {
        let (reader, typed) = (self.clone(), self.prepare(text)?);
        let (as_typed, start) = (typed.as_typed, typed.start);
        let read = run(move || {
            let read = reader.latex_object(&typed.text);
            let ways = readings(&read);
            if ways.len() > 1 {
                let (a, b) = (&ways[0], &ways[1]);
                let tree = match Value::from_obj(&read) {
                    Value::Other(text) => text,
                    other => format!("{other:?}"),
                };
                return Err(Error::Unreadable {
                    reason: format!("it can be read in {} ways, such as {a} and {b}", ways.len()),
                    at: None,
                    sympy: tree,
                });
            }
            reader.finish_latex(expr_of(&read)?, &typed)
        });
        read.map_err(|e| {
            let found = explain::latex(text);
            let by_sympy = found.is_none() && as_typed;
            let mut e = e.while_reading(|| {
                // (places in another text than the typed one mislead)
                let unknown = || Some(("it is no complete formula".into(), None));
                found.or_else(|| if as_typed { None } else { unknown() })
            });
            if by_sympy && let Error::Unreadable { at: Some(at), .. } = &mut e {
                *at += start;
            }
            e
        })
    }

    /// Reads LaTeX in every way that SymPy sees. More than one comes only from
    /// [`LatexBackend::Lark`], which has two for `\sin(x) + 1`; `parse_latex`
    /// is an error then.
    ///
    /// ```
    /// use rsympy::{LatexBackend, Parser, parse_latex};
    ///
    /// let lark = Parser::new().latex_backend(LatexBackend::Lark);
    /// let ways = lark.latex_readings(r"\sin(x) + 1")?;
    /// assert_eq!(ways[0].to_string(), "sin(x + 1)");
    /// assert_eq!(ways[1].to_string(), "sin(x) + 1");
    /// // The usual reader reads as people do:
    /// assert_eq!(parse_latex(r"\sin(x) + 1")?.to_string(), "sin(x) + 1");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn latex_readings(&self, text: &str) -> Result<Vec<Expr>> {
        let (reader, typed) = (self.clone(), self.prepare(text)?);
        let as_typed = typed.as_typed;
        let read = run(move || {
            let read = reader.latex_object(&typed.text);
            let ways = match readings(&read) {
                ways if ways.is_empty() => vec![expr_of(&read)?],
                ways => ways,
            };
            ways.into_iter()
                .map(|e| reader.finish_latex(e, &typed))
                .collect()
        });
        read.map_err(|e| {
            e.while_reading(|| {
                let found = explain::latex(text);
                // (places in another text than the typed one mislead)
                let unknown = || Some(("it is no complete formula".into(), None));
                found.or_else(|| if as_typed { None } else { unknown() })
            })
        })
    }

    fn latex_object(&self, text: &str) -> Obj {
        if self.latex == LatexBackend::Antlr && self.only.is_some() && self.is_variable("x") {
            return latex::read_with_x(text, true);
        }
        let options = match self.latex {
            LatexBackend::Antlr => {
                vec![("strict".to_string(), Obj::Bool(self.is_strict()))]
            }
            LatexBackend::Lark => vec![("backend".to_string(), Obj::str("lark"))],
        };
        call_objects("parsing.latex.parse_latex", vec![Obj::str(text)], options)
    }

    fn is_strict(&self) -> bool {
        self.strict || self.only.is_some()
    }

    /// The text as SymPy can read it, with letters for names.
    fn prepare(&self, text: &str) -> Result<Prepared> {
        let mut typed = Prepared::new(text);
        if self.latex == LatexBackend::Antlr && self.is_strict() {
            typed.start = typed.brackets();
        }
        if self.latex == LatexBackend::Antlr && self.only.is_some() {
            typed.commands();
        }
        let variables = self.only.iter().flat_map(|(variables, _)| variables);
        let variables = variables
            .filter(|v| !self.names.iter().any(|(n, _)| n == *v))
            .map(|v| (v.as_str(), symbol(names::called(v))));
        let named = self.names.iter().map(|(n, e)| (n.as_str(), e.clone()));
        let names: Vec<_> = named
            .chain(variables)
            .filter(|(n, _)| names::is_latex(n))
            .collect();
        typed.names(&names).map_err(Error::NotAllowed)?;
        if self.degrees {
            typed.degrees(&degree()).map_err(Error::NotAllowed)?;
        }
        if self.latex == LatexBackend::Antlr && self.is_strict() {
            let letters = typed.letters.clone();
            let changed = typed.braces(
                |name| {
                    let named = letters.iter().any(|(e, _)| e.name() == Some(name));
                    named || self.only.is_some() && self.is_variable(name)
                },
                self.log_base,
            );
            typed.as_typed &= !changed;
        }
        if self.latex == LatexBackend::Antlr
            && self.only.is_some()
            && let Some(number) = typed.mixed_number()
        {
            return Err(two_meanings(&number, MIXED));
        }
        if self.latex == LatexBackend::Antlr
            && self.only.is_some()
            && let Some(function) = typed.arguments()
        {
            return Err(open_argument(&function));
        }
        if self.latex == LatexBackend::Antlr
            && self.only.is_some()
            && let Some(quotient) = typed.open_quotient()
        {
            let reason = "read in two ways; write brackets, or a fraction";
            return Err(two_meanings(&quotient, reason));
        }
        if self.only.is_some()
            && let Some(command) = typed.unknown_command(|name| self.knows(name))
        {
            return Err(Error::NotAllowed(command));
        }
        Ok(typed)
    }

    fn finish_latex(&self, mut e: Expr, typed: &Prepared) -> Result<Expr> {
        // (first: `nsimplify` makes `re(x)` of some absolute values)
        self.check_symbols(&e, &typed.letters, true)?;
        if self.exact {
            let options = vec![("rational".to_string(), Obj::Bool(true))];
            e = expr_of(&call_objects("nsimplify", vec![Obj::Expr(e)], options))?;
        }
        let mut pairs = PyDict::new();
        for (name, means) in &self.names {
            pairs.insert(symbol(name), means.clone());
        }
        // (as in a text that is no LaTeX)
        if let Some((variables, functions)) = &self.only
            && !self.names.iter().any(|(n, _)| n == "pi")
            && functions.iter().any(|n| n == "pi")
            && !variables.iter().any(|n| n == "pi")
        {
            pairs.insert(symbol("pi"), functions::pi());
        }
        for (letter, means) in &typed.letters {
            pairs.insert(letter.clone(), means.clone());
        }
        if self.is_strict() {
            e = worked_logs(&e);
        }
        if !pairs.is_empty() {
            e = e.xreplace(&pairs);
        }
        Ok(e)
    }

    /// Reads an equation and gives its two sides. [`eq`](crate::eq) makes an
    /// `Eq` of them, and `left - right` is what [`solve`](crate::solve)
    /// takes too.
    ///
    /// ```
    /// use rsympy::{Parser, solve, symbol};
    ///
    /// let reader = Parser::new().implicit_multiplication().only(["x"]);
    /// let (left, right) = reader.parse_equation("2x + 3 = 7")?;
    /// assert_eq!(solve(left - right, symbol("x"))?, [2.into()]);
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn parse_equation(&self, text: &str) -> Result<(Expr, Expr)> {
        self.sides(text, Parser::parse)
    }

    /// Reads an equation in LaTeX and gives its two sides.
    pub fn parse_latex_equation(&self, text: &str) -> Result<(Expr, Expr)> {
        self.sides(text, Parser::parse_latex)
    }

    fn sides(&self, text: &str, read: fn(&Parser, &str) -> Result<Expr>) -> Result<(Expr, Expr)> {
        let (left, right) = explain::sides(text).map_err(|(reason, at)| Error::Unreadable {
            reason,
            at,
            sympy: String::new(),
        })?;
        let before = text.chars().count() - right.chars().count();
        let right = read(self, right).map_err(|e| e.moved(before));
        Ok((read(self, left)?, right?))
    }

    fn read(&self, text: &str) -> Obj {
        let mut locals = PyDict::new();
        for name in self.only.iter().flat_map(|(variables, _)| variables) {
            locals.insert(name.clone(), Obj::Expr(symbol(name)));
        }
        if self.degrees {
            locals.insert(DEGREE.into(), Obj::Expr(degree()));
        }
        for (name, means) in &self.names {
            locals.insert(name.clone(), Obj::Expr(means.clone()));
        }
        if !self.implicit {
            let options = SympifyOptions {
                locals: Some(locals),
                rational: self.exact,
                evaluate: Some(!self.as_written),
                ..SympifyOptions::default()
            };
            return sympify_str_with(text, options);
        }
        let mut transformations = STANDARD_TRANSFORMATIONS.to_vec();
        transformations.push(Transformation::ImplicitMultiplicationApplication);
        if self.exact {
            transformations.push(Transformation::Rationalize);
        }
        transformations.push(Transformation::ConvertXor);
        let mut text = text.replace('\n', "");
        if self.only.is_some() {
            text = match names::plain_arguments(&text, |n| self.is_function(n)) {
                Ok(text) => names::plain_powers(&text),
                // (`check` has refused it before)
                Err(_) => text,
            };
        }
        parse_expr_with(
            &text,
            Some(locals),
            &transformations,
            None,
            !self.as_written,
        )
    }

    /// Whether this name takes the argument after it.
    fn is_function(&self, name: &str) -> bool {
        let variables = self.only.iter().flat_map(|(variables, _)| variables);
        let mut taken = variables.chain(self.names.iter().map(|(n, _)| n));
        names::is_function(name) && !taken.any(|v| v == name)
    }

    /// Whether a text of [`Parser::only`] has this name for a value, not for a
    /// function.
    fn is_variable(&self, name: &str) -> bool {
        self.names.iter().any(|(n, _)| n == name)
            || name == "pi"
            || self.only.as_ref().is_some_and(|(variables, functions)| {
                variables.iter().any(|n| names::called(n) == name)
                    && !functions.iter().any(|n| n == name)
            })
    }

    fn knows(&self, name: &str) -> bool {
        let named = self.names.iter().any(|(n, _)| n == name);
        named
            || self.only.as_ref().is_none_or(|(variables, functions)| {
                variables.iter().chain(functions).any(|n| n == name)
            })
    }

    /// For [`Parser::only`]: that the text holds nothing but numbers, names
    /// that are allowed, and signs that have no meaning beyond formulas.
    fn check(&self, text: &str) -> Result<()> {
        if self.only.is_none() {
            return Ok(());
        }
        let refuse = |what: &str| Err(Error::NotAllowed(what.to_string()));
        let mut rest = text;
        while let Some(c) = rest.chars().next() {
            let length = if c.is_ascii_digit() || c == '.' {
                match number(rest) {
                    // (`2e+1` with Euler's number is no 20)
                    Some(length)
                        if self.implicit
                            && self.knows("e")
                            && ["e+", "e-"].iter().any(|e| rest[..length].contains(e)) =>
                    {
                        return Err(two_meanings(
                            &rest[..length],
                            "a power of ten or have the number e; write *10^ or *e",
                        ));
                    }
                    Some(length) => length,
                    None => return refuse(&c.to_string()),
                }
            } else if c.is_alphanumeric() || c == '_' {
                let ends = |c: char| !c.is_alphanumeric() && c != '_';
                let name = &rest[..rest.find(ends).unwrap_or(rest.len())];
                // (`xy` is `x*y`)
                let mut letters = name.chars();
                let product =
                    self.implicit && letters.all(|c| self.knows(c.encode_utf8(&mut [0; 4])));
                if !self.knows(name) && !product {
                    return refuse(name);
                }
                name.len()
            } else if c.is_ascii_whitespace() || "+-*/^(),!<>=".contains(c) {
                1
            } else if c == '°' && self.degrees {
                c.len_utf8()
            } else {
                return refuse(&format!("{c}{}", explain::instead(c)));
            };
            rest = &rest[length..];
        }
        if let Some(typed) = self.implicit.then(|| names::mixed_number(text)).flatten() {
            return Err(two_meanings(typed, MIXED));
        }
        if self.implicit
            && let Err(function) = names::plain_arguments(text, |n| self.is_function(n))
        {
            return Err(open_argument(&function));
        }
        Ok(())
    }

    /// For [`Parser::only`]: that no other variable or unknown function came
    /// out, however it was written.
    fn check_symbols(&self, e: &Expr, letters: &[(Expr, Expr)], latex: bool) -> Result<()> {
        if self.only.is_none() {
            return Ok(());
        }
        let mut open = vec![e.clone()];
        while let Some(e) = open.pop() {
            // (a name can mean anything: a unit has a symbol in it)
            if self.names.iter().any(|(_, means)| *means == e)
                || letters.iter().any(|(letter, _)| *letter == e)
            {
                continue;
            }
            let name = if e.is_a(Tag::Symbol) {
                e.name().unwrap_or_default().to_string()
            } else if e.is_a(Tag::AppliedUndef) || latex && has_meaning(&e) {
                e.class_name().to_string()
            } else {
                open.extend(e.args().iter().cloned());
                continue;
            };
            if !self.knows(&name) {
                return Err(Error::NotAllowed(name));
            }
            open.extend(e.args().iter().cloned());
        }
        Ok(())
    }
}

/// The name of a degree in the text that SymPy reads.
const DEGREE: &str = "one_degree";

fn degree() -> Expr {
    functions::pi() / 180
}

/// The expressions in a `lark.Tree` of readings.
fn readings(read: &Obj) -> Vec<Expr> {
    if !matches!(read, Obj::Py(_)) || eval::type_name(read) != "Tree" {
        return vec![];
    }
    let children = dispatch::iterate(&dispatch::attribute(read, "children"));
    let mut all = Vec::new();
    for child in &children {
        match expr_of(child) {
            Ok(e) => all.push(e),
            Err(_) => all.extend(readings(child)),
        }
    }
    all
}

/// The error for `sin x*2`.
fn open_argument(function: &str) -> Error {
    Error::Unreadable {
        reason: format!("it is not clear where {function} ends; write {function}(...)"),
        at: None,
        sympy: String::new(),
    }
}

/// What `3 1/2` can be.
const MIXED: &str = "a sum or a product; write + or *";

/// The error for a text that a student and SymPy read otherwise.
fn two_meanings(typed: &str, what: &str) -> Error {
    Error::Unreadable {
        reason: format!("{typed} can be {what}"),
        at: None,
        sympy: String::new(),
    }
}

/// Works out the logarithms to a base in exponents. SymPy's reader leaves
/// `log(x, 3)` as it is written, and `exp` takes that for a natural logarithm:
/// `exp(log(x, 3))` is `x` for it.
fn worked_logs(e: &Expr) -> Expr {
    let mut found = PyDict::new();
    let mut open = vec![(e.clone(), false)];
    while let Some((e, inside)) = open.pop() {
        if inside && e.class_name() == "log" && e.args().len() == 2 {
            let worked = call_objects(
                "log",
                e.args().iter().cloned().map(Obj::Expr).collect(),
                vec![],
            );
            if let Ok(worked) = expr_of(&worked) {
                found.insert(e, worked);
            }
            continue;
        }
        let exp = e.class_name() == "exp";
        let last = e.args().len().wrapping_sub(1);
        let power = e.class_name() == "Pow";
        for (i, a) in e.args().iter().enumerate() {
            open.push((a.clone(), inside || exp || power && i == last));
        }
    }
    if found.is_empty() {
        e.clone()
    } else {
        e.xreplace(&found)
    }
}

/// Whether LaTeX says this with a sign of its own, whose meaning may not be
/// that of the course: `\overline{AB}` is a conjugate, `\frac{dy}{dx}` a
/// derivative.
fn has_meaning(e: &Expr) -> bool {
    e.is_a(Tag::Function)
        || matches!(
            e.class_name(),
            "Derivative" | "Integral" | "Limit" | "Sum" | "Product"
        )
}

/// The length of the decimal number that the text begins with. No `0x10`,
/// `1_000` or `1.real`.
fn number(text: &str) -> Option<usize> {
    let digits = |from: usize| {
        let more = text[from..].bytes().take_while(u8::is_ascii_digit).count();
        from + more
    };
    let mut end = digits(0);
    if text[end..].starts_with('.') {
        let after = digits(end + 1);
        if after == 1 {
            return None;
        }
        end = after;
    }
    let exponent = text[end..].strip_prefix(['e', 'E']);
    if let Some(power) = exponent {
        let sign = usize::from(power.starts_with(['+', '-']));
        let from = end + 1 + sign;
        let after = digits(from);
        if after > from {
            end = after;
        }
    }
    let next = text[end..].chars().next();
    let odd = text.starts_with('0') && end == 1 && next.is_some_and(|c| "xXoObB".contains(c));
    (!odd && next != Some('_')).then_some(end)
}
