//! `sympy.parsing.latex._parse_latex_antlr`: from the tree of the ANTLR
//! parser to SymPy objects.

use super::antlr::{Ctx, Language, Node, Token, literal_name, parse_or_first_error};
use super::lark::check_matrix_delimiters;
use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::strip;
use crate::physics::pyval::{V, args, call, f, fk, sym, tup, v};

fn parsing_error(message: impl Into<String>) -> ! {
    raise(ErrorKind::LaTeXParsingError, message)
}

/// `sympy.parsing.latex.parse_latex(s, strict=False, backend="antlr")`; the
/// branch for `backend="lark"` is in [`super::lark::function`].
pub(crate) fn route(mut args: Args) -> Obj {
    let [s, strict, backend] = args.bind(["s", "strict", "backend"], 1);
    let Some(Obj::Str(s)) = s else {
        not_ported("parse_latex of what is no str");
    };
    check_matrix_delimiters(&s);
    match backend {
        None => {}
        Some(Obj::Str(b)) if &*b == "antlr" => {}
        Some(b) => raise(
            ErrorKind::NotImplementedError,
            format!("Using the '{b:?}' backend in the LaTeX parser is not supported."),
        ),
    }
    parse_latex(&s, strict.is_some_and(|s| s.truthy()), false).0
}

/// `parse_latex(s, strict=strict)` for a text with a variable `x`: SymPy takes
/// the `x` in `4x\sqrt{2}` for a multiplication sign, because it stands between
/// numbers, and gives `4*sqrt(2)`.
pub fn read_with_x(text: &str, strict: bool) -> Obj {
    check_matrix_delimiters(text);
    parse_latex(text, strict, true).0
}

/// `_parse_latex_antlr.parse_latex(sympy, strict=False)`
fn parse_latex(text: &str, strict: bool, has_x: bool) -> V {
    let text = strip(text);
    let math = match parse_or_first_error(Language::Latex, "math", text) {
        Ok(tree) => tree,
        Err((e, expected)) => {
            let message = error_message(&e.msg, &expected);
            let marker = "~".repeat(e.column);
            parsing_error(format!("{message}\n{text}\n{marker}^"));
        }
    };
    let relation = get(&math, "relation");
    if strict {
        let (start, stop) = ends(relation);
        if start.start != 0 || stop.stop != text.chars().count() as isize - 1 {
            parsing_error("Invalid LaTeX");
        }
    }
    let source = Source {
        text: text.chars().collect(),
        has_x,
    };
    source.relation(relation)
}

/// `MathErrorListener.syntaxError`
fn error_message(msg: &str, expected: &[i32]) -> String {
    if msg.starts_with("missing") {
        msg.to_string()
    } else if msg.starts_with("no viable") {
        "I expected something else here".to_string()
    } else if msg.starts_with("mismatched") {
        // (the end of the input is -1, so it shows as the last name)
        let names: Vec<_> = expected
            .iter()
            .filter_map(|&t| literal_name(Language::Latex, t))
            .collect();
        if names.len() < 10 {
            format!("I expected one of these: {}", names.join(" "))
        } else {
            "I expected something else here".to_string()
        }
    } else {
        "I don't understand this".to_string()
    }
}

/// `ctx.<rule>()` where the grammar says that it is there. (A tree with
/// something missing does not get here: the listener has raised.)
fn get<'a>(ctx: &'a Ctx, rule: &str) -> &'a Ctx {
    nth(ctx, rule, 0)
}

fn nth<'a>(ctx: &'a Ctx, rule: &str, i: usize) -> &'a Ctx {
    ctx.ctx(rule, i)
        .unwrap_or_else(|| unreachable!("{} without {rule}", ctx.rule))
}

fn has(ctx: &Ctx, token: &str) -> bool {
    ctx.token(token, 0).is_some()
}

/// `ctx.<label>` of an expression.
fn labelled<'a>(ctx: &'a Ctx, name: &str) -> Option<&'a Ctx> {
    match ctx.field(name) {
        Some(Node::Ctx(c)) => Some(c),
        _ => None,
    }
}

fn ends(ctx: &Ctx) -> (&Token, &Token) {
    match (&ctx.start, &ctx.stop) {
        (Some(a), Some(b)) => (a, b),
        _ => unreachable!("a rule that matched nothing"),
    }
}

/// `sympy.<name>(*args, evaluate=False)`
fn held(name: &str, args: Vec<Obj>) -> V {
    fk(name, args, vec![("evaluate", Obj::Bool(false))])
}

fn is_list(x: &V) -> bool {
    matches!(x.0, Obj::List(_))
}

/// `x.atoms(sympy.Symbol)`
fn symbols(x: &V) -> Vec<V> {
    x.m(
        "atoms",
        args![crate::physics::pyval::class("sympy.core.symbol.Symbol")],
    )
    .items()
}

/// `get_differential_var_str(text)`: what follows the `d`.
fn differential(text: &str) -> &str {
    let name = text[1..].trim_start_matches([' ', '\r', '\n', '\t']);
    name.strip_prefix('\\').unwrap_or(name)
}

/// The text that is parsed.
struct Source {
    text: Vec<char>,
    /// Whether `x` is always a variable.
    has_x: bool,
}

impl Source {
    /// `rule2text(ctx)`
    fn text(&self, ctx: &Ctx) -> String {
        let (start, stop) = ends(ctx);
        self.text[start.start as usize..=stop.stop as usize]
            .iter()
            .collect()
    }

    /// `convert_relation(rel)`
    fn relation(&self, rel: &Ctx) -> V {
        if let Some(e) = rel.ctx("expr", 0) {
            return self.expr(e);
        }
        let lh = self.relation(nth(rel, "relation", 0));
        let rh = self.relation(nth(rel, "relation", 1));
        let name = [
            ("LT", "StrictLessThan"),
            ("LTE", "LessThan"),
            ("GT", "StrictGreaterThan"),
            ("GTE", "GreaterThan"),
            ("EQUAL", "Eq"),
            ("NEQ", "Ne"),
        ]
        .into_iter()
        .find(|(token, _)| has(rel, token));
        f(name.expect("a relation").1, args![lh, rh])
    }

    /// `convert_expr(expr)`
    fn expr(&self, expr: &Ctx) -> V {
        self.add(get(expr, "additive"))
    }

    /// `convert_expr(ctx.expr())` or `convert_atom(ctx.atom())`, whichever the
    /// subscript or superscript has.
    fn expr_or_atom(&self, ctx: &Ctx) -> V {
        match ctx.ctx("expr", 0) {
            Some(e) => self.expr(e),
            None => self.atom(get(ctx, "atom")),
        }
    }

    /// `convert_add(add)`
    fn add(&self, add: &Ctx) -> V {
        let sub = has(add, "SUB");
        if !sub && !has(add, "ADD") {
            return self.mp(get(add, "mp"));
        }
        let lh = self.add(nth(add, "additive", 0));
        let rh = self.add(nth(add, "additive", 1));
        let rh = match sub {
            false => rh,
            true if rh.attr("is_Atom").truthy() => -1 * &rh,
            true => held("Mul", args![-1, rh]),
        };
        held("Add", args![lh, rh])
    }

    /// `convert_mp(mp)`, also of a `mp_nofunc`.
    fn mp(&self, mp: &Ctx) -> V {
        let any = |tokens: &[&str]| tokens.iter().any(|t| has(mp, t));
        let mul = any(&["MUL", "CMD_TIMES", "CMD_CDOT"]);
        if !mul && !any(&["DIV", "CMD_DIV", "COLON"]) {
            return self.unary(get(
                mp,
                if mp.rule == "mp" {
                    "unary"
                } else {
                    "unary_nofunc"
                },
            ));
        }
        let lh = self.mp(nth(mp, mp.rule, 0));
        let rh = self.mp(nth(mp, mp.rule, 1));
        let rh = if mul { rh } else { held("Pow", args![rh, -1]) };
        held("Mul", args![lh, rh])
    }

    /// `convert_unary(unary)`, also of a `unary_nofunc`.
    fn unary(&self, unary: &Ctx) -> V {
        if has(unary, "ADD") {
            return self.unary(get(unary, unary.rule));
        }
        if has(unary, "SUB") {
            return -self.unary(get(unary, unary.rule));
        }
        let mut postfix = unary.ctxs("postfix");
        postfix.extend(unary.ctxs("postfix_nofunc"));
        self.postfix_list(&postfix, 0)
    }

    /// `convert_postfix_list(arr, i)`
    fn postfix_list(&self, arr: &[&Ctx], i: usize) -> V {
        let res = self.postfix(arr[i]);
        if is_list(&res) {
            // a derivative
            if i == arr.len() - 1 {
                parsing_error("Expected expression for derivative");
            }
            let expr = self.postfix_list(arr, i + 1);
            return f("Derivative", args![expr, res.at(0)]);
        }
        if i == arr.len() - 1 {
            return res;
        }
        if i > 0 && !self.has_x {
            let left = self.postfix(arr[i - 1]);
            let right = self.postfix(arr[i + 1]);
            // an x between numbers is a multiplication sign
            if !is_list(&left)
                && !is_list(&right)
                && symbols(&left).is_empty()
                && symbols(&right).is_empty()
                && res.str() == "x"
            {
                return self.postfix_list(arr, i + 1);
            }
        }
        held("Mul", args![res, self.postfix_list(arr, i + 1)])
    }

    /// `do_subs(expr, at)`
    fn substitute(&self, expr: &V, at: &Ctx) -> V {
        let subs = |old: &V, new: &V| {
            if is_list(expr) {
                raise(
                    ErrorKind::AttributeError,
                    "'list' object has no attribute 'subs'",
                );
            }
            expr.m("subs", args![old, new])
        };
        if let Some(e) = at.ctx("expr", 0) {
            let at_expr = self.expr(e);
            return match &symbols(&at_expr)[..] {
                [] => expr.clone(),
                [sym] => subs(sym, &at_expr),
                _ => not_ported("parse_latex: the first of a set of symbols, in hash order"),
            };
        }
        let equality = get(at, "equality");
        let lh = self.expr(nth(equality, "expr", 0));
        let rh = self.expr(nth(equality, "expr", 1));
        subs(&lh, &rh)
    }

    /// `convert_postfix(postfix)`, also of a `postfix_nofunc`. The operator
    /// d/dx is the list `[x]`.
    fn postfix(&self, postfix: &Ctx) -> V {
        let exp = postfix.ctx("exp", 0).or(postfix.ctx("exp_nofunc", 0));
        let mut exp = self.exp(exp.expect("an operand"));
        for op in postfix.ctxs("postfix_op") {
            if has(op, "BANG") {
                if is_list(&exp) {
                    parsing_error("Cannot apply postfix to derivative");
                }
                exp = held("factorial", args![exp]);
            } else if let Some(ev) = op.ctx("eval_at", 0) {
                let at_b = ev.ctx("eval_at_sup", 0).map(|at| self.substitute(&exp, at));
                let at_a = ev.ctx("eval_at_sub", 0).map(|at| self.substitute(&exp, at));
                exp = match (at_b, at_a) {
                    (Some(b), Some(a)) => held("Add", args![b, -1 * &a]),
                    (b, a) => b.or(a).unwrap_or(exp),
                };
            }
        }
        exp
    }

    /// `convert_exp(exp)`, also of an `exp_nofunc`.
    fn exp(&self, exp: &Ctx) -> V {
        let Some(nested) = exp.ctx(exp.rule, 0) else {
            let comp = exp.ctx("comp", 0).or(exp.ctx("comp_nofunc", 0));
            return self.comp(comp.expect("an operand"));
        };
        let base = self.exp(nested);
        if is_list(&base) {
            parsing_error("Cannot raise derivative to power");
        }
        held("Pow", args![base, self.expr_or_atom(exp)])
    }

    /// `convert_comp(comp)`, also of a `comp_nofunc`.
    fn comp(&self, comp: &Ctx) -> V {
        let [Node::Ctx(c)] = &comp.children[..] else {
            unreachable!("{} is one other rule", comp.rule);
        };
        match c.rule {
            "group" => self.expr(get(c, "expr")),
            "abs_group" => held("Abs", args![self.expr(get(c, "expr"))]),
            "atom" => self.atom(c),
            "floor" => held("floor", args![self.expr(get(c, "expr"))]),
            "ceil" => held("ceiling", args![self.expr(get(c, "expr"))]),
            "func" => self.func(c),
            other => unreachable!("comp: {other}"),
        }
    }

    /// `'_{' + StrPrinter().doprint(subscript) + '}'`, or nothing.
    fn subscript(&self, ctx: &Ctx) -> String {
        ctx.ctx("subexpr", 0).map_or(String::new(), |s| {
            format!("_{{{}}}", self.expr_or_atom(s).str())
        })
    }

    /// `convert_atom(atom)`
    fn atom(&self, atom: &Ctx) -> V {
        let quantum = |name: &str, c: &Ctx| {
            let path = format!("sympy.physics.quantum.state.{name}");
            call(&path, args![self.expr(get(c, "expr"))], vec![])
        };
        if let Some(letter) = atom.token("LETTER", 0) {
            let primes = atom.token("SINGLE_QUOTES", 0).map_or("", |t| &t.text);
            return sym(&format!("{}{}{primes}", letter.text, self.subscript(atom)));
        }
        if let Some(symbol) = atom.token("SYMBOL", 0) {
            let name = &symbol.text[1..];
            if name == "infty" {
                return v(s::infinity());
            }
            return sym(&format!("{name}{}", self.subscript(atom)));
        }
        if let Some(d) = atom.token("DIFFERENTIAL", 0) {
            return sym(&format!("d{}", differential(&d.text)));
        }
        let [Node::Ctx(c)] = &atom.children[..] else {
            unreachable!("atom is one other rule");
        };
        match c.rule {
            "number" => f("Number", args![c.text().replace(',', "")]),
            "mathit" => sym(&self.text(get(c, "mathit_text"))),
            "frac" => self.frac(c),
            "binom" => {
                let n = self.expr(nth(c, "expr", 0));
                held("binomial", args![n, self.expr(nth(c, "expr", 1))])
            }
            "bra" => quantum("Bra", c),
            "ket" => quantum("Ket", c),
            other => unreachable!("atom: {other}"),
        }
    }

    /// `convert_frac(frac)`
    fn frac(&self, frac: &Ctx) -> V {
        let (upper, lower) = (labelled(frac, "upper"), labelled(frac, "lower"));
        if let (Some(upper), Some(lower)) = (upper, lower) {
            let (start, stop) = ends(lower);
            let (top_start, top_stop) = ends(upper);
            let top_is = |kind: &str, text: &str| {
                top_start == top_stop && top_start.name == kind && top_start.text == text
            };
            // what the numerator starts with if this is d.../d...
            let mut derivative = None;
            if start == stop && start.name == "DIFFERENTIAL" {
                derivative = Some((differential(&start.text), "LETTER", "d"));
            } else if stop.index - start.index == 1
                && start.name == "SYMBOL"
                && start.text == r"\partial"
                && matches!(stop.name, "LETTER" | "SYMBOL")
            {
                let from = usize::from(stop.name == "SYMBOL");
                derivative = Some((&stop.text[from..], "SYMBOL", r"\partial"));
            }
            if let Some((wrt, kind, d)) = derivative {
                let wrt = sym(wrt);
                if top_is(kind, d) {
                    return V(Obj::list(vec![wrt.0]));
                }
                let top = self.text(upper);
                if (kind == "LETTER" && top.starts_with(d))
                    || (kind == "SYMBOL" && top_start.text == d)
                {
                    let top = parse_latex(&top[d.len()..], false, self.has_x);
                    if top.truthy() {
                        return f("Derivative", args![top, wrt]);
                    }
                }
            }
        }
        let part = |expr: Option<&Ctx>, digit: &str| match (expr, frac.field(digit)) {
            (Some(e), _) => self.expr(e),
            (None, Some(Node::Token(t))) => f("Number", args![t.text]),
            _ => unreachable!("a fraction has two parts"),
        };
        let top = part(upper, "upperd");
        let inverse = held("Pow", args![part(lower, "lowerd"), -1]);
        if top == 1 {
            inverse
        } else {
            held("Mul", args![top, inverse])
        }
    }

    /// `convert_func(func)`
    fn func(&self, func: &Ctx) -> V {
        if let Some(normal) = func.ctx("func_normal", 0) {
            return self.normal_func(func, &ends(normal).0.text[1..]);
        }
        let named = match (func.token("LETTER", 0), func.token("SYMBOL", 0)) {
            (Some(t), _) => Some(&t.text[..]),
            (None, Some(t)) => Some(&t.text[1..]),
            _ => None,
        };
        if let Some(name) = named {
            let primes = func.token("SINGLE_QUOTES", 0).map_or("", |t| &t.text);
            let name = format!("{name}{}{primes}", self.subscript(func));
            let mut args = Vec::new();
            let mut input = func.ctx("args", 0);
            while let Some(a) = input {
                args.push(self.expr(get(a, "expr")).0);
                input = a.ctx("args", 0);
            }
            return V(dispatch::call(&f("Function", args![name]).0, args, vec![]));
        }
        let base = || self.expr(labelled(func, "base").expect("a base"));
        if has(func, "FUNC_INT") {
            self.integral(func)
        } else if has(func, "FUNC_SQRT") {
            let expr = base();
            match labelled(func, "root") {
                Some(r) => held("root", args![expr, self.expr(r)]),
                None => held("sqrt", args![expr]),
            }
        } else if has(func, "FUNC_OVERLINE") {
            held("conjugate", args![base()])
        } else if has(func, "FUNC_SUM") {
            self.sum_or_prod(func, "Sum")
        } else if has(func, "FUNC_PROD") {
            self.sum_or_prod(func, "Product")
        } else {
            self.limit(func)
        }
    }

    /// The first branch of `convert_func`: `\sin` and the like.
    fn normal_func(&self, func: &Ctx, name: &str) -> V {
        let arg = match func.ctx("func_arg", 0) {
            Some(a) => self.expr(get(a, "expr")),
            None => self.mp(get(get(func, "func_arg_noparens"), "mp_nofunc")),
        };
        let mut expr = match name {
            "arcsin" | "arccos" | "arctan" | "arccsc" | "arcsec" | "arccot" => {
                Some(held(&format!("a{}", &name[3..]), args![arg]))
            }
            "arsinh" | "arcosh" | "artanh" => Some(held(&format!("a{}", &name[2..]), args![arg])),
            "exp" => Some(held("exp", args![arg])),
            "log" | "lg" | "ln" => {
                let base = match func.ctx("subexpr", 0) {
                    Some(b) => self.expr_or_atom(b),
                    None if name == "lg" => v(10),
                    None => v(s::exp1()),
                };
                Some(held("log", args![arg, base]))
            }
            _ => None,
        };
        let power = func.ctx("supexpr", 0).map(|p| self.expr_or_atom(p));
        let mut should_pow = true;
        if matches!(
            name,
            "sin" | "cos" | "tan" | "csc" | "sec" | "cot" | "sinh" | "cosh" | "tanh"
        ) {
            let inverse = power.as_ref().is_some_and(|p| *p == -1);
            should_pow = !inverse;
            expr = Some(held(
                &format!("{}{name}", if inverse { "a" } else { "" }),
                args![arg],
            ));
        }
        let Some(expr) = expr else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'expr' where it is not associated with a value",
            );
        };
        match power {
            Some(p) if should_pow && p.truthy() => held("Pow", args![expr, p]),
            _ => expr,
        }
    }

    /// `handle_integral(func)`
    fn integral(&self, func: &Ctx) -> V {
        let mut integrand = match (func.ctx("additive", 0), func.ctx("frac", 0)) {
            (Some(a), _) => self.add(a),
            (None, Some(c)) => self.frac(c),
            (None, None) => v(1),
        };
        let int_var = match func.token("DIFFERENTIAL", 0) {
            Some(d) => sym(differential(&d.text)),
            None => {
                let name = |x: &V| x.str();
                let is_d = |x: &V| name(x).starts_with('d') && name(x).chars().count() > 1;
                let ds: Vec<V> = symbols(&integrand).into_iter().filter(is_d).collect();
                match &ds[..] {
                    [] => sym("x"),
                    [d] => {
                        integrand = integrand.m("subs", args![d, 1]);
                        let name = name(d);
                        sym(name[1..].strip_prefix('\\').unwrap_or(&name[1..]))
                    }
                    _ => not_ported("parse_latex: the last of a set of symbols, in hash order"),
                }
            }
        };
        let Some(lower) = func.ctx("subexpr", 0) else {
            return f("Integral", args![integrand, int_var]);
        };
        let lower = self.expr_or_atom(lower);
        let upper = self.expr_or_atom(get(func, "supexpr"));
        f(
            "Integral",
            args![integrand, tup(args![int_var, lower, upper])],
        )
    }

    /// `handle_sum_or_prod(func, name)`
    fn sum_or_prod(&self, func: &Ctx, class: &str) -> V {
        let val = self.mp(get(func, "mp"));
        let equality = get(get(func, "subeq"), "equality");
        let iter_var = self.expr(nth(equality, "expr", 0));
        let start = self.expr(nth(equality, "expr", 1));
        let end = self.expr_or_atom(get(func, "supexpr"));
        f(class, args![val, tup(args![iter_var, start, end])])
    }

    /// `handle_limit(func)`
    fn limit(&self, func: &Ctx) -> V {
        let sub = get(func, "limit_sub");
        let var = match (sub.token("LETTER", 0), sub.token("SYMBOL", 0)) {
            (Some(t), _) => sym(&t.text),
            (None, Some(t)) => sym(&t.text[1..]),
            _ => sym("x"),
        };
        let direction = if has(sub, "SUB") {
            "-"
        } else if has(sub, "ADD") {
            "+"
        } else {
            "+-"
        };
        let approaching = self.expr(get(sub, "expr"));
        let content = self.mp(get(func, "mp"));
        f("Limit", args![content, var, approaching, *direction])
    }
}
