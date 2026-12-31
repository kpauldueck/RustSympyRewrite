//! `sympy.parsing.latex.lark.transformer.TransformToSymPyExpr`: from the
//! parse tree to SymPy objects.

use rsympy_num::HashSet;

use super::Token;
use super::forest::Node;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::numbers::s;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f};

/// What the transformer makes of a part of the tree.
#[derive(Clone, Debug)]
pub enum Value {
    Obj(Obj),
    /// A token without a callback.
    Token(Token),
    /// A tree without a callback: an `_ambig`, or part of a matrix.
    Tree(&'static str, Vec<Value>),
    /// A tuple, and also the list or iterator of `list_of_expressions`.
    Tuple(Vec<Value>),
}

use Value::{Tree, Tuple};

impl Value {
    /// The value as an argument of a SymPy function. SymPy takes neither
    /// trees nor tokens; what it raises ends in a `VisitError` anyway.
    pub(super) fn operand(&self) -> Obj {
        match self {
            Value::Obj(o) => o.clone(),
            Tuple(items) => Obj::tuple(items.iter().map(Value::operand).collect()),
            Tree(..) => raise(ErrorKind::SympifyError, "cannot sympify a lark.Tree"),
            Value::Token(_) => not_ported("a lark.Token as an argument"),
        }
    }

    fn v(&self) -> V {
        V(self.operand())
    }

    /// `self == text`, true for some tokens only.
    fn is(&self, text: &str) -> bool {
        matches!(self, Value::Token(t) if &*t.text == text)
    }

    /// `self == other` for a SymPy object or number.
    fn equals(&self, other: &V) -> bool {
        matches!(self, Value::Obj(o) if V(o.clone()) == other)
    }

    /// `self.type in kinds` for a token.
    fn kind_in(&self, kinds: &[&str]) -> bool {
        matches!(self, Value::Token(t) if kinds.contains(&t.kind()))
    }

    fn token(&self) -> &Token {
        match self {
            Value::Token(t) => t,
            _ => raise(ErrorKind::AttributeError, "no attribute 'type'"),
        }
    }

    /// `transformer._obj_is_sympy_Matrix(self)`.
    fn is_matrix(&self) -> bool {
        match self {
            Value::Obj(Obj::Matrix(_)) => true,
            Value::Obj(o @ Obj::Expr(_)) => V(o.clone()).attr("is_Matrix").truthy(),
            _ => false,
        }
    }
}

impl From<V> for Value {
    fn from(v: V) -> Value {
        Value::Obj(v.0)
    }
}

/// `sympy.Symbol(name)`.
fn symbol(name: &str) -> Value {
    f("Symbol", args![*name]).into()
}

fn text(s: &str) -> Value {
    Value::Obj(Obj::str(s))
}

fn parsing_error(message: &str) -> ! {
    raise(ErrorKind::LaTeXParsingError, message)
}

/// `tokens.index(text, from)`.
fn index(tokens: &[Value], text: &str, from: usize) -> usize {
    find(&tokens[from..], text).map_or_else(
        || raise(ErrorKind::ValueError, format!("{text} is not in list")),
        |i| from + i,
    )
}

fn find(tokens: &[Value], text: &str) -> Option<usize> {
    tokens.iter().position(|t| t.is(text))
}

/// `a, b = value`.
fn unpack<const N: usize>(value: &Value) -> [Value; N] {
    let items = match value {
        Tuple(items) => items.clone(),
        other => other.v().items().into_iter().map(Value::from).collect(),
    };
    items
        .try_into()
        .unwrap_or_else(|_| raise(ErrorKind::ValueError, "wrong number of values to unpack"))
}

/// The transformer to use: an object of a class derived from
/// `TransformToSymPyExpr`, whose own callbacks come first.
pub(super) type Own<'a> = Option<&'a Obj>;

/// Calls the callback `name` of `own`, if its class has one.
fn call_own(own: Own, name: &str, arg: impl FnOnce() -> Obj) -> Option<Value> {
    let own = own?;
    let f = crate::parsing::pyrun::classes::own_function(own, name)?;
    let made = crate::parsing::dispatch::call(&f, vec![own.clone(), arg()], vec![]);
    Some(match made {
        Obj::Tuple(items) => Tuple(items.iter().cloned().map(Value::Obj).collect()),
        Obj::Inst(_) => not_ported("a Lark callback that returns such an object"),
        o => Value::Obj(o),
    })
}

/// `TransformToSymPyExpr().transform(tree)`.
pub(super) fn transform(tree: &Node, own: Own) -> Value {
    let mut names = [HashSet::default(), HashSet::default()];
    symbol_tokens(tree, &mut names);
    if !names[0].is_disjoint(&names[1]) {
        // Their names are Tokens of different types, which are not equal, so
        // \mathit{x} + x is no 2*x.
        not_ported("two symbols with the same name from different lark.Tokens");
    }
    visit(tree, own)
}

/// The names of the symbols made from the tokens of the two types that
/// become a name as they are.
fn symbol_tokens(node: &Node, names: &mut [HashSet<std::rc::Rc<str>>; 2]) {
    match node {
        Node::Token(t) => match t.kind() {
            "SYMBOL" => drop(names[0].insert(t.text.clone())),
            "MULTI_LETTER_SYMBOL" => drop(names[1].insert(t.text.clone())),
            _ => (),
        },
        Node::Tree(t) => {
            // (with primes after the brace the name is a new str)
            if t.data != "multi_letter_symbol" || t.children.borrow().len() == 4 {
                t.children
                    .borrow()
                    .iter()
                    .for_each(|c| symbol_tokens(c, names));
            }
        }
    }
}

/// `_transform_tree` and `_call_userfunc`: an exception in a callback becomes
/// a `VisitError`.
fn visit(node: &Node, own: Own) -> Value {
    let result = match node {
        Node::Token(t) => catch(|| {
            call_own(own, t.kind(), || super::token_object(t)).unwrap_or_else(|| call_token(t))
        }),
        Node::Tree(t) => {
            let children = t
                .children
                .borrow()
                .iter()
                .map(|c| visit(c, own))
                .collect::<Vec<_>>();
            catch(|| {
                let all = || Obj::list(children.iter().map(super::object).collect());
                match call_own(own, t.data, all) {
                    Some(v) => v,
                    None => call_rule(t.data, children),
                }
            })
        }
    };
    result.unwrap_or_else(|e| match e.kind {
        ErrorKind::NotPortedYet => reraise(e),
        _ => raise(
            ErrorKind::VisitError,
            format!("Error trying to process {node:?}: {e}"),
        ),
    })
}

/// `s.replace("var", "")`, as `re.sub` does it.
fn no_var(s: &str) -> String {
    s.replace("var", "")
}

/// The callbacks for tokens.
fn call_token(token: &Token) -> Value {
    let s = &*token.text;
    // the parts of a symbol with a subscript
    let split = |greek_base: bool, greek_sub: bool| {
        let (base, sub) = s.split_once('_').expect("a subscript");
        let base = if greek_base {
            no_var(&base[1..])
        } else {
            base.to_string()
        };
        let braces = sub.starts_with('{');
        let sub = &sub[usize::from(braces)..sub.len() - usize::from(braces)];
        let sub = if greek_sub {
            no_var(&sub[1..])
        } else {
            sub.to_string()
        };
        symbol(&format!("{base}_{{{sub}}}"))
    };
    match token.kind() {
        "SYMBOL" => symbol(s),
        "DIGIT" => f("Integer", args![*s]).into(),
        "CMD_INFTY" => Value::Obj(Obj::Expr(s::infinity())),
        "GREEK_SYMBOL_WITH_PRIMES" => symbol(&no_var(&s[1..])),
        "LATIN_SYMBOL_WITH_LATIN_SUBSCRIPT" => split(false, false),
        "GREEK_SYMBOL_WITH_LATIN_SUBSCRIPT" => split(true, false),
        "LATIN_SYMBOL_WITH_GREEK_SUBSCRIPT" => split(false, true),
        "GREEK_SYMBOL_WITH_GREEK_SUBSCRIPT" => split(true, true),
        _ => Value::Token(token.clone()),
    }
}

/// The callbacks for rules, by the name of the rule.
fn call_rule(data: &'static str, tokens: Vec<Value>) -> Value {
    let t = &tokens[..];
    let x = |i: usize| t[i].operand();
    let sympy = |name: &str, args: Vec<Obj>| Value::from(f(name, args));
    let quantum =
        |name: &str, args: Vec<Obj>| call(&format!("sympy.physics.quantum.{name}"), args, vec![]);
    let last = t.len() - 1;
    // \sin^2 x
    let power = |name: &str, inverse: &str| {
        if t[2].equals(&V::int(-1)) {
            sympy(inverse, vec![x(last)])
        } else {
            sympy("Pow", args![f(name, vec![x(last)]), x(2)])
        }
    };
    match data {
        "multi_letter_symbol" => match t {
            [_, _, name, _] => symbol(&name.token().text),
            [_, _, name, _, primes] => {
                symbol(&format!("{}{}", name.token().text, primes.token().text))
            }
            _ => unreachable!("the rules for \\mathit"),
        },
        "number" => {
            let s = &*t[0].token().text;
            if t[0].kind_in(&["CMD_IMAGINARY_UNIT"]) {
                Value::Obj(Obj::Expr(s::imaginary_unit()))
            } else if !s.is_ascii() {
                not_ported("numbers in other digits than 0-9")
            } else if s.contains('.') {
                sympy("Float", args![*s])
            } else {
                sympy("Integer", args![*s])
            }
        }
        "latex_string" => t[0].clone(),
        "group_round_parentheses"
        | "group_square_brackets"
        | "group_curly_parentheses"
        | "differential" => t[1].clone(),
        "eq" => sympy("Eq", vec![x(0), x(2)]),
        "ne" => sympy("Ne", vec![x(0), x(2)]),
        "lt" => sympy("Lt", vec![x(0), x(2)]),
        "lte" => sympy("Le", vec![x(0), x(2)]),
        "gt" => sympy("Gt", vec![x(0), x(2)]),
        "gte" => sympy("Ge", vec![x(0), x(2)]),
        "add" => match t {
            [_, a] => a.clone(),
            [a, _, b] if a.is_matrix() || b.is_matrix() => sympy("MatAdd", vec![x(0), x(2)]),
            _ => sympy("Add", vec![x(0), x(2)]),
        },
        "sub" => match t {
            [_, a] if a.is_matrix() => sympy("MatMul", args![-1, x(1)]),
            [_, a] => (-a.v()).into(),
            [a, _, b] if a.is_matrix() || b.is_matrix() => {
                sympy("MatAdd", args![x(0), f("MatMul", args![-1, x(2)])])
            }
            _ => sympy("Add", args![x(0), -t[2].v()]),
        },
        "mul" if t[0].is_matrix() || t[2].is_matrix() => sympy("MatMul", vec![x(0), x(2)]),
        "mul" => sympy("Mul", vec![x(0), x(2)]),
        "div" => division(&t[0], &t[2]),
        "adjacent_expressions" => {
            let is_a = |v: &Value, class: &str| {
                matches!(v, Value::Obj(o)
                    if V(o.clone()).is_a(&format!("sympy.physics.quantum.state.{class}")))
            };
            if is_a(&t[0], "Ket") && is_a(&t[1], "Bra") {
                quantum("operator.OuterProduct", vec![x(0), x(1)]).into()
            } else if t[0].equals(&f("Symbol", args!["d"])) {
                Tuple(vec![t[0].clone(), t[1].clone()])
            } else if let Tuple(d) = &t[0] {
                sympy("Derivative", vec![x(1), d[1].operand()])
            } else {
                sympy("Mul", vec![x(0), x(1)])
            }
        }
        "superscript" => superscript(&t[0], if t.len() == 3 { &t[2] } else { &t[3] }),
        "matrix_prime" => {
            if !t[0].is_matrix() {
                parsing_error("primes after what is no matrix");
            }
            if t[1].token().text.len().is_multiple_of(2) {
                t[0].clone()
            } else {
                sympy("Transpose", vec![x(0)])
            }
        }
        "symbol_prime" => {
            let name = t[0].v().attr("name").str();
            symbol(&format!("{name}{}", t[1].token().text))
        }
        "fraction" => match &t[2] {
            Tuple(_) => {
                let [_, variable] = unpack(&t[2]);
                Tuple(vec![text("derivative"), variable])
            }
            denominator => division(&t[1], denominator),
        },
        "binomial" => sympy("binomial", vec![x(1), x(2)]),
        "normal_integral" => {
            let Some(d) = ["d", r"\text{d}", r"\mathrm{d}"]
                .iter()
                .find_map(|d| find(t, d))
            else {
                parsing_error("Differential symbol was not found in the expression.");
            };
            let variable = d + 1;
            let bounds = bounds(t);
            // \int dx, \int^7_0 dx, \int_0^7 dx
            let nothing = variable == 2
                || bounds.is_some_and(|(a, b)| a + 3 == variable || b + 3 == variable);
            let integrand = if nothing {
                V::int(1).into()
            } else {
                t[variable - 2].clone()
            };
            integral(&integrand, &t[variable], t, bounds)
        }
        "group_curly_parentheses_int" => match t {
            [_, d, _] => Tuple(vec![V::int(1).into(), d.clone()]),
            [_, e, d, _] => Tuple(vec![e.clone(), d.clone()]),
            _ => unreachable!("the rules for a fraction with a differential"),
        },
        "special_fraction" => {
            let [numerator, variable] = unpack(&t[1]);
            let inverse = f("Pow", args![x(2), -1]);
            Tuple(vec![
                sympy("Mul", args![numerator.operand(), inverse]),
                variable,
            ])
        }
        "integral_with_special_fraction" => {
            let bounds = bounds(t);
            let [integrand, variable] = unpack(&t[last]);
            integral(&integrand, &variable, t, bounds)
        }
        "group_curly_parentheses_special" => {
            let underscore = index(t, "_", 0);
            let caret = index(t, "^", 0);
            let left = index(t, "{", underscore);
            let right = index(t, "}", underscore);
            let bottom = &t[left + 1..right];
            Tuple(vec![
                bottom[0].clone(),
                bottom[bottom.len() - 1].clone(),
                t[caret + 1].clone(),
            ])
        }
        "summation" => sympy("Sum", vec![x(2), x(1)]),
        "product" => sympy("Product", vec![x(2), x(1)]),
        "limit_dir_expr" => {
            let caret = index(t, "^", 0);
            let at = match find(t, "{") {
                Some(_) => index(t, "{", caret),
                None => caret,
            };
            let direction = ["+", "-"].into_iter().find(|d| t[at + 1].is(d));
            Tuple(vec![t[0].clone(), text(direction.unwrap_or("+-"))])
        }
        "group_curly_parentheses_lim" => {
            let [destination, direction] = match &t[3] {
                Tuple(_) => unpack(&t[3]),
                other => [other.clone(), text("+-")],
            };
            Tuple(vec![t[1].clone(), destination, direction])
        }
        "limit" => {
            let [variable, destination, direction] = unpack(&t[2]);
            let args = [&t[last], &variable, &destination, &direction];
            sympy("Limit", args.map(Value::operand).to_vec())
        }
        "list_of_expressions" => {
            let commas = |v: &&Value| match v {
                Value::Token(c) if c.kind() == "COMMA" => false,
                Value::Token(_) => parsing_error("A comma token was expected"),
                _ => true,
            };
            Tuple(t.iter().filter(commas).cloned().collect())
        }
        "function_applied" => {
            let function = f("Function", vec![x(0)]);
            let args = t[2].v().items().into_iter().map(|a| a.0).collect();
            V(crate::parsing::dispatch::call(&function.0, args, vec![])).into()
        }
        "min" | "max" => {
            let args = t[2].v().items().into_iter().map(|a| a.0).collect();
            sympy(if data == "min" { "Min" } else { "Max" }, args)
        }
        "bra" => quantum("state.Bra", vec![x(1)]).into(),
        "ket" => quantum("state.Ket", vec![x(1)]).into(),
        "inner_product" => {
            let bra = quantum("state.Bra", vec![x(1)]);
            let ket = quantum("state.Ket", vec![x(3)]);
            quantum("innerproduct.InnerProduct", args![bra, ket]).into()
        }
        "sin" | "cos" | "tan" | "csc" | "sec" | "cot" | "sinh" | "cosh" | "tanh" | "asinh"
        | "acosh" | "atanh" | "floor" | "conjugate" => sympy(data, vec![x(1)]),
        "sin_power" => power("sin", "asin"),
        "cos_power" => power("cos", "acos"),
        "tan_power" => power("tan", "atan"),
        "csc_power" => power("csc", "acsc"),
        "sec_power" => power("sec", "asec"),
        "cot_power" => power("cot", "acot"),
        "arcsin" => sympy("asin", vec![x(1)]),
        "arccos" => sympy("acos", vec![x(1)]),
        "arctan" => sympy("atan", vec![x(1)]),
        "arccsc" => sympy("acsc", vec![x(1)]),
        "arcsec" => sympy("asec", vec![x(1)]),
        "arccot" => sympy("acot", vec![x(1)]),
        "abs" => sympy("Abs", vec![x(1)]),
        "ceil" => sympy("ceiling", vec![x(1)]),
        "exponential" => sympy("exp", vec![x(1)]),
        "factorial" => sympy("factorial", vec![x(0)]),
        "square_root" if t.len() == 2 => sympy("sqrt", vec![x(1)]),
        "square_root" => sympy("root", vec![x(2), x(1)]),
        "log" => match t[0].token().kind() {
            "FUNC_LG" => sympy("log", args![x(1), 10]),
            "FUNC_LOG" if find(t, "_").is_some() => sympy("log", vec![x(3), x(2)]),
            _ => sympy("log", vec![x(1)]),
        },
        "matrix" => matrix(&t[1]).into(),
        "determinant" if t.len() == 2 => {
            if !t[1].is_matrix() {
                parsing_error("Cannot take determinant of non-matrix.");
            }
            t[1].v().m("det", vec![]).into()
        }
        "determinant" => matrix(&t[1]).m("det", vec![]).into(),
        "trace" => {
            if !t[1].is_matrix() {
                parsing_error("Cannot take trace of non-matrix.");
            }
            sympy("Trace", vec![x(1)])
        }
        "adjugate" => {
            if !t[1].is_matrix() {
                parsing_error("Cannot take adjugate of non-matrix.");
            }
            t[1].v().m("doit", vec![]).m("adjugate", vec![]).into()
        }
        _ => Tree(data, tokens),
    }
}

/// `transformer._handle_division(numerator, denominator)`.
fn division(numerator: &Value, denominator: &Value) -> Value {
    if denominator.is_matrix() {
        parsing_error("Cannot divide by matrices like this");
    }
    let name = if numerator.is_matrix() {
        "MatMul"
    } else {
        "Mul"
    };
    let inverse = f("Pow", args![denominator.operand(), -1]);
    f(name, args![numerator.operand(), inverse]).into()
}

/// The places of `_` and `^` in an integral with bounds.
fn bounds(tokens: &[Value]) -> Option<(usize, usize)> {
    match (find(tokens, "_"), find(tokens, "^")) {
        (Some(a), Some(b)) => Some((a, b)),
        (None, None) => None,
        _ => parsing_error("Only one bound for the integral was found."),
    }
}

fn integral(
    integrand: &Value,
    variable: &Value,
    tokens: &[Value],
    bounds: Option<(usize, usize)>,
) -> Value {
    let limits = match bounds {
        Some((lower, upper)) => Obj::tuple(vec![
            variable.operand(),
            tokens[lower + 1].operand(),
            tokens[upper + 1].operand(),
        ]),
        None => variable.operand(),
    };
    f("Integral", vec![integrand.operand(), limits]).into()
}

/// `transformer.superscript(tokens)`.
fn superscript(base: &Value, sup: &Value) -> Value {
    let prime = sup.kind_in(&["PRIMES", "PRIMES_VIA_CMD", "CMD_PRIME"]);
    let star = sup.kind_in(&["STARS", "STARS_VIA_CMD", "CMD_ASTERISK"]);
    if base.is_matrix() {
        let base = base.v();
        if sup.equals(&f("Symbol", args!["T"])) {
            return f("Transpose", args![base]).into();
        }
        if sup.equals(&f("Symbol", args!["H"])) {
            return f("adjoint", args![base]).into();
        }
        if prime || star {
            let s = &sup.token().text;
            let one = [r"\prime", r"\ast"].into_iter().find(|c| s.starts_with(c));
            let even = (s.len() / one.map_or(1, str::len)).is_multiple_of(2);
            return match (prime, even) {
                (true, true) => base,
                (true, false) => f("Transpose", args![base]),
                (false, true) => base.m("doit", vec![]),
                (false, false) => f("adjoint", args![base]),
            }
            .into();
        }
    }
    if prime || star {
        parsing_error("this superscript is not understood");
    }
    f("Pow", args![base.operand(), sup.operand()]).into()
}

/// `sympy.Matrix(rows)` of a `matrix_body`.
fn matrix(body: &Value) -> V {
    let Tree(_, rows) = body else {
        raise(ErrorKind::AttributeError, "no attribute 'children'");
    };
    let row = |r: &Value| match r {
        Tree("matrix_row", items) => Some(Obj::list(
            items
                .iter()
                .filter(|i| !i.kind_in(&["MATRIX_COL_DELIM"]))
                .map(Value::operand)
                .collect(),
        )),
        _ => None,
    };
    f(
        "Matrix",
        vec![Obj::list(rows.iter().filter_map(row).collect())],
    )
}
