//! `sympy.printing.mathml`: `mathml()`, Content and Presentation MathML.
//!
//! The printers build a small XML tree ([`Node`]) like the
//! `xml.dom.minidom` one of SymPy, whose text is written as it is, without
//! escaping: SymPy puts entities such as `&#x2211;` into it.

use rsympy_mpf as mlib;
use rsympy_num::Int;

use super::conventions::{requires_partial, split_super_sub};
use super::latex::{arg, unpack};
use super::precedence::{PREC_ATOM, PREC_FUNC, PREC_MUL, PREC_POW, precedence_traditional};
use super::pretty_symbology::translate_greek;
use super::{Obj, items, neg, sorted_objs, str_of};
use crate::compare::{as_ordered_factors, sorted_default};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::generated::ClassId as C;
use crate::generated_codeprinters::PRINT_NAMES;
use crate::generated_mathml::{
    CONTENT_METHODS, CONTENT_TAGS, CONTENT_TRANSLATE, PRESENTATION_METHODS, PRESENTATION_TAGS,
    PRESENTATION_TRANSLATE,
};
use crate::matrices::{Mat, expressions as mex};
use crate::numbers::s;
use crate::ops;

// ===========================================================================
// The tree

/// A node of an XML document.
enum Node {
    Element {
        tag: String,
        attributes: Vec<(&'static str, String)>,
        children: Vec<Node>,
    },
    Text(String),
}

/// An element with these children.
fn el(tag: &str, children: Vec<Node>) -> Node {
    Node::Element {
        tag: tag.to_string(),
        attributes: Vec::new(),
        children,
    }
}

/// An element with a text in it.
fn text(tag: &str, s: impl Into<String>) -> Node {
    el(tag, vec![Node::Text(s.into())])
}

impl Node {
    /// `self.setAttribute(name, value)`.
    fn with(mut self, name: &'static str, value: &str) -> Node {
        if let Node::Element { attributes, .. } = &mut self {
            attributes.push((name, value.to_string()));
        }
        self
    }

    /// `self.toxml()`.
    fn write(&self, out: &mut String) {
        match self {
            Node::Text(s) => *out += s,
            Node::Element {
                tag,
                attributes,
                children,
            } => {
                *out += &format!("<{tag}");
                for (k, v) in attributes {
                    *out += &format!(" {k}=\"{v}\"");
                }
                if children.is_empty() {
                    *out += "/>";
                    return;
                }
                out.push('>');
                for x in children {
                    x.write(out);
                }
                *out += &format!("</{tag}>");
            }
        }
    }

    /// `self.toprettyxml()`, `depth` tabs deep.
    fn write_pretty(&self, depth: usize, out: &mut String) {
        let indent = "\t".repeat(depth);
        match self {
            Node::Text(s) => *out += &format!("{indent}{s}\n"),
            Node::Element { children, .. }
                if children.is_empty() || matches!(children[..], [Node::Text(_)]) =>
            {
                *out += &indent;
                self.write(out);
                out.push('\n');
            }
            Node::Element { tag, children, .. } => {
                let mut open = String::new();
                self.start_tag(&mut open);
                *out += &format!("{indent}{open}\n");
                for x in children {
                    x.write_pretty(depth + 1, out);
                }
                *out += &format!("{indent}</{tag}>\n");
            }
        }
    }

    /// The start tag.
    fn start_tag(&self, out: &mut String) {
        if let Node::Element {
            tag, attributes, ..
        } = self
        {
            *out += &format!("<{tag}");
            for (k, v) in attributes {
                *out += &format!(" {k}=\"{v}\"");
            }
            out.push('>');
        }
    }
}

// ===========================================================================

/// The default settings.
fn default_settings() -> Vec<(&'static str, Obj)> {
    let text = |s: &str| Obj::Str(s.to_string());
    vec![
        ("order", Obj::None),
        ("encoding", text("utf-8")),
        ("fold_frac_powers", Obj::Bool(false)),
        ("fold_func_brackets", Obj::Bool(false)),
        ("fold_short_frac", Obj::None),
        ("inv_trig_style", text("abbreviated")),
        ("ln_notation", Obj::Bool(false)),
        ("long_frac_ratio", Obj::None),
        ("mat_delim", text("[")),
        ("mat_symbol_style", text("plain")),
        ("mul_symbol", Obj::None),
        ("root_notation", Obj::Bool(true)),
        ("symbol_names", Obj::Dict(vec![])),
        ("mul_symbol_mathml_numbers", text("&#xB7;")),
        ("disable_split_super_sub", Obj::Bool(false)),
    ]
}

/// `MathMLContentPrinter` or `MathMLPresentationPrinter`.
struct MathMlPrinter {
    presentation: bool,
    settings: Vec<(&'static str, Obj)>,
    level: std::cell::Cell<usize>,
}

/// The printer's `_print(expr)`.
fn tree(o: &Obj, presentation: bool, given: Vec<(String, Obj)>) -> Node {
    let mut settings = default_settings();
    for (k, v) in given {
        match settings.iter_mut().find(|(name, _)| *name == k) {
            Some(x) => x.1 = v,
            None => raise(ErrorKind::TypeError, format!("Unknown setting '{k}'.")),
        }
    }
    let p = MathMlPrinter {
        presentation,
        settings,
        level: std::cell::Cell::new(0),
    };
    p.print_obj(o)
}

/// What `print_mathml(expr, printer, **settings)` prints:
/// `printer._print(expr).toprettyxml()`.
pub fn pretty_xml(o: &Obj, presentation: bool, given: Vec<(String, Obj)>) -> String {
    let mut xml = String::new();
    tree(o, presentation, given).write_pretty(0, &mut xml);
    xml
}

/// `mathml(expr, printer, **settings)`.
pub fn mathml(o: &Obj, presentation: bool, given: Vec<(String, Obj)>) -> String {
    let mut xml = String::new();
    tree(o, presentation, given).write(&mut xml);
    // unistr.encode('ascii', 'xmlcharrefreplace')
    let mut out = String::new();
    for c in xml.chars() {
        match c.is_ascii() {
            true => out.push(c),
            false => out += &format!("&#{};", c as u32),
        }
    }
    out
}

fn find<'a>(table: &'a [(&'a str, &'a str)], key: &str) -> Option<&'a str> {
    table.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

fn paren(inner: Vec<Node>) -> Node {
    fenced(text("mo", "("), inner, text("mo", ")"))
}

/// An `mrow` with `left`, the nodes and `right`.
fn fenced(left: Node, mut inner: Vec<Node>, right: Node) -> Node {
    inner.insert(0, left);
    inner.push(right);
    el("mrow", inner)
}

/// The nodes with an operator between them.
fn joined(nodes: Vec<Node>, op: &str) -> Vec<Node> {
    let mut out = Vec::new();
    for (i, n) in nodes.into_iter().enumerate() {
        if i > 0 {
            out.push(text("mo", op));
        }
        out.push(n);
    }
    out
}

/// `e.exp.is_Rational`: its numerator and denominator.
fn as_rational(e: &Expr) -> Option<(Int, Int)> {
    e.is_Rational().then(|| (e.p(), e.q()))
}

/// What `appendChild` and `toxml` do with the text of `emptyPrinter`.
fn no_method() -> ! {
    raise(
        ErrorKind::AttributeError,
        "'str' object has no attribute 'toxml'",
    )
}

/// `x < n`, which must be true or false.
fn less(x: &Expr, n: i64) -> bool {
    ops::lt(x, &Expr::integer(n)).truthy()
}

#[allow(non_snake_case)]
impl MathMlPrinter {
    // ----- settings -----

    fn setting(&self, name: &str) -> &Obj {
        let found = self.settings.iter().find(|(k, _)| *k == name);
        &found.expect("a setting").1
    }

    /// `if self._settings[name]:`.
    fn flag(&self, name: &str) -> bool {
        super::codeprinter::truthy(self.setting(name))
    }

    /// `self.order`.
    fn order(&self) -> Option<&str> {
        match self.setting("order") {
            Obj::Str(s) => Some(s),
            Obj::None => None,
            o => not_ported(format!("mathml with the order {o}")),
        }
    }

    // ----- dispatch -----

    /// `self._print(e)`.
    fn print(&self, e: &Expr) -> Node {
        self.level.set(self.level.get() + 1);
        if self.level.get() > 900 {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        let methods = match self.presentation {
            true => PRESENTATION_METHODS,
            false => CONTENT_METHODS,
        };
        let names = PRINT_NAMES[e.cls() as usize].iter();
        let found = names.copied().find_map(|n| {
            let i = methods.binary_search_by(|m| m.0.cmp(n)).ok()?;
            Some(methods[i].1)
        });
        let node = match (self.presentation, found) {
            (_, None) => no_method(),
            (true, Some(m)) => self.presentation_method(m, e),
            (false, Some(m)) => self.content_method(m, e),
        };
        self.level.set(self.level.get() - 1);
        node
    }

    fn print_all(&self, v: &[Expr]) -> Vec<Node> {
        v.iter().map(|x| self.print(x)).collect()
    }

    /// `self._print(o)` for a Python object.
    fn print_obj(&self, o: &Obj) -> Node {
        let all = |v: &[Obj]| v.iter().map(|x| self.print_obj(x)).collect::<Vec<_>>();
        match (self.presentation, o) {
            (_, Obj::Expr(e)) => self.print(e),
            (_, Obj::Matrix(m)) => self.print_mat(m),
            (_, Obj::Other(_)) => not_ported("mathml of a sympy.polys object"),
            (true, Obj::Int(i)) => text("mn", i.to_string()),
            (false, Obj::Int(i)) => text("cn", i.to_string()),
            // the class bool is an int
            (true, Obj::Bool(_)) => text("mi", "mn"),
            (false, Obj::Bool(_)) => text("cn", o.py_str()),
            (true, Obj::None) => text("mi", "None"),
            (true, Obj::Tuple(v)) => paren(joined(all(v), ",")),
            (true, Obj::Set(v)) => {
                let v = sorted_objs(v).into_iter().map(|x| self.print_obj(x));
                fenced(text("mo", "{"), joined(v.collect(), ","), text("mo", "}"))
            }
            (false, Obj::List(v)) => el("list", all(v)),
            _ => no_method(),
        }
    }

    /// `self.mathml_tag(e)`.
    fn tag(&self, e: &Expr) -> String {
        let (tags, names) = match self.presentation {
            true => (&PRESENTATION_TAGS, PRESENTATION_TRANSLATE),
            false => (&CONTENT_TAGS, CONTENT_TRANSLATE),
        };
        match e.cls() {
            // the class has the name the user gave it
            C::AppliedUndef => match find(names, e.class_name()) {
                Some(tag) => tag.to_string(),
                None => e.class_name().to_lowercase(),
            },
            // mul_symbol_selection()
            C::Mul if self.presentation => match self.setting("mul_symbol") {
                Obj::None => "&InvisibleTimes;".to_string(),
                Obj::Str(s) => match s.as_str() {
                    "None" => "&InvisibleTimes;",
                    "times" => "&#xD7;",
                    "dot" => "&#xB7;",
                    "ldot" => "&#x2024;",
                    s => s,
                }
                .to_string(),
                _ => raise(ErrorKind::TypeError, ""),
            },
            cls => tags[cls as usize].to_string(),
        }
    }

    /// The name of a symbol, its superscripts and its subscripts with Greek
    /// letters.
    fn split_name(&self, e: &Expr) -> (String, Vec<String>, Vec<String>) {
        let name = match e.name() {
            Some(name) => name.to_string(),
            None if e.is_cls(C::MatrixSymbol) => mex::name(e),
            None => raise(ErrorKind::AttributeError, "no attribute 'name'"),
        };
        let (name, supers, subs) = match self.flag("disable_split_super_sub") {
            true => (name, vec![], vec![]),
            false => split_super_sub(&name),
        };
        let translate = |s: String| translate_greek(&s).map_or(s, str::to_string);
        (
            translate(name),
            supers.into_iter().map(translate).collect(),
            subs.into_iter().map(translate).collect(),
        )
    }

    /// The factors `_print_Mul` prints, without the coefficient.
    fn factors(&self, terms: Vec<Expr>) -> Vec<Expr> {
        match self.order() {
            Some("old") => terms,
            _ => as_ordered_factors(&raw(C::Mul, terms), None),
        }
    }

    // ----- content -----

    /// `<apply><op/>...</apply>` for the arguments.
    fn apply(&self, op: &str, args: &[Expr]) -> Node {
        let mut v = vec![el(op, vec![])];
        v.extend(args.iter().map(|a| self.print(a)));
        el("apply", v)
    }

    /// The methods of `MathMLContentPrinter`.
    fn content_method(&self, name: &str, e: &Expr) -> Node {
        let empty = |tag: &str| el(tag, vec![]);
        match name {
            "_print_Mul" => self.content_Mul(e),
            "_print_Add" => self.content_Add(e),
            "_print_Piecewise" => {
                super::codeprinter::need_default(e);
                let last = e.args().len() - 1;
                let piece = |(i, p): (usize, &Expr)| match i == last {
                    true => el("otherwise", vec![self.print(p.arg(0))]),
                    false => el("piece", self.print_all(p.args())),
                };
                el(
                    "piecewise",
                    e.args().iter().enumerate().map(piece).collect(),
                )
            }
            "_print_Rational" => {
                let cn = |i: Int| text("cn", i.to_string());
                match e.q().is_one() {
                    // don't divide
                    true => cn(e.p()),
                    false => el("apply", vec![empty("divide"), cn(e.p()), cn(e.q())]),
                }
            }
            "_print_Limit" => el(
                "apply",
                vec![
                    empty(&self.tag(e)),
                    el("bvar", vec![self.print(e.arg(1))]),
                    el("lowlimit", vec![self.print(e.arg(2))]),
                    self.print(e.arg(0)),
                ],
            ),
            "_print_ImaginaryUnit" => empty("imaginaryi"),
            "_print_EulerGamma" => empty("eulergamma"),
            "_print_GoldenRatio" => text("cn", "\u{3c6}"),
            "_print_Exp1" => empty("exponentiale"),
            "_print_Pi" => empty("pi"),
            "_print_Infinity" => empty("infinity"),
            "_print_NaN" => empty("notanumber"),
            "_print_EmptySet" => empty("emptyset"),
            "_print_BooleanTrue" => empty("true"),
            "_print_BooleanFalse" => empty("false"),
            "_print_NegativeInfinity" => el("apply", vec![empty("minus"), empty("infinity")]),
            "_print_Integral" | "_print_Sum" => {
                // limits[0]
                arg(e, 1);
                let mut node = self.print(e.arg(0));
                // lime_recur(limits)
                for lim in &e.args()[1..] {
                    let lim = items(lim, 1);
                    let mut v = vec![empty(&self.tag(e)), el("bvar", vec![self.print(&lim[0])])];
                    match lim {
                        [_, low, up] => {
                            v.push(el("lowlimit", vec![self.print(low)]));
                            v.push(el("uplimit", vec![self.print(up)]));
                        }
                        [_, up] => v.push(el("uplimit", vec![self.print(up)])),
                        _ => {}
                    }
                    v.push(node);
                    node = el("apply", v);
                }
                node
            }
            "_print_Symbol" => self.content_Symbol(e),
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix")),
            "_print_Pow" => {
                let (base, exp) = (e.arg(0), e.arg(1));
                // Here we use root instead of power if the exponent is the
                // reciprocal of an integer
                if self.flag("root_notation")
                    && let Some((p, q)) = as_rational(exp)
                    && p.is_one()
                {
                    let mut v = vec![empty("root")];
                    if q != Int::from(2) {
                        v.push(el("degree", vec![text("cn", q.to_string())]));
                    }
                    v.push(self.print(base));
                    return el("apply", v);
                }
                self.apply(&self.tag(e), e.args())
            }
            "_print_Number" => text(&self.tag(e), str_of(e)),
            "_print_Float" => {
                let (m, prec) = e.as_float().expect("a Float");
                let digits = mlib::to_str(m, mlib::repr_dps(prec), true, None, None, false);
                text(&self.tag(e), digits)
            }
            "_print_Derivative" => {
                let expr = e.arg(0);
                let diff = match requires_partial(expr) {
                    true => "partialdiff".to_string(),
                    false => self.tag(e),
                };
                let mut bvar = Vec::new();
                for (sym, times) in crate::derivative::variable_count(e).iter().rev() {
                    bvar.push(self.print(sym));
                    if ops::lt(&s::one(), times).truthy() {
                        bvar.push(el("degree", vec![self.print(times)]));
                    }
                }
                el(
                    "apply",
                    vec![empty(&diff), el("bvar", bvar), self.print(expr)],
                )
            }
            "_print_Function" | "_print_AssocOp" | "_print_Relational" => {
                self.apply(&self.tag(e), e.args())
            }
            "_print_Basic" => el(&self.tag(e), self.print_all(e.args())),
            "_print_FiniteSet" => el("set", self.print_all(e.args())),
            "_print_Complement" => self.apply("setdiff", e.args()),
            "_print_ProductSet" => self.apply("cartesianproduct", e.args()),
            "_print_Lambda" if e.is_cls(C::IdentityFunction) => {
                // e.signature and e.expr are Dummy('x')
                let x = || self.print(&crate::symbol::symbol("x"));
                el(&self.tag(e), vec![el("bvar", vec![x()]), x()])
            }
            "_print_Lambda" => {
                let [signature, expr] = unpack(e);
                let mut v: Vec<Node> = items(signature, 0)
                    .iter()
                    .map(|x| el("bvar", vec![self.print(x)]))
                    .collect();
                v.push(self.print(expr));
                el(&self.tag(e), v)
            }
            name => not_ported(format!("MathMLContentPrinter.{name}")),
        }
    }

    fn content_Mul(&self, e: &Expr) -> Node {
        if e.could_extract_minus_sign() {
            return el(
                "apply",
                vec![el("minus", vec![]), self.content_Mul(&neg(e))],
            );
        }
        let (numer, denom) = fraction(e, false);
        if !denom.is_cls(C::One) {
            return self.apply("divide", &[numer, denom]);
        }
        let (coeff, terms) = e.as_coeff_mul();
        if coeff.is_cls(C::One) && terms.len() == 1 {
            // XXX since the negative coefficient has been handled, I don't
            // think a coeff of 1 can remain
            return self.print(&terms[0]);
        }
        let mut args = self.factors(terms);
        if coeff != s::one() {
            args.insert(0, coeff);
        }
        self.apply("times", &args)
    }

    fn content_Add(&self, e: &Expr) -> Node {
        let args = super::as_ordered_terms(self.order(), e, None);
        let last_arg = args.last().expect("terms");
        let mut last_processed = Some(self.print(&args[0]));
        let mut plus_nodes: Vec<Option<Node>> = Vec::new();
        for arg in &args[1..] {
            if arg.could_extract_minus_sign() {
                // use minus
                let before = last_processed.take().expect("a node");
                let x = vec![el("minus", vec![]), before, self.print(&neg(arg))];
                // invert expression since this is now minused
                last_processed = Some(el("apply", x));
                if arg == last_arg {
                    plus_nodes.push(None);
                }
            } else {
                plus_nodes.push(last_processed.take());
                last_processed = Some(self.print(arg));
                if arg == last_arg {
                    plus_nodes.push(Some(self.print(arg)));
                }
            }
        }
        if plus_nodes.len() == 1 {
            return last_processed.expect("a node");
        }
        let mut children = vec![el("plus", vec![])];
        for node in plus_nodes {
            // (what was not taken yet is lastProcessed itself)
            match node.or_else(|| last_processed.take()) {
                Some(node) => children.push(node),
                None => not_ported("mathml of a sum with equal terms"),
            }
        }
        el("apply", children)
    }

    fn content_Symbol(&self, e: &Expr) -> Node {
        let (name, supers, subs) = self.split_name(e);
        let inner = match (supers.is_empty(), subs.is_empty()) {
            (true, true) => Node::Text(name),
            _ => scripts("mml:", name, &supers, &subs),
        };
        el(&self.tag(e), vec![inner])
    }

    // ----- presentation -----

    /// `_print_MatrixBase`.
    fn print_mat(&self, m: &Mat) -> Node {
        let (row, cell) = match self.presentation {
            true => ("mtr", Some("mtd")),
            false => ("matrixrow", None),
        };
        let print = |e: &Expr| match cell {
            Some(tag) => el(tag, vec![self.print(e)]),
            None => self.print(e),
        };
        let rows = m.tolist();
        let rows = rows.iter().map(|r| el(row, r.iter().map(print).collect()));
        let rows = rows.collect();
        if !self.presentation {
            return el("matrix", rows);
        }
        let table = el("mtable", rows);
        let (left, right) = match self.setting("mat_delim") {
            Obj::Str(s) if s.is_empty() => return table,
            Obj::Str(s) if s == "[" => ("[", "]"),
            _ => ("(", ")"),
        };
        fenced(text("mo", left), vec![table], text("mo", right))
    }

    /// A matrix with an exponent: in parentheses unless it is a symbol.
    fn base_matrix(&self, m: &Expr) -> Node {
        match m.is_cls(C::MatrixSymbol) {
            true => self.print(m),
            false => paren(vec![self.print(m)]),
        }
    }

    /// `self._paren_comma_separated(*args)`.
    fn paren_comma(&self, args: &[Expr]) -> Node {
        paren(joined(self.print_all(args), ","))
    }

    /// `self.parenthesize(item, level, strict)`.
    fn parenthesize(&self, item: &Expr, level: i32, strict: bool) -> Node {
        let prec = precedence_traditional(item);
        match prec < level || (!strict && prec <= level) {
            true => paren(vec![self.print(item)]),
            false => self.print(item),
        }
    }

    /// `self._get_printed_Rational(e, folded)`.
    fn printed_Rational(&self, e: &Expr, folded: bool) -> Node {
        let p = e.p();
        let mn = |i: Int| text("mn", i.to_string());
        let abs = if p.is_negative() { -&p } else { p.clone() };
        let mut x = el("mfrac", vec![mn(abs), mn(e.q())]);
        if folded || self.flag("fold_short_frac") {
            x = x.with("bevelled", "true");
        }
        match p.is_negative() {
            true => el("mrow", vec![text("mo", "-"), x]),
            false => x,
        }
    }

    /// `<name>(args)` with the first `down` arguments in a subscript (and
    /// the next `up` as a superscript).
    fn polynomial(&self, letter: &str, e: &Expr, up: usize) -> Node {
        let mut v = vec![text("mo", letter), self.print(arg(e, 0))];
        let (tag, rest) = match up {
            0 => ("msub", &e.args()[1..]),
            _ => {
                v.push(self.paren_comma(&e.args()[1..1 + up]));
                ("msubsup", &e.args()[1 + up..])
            }
        };
        el("mrow", vec![el(tag, v), self.paren_comma(rest)])
    }

    /// `self._print_number_function(e, name)`.
    fn number_function(&self, e: &Expr, name: &str) -> Node {
        // Print name_arg[0] for one argument or name_arg[0](arg[1])
        // for more than one argument
        let sub = el("msub", vec![text("mi", name), self.print(arg(e, 0))]);
        match e.args().len() {
            1 => sub,
            _ => el("mrow", vec![sub, self.paren_comma(&e.args()[1..])]),
        }
    }

    /// `self._print_SetOp(expr, symbol, prec)`.
    fn set_op(&self, e: &Expr, symbol: &str) -> Node {
        let prec = precedence_traditional(e);
        let args = e.args().iter().map(|a| self.parenthesize(a, prec, false));
        el("mrow", joined(args.collect(), symbol))
    }

    /// `self._print_LogOp(args, symbol)`.
    fn log_op(&self, args: &[Expr], symbol: &str) -> Node {
        if args.is_empty() {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let args = args
            .iter()
            .map(|a| self.print_boolean(a, !a.is_cls(C::Not)));
        el("mrow", joined(args.collect(), symbol))
    }

    /// `e`, in parentheses if it `is_Boolean` (and `fence`).
    fn print_boolean(&self, e: &Expr, fence: bool) -> Node {
        match e.is_Boolean() && fence {
            true => paren(vec![self.print(e)]),
            false => self.print(e),
        }
    }

    /// The methods of `MathMLPresentationPrinter`.
    fn presentation_method(&self, name: &str, e: &Expr) -> Node {
        let mi = |s: &str| text("mi", s);
        let mo = |s: &str| text("mo", s);
        let normal = |s: &str| text("mi", s).with("mathvariant", "normal");
        let first = || self.print(arg(e, 0));
        // sorted(expr.args, key=default_sort_key)
        let sorted = || {
            let mut args = e.args().to_vec();
            sorted_default(&mut args);
            args
        };
        match name {
            "_print_Mul" => self.presentation_Mul(e),
            "_print_Add" => {
                let args = super::as_ordered_terms(self.order(), e, None);
                let mut v = vec![self.print(&args[0])];
                for arg in &args[1..] {
                    if arg.could_extract_minus_sign() {
                        // use minus
                        v.push(mo("-"));
                        // invert expression since this is now minused
                        v.push(self.print(&neg(arg)));
                    } else {
                        v.push(mo("+"));
                        v.push(self.print(arg));
                    }
                }
                el("mrow", v)
            }
            "_print_Rational" => match e.q().is_one() {
                // don't divide
                true => text("mn", e.p().to_string()),
                false => self.printed_Rational(e, false),
            },
            "_print_Limit" => {
                let x = vec![self.print(e.arg(1)), mo(&self.tag(e)), self.print(e.arg(2))];
                let munder = el("munder", vec![mi("lim"), el("mrow", x)]);
                el("mrow", vec![munder, first()])
            }
            "_print_ImaginaryUnit" => mi("&ImaginaryI;"),
            "_print_GoldenRatio" => mi("&#x3A6;"),
            "_print_Exp1" => mi("&ExponentialE;"),
            "_print_Pi" => mi("&pi;"),
            "_print_HBar" => mi("&#x210F;"),
            "_print_Infinity" => mi("&#x221E;"),
            "_print_NegativeInfinity" => el("mrow", vec![mo("-"), mi("&#x221E;")]),
            "_print_EulerGamma" => mi("&#x3B3;"),
            "_print_TribonacciConstant" => mi("TribonacciConstant"),
            "_print_Contains" => el("mrow", vec![first(), mo("&#x2208;"), self.print(arg(e, 1))]),
            "_print_Integral" => self.presentation_Integral(e),
            "_print_Sum" => {
                let lim = items(arg(e, 1), 0);
                let get = |i: usize| {
                    lim.get(i)
                        .unwrap_or_else(|| raise(ErrorKind::IndexError, "Tuple index out of range"))
                };
                let (low, up) = (self.print(get(1)), self.print(get(2)));
                let low = el("mrow", vec![self.print(get(0)), mo("="), low]);
                let subsup = el("munderover", vec![mo(&self.tag(e)), low, up]);
                let prec = precedence_traditional(e);
                el(
                    "mrow",
                    vec![subsup, self.parenthesize(e.arg(0), prec, false)],
                )
            }
            "_print_Symbol" => {
                let (name, supers, subs) = self.split_name(e);
                scripts("", name, &supers, &subs)
            }
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix")),
            "_print_MatrixSymbol" => {
                let (name, supers, subs) = self.split_name(e);
                let x = scripts("", name, &supers, &subs);
                match self.setting("mat_symbol_style") {
                    Obj::Str(s) if s == "bold" => x.with("mathvariant", "bold"),
                    _ => x,
                }
            }
            "_print_Adjoint" => el("msup", vec![self.base_matrix(e.arg(0)), mo("&#x2020;")]),
            "_print_Transpose" => el("msup", vec![self.base_matrix(e.arg(0)), mo("T")]),
            "_print_Inverse" => {
                let exp = text("mn", "-1");
                el("msup", vec![self.base_matrix(e.arg(0)), exp])
            }
            "_print_MatPow" => {
                let base = self.base_matrix(e.arg(0));
                el("msup", vec![base, self.print(e.arg(1))])
            }
            "_print_MatMul" => {
                let mut args = match e.args() {
                    [m, rest @ ..] if m.is_Mul() => {
                        let mut v = as_ordered_factors(m, None);
                        v.extend_from_slice(rest);
                        v
                    }
                    v => v.to_vec(),
                };
                let mut out = Vec::new();
                if e.could_extract_minus_sign() {
                    if args[0].is_cls(C::NegativeOne) {
                        args.remove(0);
                    } else {
                        args[0] = neg(&args[0]);
                    }
                    out.push(mo("-"));
                }
                let level = precedence_traditional(e);
                let args = args.iter().map(|a| self.parenthesize(a, level, false));
                out.extend(joined(args.collect(), "&InvisibleTimes;"));
                el("mrow", out)
            }
            "_print_HadamardProduct" => {
                let level = precedence_traditional(e);
                let args = e.args().iter();
                let args = args.map(|a| self.parenthesize(a, level, false));
                el("mrow", joined(args.collect(), "&#x2218;"))
            }
            "_print_ZeroMatrix" => text("mn", "&#x1D7D8"),
            "_print_OneMatrix" => text("mn", "&#x1D7D9"),
            "_print_Identity" => mi("&#x1D540;"),
            "_print_MatrixElement" => {
                let parent = self.parenthesize(e.arg(0), PREC_ATOM, true);
                let indices = joined(self.print_all(&e.args()[1..]), ",");
                el("msub", vec![parent, el("mrow", indices)])
            }
            "_print_conjugate" => el("menclose", vec![first()]).with("notation", "top"),
            "_print_factorial" | "_print_factorial2" => {
                let op = if name == "_print_factorial" {
                    "!"
                } else {
                    "!!"
                };
                el(
                    "mrow",
                    vec![self.parenthesize(arg(e, 0), PREC_FUNC, false), mo(op)],
                )
            }
            "_print_binomial" => {
                let frac = el("mfrac", self.print_all(&unpack::<2>(e)[..]));
                paren(vec![frac.with("linethickness", "0")])
            }
            "_print_Pow" => self.presentation_Pow(e),
            "_print_Number" => text(&self.tag(e), str_of(e)),
            "_print_AccumulationBounds" => {
                let v = joined(self.print_all(e.args()), ",");
                fenced(mo("\u{27e8}"), v, mo("\u{27e9}"))
            }
            "_print_Derivative" => self.presentation_Derivative(e),
            "_print_Function" => {
                let name = match self.tag(e) {
                    t if t == "log" && self.flag("ln_notation") => "ln".to_string(),
                    t => t,
                };
                el("mrow", vec![mi(&name), self.paren_comma(e.args())])
            }
            "_print_Float" => self.presentation_Float(e),
            "_print_Basic" => el("mrow", vec![mi(&self.tag(e)), self.paren_comma(e.args())]),
            "_print_Tuple" => self.paren_comma(e.args()),
            "_print_Interval" => {
                let [start, end, left_open, right_open] = unpack(e);
                let left = mo(if left_open.truthy() { "(" } else { "[" });
                let right = mo(if right_open.truthy() { ")" } else { "]" });
                let v = joined(vec![self.print(start), self.print(end)], ",");
                fenced(left, v, right)
            }
            "_print_Abs" => fenced(mo("|"), vec![first()], mo("|")),
            "_print_re" => el("mrow", vec![mi("\u{211c}"), paren(vec![first()])]),
            "_print_im" => el("mrow", vec![mi("\u{2111}"), paren(vec![first()])]),
            "_print_AssocOp" => {
                let mut v = vec![mi(&self.tag(e))];
                v.append(&mut self.print_all(e.args()));
                el("mrow", v)
            }
            "_print_Union" => self.set_op(e, "&#x222A;"),
            "_print_Intersection" => self.set_op(e, "&#x2229;"),
            "_print_Complement" => self.set_op(e, "&#x2216;"),
            "_print_SymmetricDifference" => self.set_op(e, "&#x2206;"),
            "_print_ProductSet" => self.set_op(e, "&#x00d7;"),
            "_print_FiniteSet" => fenced(mo("{"), joined(self.print_all(&sorted()), ","), mo("}")),
            "_print_And" => self.log_op(&sorted(), "&#x2227;"),
            "_print_Or" => self.log_op(&sorted(), "&#x2228;"),
            "_print_Xor" => self.log_op(&sorted(), "&#x22BB;"),
            "_print_Implies" => self.log_op(e.args(), "&#x21D2;"),
            "_print_Equivalent" => self.log_op(&sorted(), "&#x21D4;"),
            "_print_Not" => el(
                "mrow",
                vec![mo("&#xAC;"), self.print_boolean(arg(e, 0), true)],
            ),
            "_print_bool" => mi(&self.tag(e)),
            "_print_Range" => self.presentation_Range(e),
            "_hprint_variadic_function" => {
                let name = e.class_name().to_lowercase();
                el("mrow", vec![mo(&name), self.paren_comma(&sorted())])
            }
            "_print_exp" => el("msup", vec![mi("&ExponentialE;"), first()]),
            "_print_Relational" => {
                let [lhs, rhs] = unpack(e);
                let lhs = self.print(lhs);
                el("mrow", vec![lhs, mo(&self.tag(e)), self.print(rhs)])
            }
            "_print_Integers" => normal("&#x2124;"),
            "_print_Complexes" => normal("&#x2102;"),
            "_print_Reals" => normal("&#x211D;"),
            "_print_Naturals" => normal("&#x2115;"),
            "_print_Naturals0" => el("msub", vec![normal("&#x2115;"), text("mn", "0")]),
            "_print_NaN" => mi("NaN"),
            "_print_bernoulli" => self.number_function(e, "B"),
            "_print_catalan" => self.number_function(e, "C"),
            "_print_euler" => self.number_function(e, "E"),
            "_print_fibonacci" => self.number_function(e, "F"),
            "_print_lucas" => self.number_function(e, "L"),
            "_print_stieltjes" => self.number_function(e, "&#x03B3;"),
            "_print_tribonacci" => self.number_function(e, "T"),
            "_print_ComplexInfinity" => el("mover", vec![mo("&#x221E;"), mo("~")]),
            "_print_EmptySet" => mo("&#x2205;"),
            "_print_UniversalSet" => mo("&#x1D54C;"),
            "_print_floor" => fenced(mo("\u{230a}"), vec![first()], mo("\u{230b}")),
            "_print_ceiling" => fenced(mo("\u{2308}"), vec![first()], mo("\u{2309}")),
            "_print_Lambda" => {
                arg(e, 0);
                let [signature, expr] = unpack(e);
                let symbols = match items(signature, 0) {
                    [x] => self.print(x),
                    _ => self.print(signature),
                };
                paren(vec![symbols, mo("&#x21A6;"), self.print(expr)])
            }
            "_print_IndexedBase" => first(),
            "_print_Indexed" => {
                let base = first();
                let indices = match &e.args()[1..] {
                    [i] => self.print(i),
                    v => self.paren_comma(v),
                };
                el("msub", vec![base, indices])
            }
            "_print_SingularityFunction" => {
                let [x, a, n] = unpack(e);
                let shift = self.print(&ops::sub(x, a));
                let brac = fenced(mo("\u{27e8}"), vec![shift], mo("\u{27e9}"));
                el("msup", vec![brac, self.print(n)])
            }
            "_print_polylog" => {
                let [n, z] = unpack(e);
                let li = el("msub", vec![mi("Li"), self.print(n)]);
                el("mrow", vec![li, paren(vec![self.print(z)])])
            }
            "_print_elliptic_f" | "_print_elliptic_e" => {
                let name = match name {
                    "_print_elliptic_f" => "&#x1d5a5;",
                    _ => "&#x1d5a4;",
                };
                let args = paren(joined(self.print_all(e.args()), "|"));
                el("mrow", vec![mi(name), args])
            }
            "_print_elliptic_pi" => {
                let mut v = self.print_all(e.args()).into_iter();
                let mut inner = vec![v.next().expect("n")];
                let rest: Vec<Node> = v.collect();
                let seps: &[&str] = if rest.len() == 1 { &["|"] } else { &[";", "|"] };
                for (sep, x) in seps.iter().zip(rest) {
                    inner.push(mo(sep));
                    inner.push(x);
                }
                el("mrow", vec![mi("&#x1d6f1;"), paren(inner)])
            }
            "_print_Ei" => el("mrow", vec![mi("Ei"), self.paren_comma(e.args())]),
            "_print_expint" => self.polynomial("E", e, 0),
            "_print_jacobi" => self.polynomial("P", e, 2),
            "_print_gegenbauer" => self.polynomial("C", e, 1),
            "_print_chebyshevt" => self.polynomial("T", e, 0),
            "_print_chebyshevu" => self.polynomial("U", e, 0),
            "_print_legendre" => self.polynomial("P", e, 0),
            "_print_assoc_legendre" => self.polynomial("P", e, 1),
            "_print_laguerre" => self.polynomial("L", e, 0),
            "_print_assoc_laguerre" => self.polynomial("L", e, 1),
            "_print_hermite" => self.polynomial("H", e, 0),
            name => not_ported(format!("MathMLPresentationPrinter.{name}")),
        }
    }

    fn presentation_Mul(&self, e: &Expr) -> Node {
        let mut row = Vec::new();
        let expr = match e.could_extract_minus_sign() {
            true => {
                row.push(text("mo", "-"));
                neg(e)
            }
            false => e.clone(),
        };
        // multiply(expr, mrow)
        let (numer, denom) = fraction(&expr, false);
        if !denom.is_cls(C::One) {
            let bevelled = self.flag("fold_short_frac") && str_of(&expr).chars().count() < 7;
            let frac = el("mfrac", vec![self.print(&numer), self.print(&denom)]);
            row.push(match bevelled {
                true => frac.with("bevelled", "true"),
                false => frac,
            });
            return el("mrow", row);
        }
        let (coeff, terms) = expr.as_coeff_mul();
        if coeff.is_cls(C::One) && terms.len() == 1 {
            row.push(self.print(&terms[0]));
            return el("mrow", row);
        }
        let terms = self.factors(terms);
        if coeff != s::one() {
            row.push(self.print(&coeff));
            row.push(text("mo", self.tag(&expr)));
        }
        let last = terms.last().expect("factors");
        for term in &terms {
            row.push(self.parenthesize(term, PREC_MUL, false));
            if term != last {
                row.push(text("mo", self.tag(&expr)));
            }
        }
        el("mrow", row)
    }

    fn presentation_Integral(&self, e: &Expr) -> Node {
        let sign = |n: usize| text("mo", ["&#x222B;", "&#x222C;", "&#x222D;"][n - 1]);
        let limits: Vec<&[Expr]> = e.args()[1..].iter().map(|l| items(l, 1)).collect();
        let mut row = Vec::new();
        if limits.is_empty() {
            raise(ErrorKind::KeyError, "0");
        }
        if limits.len() <= 3 && limits.iter().all(|l| l.len() == 1) {
            // Only up to three-integral signs exists
            row.push(sign(limits.len()));
        } else {
            // Either more than three or limits provided
            for lim in limits.iter().rev() {
                row.push(match lim {
                    [_, up] => el("msup", vec![sign(1), self.print(up)]),
                    [_, low, up] => el("msubsup", vec![sign(1), self.print(low), self.print(up)]),
                    _ => sign(1),
                });
            }
        }
        // print function
        row.push(self.parenthesize(e.arg(0), PREC_MUL, true));
        // print integration variables
        for lim in limits.iter().rev() {
            row.push(text("mo", "&dd;"));
            row.push(self.print(&lim[0]));
        }
        el("mrow", row)
    }

    fn presentation_Pow(&self, e: &Expr) -> Node {
        let (base, exp) = (e.arg(0), e.arg(1));
        let one_over = |x: Node| el("mfrac", vec![text("mn", "1"), x]);
        let msup = |exp: Node| el("msup", vec![self.parenthesize(base, PREC_POW, false), exp]);
        if let Some((p, q)) = as_rational(exp)
            && !q.is_one()
        {
            // Here we use root instead of power if the exponent is the
            // reciprocal of an integer
            if p.abs().is_one() && self.flag("root_notation") {
                let x = match q == Int::from(2) {
                    true => el("msqrt", vec![self.print(base)]),
                    false => el("mroot", vec![self.print(base), text("mn", q.to_string())]),
                };
                return if p.is_negative() { one_over(x) } else { x };
            }
            let folded = self.flag("fold_frac_powers");
            return match p.is_negative() {
                true => one_over(msup(self.printed_Rational(&neg(exp), folded))),
                false => msup(self.printed_Rational(exp, folded)),
            };
        }
        if exp.is_negative() == Some(true) {
            return one_over(match exp.is_cls(C::NegativeOne) {
                true => self.print(base),
                false => msup(self.print(&neg(exp))),
            });
        }
        msup(self.print(exp))
    }

    fn presentation_Derivative(&self, e: &Expr) -> Node {
        let expr = e.arg(0);
        let d = match requires_partial(expr) {
            true => "&#x2202;".to_string(),
            false => self.tag(e),
        };
        // d or d**n
        let power = |n: &Expr| match less(n, 2) {
            true => text("mo", d.clone()),
            false => el("msup", vec![text("mo", d.clone()), self.print(n)]),
        };
        // Determine denominator
        let mut m = Vec::new();
        let mut dim = s::zero(); // Total diff dimension, for numerator
        for (sym, num) in crate::derivative::variable_count(e).iter().rev() {
            dim = ops::add(&dim, num);
            m.push(power(num));
            m.push(self.print(sym));
        }
        let mnum = el("mrow", vec![power(&dim)]);
        let frac = el("mfrac", vec![mnum, el("mrow", m)]);
        // Print function
        el("mrow", vec![frac, self.print(expr)])
    }

    fn presentation_Float(&self, e: &Expr) -> Node {
        let (m, prec) = e.as_float().expect("a Float");
        let digits = mlib::to_str(m, mlib::prec_to_dps(prec), true, None, None, false);
        let Some((mant, exp)) = digits.split_once('e') else {
            return match digits.as_str() {
                "+inf" => text("mi", "&#x221E;"),
                "-inf" => el("mrow", vec![text("mo", "-"), text("mi", "&#x221E;")]),
                _ => text("mn", digits),
            };
        };
        // Must always have a mul symbol (as 2.5 10^{20} just looks odd)
        // thus we use the number separator
        let Obj::Str(separator) = self.setting("mul_symbol_mathml_numbers") else {
            not_ported("this mul_symbol_mathml_numbers")
        };
        let exp = exp.strip_prefix('+').unwrap_or(exp);
        let power = el("msup", vec![text("mn", "10"), text("mn", exp)]);
        el(
            "mrow",
            vec![text("mn", mant), text("mo", separator.clone()), power],
        )
    }

    fn presentation_Range(&self, e: &Expr) -> Node {
        use crate::sets::range;
        let [start, stop, step] = unpack(e);
        let infinite = |x: &Expr| x.is_infinite() == Some(true);
        let dots = || text("mi", "\u{2026}");
        let p = |x: &Expr| self.print(x);
        let int = |i: i64| text("mn", i.to_string());
        let two = || {
            let it = range::first(e, 2);
            if it.len() < 2 {
                raise(ErrorKind::ValueError, "StopIteration");
            }
            [p(&it[0]), p(&it[1])]
        };
        let printset = if infinite(start) && infinite(stop) {
            let sign = if step.is_positive() == Some(true) {
                1
            } else {
                -1
            };
            vec![dots(), int(-sign), int(0), int(sign), dots()]
        } else if infinite(start) {
            let last = range::last(e);
            vec![dots(), p(&ops::sub(&last, step)), p(&last)]
        } else if infinite(stop) {
            let [a, b] = two();
            vec![a, b, dots()]
        } else if range::len(e) > Int::from(4) {
            let [a, b] = two();
            vec![a, b, dots(), p(&range::last(e))]
        } else {
            range::first(e, 4).iter().map(p).collect()
        };
        fenced(text("mo", "{"), joined(printset, ","), text("mo", "}"))
    }
}

/// `mname` with its superscripts and subscripts; `ns` comes before the
/// names of the elements.
fn scripts(ns: &str, name: String, supers: &[String], subs: &[String]) -> Node {
    let mi = |s: &str| text(&format!("{ns}mi"), s);
    let join = |items: &[String]| match items {
        [x] => mi(x),
        v => {
            let mut row = Vec::new();
            for (i, x) in v.iter().enumerate() {
                if i > 0 {
                    row.push(text(&format!("{ns}mo"), " "));
                }
                row.push(mi(x));
            }
            el(&format!("{ns}mrow"), row)
        }
    };
    let mut v = vec![mi(&name)];
    let tag = match (supers.is_empty(), subs.is_empty()) {
        (true, true) => return v.remove(0),
        (true, false) => "msub",
        (false, true) => "msup",
        (false, false) => "msubsup",
    };
    if !subs.is_empty() {
        v.push(join(subs));
    }
    if !supers.is_empty() {
        v.push(join(supers));
    }
    el(&format!("{ns}{tag}"), v)
}
