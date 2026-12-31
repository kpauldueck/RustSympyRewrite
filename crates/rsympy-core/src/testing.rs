//! The oracle's expression encoding, for differential tests.
//!
//! Test vectors carry SymPy objects as text: `srepr(e, order='none')`
//! (args in storage order rather than printing order), with these
//! extensions so the encoding is lossless:
//!
//! - an undefined function prints its assumptions,
//!   `Function('f', real=True, ...)(x)`, listing all of `_kwargs` in
//!   alphabetical order (with `nargs=...` when it was given);
//! - a `Wild` prints its `exclude` and `properties`,
//!   `Wild('w', exclude=(Symbol('x'), Function('f'), sin, ),
//!   properties=(prop_is_Integer, ))`, naming the functions of
//!   [`wild_property`];
//! - nothing else: `Float('...', precision=p)` round-trips exactly because
//!   `srepr` prints `repr_dps(p)` digits.
//!
//! [`parse`] builds the tree without evaluating anything (each node is
//! `Basic.__new__(cls, *args)`, or `_from_args` for Add and Mul), so a
//! module can be tested on exactly the inputs SymPy handed it. [`encode`]
//! is the inverse; `Debug` for [`Expr`] uses it. The oracle side is
//! `oracle/exprenc.py`.

use rsympy_num::InOrder;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::{Arc, LazyLock};

use rsympy_num::Int;

use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AssumptionKey, AttrValue, Data, Expr, WildData, WildProperty};
use crate::functions::imp::{ClassFunction, Imp};
use crate::generated::{ALL_CLASSES, CLASSES, ClassId as C};
use crate::numbers::{self, s};
use crate::parsing::core::mpnum;
use crate::parsing::frontends::pattern;
use crate::parsing::instance::{self, Inst, ObjClass};
use crate::parsing::{
    Obj, PyIter, dispatch, matobj, namespace, objects, pyrun, routes_agca, routes_puiseux,
    strategies,
};
use crate::places::{Places, places};
use crate::plotting::{array, numeric};
use crate::polys::algebraicnumber;
use crate::printing::smtlib;
use crate::py::PyDict;
use crate::series::gruntz::SubsSet;
use crate::symbol;
use crate::tensor::array::{Class, NDimArray};

mod polys;
pub(crate) use polys::{anp_text, dmf_text, puiseux_ring_text, puiseux_text};
pub use polys::{
    domain_type, element_type, encode_obj, matrix_text, parse_obj, scalar_text, with_sorted_terms,
};

thread_local! {
    static ARGS_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f`, which reads the objects of `sympy.diffgeom` by their args alone:
/// what is recorded of the attributes of `sympy.diffgeom.rn`'s objects depends
/// on where they stand.
pub fn diffgeom_by_args<T>(f: impl FnOnce() -> T) -> T {
    let before = ARGS_ONLY.replace(true);
    let v = f();
    ARGS_ONLY.set(before);
    v
}

/// Parses the oracle's encoding of a SymPy object into a raw tree.
///
/// Raises `ValueError` for malformed text and `NotPortedYet` for classes
/// rsympy does not have yet.
pub fn parse(text: &str) -> Expr {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let v = p.expr();
    p.skip_ws();
    if p.pos != p.src.len() {
        p.fail("trailing text");
    }
    v
}

/// Parses the text of any Python object in the recorder's form
/// (`oracle/suite/codec.py`): what [`parse`] reads, containers, and objects
/// written with their state.
pub fn parse_object(text: &str) -> Obj {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let v = p.value();
    p.skip_ws();
    if p.pos != p.src.len() {
        p.fail("trailing text");
    }
    p.object(v)
}

/// The inverse of [`parse_object`].
pub fn encode_object(o: &Obj) -> String {
    instance::encode(o)
}

/// The expression of an object of a class that a test derives, or of a Tuple
/// that holds some.
fn node_or_tuple(o: &Obj) -> Option<Expr> {
    if let Obj::Inst(i) = o
        && i.is(objects::TUPLE)
    {
        let args = i.args();
        let args = args.iter().map(|a| match a {
            Obj::Expr(e) => Some(e.clone()),
            a => node_or_tuple(a),
        });
        return args.collect::<Option<_>>().map(crate::containers::tuple);
    }
    pyrun::nodes::node(o).or_else(|| pyrun::nodes::number_node(o))
}

const SUBS_SET: &str = "'sympy.series.gruntz.SubsSet'";

/// Parses the recorded form of a `gruntz.SubsSet`:
/// `New_(1, 'sympy.series.gruntz.SubsSet', {...}, {'rewrites': {...}})`.
pub fn parse_subs_set(text: &str) -> SubsSet {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    p.literal("New_(");
    p.int();
    p.literal(",");
    p.literal(SUBS_SET);
    p.literal(",");
    let vars = p.expr_dict();
    p.literal(",");
    p.literal("{'rewrites':");
    let rewrites = p.expr_dict();
    p.literal("})");
    SubsSet { vars, rewrites }
}

/// The text [`parse_subs_set`] reads.
pub fn encode_subs_set(s: &SubsSet) -> String {
    let dict = |d: &PyDict<Expr, Expr>| {
        let items: Vec<String> = d
            .iter()
            .map(|(k, v)| format!("{}: {}", encode(k), encode(v)))
            .collect();
        format!("{{{}}}", items.join(", "))
    };
    format!(
        "New_(1, {SUBS_SET}, {}, {{'rewrites': {}}})",
        dict(&s.vars),
        dict(&s.rewrites)
    )
}

/// Parses `Function('f', ...)` on its own: the undefined function itself.
/// `None` if the text goes on, applying it.
pub fn parse_function(text: &str) -> Option<Arc<crate::expr::UndefData>> {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    match p.value() {
        Val::Class(Pattern::Undef(f)) => Some(f),
        _ => None,
    }
}

/// Parses a matrix, `MutableDenseMatrix(2, 2, (a, b, c, d, ))`.
pub fn parse_matrix(text: &str) -> crate::matrices::Mat {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let name = p.ident();
    let args = p.args();
    p.matrix(&name, args)
}

/// The inverse of [`parse_matrix`].
pub fn encode_matrix(m: &crate::matrices::Mat) -> String {
    let mut out = format!("{}({}, {}, (", m.cls.name(), m.rows(), m.cols());
    for e in m.flat() {
        write_expr(&mut out, &e);
        out.push_str(", ");
    }
    out.push_str("))");
    out
}

/// The inverse of [`parse_function`].
pub fn encode_function(f: &crate::expr::UndefData) -> String {
    let mut out = String::new();
    write_undef(&mut out, f);
    out
}

/// The class whose SymPy `__name__` is `name` (`"exp"`, `"Mod"`, ...).
pub fn class_by_name(name: &str) -> Option<C> {
    CLASS_BY_NAME.get(name).copied()
}

/// Encodes `e` the way the oracle does (see the module docs).
pub fn encode(e: &Expr) -> String {
    if e.is_Atom() && e.symbol_data().is_none_or(|d| d.extra.is_none()) {
        let mut out = String::new();
        write_expr(&mut out, e);
        return out;
    }
    instance::one_text(&|| {
        let mut out = String::new();
        write_expr(&mut out, e);
        out
    })
}

/// The modelled classes outside `from sympy import *`, which an encoding
/// names with their module.
const DOTTED: [(C, &str); 2] = [
    (
        C::HyperFunction,
        "sympy.simplify.hyperexpand.Hyper_Function",
    ),
    (C::GFunction, "sympy.simplify.hyperexpand.G_Function"),
];

// ---------------------------------------------------------------------------
// parsing

static CLASS_BY_NAME: LazyLock<crate::expr::NameMap<&'static str, C>> = LazyLock::new(|| {
    CLASSES
        .iter()
        .zip(ALL_CLASSES)
        .filter(|(_, id)| !by_path_only(*id))
        .map(|(c, id)| (c.name, id))
        .collect()
});

/// The classes of the areas are found by their path only, unless `from sympy
/// import *` gives them.
fn by_path_only(c: C) -> bool {
    let c = &CLASSES[c as usize];
    c.area && !c.in_namespace
}

/// The class whose `module.qualname` is `path`.
pub fn class_by_path(path: &str) -> Option<C> {
    static PLACES: Places<2048> = places!(2048; i < CLASSES.len() => CLASSES[i].path);
    let place = PLACES.find(path, |i| CLASSES[i].path)?;
    Some(ALL_CLASSES[place])
}

/// A name, its `assumption=bool` keywords and its integer keywords.
type NamedArgs = (String, Vec<(AssumptionKey, bool)>, Vec<(String, Int)>);

/// What `Function(name, ...)` is written with.
struct FunctionArgs {
    name: String,
    /// The `fact=bool` keywords.
    facts: Vec<(AssumptionKey, bool)>,
    nargs: Option<crate::functions::NargsArg>,
    /// `_imp_=staticmethod(...)`.
    imp: Option<Imp>,
    /// `args=(...)`.
    own_args: Option<Vec<Expr>>,
    /// The keywords that are functions or classmethods.
    methods: Vec<(Arc<str>, ClassFunction)>,
}

/// A singleton written as its class name (`EmptySet`, `Catalan`), which is
/// the object, not the class.
fn constant(c: C) -> bool {
    matches!(
        c,
        C::EulerGamma | C::Catalan | C::GoldenRatio | C::TribonacciConstant
    ) || number_set(c)
}

/// A set (or `EmptySequence`) that is a singleton and prints as its name.
fn number_set(c: C) -> bool {
    crate::sets::singleton(c).is_some() || c == C::EmptySequence
}

/// The functions `oracle/exprenc.py` can put in a Wild's `properties`
/// (`PROPERTIES` there), by name. Each is one object, as in Python.
pub fn wild_property(name: &str) -> Option<WildProperty> {
    static PROPERTIES: LazyLock<Vec<WildProperty>> = LazyLock::new(|| {
        vec![
            WildProperty::new("prop_is_Integer", Expr::is_Integer),
            WildProperty::new("prop_is_Symbol", Expr::is_Symbol),
            WildProperty::new("prop_is_Add", Expr::is_Add),
            WildProperty::new("prop_nonzero", |e| *e != s::zero()),
            WildProperty::new("prop_is_positive", |e| e.is_positive() == Some(true)),
            // of the Wild `_n` in sympy.codegen.rewriting
            WildProperty::new("sympy.codegen.rewriting.<lambda>4", Expr::is_number),
        ]
    });
    PROPERTIES.iter().find(|p| p.name() == name).cloned()
}

enum Val {
    Expr(Expr),
    Int(Int),
    Str(String),
    Bool(bool),
    None,
    /// A class: `Function('f')` not applied, or a class's bare name.
    Class(Pattern),
    /// `prop_<name>`: one of the functions of [`wild_property`].
    Property(WildProperty),
    /// A Python tuple, `(1,)` or `(1, 2)`.
    Tuple(Vec<Val>),
    /// Any other Python object: a list, a dict, or an object written with
    /// its state ([`crate::parsing::instance`]).
    Obj(Obj),
    /// A Python list.
    List(Vec<Val>),
}

struct Arg {
    key: Option<String>,
    val: Val,
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    /// The objects whose class is being read, by number, and where the
    /// class's text starts: its attributes can hold the object itself.
    unmade: Vec<(u64, usize)>,
}

impl Parser<'_> {
    fn fail(&self, what: &str) -> ! {
        let text = String::from_utf8_lossy(self.src);
        raise(
            ErrorKind::ValueError,
            format!(
                "bad expression encoding at byte {}: {what}: {text}",
                self.pos
            ),
        )
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }

    fn eat(&mut self, c: u8) -> bool {
        if self.peek() == Some(c) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, c: u8) {
        if !self.eat(c) {
            self.fail(&format!("expected '{}'", c as char));
        }
    }

    fn literal(&mut self, text: &str) {
        self.skip_ws();
        if !self.src[self.pos..].starts_with(text.as_bytes()) {
            self.fail(&format!("expected {text}"));
        }
        self.pos += text.len();
    }

    /// `{expr: expr, ...}`.
    fn expr_dict(&mut self) -> PyDict<Expr, Expr> {
        let mut out = PyDict::new();
        self.expect(b'{');
        while !self.eat(b'}') {
            let k = self.expr();
            self.expect(b':');
            out.insert(k, self.expr());
            self.eat(b',');
        }
        out
    }

    fn ident(&mut self) -> String {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.src.len()
            && (self.src[self.pos].is_ascii_alphanumeric() || self.src[self.pos] == b'_')
        {
            self.pos += 1;
        }
        if start == self.pos {
            self.fail("expected a name");
        }
        String::from_utf8_lossy(&self.src[start..self.pos]).into_owned()
    }

    /// `(a, b, ...)`.
    fn objects(&mut self) -> Vec<Obj> {
        let args = self.args();
        args.into_iter().map(|a| self.object(a.val)).collect()
    }

    /// `([1, 0, 2], 3)` after `Permutation`.
    fn permutation(&mut self) -> Expr {
        self.expect(b'(');
        self.expect(b'[');
        let mut af = Vec::new();
        while !self.eat(b']') {
            let i = self.int().as_usize();
            af.push(i.unwrap_or_else(|| self.fail("a point of a permutation")));
            self.eat(b',');
        }
        self.expect(b',');
        self.int();
        self.expect(b')');
        crate::combinatorics::perm::permutation(af)
    }

    /// `(permutation, x)`.
    fn applied_permutation(&mut self) -> Expr {
        let mut args = Vec::new();
        self.expect(b'(');
        while !self.eat(b')') {
            match self.value() {
                Val::Expr(e) => args.push(e),
                _ => self.fail("an expression"),
            }
            self.eat(b',');
        }
        crate::construct::raw(C::AppliedPermutation, args)
    }

    fn int(&mut self) -> Int {
        self.skip_ws();
        let start = self.pos;
        if self.src.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let text = std::str::from_utf8(&self.src[start..self.pos]).expect("ascii");
        text.parse()
            .unwrap_or_else(|_| self.fail("expected an integer"))
    }

    /// A Python string literal, `'...'` or `"..."`.
    fn string(&mut self) -> String {
        let quote = self
            .peek()
            .unwrap_or_else(|| self.fail("expected a string"));
        self.pos += 1;
        let mut bytes = Vec::new();
        loop {
            let Some(&c) = self.src.get(self.pos) else {
                self.fail("unterminated string")
            };
            self.pos += 1;
            if c == quote {
                break;
            }
            if c != b'\\' {
                bytes.push(c);
                continue;
            }
            let Some(&e) = self.src.get(self.pos) else {
                self.fail("unterminated escape")
            };
            self.pos += 1;
            let ch = match e {
                b'\\' => '\\',
                b'\'' => '\'',
                b'"' => '"',
                b'n' => '\n',
                b't' => '\t',
                b'r' => '\r',
                b'x' | b'u' | b'U' => {
                    let n = match e {
                        b'x' => 2,
                        b'u' => 4,
                        _ => 8,
                    };
                    let hex = self
                        .src
                        .get(self.pos..self.pos + n)
                        .unwrap_or_else(|| self.fail("short escape"));
                    self.pos += n;
                    let v = u32::from_str_radix(std::str::from_utf8(hex).unwrap_or(""), 16)
                        .unwrap_or_else(|_| self.fail("bad escape"));
                    char::from_u32(v).unwrap_or_else(|| self.fail("bad code point"))
                }
                _ => self.fail("unknown escape"),
            };
            let mut buf = [0u8; 4];
            bytes.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
        }
        String::from_utf8(bytes).unwrap_or_else(|_| self.fail("string is not UTF-8"))
    }

    fn args(&mut self) -> Vec<Arg> {
        self.expect(b'(');
        let mut out = Vec::new();
        if self.eat(b')') {
            return out;
        }
        loop {
            out.push(self.arg());
            if self.eat(b')') {
                return out;
            }
            self.expect(b',');
        }
    }

    fn arg(&mut self) -> Arg {
        let save = self.pos;
        if (self.peek()).is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') {
            let name = self.ident();
            if self.eat(b'=') {
                let val = self.value();
                return Arg {
                    key: Some(name),
                    val,
                };
            }
            self.pos = save;
        }
        Arg {
            key: None,
            val: self.value(),
        }
    }

    fn value(&mut self) -> Val {
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let mut items = Vec::new();
                if self.eat(b')') {
                    return Val::Tuple(items);
                }
                loop {
                    items.push(self.value());
                    if self.eat(b')') {
                        if items.len() == 1 {
                            self.fail("a 1-tuple needs its trailing comma");
                        }
                        return Val::Tuple(items);
                    }
                    self.expect(b',');
                    if self.eat(b')') {
                        return Val::Tuple(items);
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                let mut items = Vec::new();
                while !self.eat(b']') {
                    items.push(self.value());
                    if !self.eat(b',') {
                        self.expect(b']');
                        break;
                    }
                }
                Val::List(items)
            }
            Some(b'{') => {
                let dict = Obj::dict(vec![]);
                self.dict_items(&dict);
                Val::Obj(dict)
            }
            Some(b'\'' | b'"') => Val::Str(self.string()),
            Some(c) if c.is_ascii_digit() => Val::Int(self.int()),
            Some(b'-') if self.src.get(self.pos + 1).is_some_and(u8::is_ascii_digit) => {
                Val::Int(self.int())
            }
            _ => {
                let save = self.pos;
                if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
                    if let Some(o) = self.poly_object() {
                        return Val::Obj(o);
                    }
                    if let Some((t, path)) = std::str::from_utf8(&self.src[self.pos..])
                        .ok()
                        .and_then(mpnum::written)
                    {
                        self.pos += t.len() - 1;
                        let args = self.objects();
                        return Val::Obj(mpnum::read(path, args));
                    }
                    match self.ident().as_str() {
                        "True" => return Val::Bool(true),
                        "False" => return Val::Bool(false),
                        "None" => return Val::None,
                        "float" => {
                            self.expect(b'(');
                            let x = self.string();
                            self.expect(b')');
                            let x = x.parse().unwrap_or_else(|_| self.fail("a float"));
                            return Val::Obj(Obj::Float(x));
                        }
                        "Pattern_" => {
                            self.expect(b'(');
                            let text = self.string();
                            self.expect(b',');
                            let flags = self.int().as_i64();
                            self.expect(b')');
                            let flags = flags.unwrap_or_else(|| self.fail("flags"));
                            return Val::Obj(pattern::with_flags(&text, flags));
                        }
                        "Count_" => {
                            self.expect(b'(');
                            let n = self.int();
                            self.expect(b')');
                            return Val::Int(n);
                        }
                        "Set_" => {
                            self.expect(b'(');
                            let Obj::List(items) = self.list() else {
                                unreachable!("a list")
                            };
                            self.expect(b')');
                            return Val::Obj(Obj::set(items.borrow().clone()));
                        }
                        "FrozenSet_" => {
                            self.expect(b'(');
                            let Obj::List(items) = self.list() else {
                                unreachable!("a list")
                            };
                            self.expect(b')');
                            return Val::Obj(Obj::frozenset(items.borrow().clone()));
                        }
                        "Cycle_" => {
                            self.expect(b'(');
                            let v = self.value();
                            self.expect(b')');
                            let cycle = Inst::with_base(objects::CYCLE, self.object(v));
                            return Val::Obj(Obj::Inst(cycle));
                        }
                        name if array_class(name).is_some() && self.peek() == Some(b'(') => {
                            let class = array_class(name).expect("checked above");
                            let args = self.args();
                            return match self.array(class, args).into_obj() {
                                Obj::Expr(e) => Val::Expr(e),
                                o => Val::Obj(o),
                            };
                        }
                        "range" => {
                            let v: Vec<i64> = (self.objects().iter())
                                .map(|n| match n {
                                    Obj::Int(n) => n.as_i64().expect("a small number"),
                                    _ => self.fail("a range"),
                                })
                                .collect();
                            let step = v.get(2).copied().unwrap_or(1);
                            return Val::Obj(Obj::PyRange(v[0], v[1], step));
                        }
                        name @ ("MutableDenseMatrix"
                        | "MutableSparseMatrix"
                        | "MutableRepMatrix")
                            if self.peek() == Some(b'(') =>
                        {
                            let args = self.args();
                            return Val::Obj(matobj::wrap(self.matrix(name, args)));
                        }
                        numeric::LAMBDIFIED => {
                            let args = self.objects();
                            return Val::Obj(Obj::Inst(Inst::plain(numeric::LAMBDIFIED, args)));
                        }
                        "Method_" => {
                            self.expect(b'(');
                            let v = self.value();
                            let of = self.object(v);
                            self.expect(b',');
                            let name = self.string();
                            self.expect(b')');
                            return Val::Obj(Obj::Method(Rc::new((of, name))));
                        }
                        // typing.Callable[[...], result]
                        "Callable_" => {
                            let args = self.objects();
                            return Val::Obj(Obj::Inst(Inst::plain(smtlib::CALLABLE, args)));
                        }
                        name @ ("New_" | "Ref_" | "Shared_" | "Class_" | "PyFunc_" | "PyClass_"
                        | "Closure_") => {
                            return match self.numbered(name) {
                                Obj::Expr(e) => Val::Expr(e),
                                o => Val::Obj(o),
                            };
                        }
                        "Xml_" => {
                            // (kind, name, attributes, nodes)
                            let args = self.objects();
                            let [Obj::Str(kind), name, attributes, nodes] = args.as_slice() else {
                                self.fail("Xml_ of four")
                            };
                            let node = crate::parsing::minidom::Dom::recorded(
                                kind, name, attributes, nodes,
                            );
                            return Val::Obj(node.obj());
                        }
                        "StringIO_" => {
                            self.expect(b'(');
                            let text = self.string();
                            self.expect(b',');
                            let at = self.int();
                            self.expect(b')');
                            let at = at.as_i64().and_then(|i| usize::try_from(i).ok());
                            let at = at.expect("a place in the text");
                            return Val::Obj(crate::parsing::stringio::StringIO::object(&text, at));
                        }
                        name @ ("Static_" | "ClassMethod_" | "mpmath_" | "Module_") => {
                            self.expect(b'(');
                            let v = self.value();
                            let v = self.object(v);
                            self.expect(b')');
                            return Val::Obj(match (name, v) {
                                ("Static_", f) => Obj::Run(Rc::new(pyrun::PyObj::Static(f))),
                                ("ClassMethod_", f) => {
                                    Obj::Run(Rc::new(pyrun::PyObj::ClassMethod(f)))
                                }
                                ("mpmath_", Obj::Str(f)) => {
                                    dispatch::object(&format!("mpmath.{f}"), false)
                                }
                                (_, Obj::Str(m)) if crate::parsing::lambdify::is_module(&m) => {
                                    dispatch::object(&m, false)
                                }
                                (_, Obj::Str(m)) => objects::module(&m),
                                _ => self.fail("a name"),
                            });
                        }
                        // `mpmath.matrix(rows)`
                        "mpmatrix_" => {
                            self.expect(b'(');
                            let rows = self.value();
                            let rows = self.object(rows);
                            self.expect(b')');
                            return Val::Obj(Obj::Inst(Inst::new(objects::MPMATRIX, rows, vec![])));
                        }
                        "Array_" => {
                            self.expect(b'(');
                            let typecode = Obj::str(&self.string());
                            self.expect(b',');
                            let items = self.value();
                            let items = self.object(items);
                            self.expect(b')');
                            return Val::Obj(Obj::Inst(Inst::new(
                                objects::ARRAY,
                                items,
                                vec![("typecode", typecode)],
                            )));
                        }
                        "Random_" => {
                            // (`getstate()`)
                            self.expect(b'(');
                            let state = self.value();
                            let state = self.object(state);
                            self.expect(b')');
                            return Val::Obj(Obj::Inst(Inst::with_base(objects::RANDOM, state)));
                        }
                        "numbered_symbols_" => {
                            // (prefix, cls, start, exclude, args, assumptions)
                            let args = self.objects();
                            let [prefix, cls, start, exclude, rest, facts] = args.as_slice() else {
                                self.fail("numbered_symbols_ of six")
                            };
                            let (Obj::Tuple(rest), Obj::Dict(facts)) = (rest, facts) else {
                                self.fail("the arguments of the symbols")
                            };
                            let mut pos =
                                vec![prefix.clone(), cls.clone(), start.clone(), exclude.clone()];
                            pos.extend(rest.iter().cloned());
                            let facts = facts.borrow();
                            let facts = facts.iter().map(|(k, v)| match k {
                                Obj::Str(k) => (k.to_string(), v.clone()),
                                _ => self.fail("an assumption"),
                            });
                            let f = dispatch::object(
                                "sympy.utilities.iterables.numbered_symbols",
                                false,
                            );
                            return Val::Obj(dispatch::call(&f, pos, facts.collect()));
                        }
                        // (the views of a dict read as lists of their items)
                        "Keys_" | "Values_" | "ItemsView_" => {
                            self.expect(b'(');
                            let items = self.list();
                            self.expect(b')');
                            return Val::Obj(items);
                        }
                        "Gen_" => {
                            self.expect(b'(');
                            let Obj::List(items) = self.list() else {
                                unreachable!("a list")
                            };
                            // the first items of an iterator that goes on
                            let more = self.eat(b',');
                            if more {
                                self.ident();
                            }
                            self.expect(b')');
                            let items = items.borrow().clone().into_iter();
                            let end = std::iter::from_fn(move || {
                                if more {
                                    not_ported("more items than the recording has");
                                }
                                None
                            });
                            return Val::Obj(Obj::Iter(Rc::new(PyIter::new(items.chain(end)))));
                        }
                        "sympy" | "builtins" | "numpy" | "math" | "cmath"
                            if self.src.get(self.pos) == Some(&b'.') =>
                        {
                            // a class or function by its dotted name, unless
                            // it is called
                            while self.src.get(self.pos) == Some(&b'.') {
                                self.pos += 1;
                                self.ident();
                            }
                            if self.peek() != Some(b'(') {
                                let path = std::str::from_utf8(&self.src[save..self.pos])
                                    .expect("ascii")
                                    .trim();
                                if let "sympy.lex" | "sympy.grlex" | "sympy.grevlex" = path {
                                    let order = rsympy_poly::Order::from_name(&path[6..]);
                                    return Val::Obj(Obj::Order(order));
                                }
                                let name = path.rsplit('.').next().expect("a name");
                                let class = match path.strip_prefix("builtins.") {
                                    Some(b) => namespace::builtin(b)
                                        .is_some_and(|e| e.kind == namespace::NsKind::Type),
                                    None => name
                                        .trim_start_matches('_')
                                        .starts_with(|c: char| c.is_ascii_uppercase()),
                                };
                                return Val::Obj(dispatch::object(path, class));
                            }
                            let path = std::str::from_utf8(&self.src[save..self.pos]);
                            let path = path.expect("ascii").trim();
                            if objects::PLAIN.contains(&path) || numeric::is_plain(path) {
                                let args = self.objects();
                                return Val::Obj(Obj::Inst(Inst::plain(path, args)));
                            }
                            self.pos = save;
                        }
                        "Function" if self.peek() == Some(b'(') => {
                            let args = self.args();
                            if self.peek() != Some(b'(') {
                                return Val::Class(Pattern::Undef(self.undefined(&args)));
                            }
                            self.pos = save;
                        }
                        "Lambda_" => {
                            let args = self.objects();
                            let [Obj::Str(source), Obj::Dict(names)] = args.as_slice() else {
                                self.fail("Lambda_(source, {name: value})")
                            };
                            let names = names.borrow();
                            let names = names.iter().map(|(k, v)| match k {
                                Obj::Str(k) => (k.to_string(), v.clone()),
                                _ => self.fail("a name"),
                            });
                            return Val::Obj(pyrun::compiled(source, names.collect()));
                        }
                        // (it may hold Python objects)
                        "Tuple" if self.peek() == Some(b'(') => {
                            let args = self.objects();
                            return match objects::tuple_of(args) {
                                Obj::Expr(e) => Val::Expr(e),
                                o => Val::Obj(o),
                            };
                        }
                        name @ ("Basic" | "Subs") if self.peek() == Some(b'(') => {
                            let args = self.objects();
                            let exprs: Option<Vec<Expr>> = (args.iter())
                                .map(|o| match o {
                                    Obj::Expr(e) => Some(e.clone()),
                                    o => node_or_tuple(o),
                                })
                                .collect();
                            return match exprs {
                                Some(v) => Val::Expr(crate::construct::raw(CLASS_BY_NAME[name], v)),
                                None => Val::Obj(crate::parsing::core::held::decoded(name, args)),
                            };
                        }
                        name if name.starts_with("prop_") => {
                            return Val::Property(
                                wild_property(name)
                                    .unwrap_or_else(|| self.fail("unknown property")),
                            );
                        }
                        name => {
                            if self.peek() != Some(b'(')
                                && let Some(&c) = CLASS_BY_NAME.get(name)
                                && !constant(c)
                            {
                                return Val::Class(Pattern::Class(c));
                            }
                            // (an abstract class: Function, Number)
                            if self.peek() != Some(b'(')
                                && let Some(o @ Obj::Entry(e)) = namespace::default_global_obj(name)
                                && e.kind == namespace::NsKind::Type
                            {
                                return Val::Obj(o);
                            }
                            self.pos = save;
                            if let Some(o) = self.poly_object() {
                                return Val::Obj(o);
                            }
                        }
                    }
                }
                Val::Expr(self.expr())
            }
        }
    }

    fn expr(&mut self) -> Expr {
        if self.eat(b'-') {
            let e = self.expr();
            if e.is_cls(C::Infinity) {
                return s::negative_infinity();
            }
            self.fail("unary minus is only written for -oo");
        }
        let mut name = self.ident();
        match name.as_str() {
            "oo" => return s::infinity(),
            "zoo" => return s::complex_infinity(),
            "nan" => return s::nan(),
            "I" => return s::imaginary_unit(),
            "E" => return s::exp1(),
            "pi" => return s::pi(),
            "EulerGamma" => return s::euler_gamma(),
            "Catalan" => return s::catalan(),
            "GoldenRatio" => return s::golden_ratio(),
            "TribonacciConstant" => return s::tribonacci_constant(),
            "true" => return s::true_(),
            "false" => return s::false_(),
            _ => {}
        }
        if self.src.get(self.pos) == Some(&b'.') {
            // sympy.series.sequences.SeqExpr(...): a class outside
            // `from sympy import *` (oracle/suite/codec.py)
            let mut path = name;
            while self.eat(b'.') {
                path = format!("{path}.{}", self.ident());
            }
            name = path.rsplit('.').next().expect("a name").to_string();
            match class_by_path(&path) {
                Some(c) => {
                    if self.peek() != Some(b'(') {
                        not_ported(format!("the class {name} in an encoded expression"));
                    }
                    if CLASSES[c as usize].area {
                        let args = self.args();
                        return self.area_node(c, args);
                    }
                    if class_by_name(&name) != Some(c) || c == C::AppliedUndef {
                        let args = self.args();
                        return crate::construct::raw(c, self.exprs(args));
                    }
                }
                _ => not_ported(format!("class {name} in an encoded expression")),
            }
        }
        if self.peek() != Some(b'(') {
            if name == "EmptySequence" {
                return crate::series::sequences::empty_sequence();
            }
            if let Some(e) = class_by_name(&name).and_then(crate::sets::singleton) {
                return e;
            }
            not_ported(format!("the object {name} in an encoded expression"));
        }
        if name == "Permutation" {
            return self.permutation();
        }
        if matches!(name.as_str(), "New_" | "Ref_") {
            return match self.numbered(&name) {
                Obj::Expr(e) => e,
                o => node_or_tuple(&o).unwrap_or_else(|| {
                    not_ported(format!("{o:?} among the args of an expression"))
                }),
            };
        }
        if name == "AlgebraicNumber" {
            return self.algebraic_number();
        }
        if let "Poly" | "PurePoly" = name.as_str() {
            return self.poly(name == "PurePoly");
        }
        const BUILDERS: [&str; 9] = [
            "Integer",
            "Rational",
            "Float",
            "Str",
            "Symbol",
            "Dummy",
            "Wild",
            "WildFunction",
            "Function",
        ];
        if !BUILDERS.contains(&name.as_str()) && !CLASS_BY_NAME.contains_key(name.as_str()) {
            not_ported(format!("class {name} in an encoded expression"));
        }
        let args = self.args();
        if let Some(class) = array_class(&name) {
            return self.array(class, args).to_expr();
        }
        if crate::matrices::MatClass::from_name(&name).is_some() {
            return self.matrix(&name, args).to_expr();
        }
        match name.as_str() {
            "Integer" => match args.as_slice() {
                [
                    Arg {
                        key: None,
                        val: Val::Int(p),
                    },
                ] => Expr::integer(p.clone()),
                _ => self.fail("Integer(p)"),
            },
            "Rational" => match args.as_slice() {
                [
                    Arg {
                        key: None,
                        val: Val::Int(p),
                    },
                    Arg {
                        key: None,
                        val: Val::Int(q),
                    },
                ] => Expr::rational(p.clone(), q.clone()),
                _ => self.fail("Rational(p, q)"),
            },
            "Float" => match args.as_slice() {
                [
                    Arg {
                        key: None,
                        val: Val::Str(t),
                    },
                    Arg {
                        key: Some(k),
                        val: Val::Int(prec),
                    },
                ] if k == "precision" => {
                    let prec = prec.as_i64().unwrap_or_else(|| self.fail("precision"));
                    numbers::float_from_str(t, None, Some(prec))
                }
                _ => self.fail("Float('digits', precision=p)"),
            },
            "Str" => match args.as_slice() {
                [
                    Arg {
                        key: None,
                        val: Val::Str(t),
                    },
                ] => Expr::make(C::Str, Data::Str(Arc::from(t.as_str())), vec![]),
                _ => self.fail("Str('name')"),
            },
            "Symbol" | "Dummy" | "DeferredVector" => self.symbol(&name, &args),
            "Wild" => self.wild(args),
            "WildFunction" => match args.as_slice() {
                // WildFunction('F'): the constructor, as the oracle's
                // decoder calls it (it sympifies the name)
                [
                    Arg {
                        key: None,
                        val: Val::Str(t),
                    },
                ] => crate::functions::application::wild_function(t, None),
                _ => self.fail("WildFunction('name')"),
            },
            "Function" => {
                let f = self.undefined(&args);
                let applied = self.args();
                let applied = self.exprs(applied);
                let kb = f.assumptions;
                Expr::make_with_kb(C::AppliedUndef, Data::Undef(f), applied, kb)
            }
            // TEMPORARY (vector::tmp_matrix)
            "ImmutableDenseMatrix" => {
                let mut vals = args.into_iter().map(|a| a.val);
                let (Some(Val::Int(r)), Some(Val::Int(c)), Some(Val::Tuple(flat))) =
                    (vals.next(), vals.next(), vals.next())
                else {
                    self.fail("ImmutableDenseMatrix(rows, cols, (...))")
                };
                let flat = flat.into_iter().map(|v| match v {
                    Val::Expr(e) => e,
                    _ => not_ported("a Python object in an encoded matrix"),
                });
                let size = |i: Int| i.as_i64().unwrap_or_else(|| self.fail("a size")) as usize;
                crate::vector::tmp_matrix::matrix(size(r), size(c), flat.collect())
            }
            _ => {
                let Some(&cls) = CLASS_BY_NAME.get(name.as_str()) else {
                    not_ported(format!("class {name} in an encoded expression"))
                };
                let args = self.exprs(args);
                if matches!(cls, C::Add | C::Mul) {
                    // `is_commutative` as flatten() finds it: an Order term,
                    // whose own is None, does not make an Add noncommutative
                    let c = args.iter().all(|a| {
                        a.is_commutative() == Some(true) || cls == C::Add && a.is_cls(C::Order)
                    });
                    return crate::construct::assoc_from_args(cls, args, Some(Some(c)));
                }
                if cls == C::GroebnerBasis {
                    return crate::polys::groebner::GroebnerBasis::from_args(&args).expr();
                }
                if cls == C::ComplexRootOf {
                    return crate::polys::rootoftools::RootOf::from_args(&args);
                }
                if cls == C::RootSum {
                    return crate::polys::rootoftools::RootSum::from_args(&args);
                }
                crate::construct::raw(cls, args)
            }
        }
    }

    /// `AlgebraicNumber(root, [coeffs])`, whose name is read already.
    fn algebraic_number(&mut self) -> Expr {
        self.expect(b'(');
        let root = self.expr();
        self.expect(b',');
        let Obj::List(coeffs) = self.list() else {
            unreachable!("a list")
        };
        self.expect(b')');
        let coeffs: Vec<Expr> = coeffs
            .borrow()
            .iter()
            .map(|o| match o {
                Obj::Expr(e) => e.clone(),
                _ => self.fail("the coefficients of an AlgebraicNumber"),
            })
            .collect();
        algebraicnumber::plain(&root, &coeffs)
    }

    /// `[a, b]`.
    fn list(&mut self) -> Obj {
        let list = Obj::list(vec![]);
        self.list_items(&list);
        list
    }

    fn list_items(&mut self, list: &Obj) {
        let Obj::List(items) = list else {
            unreachable!("a list")
        };
        self.expect(b'[');
        while !self.eat(b']') {
            let v = self.value();
            let v = self.object(v);
            items.borrow_mut().push(v);
            self.eat(b',');
        }
    }

    fn dict_items(&mut self, dict: &Obj) {
        let Obj::Dict(items) = dict else {
            unreachable!("a dict")
        };
        self.expect(b'{');
        while !self.eat(b'}') {
            let k = self.value();
            let k = self.object(k);
            self.expect(b':');
            let v = self.value();
            let v = self.object(v);
            items.borrow_mut().push((k, v));
            self.eat(b',');
        }
    }

    fn object(&self, v: Val) -> Obj {
        match v {
            Val::Expr(e) => Obj::Expr(e),
            Val::Int(i) => Obj::Int(i),
            Val::Str(t) => Obj::str(&t),
            Val::Bool(b) => Obj::Bool(b),
            Val::None => Obj::None,
            Val::Class(Pattern::Undef(f)) => Obj::UndefFunction(f),
            Val::Class(Pattern::Class(c)) => {
                let name = CLASSES[c as usize].name;
                // (a base class that `from sympy import *` does not give)
                namespace::default_global_obj(name)
                    .unwrap_or_else(|| dispatch::object(CLASSES[c as usize].path, true))
            }
            Val::Class(_) | Val::Property(_) => not_ported("a class or function as a value"),
            Val::Tuple(items) => Obj::tuple(items.into_iter().map(|x| self.object(x)).collect()),
            Val::Obj(o) => o,
            Val::List(items) => Obj::list(items.into_iter().map(|x| self.object(x)).collect()),
        }
    }

    /// `New_(...)`, `Ref_(...)`, `Shared_(...)`, `Class_(...)`,
    /// `PyFunc_(...)`, `PyClass_(...)` or `Closure_(...)`, after the name. An
    /// object must exist before its attributes are read, since they can refer
    /// to it.
    fn numbered(&mut self, name: &str) -> Obj {
        self.expect(b'(');
        let n = self
            .int()
            .as_i64()
            .and_then(|n| u64::try_from(n).ok())
            .unwrap_or_else(|| self.fail("an object's number"));
        let known = instance::decoded(n);
        if name == "Ref_" {
            self.expect(b')');
            return known
                .or_else(|| self.later_object(n))
                .or_else(|| self.make_early(n))
                .unwrap_or_else(|| self.fail("a number without an object"));
        }
        self.expect(b',');
        // (what is read now can refer to an object that needs it to be made)
        self.unmade.push((n, usize::MAX));
        let out = match name {
            "Shared_" => {
                let o = match self.peek() {
                    Some(b'[') => Obj::list(vec![]),
                    Some(b'{') => Obj::dict(vec![]),
                    _ => {
                        let v = self.value();
                        let o = self.object(v);
                        self.expect(b')');
                        instance::set_decoded(n, o.clone());
                        self.unmade.pop();
                        return known.unwrap_or(o);
                    }
                };
                if known.is_none() {
                    instance::set_decoded(n, o.clone());
                }
                match &o {
                    Obj::List(_) => self.list_items(&o),
                    _ => self.dict_items(&o),
                }
                o
            }
            "Class_" => {
                let class = self.string();
                self.expect(b',');
                let Val::Tuple(bases) = self.value() else {
                    self.fail("a tuple of bases")
                };
                let bases: Vec<String> = bases
                    .into_iter()
                    .map(|b| match b {
                        Val::Str(b) => b,
                        _ => self.fail("a class's name"),
                    })
                    .collect();
                self.expect(b',');
                let made = instance::made_class(&class, &bases);
                let o = Obj::MadeClass(made.clone());
                if known.is_none() {
                    instance::set_decoded(n, o.clone());
                }
                for (k, v) in self.attributes() {
                    made.attributes.borrow_mut().push((k, v));
                }
                o
            }
            "PyFunc_" => self.py_function(n, known.is_none()),
            "PyClass_" => self.py_class(n, known.is_none()),
            "Closure_" => self.closure(n, known.is_none()),
            _ => match self.new_object(n, known.is_none()) {
                Obj::Inst(i) if crate::parsing::domainmatrix::is_class(i.path()) => {
                    let made = crate::parsing::domainmatrix::from_instance(&i);
                    if known.is_none() {
                        instance::set_decoded(n, made.clone());
                    }
                    made
                }
                Obj::Inst(i) if crate::parsing::numberfields::is_class(i.path()) => {
                    let made = crate::parsing::numberfields::from_instance(&i);
                    if known.is_none() {
                        instance::set_decoded(n, made.clone());
                    }
                    made
                }
                Obj::Inst(i) if i.is(routes_puiseux::POLY) => {
                    let made = routes_puiseux::from_attributes(&i.attributes());
                    instance::set_decoded(n, made.clone());
                    made
                }
                Obj::Inst(i) if routes_agca::is_class(i.path()) => {
                    let made = routes_agca::from_instance(&i);
                    instance::complete(|o| routes_agca::completed(o, &i, &made));
                    if known.is_none() {
                        instance::set_decoded(n, made.clone());
                    }
                    made
                }
                o => o,
            },
        };
        self.unmade.pop();
        self.expect(b')');
        known.unwrap_or(out)
    }

    /// `PyFunc_`'s source, names and default values.
    fn py_function(&mut self, n: u64, first: bool) -> Obj {
        let source = self.string();
        self.expect(b',');
        let f = pyrun::function(&source, vec![]);
        if first {
            instance::set_decoded(n, Obj::Lambda(f.clone()));
        }
        f.capture(self.attributes());
        if self.eat(b',') {
            let v = self.value();
            let Obj::Tuple(defaults) = self.object(v) else {
                self.fail("the default values")
            };
            *f.defaults.borrow_mut() = defaults.to_vec();
        }
        if self.eat(b',') {
            *f.keyword_defaults.borrow_mut() = self.attributes();
        }
        if self.eat(b',') {
            f.capture(vec![(
                "builtins".to_string(),
                dispatch::object("builtins", false),
            )]);
            f.set_attribute("__doc__", Obj::str(&self.string()));
        }
        Obj::Lambda(f)
    }

    /// `PyClass_`'s source and names.
    fn py_class(&mut self, n: u64, first: bool) -> Obj {
        let source = self.string();
        self.expect(b',');
        let early = self.attributes();
        let c = pyrun::classes::class(&source, early);
        let o = pyrun::classes::object(&c);
        if first {
            instance::set_decoded(n, o.clone());
        }
        self.expect(b',');
        c.add_later(self.attributes());
        o
    }

    /// `Closure_`'s place in SymPy's source and what it captured.
    fn closure(&mut self, n: u64, first: bool) -> Obj {
        let module = self.string();
        self.expect(b',');
        let name = self.string();
        self.expect(b',');
        // (which of the function objects made there it is)
        let index = self.int().as_i64().unwrap_or(-1);
        self.expect(b',');
        let native =
            pyrun::Native::is_returned(&module, &name) || pyrun::is_inner(&module, &name, index);
        if !native && (name.contains('<') || strategies::shared(&module, &name, 0).is_some()) {
            let o = strategies::shared(&module, &name, index)
                .unwrap_or_else(|| pyrun::Closure::object(&module, &name, index, vec![]));
            // (it may refer to itself)
            if first {
                instance::set_decoded(n, o.clone());
            }
            let mut captured = self.attributes();
            if self.eat(b',') {
                let defaults = self.value();
                let defaults = self.object(defaults);
                captured.push((pyrun::Closure::DEFAULTS.to_string(), defaults));
            }
            if let Obj::Run(p) = &o
                && let pyrun::PyObj::Closure(f) = &**p
                && !captured.is_empty()
            {
                *f.captured.borrow_mut() = captured;
            }
            while self.eat(b',') {
                self.value();
            }
            return o;
        }
        let captured = self.attributes();
        while self.eat(b',') {
            self.value();
        }
        let known = pyrun::Native::by_place(&module, &name, &captured).or_else(|| {
            if captured.is_empty()
                && name == "<lambda>"
                && let Some(f) = pyrun::Native::lambda(&module, index)
            {
                return Some(f);
            }
            pyrun::inner(&module, &name, index, captured.clone())
        });
        if let Some(o) = known {
            if first {
                instance::set_decoded(n, o.clone());
            }
            return o;
        }
        if !captured.is_empty() || name.contains('<') {
            not_ported(format!("the function {name} that {module} made"));
        }
        // a function of a module
        let o = pyrun::Native::named(&module, &name)
            .unwrap_or_else(|| dispatch::object(&format!("{module}.{name}"), false));
        if first {
            instance::set_decoded(n, o.clone());
        }
        o
    }

    /// `{'name': value, ...}`.
    fn attributes(&mut self) -> Vec<(String, Obj)> {
        let mut out = Vec::new();
        self.expect(b'{');
        while !self.eat(b'}') {
            let k = self.string();
            self.expect(b':');
            let v = self.value();
            let v = self.object(v);
            out.push((k, v));
            self.eat(b',');
        }
        out
    }

    /// `New_`'s args and state of a PermutationGroup.
    fn permutation_group(&mut self, n: u64, first: bool) -> Obj {
        self.expect(b',');
        let args = self.value();
        let Obj::Tuple(args) = self.object(args) else {
            self.fail("the args of a group")
        };
        self.expect(b',');
        self.unmade.push((n, self.pos));
        let state = self.attributes();
        self.unmade.pop();
        let g = objects::groups::with_state(args.to_vec(), &state);
        if first {
            instance::set_decoded(n, g.clone());
        }
        g
    }

    /// `New_`'s class, base and attributes.
    fn new_object(&mut self, n: u64, first: bool) -> Obj {
        let class = match self.peek() {
            Some(b'\'') => {
                let path = self.string();
                match instance::class_row(&path) {
                    Some(row) => ObjClass::Known(row),
                    None if path == objects::groups::GROUP => {
                        return self.permutation_group(n, first);
                    }
                    None if crate::parsing::objects::known(&path)
                        || path == objects::OPTIONS
                        || path == "builtins.object"
                        || crate::parsing::domainmatrix::is_class(&path)
                        || crate::parsing::matobj::is_other_domain(&path)
                        || path == array::PATH
                        || crate::parsing::numberfields::is_class(&path)
                        || path == routes_puiseux::POLY
                        || path == "sympy.tensor.tensor._IndexStructure"
                        || routes_agca::is_class(&path) =>
                    {
                        ObjClass::of_path(&path)
                    }
                    None if path.starts_with("sympy.diffgeom.") => {
                        self.unmade.push((n, usize::MAX));
                        let e = self.diffgeom_object(n, &path);
                        self.unmade.pop();
                        return Obj::Expr(e);
                    }
                    None => {
                        // a Basic that its args do not rebuild
                        self.expect(b',');
                        let Val::Tuple(args) = self.value() else {
                            not_ported(format!("objects of {path}"))
                        };
                        let args = args
                            .into_iter()
                            .map(|a| match self.object(a) {
                                Obj::Expr(e) => e,
                                Obj::None => Expr::py_none(),
                                o => node_or_tuple(&o).unwrap_or_else(|| {
                                    not_ported(format!("{o:?} among the args of an expression"))
                                }),
                            })
                            .collect();
                        self.expect(b',');
                        if path == "sympy.tensor.tensor.TensorIndexType" {
                            // (its metric and delta, which refer to it, follow
                            // from its args)
                            let e = crate::construct::with_state(&path, args, &[]);
                            if first {
                                instance::set_decoded(n, Obj::Expr(e.clone()));
                            }
                            crate::tensor::tensor::set_autogenerated(&e, &self.attributes());
                            return Obj::Expr(e);
                        }
                        let whole = self.src.starts_with(format!("New_({n},").as_bytes());
                        if whole && path == "sympy.combinatorics.permutations.Permutation" {
                            // (its `_rank`, `_cyclic_form`, ... may be asked for)
                            not_ported("a Permutation with what it has worked out");
                        }
                        let coordinate = path == "sympy.physics.vector.frame.CoordinateSym";
                        if coordinate {
                            self.unmade.push((n, self.pos));
                        }
                        let attrs = self.attributes();
                        if coordinate {
                            self.unmade.pop();
                        }
                        if let Some(e) = instance::decoded(n).filter(|_| first) {
                            return e; // made early
                        }
                        let e = crate::construct::with_state(&path, args, &attrs);
                        if first {
                            instance::set_decoded(n, Obj::Expr(e.clone()));
                        }
                        return Obj::Expr(e);
                    }
                }
            }
            _ => {
                self.unmade.push((n, self.pos));
                let v = self.value();
                self.unmade.pop();
                ObjClass::of_object(&self.object(v)).unwrap_or_else(|| self.fail("a class"))
            }
        };
        // (a class's attributes can hold an object of the class itself)
        if let Some(o) = instance::decoded(n).filter(|_| first) {
            return self.skip_state(o);
        }
        self.expect(b',');
        // lists and dicts are filled later, like the attributes
        let base = match self.peek() {
            Some(b'[') => Obj::list(vec![]),
            Some(b'{') => Obj::dict(vec![]),
            _ => {
                let v = self.value();
                self.object(v)
            }
        };
        if let ObjClass::Python(c) = &class
            && pyrun::class_nodes::base(c).is_some()
        {
            // (`hilbert_space` and `nargs` follow from the class and args)
            self.expect(b',');
            self.attributes();
            let args = crate::parsing::dispatch::iterate(&base);
            let args = args
                .into_iter()
                .map(|a| match a {
                    Obj::Expr(e) => e,
                    o => not_ported(format!("{o:?} among the args of an expression")),
                })
                .collect();
            let e = Obj::Expr(pyrun::class_nodes::node(c, args));
            if first {
                instance::set_decoded(n, e.clone());
            }
            return e;
        }
        let inst = Inst::of_class(class, base.clone());
        if first {
            instance::set_decoded(n, Obj::Inst(inst.clone()));
        }
        match &base {
            Obj::List(l) if l.borrow().is_empty() => self.list_items(&base),
            Obj::Dict(d) if d.borrow().is_empty() => self.dict_items(&base),
            _ => {}
        }
        self.expect(b',');
        for (k, v) in self.attributes() {
            inst.set(&k, v);
        }
        Obj::Inst(inst)
    }

    /// Reads past a base and attributes that are known already.
    fn skip_state(&mut self, known: Obj) -> Obj {
        self.expect(b',');
        self.value();
        self.expect(b',');
        for (k, v) in self.attributes() {
            if let Obj::Inst(i) = &known {
                i.set(&k, v);
            }
        }
        known
    }

    /// Makes an object that its own class refers to, from the base that its
    /// text gives after the class.
    fn make_early(&mut self, n: u64) -> Option<Obj> {
        let (_, start) = *self.unmade.iter().rfind(|(m, _)| *m == n)?;
        if start == usize::MAX {
            not_ported("an object that its own attributes refer to");
        }
        let back = std::mem::replace(&mut self.pos, start);
        if self.peek() == Some(b'{') {
            let e = self.coordinate_early();
            self.pos = back;
            instance::set_decoded(n, Obj::Expr(e.clone()));
            return Some(Obj::Expr(e));
        }
        // Class_(2, ...): made already, since its attributes are being read
        let class = self.ident();
        self.expect(b'(');
        let number = self.int().as_i64().and_then(|n| u64::try_from(n).ok());
        let made = number.and_then(instance::decoded);
        let Some(made) = made.as_ref().and_then(ObjClass::of_object) else {
            self.fail(&format!("the class {class}"))
        };
        self.skip_to_close();
        self.expect(b',');
        let base = self.value();
        let base = self.object(base);
        self.pos = back;
        let o = Obj::Inst(Inst::of_class(made, base));
        instance::set_decoded(n, o.clone());
        Some(o)
    }

    /// Reads past the bracket that closes the one just read.
    fn skip_to_close(&mut self) {
        let mut open = 1;
        while open > 0 {
            match self.src.get(self.pos) {
                Some(b'(' | b'[' | b'{') => open += 1,
                Some(b')' | b']' | b'}') => open -= 1,
                Some(b'\'' | b'"') => {
                    self.string();
                    continue;
                }
                None => self.fail("an open bracket"),
                _ => {}
            }
            self.pos += 1;
        }
    }

    /// A `CoordinateSym` whose frame's attributes, which hold it, are being
    /// read: from its own attributes `{'name': ..., '_id': (New_(2, ...), 0, )}`.
    fn coordinate_early(&mut self) -> Expr {
        self.expect(b'{');
        let mut attrs = Vec::new();
        loop {
            let k = self.string();
            self.expect(b':');
            if k == "_id" {
                break;
            }
            let v = self.value();
            attrs.push((k, self.object(v)));
            self.expect(b',');
        }
        self.expect(b'(');
        self.ident();
        self.expect(b'(');
        let frame = self.int().as_i64().and_then(|n| u64::try_from(n).ok());
        let Some(frame) = frame.and_then(instance::decoded) else {
            self.fail("the frame of a coordinate")
        };
        self.skip_to_close();
        self.expect(b',');
        let index = Obj::Int(self.int());
        attrs.push(("_id".to_string(), Obj::tuple(vec![frame, index])));
        let path = "sympy.physics.vector.frame.CoordinateSym";
        crate::construct::with_state(path, vec![], &attrs)
    }

    /// `(arg, ...), {'attribute': value, ...}` of an object of
    /// `sympy.diffgeom`, after its class: only some of its attributes are
    /// read, as they can refer to the object itself.
    fn diffgeom_object(&mut self, number: u64, path: &str) -> Expr {
        let Some(cls) = class_by_path(path) else {
            not_ported(format!("class {path} in an encoded expression"))
        };
        self.expect(b',');
        let Val::Tuple(args) = self.value() else {
            self.fail("expected the args of an object")
        };
        let args = args.into_iter().map(|val| Arg { key: None, val });
        let args = self.exprs(args.collect());
        let mut attributes = Vec::new();
        self.expect(b',');
        self.expect(b'{');
        while !self.eat(b'}') {
            let name = self.string();
            self.expect(b':');
            attributes.push((name, self.pos));
            self.skip_value();
            if !self.eat(b',') {
                self.expect(b'}');
                break;
            }
        }
        let e = if cls == C::CoordinateSymbol {
            self.coordinate_symbol(&attributes)
        } else {
            let e = crate::construct::raw(cls, args);
            // R2, its patch and the systems of sympy.diffgeom.rn
            let vector = |(name, _): &(String, usize)| name.starts_with("e_");
            match attributes.iter().any(vector) && !ARGS_ONLY.get() {
                true => crate::diffgeom::rn::flag(&e),
                false => e,
            }
        };
        instance::set_decoded(number, Obj::Expr(e.clone()));
        e
    }

    /// A `CoordinateSymbol` from where the values of its attributes are.
    fn coordinate_symbol(&mut self, attributes: &[(String, usize)]) -> Expr {
        let end = self.pos;
        let place = |name: &str| match attributes.iter().find(|(n, _)| n == name) {
            Some((_, at)) => *at,
            None => not_ported(format!("a CoordinateSymbol without {name}")),
        };
        self.pos = place("coord_sys");
        let sys = self.expr();
        self.pos = place("index");
        let index = self.int().as_i64().unwrap_or_else(|| self.fail("index"));
        self.pos = place("_assumptions_orig");
        self.expect(b'{');
        let mut facts = Vec::new();
        while !self.eat(b'}') {
            let f = AssumptionKey::new(&self.string());
            self.expect(b':');
            match self.value() {
                Val::Bool(b) => facts.push((f, b)),
                _ => self.fail("expected True or False"),
            }
            if !self.eat(b',') {
                self.expect(b'}');
                break;
            }
        }
        self.pos = end;
        let name = crate::diffgeom::symbol_name(&sys, &Expr::integer(index)).to_string();
        symbol::coordinate_symbol(&name, &facts, (sys, index))
    }

    /// The object of `sympy.diffgeom` that `Ref_(number)` stands for, written
    /// elsewhere in the text.
    fn later_object(&mut self, number: u64) -> Option<Obj> {
        let start = format!("New_({number}, 'sympy.diffgeom.");
        let at = self
            .src
            .windows(start.len())
            .position(|w| w == start.as_bytes())?;
        let save = std::mem::replace(&mut self.pos, at);
        let e = self.expr();
        self.pos = save;
        Some(Obj::Expr(e))
    }

    /// Goes past a value without reading it.
    fn skip_value(&mut self) {
        let mut depth = 0;
        loop {
            match self.peek() {
                None => self.fail("unterminated value"),
                Some(b'\'' | b'"') => {
                    self.string();
                }
                Some(b',' | b'}' | b')' | b']') if depth == 0 => return,
                Some(c) => {
                    match c {
                        b'(' | b'[' | b'{' => depth += 1,
                        b')' | b']' | b'}' => depth -= 1,
                        _ => {}
                    }
                    self.pos += 1;
                }
            }
        }
    }

    /// `ImmutableDenseNDimArray((item, ...), (length, ...))`, or
    /// `ImmutableSparseNDimArray({place: item, ...}, (length, ...))`.
    fn array(&self, class: Class, args: Vec<Arg>) -> NDimArray {
        let mut args = args.into_iter().map(|a| a.val);
        let (Some(items), Some(Val::Tuple(shape)), None) = (args.next(), args.next(), args.next())
        else {
            self.fail("(items), (shape)");
        };
        let obj = |v: Val| match v {
            Val::Expr(e) => Obj::Expr(e),
            Val::Int(i) => Obj::Int(i),
            _ => not_ported("this Python object as an item of an array"),
        };
        let items = match items {
            Val::Tuple(items) => Obj::list(items.into_iter().map(obj).collect()),
            Val::Obj(dict @ Obj::Dict(_)) => dict,
            _ => self.fail("the items of an array"),
        };
        let shape = Obj::tuple(shape.into_iter().map(obj).collect());
        NDimArray::new(class, Some(&items), Some(&shape))
    }

    /// The matrix `name(rows, cols, (entries, ))`.
    fn matrix(&self, name: &str, args: Vec<Arg>) -> crate::matrices::Mat {
        let cls = crate::matrices::MatClass::from_name(name)
            .unwrap_or_else(|| not_ported(format!("class {name} in an encoded expression")));
        let vals: Vec<Val> = args.into_iter().map(|a| a.val).collect();
        let Ok([Val::Int(r), Val::Int(c), Val::Tuple(items)]) = <[Val; 3]>::try_from(vals) else {
            self.fail("Matrix(rows, cols, (entries))")
        };
        let size = |n: Int| n.as_usize().unwrap_or_else(|| self.fail("a size"));
        let (r, c) = (size(r), size(c));
        let flat: Vec<Expr> = items
            .into_iter()
            .map(|v| match v {
                Val::Expr(e) => e,
                Val::Obj(o) => pyrun::nodes::node(&o)
                    .unwrap_or_else(|| not_ported("a matrix entry that is no SymPy object")),
                _ => not_ported("a matrix entry that is no SymPy object"),
            })
            .collect();
        if flat.len() != r * c {
            self.fail("rows*cols entries");
        }
        crate::matrices::Mat::new(cls, r, c, flat)
    }

    /// A node of a class written with its module: args, then what
    /// `_Printer._generic` of `oracle/suite/codec.py` adds.
    fn area_node(&self, cls: C, args: Vec<Arg>) -> Expr {
        // String('text') and literal_dp('1.0', precision=53) of
        // sympy.codegen
        match args.as_slice() {
            [
                Arg {
                    key: None,
                    val: Val::Str(t),
                },
            ] if crate::codegen::ast::is_token_class(cls) => {
                return crate::codegen::ast::string_node(cls, t);
            }
            [
                Arg {
                    key: None,
                    val: Val::Str(t),
                },
                Arg {
                    key: Some(k),
                    val: Val::Int(prec),
                },
            ] if k == "precision" && crate::codegen::fnodes::is_literal(cls) => {
                let prec = prec.as_i64().unwrap_or_else(|| self.fail("precision"));
                let x = numbers::float_from_str(t, None, Some(prec));
                return Expr::make(cls, x.data().clone(), vec![]);
            }
            _ => {}
        }
        let mut exprs = Vec::new();
        let mut strings = Vec::new();
        let mut keywords = Vec::new();
        for a in args {
            match (a.key, a.val) {
                (None, Val::Expr(e)) => exprs.push(e),
                (None, Val::None) => exprs.push(Expr::py_none()),
                (None, Val::Str(t)) => strings.push(AttrValue::Str(Arc::from(t.as_str()))),
                (Some(k), Val::Str(t)) if cls == C::Quantity => {
                    keywords.push((k, AttrValue::Str(Arc::from(t.as_str()))));
                }
                (Some(k), Val::Bool(b)) if cls == C::Quantity => {
                    keywords.push((k, AttrValue::from_obj(&Obj::Bool(b))));
                }
                (Some(k), Val::List(items)) => {
                    let items = items.into_iter().map(|v| match v {
                        Val::Str(t) => AttrValue::Str(Arc::from(t.as_str())),
                        _ => not_ported("a list that holds other than strings"),
                    });
                    keywords.push((k, AttrValue::List(items.collect())));
                }
                (Some(k), _) => not_ported(format!("an object written with {k}=")),
                _ => not_ported("a Python object among the args of an object"),
            }
        }
        if cls == C::Quantity && strings.is_empty() && !keywords.is_empty() {
            return crate::physics::units::quantities::quantity_with(exprs, &keywords);
        }
        let names: &[&'static str] = match cls {
            C::BaseVector | C::BaseScalar => &["_pretty_form", "_latex_form"],
            C::CoordSys3D => &[],
            _ if strings.is_empty() && keywords.is_empty() => {
                return crate::construct::raw(cls, exprs);
            }
            _ => not_ported("a Python string among the args of an object"),
        };
        if names.len() != strings.len() {
            self.fail("the strings of this object");
        }
        let mut attrs: Vec<_> = names.iter().copied().zip(strings).collect();
        for (k, v) in keywords {
            attrs.push(match k.as_str() {
                "vector_names" => ("_vector_names", v),
                "variable_names" => ("_variable_names", v),
                _ => not_ported(format!("an object written with {k}=")),
            });
        }
        crate::vector::raw_with_attrs(cls, exprs, attrs)
    }

    fn exprs(&self, args: Vec<Arg>) -> Vec<Expr> {
        args.into_iter()
            .map(|a| match a {
                Arg {
                    key: None,
                    val: Val::Expr(e),
                } => e,
                Arg {
                    key: None,
                    val: Val::Str(_),
                } => not_ported("a Python string among the args of an object"),
                Arg { key: Some(k), .. } => not_ported(format!("an object written with {k}=")),
                Arg {
                    val: Val::Obj(o), ..
                } => node_or_tuple(&o).unwrap_or_else(|| {
                    not_ported(format!("{o:?} among the args of an expression"))
                }),
                _ => self.fail("expected an expression argument"),
            })
            .collect()
    }

    /// The undefined function `Function(*args)`.
    fn undefined(&self, args: &[Arg]) -> Arc<crate::expr::UndefData> {
        use crate::functions::application::{
            undefined_function_with, with_args, with_imp, with_methods,
        };
        let a = self.function_args(args);
        let f = undefined_function_with(&a.name, &a.facts, a.nargs);
        let f = match a.own_args {
            Some(args) => with_args(&f, args),
            None => f,
        };
        let f = match a.methods.is_empty() {
            true => f,
            false => with_methods(&f, a.methods),
        };
        match a.imp {
            Some(i) => with_imp(&f, i),
            None => f,
        }
    }

    /// `Function`'s `('name', _imp_=..., fact=bool, ..., nargs=...)`.
    fn function_args(&self, args: &[Arg]) -> FunctionArgs {
        use crate::functions::NargsArg;
        let Some(Arg {
            key: None,
            val: Val::Str(name),
        }) = args.first()
        else {
            self.fail("expected a name string")
        };
        let small = |i: &Int| i.as_i64().unwrap_or_else(|| self.fail("nargs"));
        let mut facts = Vec::new();
        let mut nargs = None;
        let mut imp = None;
        let mut own_args = None;
        let mut methods = Vec::new();
        for a in &args[1..] {
            match (a.key.as_deref(), &a.val) {
                (Some("nargs"), Val::None) => nargs = Some(NargsArg::None),
                (Some("nargs"), Val::Int(i)) => nargs = Some(NargsArg::Int(small(i))),
                (Some("nargs"), Val::Tuple(items)) => {
                    let v = items
                        .iter()
                        .map(|x| match x {
                            Val::Int(i) => small(i),
                            _ => self.fail("nargs=(int, ...)"),
                        })
                        .collect();
                    nargs = Some(NargsArg::Tuple(v));
                }
                (Some(k), Val::Bool(b)) => {
                    facts.push((AssumptionKey::new(k), *b));
                }
                (Some("_imp_"), Val::Obj(Obj::Run(o))) if let pyrun::PyObj::Static(f) = &**o => {
                    imp = Some(Imp::written(f.clone()));
                }
                (Some("args"), Val::Tuple(items)) => {
                    let one = |x: &Val| match x {
                        Val::Expr(e) => e.clone(),
                        _ => self.fail("args=(expression, ...)"),
                    };
                    own_args = Some(items.iter().map(one).collect());
                }
                (Some(k), Val::Obj(o)) if let Some(f) = ClassFunction::new(o) => {
                    methods.push((Arc::from(k), f));
                }
                (Some(k), _) => not_ported(format!("Function with the keyword {k}")),
                _ => self.fail("expected fact=True/False or nargs=..."),
            }
        }
        FunctionArgs {
            name: name.clone(),
            facts,
            nargs,
            imp,
            own_args,
            methods,
        }
    }

    /// `('name', fact=bool, ...)`, plus the integer keywords in `extra`.
    fn name_and_assumptions(&self, args: &[Arg], extra: &[&str]) -> NamedArgs {
        let Some(Arg {
            key: None,
            val: Val::Str(name),
        }) = args.first()
        else {
            self.fail("expected a name string")
        };
        let mut facts = Vec::new();
        let mut ints = Vec::new();
        for a in &args[1..] {
            match (&a.key, &a.val) {
                (Some(k), Val::Bool(b)) => {
                    facts.push((AssumptionKey::new(k), *b));
                }
                (Some(k), Val::Int(i)) if extra.contains(&k.as_str()) => {
                    ints.push((k.clone(), i.clone()));
                }
                _ => self.fail("expected fact=True/False"),
            }
        }
        (name.clone(), facts, ints)
    }

    /// `Wild('name', exclude=(...), properties=(...), fact=bool, ...)`.
    fn wild(&self, mut args: Vec<Arg>) -> Expr {
        let mut exclude = Vec::new();
        let mut properties = Vec::new();
        args.retain_mut(|a| {
            let items = match (a.key.as_deref(), &mut a.val) {
                (Some("exclude" | "properties"), Val::Tuple(items)) => std::mem::take(items),
                _ => return true,
            };
            for item in items {
                match item {
                    Val::Expr(e) => exclude.push(Pattern::Expr(e)),
                    Val::Class(c) => exclude.push(c),
                    Val::Property(p) => properties.push(p),
                    Val::Obj(Obj::Lambda(f)) if let pyrun::Origin::SymPy(f) = f.origin => {
                        let name = format!("{}.{}{}", f.module, f.name, f.index);
                        let p = wild_property(&name);
                        properties
                            .push(p.unwrap_or_else(|| not_ported(format!("a Wild with {name}"))));
                    }
                    Val::Obj(f) => properties.push(pyrun::nodes::property(&f)),
                    _ => self.fail("exclude=(expr or class, ...), properties=(prop_..., ...)"),
                }
            }
            false
        });
        let (name, facts, _) = self.name_and_assumptions(&args, &[]);
        symbol::wild_keys(&name, exclude, properties, &facts)
    }

    fn symbol(&self, cls: &str, args: &[Arg]) -> Expr {
        let (name, facts, ints) = self.name_and_assumptions(args, &["dummy_index"]);
        match cls {
            "Symbol" => symbol::symbol_keys(&name, &facts),
            "DeferredVector" => symbol::deferred_vector(&name, &facts),
            _ => {
                let [(_, index)] = ints.as_slice() else {
                    self.fail("Dummy needs dummy_index")
                };
                let index = index
                    .as_i64()
                    .and_then(|i| u64::try_from(i).ok())
                    .unwrap_or_else(|| self.fail("dummy_index"));
                symbol::dummy_keys(Some(&name), Some(index), &facts)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// encoding

thread_local! {
    /// Whether every attribute of an `AlgebraicNumber` is written that the
    /// text of its root and coefficients leaves out.
    static WHOLE_NUMBERS: Cell<bool> = const { Cell::new(false) };
}

/// The recorder writes the whole state of the `AlgebraicNumber`s for some of
/// the tests only (`strict` in oracle/suite/codec.py).
pub fn whole_numbers(on: bool) {
    WHOLE_NUMBERS.set(on);
}

fn write_algebraic_number(out: &mut String, e: &Expr) {
    let a = algebraicnumber::number(e)
        .unwrap_or_else(|| not_ported("the text of an AlgebraicNumber without attributes"));
    if WHOLE_NUMBERS.get() && !a.is_plain() {
        let node = |p: Option<&crate::polys::Poly>| p.map_or(Obj::None, |p| Obj::Expr(p.expr()));
        let attrs = [
            ("rep", Obj::Dmp(Rc::new(a.data.rep.clone()))),
            ("root", Obj::Expr(a.root().clone())),
            (
                "alias",
                a.alias().map_or(Obj::None, |x| Obj::Expr(x.clone())),
            ),
            ("minpoly", node(Some(&a.data.minpoly))),
            ("_own_minpoly", node(a.data.own_minpoly.get())),
        ];
        instance::write_expr_state(out, e.address(), e.info().path, e.args(), &attrs);
        return;
    }
    out.push_str("AlgebraicNumber(");
    write_expr(out, a.root());
    out.push_str(", [");
    for (i, c) in a.coeffs().iter().enumerate() {
        out.push_str(if i > 0 { ", " } else { "" });
        write_expr(out, c);
    }
    out.push_str("])");
}

fn write_expr(out: &mut String, e: &Expr) {
    if let Some(o) = crate::parsing::pyrun::nodes::object(e) {
        return instance::write(out, &o);
    }
    if let Some(c) = pyrun::class_nodes::class(e) {
        let attribute = match e.attr("hilbert_space") {
            None if crate::physics::quantum::is_quantum(e) => "hilbert_space",
            None => "nargs",
            Some(_) => not_ported("writing an object with another Hilbert space"),
        };
        let v = match attribute {
            "nargs" => {
                let n = Obj::Int(Int::from(e.args().len() as i64));
                crate::parsing::eval::call_global("FiniteSet", vec![n], vec![])
            }
            _ => Obj::Expr(crate::physics::quantum::qexpr::hilbert_space(e)),
        };
        let class = pyrun::classes::object(&c);
        instance::write_node(out, identity(e), &class, e.args(), &[(attribute, v)]);
        return;
    }
    let name = match e.cls() {
        C::Integer | C::Zero | C::One | C::NegativeOne => {
            out.push_str(&format!("Integer({})", e.p()));
            return;
        }
        C::Rational | C::Half => {
            out.push_str(&format!("Rational({}, {})", e.p(), e.q()));
            return;
        }
        C::Float => {
            let (m, prec) = e.as_float().expect("a Float");
            let digits = rsympy_mpf::to_str(m, rsympy_mpf::repr_dps(prec), true, None, None, false);
            out.push_str(&format!("Float('{digits}', precision={prec})"));
            return;
        }
        C::Infinity => "oo",
        C::NegativeInfinity => "-oo",
        C::ComplexInfinity => "zoo",
        C::NaN => "nan",
        C::ImaginaryUnit => "I",
        C::Exp1 => "E",
        C::Pi => "pi",
        C::BooleanTrue => "true",
        C::BooleanFalse => "false",
        C::CoordinateSymbol => {
            write_coordinate_symbol(out, e);
            return;
        }
        C::CategoryObject => {
            write_category_object(out, e);
            return;
        }
        C::Symbol | C::Dummy | C::Wild | C::DeferredVector | C::CoordinateSym | C::Pauli => {
            let d = e.symbol_data().expect("a symbol");
            if let Some(x) = &d.extra {
                write_symbol_state(out, e, d, x);
                return;
            }
            out.push_str(e.class_name());
            out.push('(');
            out.push_str(&crate::py::repr_str(&d.name));
            if let Some(w) = &d.wild {
                write_wild_data(out, w);
            }
            for (f, v) in &d.assumptions_orig {
                out.push_str(&format!(", {}={}", f.name(), py_bool(*v)));
            }
            if let Some(i) = d.dummy_index {
                out.push_str(&format!(", dummy_index={i}"));
            }
            out.push(')');
            return;
        }
        C::Str if e.is_py_none() => {
            out.push_str("None");
            return;
        }
        C::Str => {
            let name = e.name().expect("Str has a name");
            out.push_str(&format!("Str({})", crate::py::repr_str(name)));
            return;
        }
        C::Permutation => {
            let a = e.permutation().expect("a Permutation has its array form");
            out.push_str(&format!("Permutation({a:?}, {})", a.len()));
            return;
        }
        C::AppliedPermutation => {
            out.push_str("sympy.combinatorics.permutations.AppliedPermutation");
            write_args(out, e.args());
            return;
        }
        C::AppliedUndef if e.undef_data().is_none() => {
            out.push_str(e.info().path);
            write_args(out, e.args());
            return;
        }
        C::AppliedUndef => {
            let u = e.undef_data().expect("AppliedUndef has its function");
            write_undef(out, u);
            write_args(out, e.args());
            return;
        }
        C::WildFunction => {
            // ReprPrinter._print_WildFunction: "%s('%s')" % (cls, expr.name)
            use crate::expr::WildFunctionName as N;
            let d = e.wild_function_data().expect("a WildFunction");
            let name = match &d.name {
                N::Str(t) => t.to_string(),
                N::Expr(x) => x.to_string(),
                N::Unset => raise(
                    ErrorKind::AttributeError,
                    "'WildFunction' object has no attribute 'name'",
                ),
            };
            out.push_str(&format!("WildFunction('{name}')"));
            return;
        }
        C::ImmutableDenseNDimArray | C::ImmutableSparseNDimArray => {
            out.push_str(&encode_array(&NDimArray::of_expr(e).expect("an array")));
            return;
        }
        c if !CLASS_BY_NAME.contains_key(e.class_name()) || by_path_only(c) => {
            // (a QExpr's hilbert_space is a slot, which the recordings leave out)
            let attrs = e
                .attrs()
                .filter(|a| a.iter().any(|x| x.0 != "hilbert_space"));
            match attrs {
                // as the call that makes it
                Some(attrs) if e.is_cls(C::Quantity) => {
                    out.push_str(e.info().path);
                    out.push('(');
                    write_expr(out, e.arg(0));
                    out.push_str(", ");
                    write_expr(out, e.arg(1));
                    for (key, name) in [
                        ("latex_repr", "_latex_repr"),
                        ("pretty_unicode_repr", "_unicode_repr"),
                        ("pretty_ascii_repr", "_ascii_repr"),
                        ("mathml_presentation_repr", "_mathml_repr"),
                        ("is_prefixed", "_is_prefixed"),
                    ] {
                        let v = attrs
                            .iter()
                            .find(|(k, _)| *k == name)
                            .map(|(_, v)| v.to_obj());
                        if let Some(v) = v.filter(Obj::truthy) {
                            out.push_str(&format!(", {key}={}", instance::encode(&v)));
                        }
                    }
                    out.push(')');
                }
                Some(attrs)
                    if !matches!(
                        e.cls(),
                        // (what their text leaves out, the recordings do too)
                        C::BaseVector
                            | C::BaseScalar
                            | C::CoordSys3D
                            | C::VectorAdd
                            | C::VectorMul
                            | C::DyadicAdd
                            | C::DyadicMul
                            | C::Dimension
                            | C::PhysicalConstant
                            | C::Prefix
                            | C::IndexedIntegral
                            | C::ArrayComprehensionMap
                    ) =>
                {
                    // its args alone do not rebuild it
                    let attrs: Vec<(&str, Obj)> =
                        attrs.iter().map(|(k, v)| (*k, v.to_obj())).collect();
                    instance::write_expr_state(out, identity(e), e.info().path, e.args(), &attrs);
                }
                // (the recorder writes a node with its state if anything in it
                // needs that)
                _ if needs_state(e) => {
                    let attrs = state_of(e);
                    instance::write_expr_state(out, identity(e), e.info().path, e.args(), &attrs);
                }
                _ => write_area_node(out, e),
            }
            return;
        }
        C::AlgebraicNumber => {
            write_algebraic_number(out, e);
            return;
        }
        // (their args say nothing about `auto` and the order)
        C::RootSum
            if let Some(r) = crate::polys::rootoftools::RootSum::of(e).filter(|r| !r.auto) =>
        {
            let attrs = [
                ("poly", Obj::Expr(r.poly.expr())),
                ("fun", Obj::Expr(r.fun.clone())),
                ("auto", Obj::Bool(false)),
            ];
            instance::write_expr_state(out, identity(e), e.info().path, &[], &attrs);
            return;
        }
        C::GroebnerBasis
            if let Some(g) =
                crate::polys::groebner::GroebnerBasis::of(e).filter(|g| !g.rebuilds()) =>
        {
            let basis = g.basis.iter().map(|p| Obj::Expr(p.expr())).collect();
            let attrs = [
                ("_basis", Obj::tuple(basis)),
                ("_options", Obj::Options(Rc::new(g.opt.clone()))),
            ];
            instance::write_expr_state(out, identity(e), e.info().path, &[], &attrs);
            return;
        }
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            out.push_str(&encode_matrix(e.as_mat().expect("a matrix")));
            return;
        }
        C::IndexedBase if let Some(attrs) = crate::tensor::indexed::state(e) => {
            instance::write_expr_state(out, e.address(), e.info().path, e.args(), &attrs);
            return;
        }
        C::Poly | C::PurePoly => {
            polys::write_poly(out, e);
            return;
        }
        _ if !e.info().in_namespace => {
            out.push_str(e.info().path);
            write_args(out, e.args());
            return;
        }
        _ => e.class_name(),
    };
    out.push_str(name);
    // Atoms (EulerGamma, ...) and the singleton sets print bare;
    // everything else as a call, even with no args (`IdentityFunction()`).
    // (Indexed and IndexedBase say is_Atom, but have args.)
    if !(e.is_Atom()
        && e.args().is_empty()
        && !matches!(e.cls(), C::AtomBase | C::AtomicExpr | C::NumberSymbol)
        || number_set(e.cls()))
    {
        write_args(out, e.args());
    }
}

fn array_class(name: &str) -> Option<Class> {
    [
        Class::DENSE,
        Class::SPARSE,
        Class::MUTABLE_DENSE,
        Class::MUTABLE_SPARSE,
    ]
    .into_iter()
    .find(|c| c.name() == name)
}

/// The array, mutable or not, that `text` (see [`encode_array`]) encodes.
pub fn parse_array(text: &str) -> NDimArray {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        unmade: Vec::new(),
    };
    let name = p.ident();
    let class = array_class(&name).unwrap_or_else(|| p.fail("an array"));
    let args = p.args();
    p.array(class, args)
}

/// A sparse array with more places than this is written by the ones it holds
/// (`LARGE_ARRAY` of `oracle/suite/codec.py`).
const LARGE_ARRAY: i64 = 10_000;

/// The text of an array: `MutableDenseNDimArray((1, Symbol('x'), ), (2,))`,
/// or of a large sparse one: `MutableSparseNDimArray({5: 1}, (100000,))`.
pub fn encode_array(a: &NDimArray) -> String {
    let item = |out: &mut String, o: &Obj| match o {
        Obj::Expr(e) => write_expr(out, e),
        Obj::Int(i) => out.push_str(&i.to_string()),
        o => not_ported(format!("the item {o:?} of an array")),
    };
    let mut out = format!("{}(", a.class().name());
    match a.sparse_items().filter(|_| a.len() > LARGE_ARRAY) {
        Some(held) => {
            out.push('{');
            for (n, (i, o)) in held.iter().enumerate() {
                out.push_str(if n > 0 { ", " } else { "" });
                out.push_str(&format!("{i}: "));
                item(&mut out, o);
            }
            out.push('}');
        }
        None => {
            out.push('(');
            for o in a.values() {
                item(&mut out, &o);
                out.push_str(", ");
            }
            out.push(')');
        }
    }
    out.push_str(", ");
    out.push_str(&crate::tensor::array::tuple_text(&a.dims()));
    out.push(')');
    out
}

/// The attributes of a Symbol, as its `__getstate__` has them.
pub(crate) fn symbol_state(d: &crate::expr::SymbolData) -> Vec<(&'static str, Obj)> {
    let py = |v: bool| Obj::Bool(v);
    let orig = d
        .assumptions_orig
        .iter()
        .map(|(f, v)| (Obj::str(f.name()), py(*v)))
        .collect();
    // sorted(assumptions.items()) without the ones that are None
    let all = d
        .assumptions0_items()
        .into_iter()
        .map(|(k, v)| Obj::tuple(vec![Obj::str(k), py(v)]))
        .collect();
    vec![
        ("name", Obj::str(&d.name)),
        ("_assumptions_orig", Obj::dict(orig)),
        ("_assumptions0", Obj::tuple(all)),
    ]
}

/// A symbol of a subclass with attributes of its own: `New_(...)`.
fn write_symbol_state(
    out: &mut String,
    e: &Expr,
    d: &crate::expr::SymbolData,
    extra: &crate::expr::SymbolExtra,
) {
    use crate::expr::SymbolExtra as X;
    let mut attrs = symbol_state(d);
    let path = match extra {
        X::Coordinate { frame, index } => {
            let id = vec![instance::obj_by_id(*frame), instance::int(*index)];
            attrs.push(("_id", Obj::tuple(id)));
            "sympy.physics.vector.frame.CoordinateSym"
        }
        X::Pauli { i, label } => {
            attrs.push(("i", instance::int(*i)));
            attrs.push(("label", Obj::str(label)));
            "sympy.physics.paulialgebra.Pauli"
        }
        X::System { .. } => unreachable!("written by write_diffgeom"),
        X::Python(_) => unreachable!("written as the object that it stands for"),
    };
    instance::write_expr_state(out, identity(e), path, &[], &attrs);
}

/// What tells the node apart from others: in texts that are compared, only
/// what it holds.
fn identity(e: &Expr) -> usize {
    match polys::by_value() {
        true => e.hash_value() as usize,
        false => e.address(),
    }
}

/// The slots of a node that the recorder writes with its state.
fn state_of(e: &Expr) -> Vec<(&'static str, Obj)> {
    use crate::physics::quantum;
    if e.is_cls(C::OracleGateFunction) {
        return vec![("function", quantum::grover::function_of(e))];
    }
    if quantum::is_quantum(e) && quantum::is_qexpr(e) {
        let space = quantum::qexpr::hilbert_space(e);
        return vec![("hilbert_space", Obj::Expr(space))];
    }
    vec![]
}

/// The recorder's `needs_state`: whether the args of `e`, or of something in
/// it, do not rebuild it.
fn needs_state(e: &Expr) -> bool {
    if matches!(
        e.data(),
        crate::expr::Data::Class(_) | crate::expr::Data::Function(_)
    ) {
        return true;
    }
    // (what their text leaves out, the recordings do too)
    let silent = matches!(
        e.cls(),
        C::BaseVector
            | C::BaseScalar
            | C::CoordSys3D
            | C::VectorAdd
            | C::VectorMul
            | C::DyadicAdd
            | C::DyadicMul
            | C::Dimension
            | C::PhysicalConstant
            | C::Prefix
            | C::Dict
            | C::IndexedIntegral
            | C::ArrayComprehensionMap
    );
    let attrs = e
        .attrs()
        .is_some_and(|a| a.iter().any(|x| x.0 != "hilbert_space"));
    !e.is_cls(C::CoordinateSymbol) && e.symbol_data().is_some_and(|d| d.extra.is_some())
        // (a number that is not equal to what its text makes)
        || WHOLE_NUMBERS.get()
            && algebraicnumber::number(e)
                .is_some_and(|a| a.alias().is_some() || e.arg(1).args() != a.coeffs())
        || e.python().is_some()
        || attrs && !silent
        || matches!(
            e.cls(),
            C::CoordinateSym | C::Pauli | C::OracleGateFunction | C::CategoryObject
        )
        // (the constructor's fourth parameter is `w`, the fourth arg is `n`)
        || e.is_cls(C::BeamParameter) && *e.arg(3) != crate::numbers::s::one()
        || e.args().iter().any(needs_state)
}

/// The inverse of `Parser::area_node`.
fn write_area_node(out: &mut String, e: &Expr) {
    let plain = e
        .attrs()
        .is_none_or(|a| a.iter().all(|x| x.0 == "hilbert_space"));
    if plain && e.args().iter().any(needs_state) {
        // the recorder's rule: no constructor text gives an equal object
        instance::write_expr_state(out, identity(e), e.info().path, e.args(), &state_of(e));
        return;
    }
    if !crate::vector::given_by_args(e) {
        // (codec.py writes `New_(...)`)
        not_ported("encoding an object that its args do not give back");
    }
    out.push_str(e.info().path);
    out.push('(');
    if crate::codegen::ast::is_string(e) {
        out.push_str(&crate::py::repr_str(crate::codegen::ast::text(e)));
        out.push(')');
        return;
    }
    if let Some((m, prec)) = e.as_float() {
        let digits = rsympy_mpf::to_str(m, rsympy_mpf::repr_dps(prec), true, None, None, false);
        out.push_str(&format!("'{digits}', precision={prec})"));
        return;
    }
    let mut items: Vec<String> = e.args().iter().map(encode).collect();
    for name in ["_pretty_form", "_latex_form"] {
        if let Some(t) = e.attr_str(name) {
            items.push(crate::py::repr_str(t));
        }
    }
    let names = |v: &AttrValue| match v {
        AttrValue::List(v) => v
            .iter()
            .map(|s| match s {
                AttrValue::Str(s) => Some(s.to_string()),
                _ => None,
            })
            .collect::<Option<Vec<String>>>(),
        _ => None,
    };
    if e.is_cls(C::CoordSys3D) {
        const VARIABLES: [[&str; 3]; 4] = [
            ["x", "y", "z"],
            ["r", "theta", "phi"],
            ["r", "theta", "z"],
            ["x1", "x2", "x3"],
        ];
        let text = |v: &[String]| {
            let v: Vec<String> = v.iter().map(|s| crate::py::repr_str(s)).collect();
            format!("[{}]", v.join(", "))
        };
        if let Some(v) = e.attr("_vector_names").and_then(names)
            && v != ["i", "j", "k"]
        {
            items.push(format!("vector_names={}", text(&v)));
        }
        if let Some(v) = e.attr("_variable_names").and_then(names)
            && !(VARIABLES.iter().any(|k| v == *k)
                && (!e.arg(1).is_cls(C::Lambda) || v == VARIABLES[3]))
        {
            items.push(format!("variable_names={}", text(&v)));
        }
    }
    out.push_str(&items.join(", "));
    out.push(')');
}

/// A `sympy.categories.Object`: a Symbol without a constructor that takes its
/// name.
fn write_category_object(out: &mut String, e: &Expr) {
    let name = Obj::str(e.name().expect("a symbol"));
    let commutative = Obj::tuple(vec![Obj::str("commutative"), Obj::Bool(true)]);
    let attrs = [
        ("name", name),
        ("_assumptions_orig", Obj::dict(vec![])),
        ("_assumptions0", Obj::tuple(vec![commutative])),
    ];
    instance::write_expr_state(out, e.address(), e.info().path, &[], &attrs);
}

/// A `CoordinateSymbol` with what [`Parser::coordinate_symbol`] reads.
fn write_coordinate_symbol(out: &mut String, e: &Expr) {
    let d = e.symbol_data().expect("a CoordinateSymbol");
    let (sys, index) = crate::diffgeom::coords::system_and_index(e);
    let facts = (d.assumptions_orig.iter()).map(|(f, v)| (Obj::str(f.name()), Obj::Bool(*v)));
    let attrs = [
        ("name", Obj::str(&d.name)),
        ("_assumptions_orig", Obj::dict(facts.collect())),
        ("coord_sys", Obj::Expr(sys)),
        ("index", Obj::Int(index.into())),
    ];
    instance::write_expr_state(out, e.address(), e.info().path, &[], &attrs);
}

/// `Function('f', fact=bool, ...)`.
fn write_undef(out: &mut String, u: &crate::expr::UndefData) {
    out.push_str("Function(");
    out.push_str(&crate::py::repr_str(&u.name));
    if let Some(args) = &u.args {
        out.push_str(", args=(");
        for a in args {
            write_expr(out, a);
            out.push_str(", ");
        }
        out.push(')');
    }
    let plain = crate::functions::application::undefined_kwargs_repr(u);
    let mut keywords: Vec<(&str, Option<&ClassFunction>, &str)> = (plain.iter())
        .map(|(k, v)| (k.as_str(), None, v.as_str()))
        .collect();
    keywords.extend(u.methods.iter().map(|(k, f)| (&**k, Some(f), "")));
    keywords.in_order_by_key(|(k, ..)| *k);
    for (k, f, text) in keywords {
        out.push_str(&format!(", {k}={text}"));
        if let Some(f) = f {
            instance::write(out, &f.object());
        }
    }
    out.push(')');
}

/// `, exclude=(...), properties=(...)`, each only when not empty.
fn write_wild_data(out: &mut String, w: &WildData) {
    if !w.exclude.is_empty() {
        out.push_str(", exclude=(");
        for x in &w.exclude {
            match x {
                Pattern::Expr(e) => write_expr(out, e),
                Pattern::Class(c) => out.push_str(CLASSES[*c as usize].name),
                Pattern::Undef(u) => write_undef(out, u),
                Pattern::Tag(t) => out.push_str(&format!("{t:?}")),
                Pattern::Never | Pattern::Python(_) => out.push_str("Never"),
            }
            out.push_str(", ");
        }
        out.push(')');
    }
    if !w.properties.is_empty() {
        out.push_str(", properties=(");
        for p in &w.properties {
            match pyrun::nodes::property_function(p) {
                Some(f) => instance::write(out, &f),
                None => out.push_str(p.name()),
            }
            out.push_str(", ");
        }
        out.push(')');
    }
}

fn write_args(out: &mut String, args: &[Expr]) {
    out.push('(');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write_expr(out, a);
    }
    out.push(')');
}

fn py_bool(v: bool) -> &'static str {
    if v { "True" } else { "False" }
}

/// Numbers the objects written with their state (`New_(7, ...)`) from 1, in
/// the order they appear.
pub fn number_objects(text: &str) -> String {
    const MARKS: [&str; 7] = [
        "New_(",
        "Class_(",
        "Shared_(",
        "Ref_(",
        "PyFunc_(",
        "PyClass_(",
        "Closure_(",
    ];
    if !MARKS.iter().any(|m| text.contains(m)) {
        return text.to_string();
    }
    let mut seen: rsympy_num::HashMap<&str, usize> = Default::default();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find("_(") {
        let (head, tail) = rest.split_at(i + 2);
        out.push_str(head);
        rest = tail;
        if MARKS.iter().any(|m| head.ends_with(m)) && tail.starts_with(|c: char| c.is_ascii_digit())
        {
            let (n, after) = tail.split_at(
                tail.find(|c: char| !c.is_ascii_digit())
                    .unwrap_or(tail.len()),
            );
            let next = seen.len() + 1;
            out.push_str(&seen.entry(n).or_insert(next).to_string());
            rest = after;
        }
    }
    out.push_str(rest);
    out
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// Strings printed by SymPy 1.14's `srepr(e, order='none')`.
    static SAMPLES: &[&str] = &[
        "Integer(0)",
        "Integer(-1)",
        "Integer(123456789012345678901234567890)",
        "Rational(1, 2)",
        "Rational(-3, 7)",
        "Float('1.5', precision=53)",
        "Float('0.0999999999999999999999999999999951', precision=103)",
        "Float('0.0', precision=53)",
        "-oo",
        "zoo",
        "nan",
        "I",
        "pi",
        "EulerGamma",
        "Symbol('y', positive=True)",
        "Symbol('z', commutative=False)",
        "Symbol(\"it's\")",
        "Symbol('a\\\\b')",
        "Dummy('d', dummy_index=1708795)",
        "Wild('w')",
        "Function('f')(Symbol('x'))",
        "exp(Symbol('x'))",
        "Tuple(Integer(1), Symbol('x'))",
        "Str('s')",
        "Equality(Symbol('x'), Integer(1))",
        "Add(Symbol('x'), Integer(1))",
        "Mul(Integer(-1), Symbol('x'))",
        "Pow(Symbol('x'), Integer(2))",
        "Integral(Symbol('x'), Tuple(Symbol('x'), Integer(0), Integer(1)))",
        "Piecewise(ExprCondPair(Symbol('x'), StrictGreaterThan(Symbol('x'), Integer(0))), \
         ExprCondPair(Integer(0), true))",
        "Interval(Integer(0), Integer(1), false, false)",
        "EmptySet",
    ];

    pub(crate) fn round_trips() {
        for &s in SAMPLES {
            assert_eq!(encode(&parse(s)), s);
        }
    }

    pub(crate) fn builds_raw_nodes() {
        let e = parse("Add(Integer(1), Integer(1))");
        assert!(e.is_Add());
        assert_eq!(e.args().len(), 2);
        let m = parse("Mul(Symbol('A', commutative=False), Symbol('x'))");
        assert_eq!(m.is_commutative(), Some(false));
        assert_eq!(parse("Integer(1)").cls(), C::One);
        assert_eq!(parse("Rational(1, 2)").cls(), C::Half);
    }

    pub(crate) fn function_assumptions() {
        let e = parse("Function('g', real=True)(Symbol('x'))");
        assert_eq!(e.is_real(), Some(true));
        assert_eq!(e.is_commutative(), Some(true));
        // Same deduced kwargs, so the same class.
        assert_eq!(
            parse("Function('g', complex=True, real=True)(Symbol('x'))"),
            e
        );
        // An explicit commutative=True is kept in _kwargs, so SymPy's
        // Function('g', real=True) != Function('g', real=True, commutative=True).
        assert_ne!(
            parse("Function('g', commutative=True, real=True)(Symbol('x'))"),
            e
        );
        assert_eq!(
            encode(&e),
            "Function('g', complex=True, extended_real=True, finite=True, hermitian=True, \
             imaginary=False, infinite=False, real=True)(Symbol('x'))"
        );
    }
}
