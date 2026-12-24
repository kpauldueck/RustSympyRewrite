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

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, LazyLock, Mutex};

use rsympy_num::Int;

use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AttrValue, Data, Expr, WildData, WildProperty};
use crate::facts::Fact;
use crate::generated::{ALL_CLASSES, CLASSES, ClassId as C};
use crate::numbers::{self, s};
use crate::parsing::pyobj::Obj;
use crate::symbol;
use crate::tensor::array::{Class, NDimArray};

mod polys;
pub use polys::{domain_type, element_type, encode_obj, parse_obj, with_sorted_terms};

/// Parses the oracle's encoding of a SymPy object into a raw tree.
///
/// Raises `ValueError` for malformed text and `NotPortedYet` for classes
/// rsympy does not have yet.
pub fn parse(text: &str) -> Expr {
    parse_part(text, 0, text.len(), &mut HashMap::new())
}

/// The expression at `text[start..end]`, which names `objects` by their
/// numbers (`Ref_(7)`) and may add to them. An object of `sympy.diffgeom`
/// that it refers to may be written elsewhere in `text`.
pub(crate) fn parse_part(
    text: &str,
    start: usize,
    end: usize,
    objects: &mut HashMap<String, Expr>,
) -> Expr {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: start,
        objects: std::mem::take(objects),
    };
    let v = p.expr();
    if p.pos != end {
        p.skip_ws();
    }
    if p.pos != end {
        p.fail("trailing text");
    }
    *objects = p.objects;
    v
}

/// Parses `Function('f', ...)` on its own: the undefined function itself.
/// `None` if the text goes on, applying it.
pub fn parse_function(text: &str) -> Option<Arc<crate::expr::UndefData>> {
    let mut p = Parser {
        src: text.as_bytes(),
        pos: 0,
        objects: HashMap::new(),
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
        objects: HashMap::new(),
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
    let mut out = String::new();
    write_expr(&mut out, e);
    out
}

// ---------------------------------------------------------------------------
// parsing

static CLASS_BY_NAME: LazyLock<HashMap<&'static str, C>> = LazyLock::new(|| {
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

static CLASS_BY_PATH: LazyLock<HashMap<&'static str, C>> = LazyLock::new(|| {
    CLASSES
        .iter()
        .zip(ALL_CLASSES)
        .map(|(c, id)| (c.path, id))
        .collect()
});

/// The class whose `module.qualname` is `path`.
pub fn class_by_path(path: &str) -> Option<C> {
    CLASS_BY_PATH.get(path).copied()
}

/// A name, its `fact=bool` keywords and its integer keywords.
type NamedArgs = (String, Vec<(Fact, bool)>, Vec<(String, Int)>);

/// A `Function`'s name, its `fact=bool` keywords and its `nargs=`.
type FunctionArgs = (
    String,
    Vec<(Fact, bool)>,
    Option<crate::functions::NargsArg>,
);

/// A singleton written as its class name (`EmptySet`, `Catalan`), which is
/// the object, not the class.
fn constant(c: C) -> bool {
    matches!(
        c,
        C::EulerGamma | C::Catalan | C::GoldenRatio | C::TribonacciConstant
    ) || number_set(c)
}

/// A set that is a singleton and prints as its name.
fn number_set(c: C) -> bool {
    crate::sets::singleton(c).is_some()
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
    /// A Python list.
    List(Vec<Val>),
    /// A Python dict.
    Dict(Vec<(Val, Val)>),
}

/// `name` as the attribute names are kept: one copy for each.
fn attribute_name(name: &str) -> &'static str {
    static NAMES: LazyLock<Mutex<HashSet<&'static str>>> = LazyLock::new(Mutex::default);
    let mut names = NAMES.lock().expect("no panic while it is held");
    if let Some(n) = names.get(name) {
        return n;
    }
    let n: &'static str = Box::leak(name.to_string().into_boxed_str());
    names.insert(n);
    n
}

fn attr_value(v: Val) -> AttrValue {
    let all = |v: Vec<Val>| v.into_iter().map(attr_value).collect();
    match v {
        Val::Expr(e) => AttrValue::Expr(e),
        Val::Int(i) => AttrValue::Int(i),
        Val::Str(t) => AttrValue::Str(Arc::from(t.as_str())),
        Val::Bool(b) => AttrValue::Bool(b),
        Val::None => AttrValue::None,
        Val::Tuple(v) => AttrValue::Tuple(all(v)),
        Val::List(v) => AttrValue::List(all(v)),
        Val::Dict(d) => AttrValue::Dict(
            d.into_iter()
                .map(|(k, v)| (attr_value(k), attr_value(v)))
                .collect(),
        ),
        Val::Class(_) | Val::Property(_) => not_ported("a class as an attribute"),
    }
}

fn write_attr(out: &mut String, v: &AttrValue) {
    let mut all = |v: &[AttrValue], open: char, close: char| {
        out.push(open);
        for x in v {
            write_attr(out, x);
            out.push_str(", ");
        }
        out.push(close);
    };
    match v {
        AttrValue::None => out.push_str("None"),
        AttrValue::Bool(b) => out.push_str(py_bool(*b)),
        AttrValue::Int(i) => out.push_str(&i.to_string()),
        AttrValue::Str(t) => out.push_str(&crate::py::repr_str(t)),
        AttrValue::Expr(e) => write_expr(out, e),
        AttrValue::Tuple(v) => all(v, '(', ')'),
        AttrValue::List(v) => all(v, '[', ']'),
        AttrValue::Dict(d) => {
            out.push('{');
            for (k, v) in d {
                write_attr(out, k);
                out.push_str(": ");
                write_attr(out, v);
                out.push_str(", ");
            }
            out.push('}');
        }
    }
}

struct Arg {
    key: Option<String>,
    val: Val,
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    /// The objects written with a number, `New_(number, ...)`.
    objects: HashMap<String, Expr>,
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
        if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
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
                self.pos += 1;
                let mut items = Vec::new();
                while !self.eat(b'}') {
                    let k = self.value();
                    self.expect(b':');
                    items.push((k, self.value()));
                    if !self.eat(b',') {
                        self.expect(b'}');
                        break;
                    }
                }
                Val::Dict(items)
            }
            Some(b'\'' | b'"') => Val::Str(self.string()),
            Some(c) if c.is_ascii_digit() => Val::Int(self.int()),
            Some(b'-') if self.src.get(self.pos + 1).is_some_and(u8::is_ascii_digit) => {
                Val::Int(self.int())
            }
            _ => {
                let save = self.pos;
                if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
                    match self.ident().as_str() {
                        "True" => return Val::Bool(true),
                        "False" => return Val::Bool(false),
                        "None" => return Val::None,
                        "Function" => {
                            let args = self.args();
                            if self.peek() != Some(b'(') {
                                let (name, facts, nargs) = self.function_args(&args);
                                return Val::Class(Pattern::Undef(
                                    crate::functions::application::undefined_function(
                                        &name, &facts, nargs,
                                    ),
                                ));
                            }
                            self.pos = save;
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
                            self.pos = save;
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
            // sympy.physics.units.quantities.Quantity(...): a class outside
            // `from sympy import *` (oracle/suite/codec.py)
            let mut path = name;
            while self.eat(b'.') {
                path = format!("{path}.{}", self.ident());
            }
            name = path.rsplit('.').next().expect("a name").to_string();
            match class_by_path(&path) {
                Some(c) if c != C::AppliedUndef => {
                    if self.peek() != Some(b'(') {
                        not_ported(format!("the class {name} in an encoded expression"));
                    }
                    if CLASSES[c as usize].area {
                        let args = self.args();
                        return self.area_node(c, args);
                    }
                    if class_by_name(&name) != Some(c) {
                        let args = self.args();
                        return crate::construct::raw(c, self.exprs(args));
                    }
                }
                _ => not_ported(format!("class {name} in an encoded expression")),
            }
        }
        if self.peek() != Some(b'(') {
            if let Some(e) = class_by_name(&name).and_then(crate::sets::singleton) {
                return e;
            }
            not_ported(format!("the object {name} in an encoded expression"));
        }
        if name == "Permutation" {
            return self.permutation();
        }
        if name == "New_" {
            // New_(7, 'sympy.physics.vector.frame.ReferenceFrame', ...)
            let start = self.pos;
            self.expect(b'(');
            let number = self.int();
            self.expect(b',');
            let path = match self.peek() {
                Some(b'\'') => self.string(),
                _ => "an object of a class made at run time".to_string(),
            };
            let Some(cls) = class_by_path(&path).filter(|c| CLASSES[*c as usize].area) else {
                let class = path.rsplit('.').next().unwrap_or_default();
                not_ported(format!("class {class} in an encoded expression"));
            };
            if path.starts_with("sympy.diffgeom.") {
                self.pos = start;
                return self.diffgeom_object();
            }
            self.expect(b',');
            let args = self.value();
            self.expect(b',');
            let attributes = self.value();
            self.expect(b')');
            let e = self.object_with_state(cls, args, attributes);
            self.objects.insert(number.to_string(), e.clone());
            return e;
        }
        if name == "Ref_" {
            self.expect(b'(');
            let number = self.int().to_string();
            self.expect(b')');
            return match self.objects.get(&number) {
                Some(e) => e.clone(),
                None => self.later_object(&number),
            };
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
            "Symbol" | "Dummy" => self.symbol(&name, &args),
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
                let (fname, assumptions, nargs) = self.function_args(&args);
                let f =
                    crate::functions::application::undefined_function(&fname, &assumptions, nargs);
                let applied = self.args();
                let applied = self.exprs(applied);
                let kb = f.assumptions;
                Expr::make_with_kb(C::AppliedUndef, Data::Undef(f), applied, kb)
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
                crate::construct::raw(cls, args)
            }
        }
    }

    /// `(7, 'sympy.diffgeom.diffgeom.Manifold', (arg, ...), {'attribute':
    /// value, ...})`: only some of its attributes are read, as they can
    /// refer to the object itself.
    fn diffgeom_object(&mut self) -> Expr {
        self.expect(b'(');
        let id = self.int().to_string();
        self.expect(b',');
        let class = self.string();
        let cls = class_by_path(&class).expect("the caller knows it");
        self.expect(b',');
        let Val::Tuple(args) = self.value() else {
            self.fail("expected the args of an object")
        };
        let args = args.into_iter().map(|val| Arg { key: None, val });
        let args = self.exprs(args.collect());
        let mut attributes = Vec::new();
        if self.eat(b',') {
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
        }
        self.expect(b')');
        let e = if cls == C::CoordinateSymbol {
            self.coordinate_symbol(&attributes)
        } else {
            let e = crate::construct::raw(cls, args);
            // R2, its patch and the systems of sympy.diffgeom.rn
            let vector = |(name, _): &(String, usize)| name.starts_with("e_");
            match attributes.iter().any(vector) {
                true => crate::diffgeom::rn::flag(&e),
                false => e,
            }
        };
        self.objects.insert(id, e.clone());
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
            let f = fact(&self.string());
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
    fn later_object(&mut self, number: &str) -> Expr {
        let start = format!("New_({number}, 'sympy.diffgeom.");
        let Some(at) = self
            .src
            .windows(start.len())
            .position(|w| w == start.as_bytes())
        else {
            not_ported("an object that refers to itself")
        };
        let save = std::mem::replace(&mut self.pos, at + "New_".len());
        let e = self.diffgeom_object();
        self.pos = save;
        e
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

    /// `New_(number, class, args, attributes)`.
    fn object_with_state(&self, cls: C, args: Val, attributes: Val) -> Expr {
        let (Val::Tuple(args), Val::Dict(attributes)) = (args, attributes) else {
            self.fail("New_(number, class, (args), {attributes})");
        };
        let args = args.into_iter().map(|a| match a {
            Val::Expr(e) => e,
            _ => not_ported("a Python object among the args of an object"),
        });
        let args: Vec<Expr> = args.collect();
        if CLASSES[cls as usize].path.starts_with("sympy.codegen.") {
            return self.codegen_object(cls, args, attributes);
        }
        let attributes: Vec<(&'static str, AttrValue)> = attributes
            .into_iter()
            .map(|(k, v)| match k {
                Val::Str(k) => (attribute_name(&k), attr_value(v)),
                _ => self.fail("the name of an attribute"),
            })
            .collect();
        if cls == C::CategoryObject {
            // a Symbol: _assumptions0 follows from _assumptions_orig
            let get = |name: &str| attributes.iter().find(|(k, _)| *k == name).map(|(_, v)| v);
            let (Some(AttrValue::Str(name)), Some(AttrValue::Dict(orig))) =
                (get("name"), get("_assumptions_orig"))
            else {
                self.fail("the attributes of an Object");
            };
            if !orig.is_empty() {
                not_ported("an Object with assumptions");
            }
            return symbol::of_class(cls, name, &[]);
        }
        if attributes.is_empty() {
            return crate::construct::raw(cls, args);
        }
        Expr::make_with_attrs(cls, args, attributes)
    }

    /// The objects of `sympy.codegen` have nothing in their state that is
    /// not in their args, but for the text of a `String` and the value of a
    /// Fortran literal.
    fn codegen_object(&self, cls: C, args: Vec<Expr>, state: Vec<(Val, Val)>) -> Expr {
        let state: Vec<(String, Val)> = state
            .into_iter()
            .map(|(k, v)| match k {
                Val::Str(k) => (k.to_string(), v),
                _ => self.fail("the name of an attribute"),
            })
            .collect();
        match state.as_slice() {
            [(k, Val::Str(t))] if k == "text" => crate::codegen::ast::string_node(cls, t),
            [(m, Val::Tuple(mpf)), (p, Val::Int(prec))] if m == "_mpf_" && p == "_prec" => {
                let [Val::Int(sign), Val::Int(man), Val::Int(exp), Val::Int(_)] = mpf.as_slice()
                else {
                    self.fail("the value of a Float");
                };
                let small = |i: &Int| i.as_i64().unwrap_or_else(|| self.fail("a small number"));
                let man = if sign.is_zero() {
                    man.clone()
                } else {
                    -man.clone()
                };
                let m = rsympy_mpf::from_man_exp(
                    &man,
                    small(exp),
                    small(prec),
                    rsympy_mpf::Rnd::Nearest,
                );
                Expr::make(cls, Data::Float(m, small(prec)), vec![])
            }
            _ => crate::construct::raw(cls, args),
        }
    }

    /// `ImmutableDenseNDimArray((item, ...), (length, ...))`.
    fn array(&self, class: Class, args: Vec<Arg>) -> NDimArray {
        let mut args = args.into_iter().map(|a| a.val);
        let (Some(Val::Tuple(items)), Some(Val::Tuple(shape)), None) =
            (args.next(), args.next(), args.next())
        else {
            self.fail("(items), (shape)");
        };
        let obj = |v: Val| match v {
            Val::Expr(e) => Obj::Expr(e),
            Val::Int(i) => Obj::Int(i),
            _ => not_ported("this Python object as an item of an array"),
        };
        let items = Obj::list(items.into_iter().map(obj).collect());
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
        Expr::make_with_attrs(cls, exprs, attrs)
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
                _ => self.fail("expected an expression argument"),
            })
            .collect()
    }

    /// `Function`'s `('name', fact=bool, ..., nargs=...)`.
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
                    let f = fact(k);
                    facts.push((f, *b));
                }
                _ => self.fail("expected fact=True/False or nargs=..."),
            }
        }
        (name.clone(), facts, nargs)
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
                    let f = fact(k);
                    facts.push((f, *b));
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
                    _ => self.fail("exclude=(expr or class, ...), properties=(prop_..., ...)"),
                }
            }
            false
        });
        let (name, facts, _) = self.name_and_assumptions(&args, &[]);
        symbol::wild_with(&name, exclude, properties, &facts)
    }

    fn symbol(&self, cls: &str, args: &[Arg]) -> Expr {
        let (name, facts, ints) = self.name_and_assumptions(args, &["dummy_index"]);
        match cls {
            "Symbol" => symbol::symbol_with(&name, &facts),
            _ => {
                let [(_, index)] = ints.as_slice() else {
                    self.fail("Dummy needs dummy_index")
                };
                let index = index
                    .as_i64()
                    .and_then(|i| u64::try_from(i).ok())
                    .unwrap_or_else(|| self.fail("dummy_index"));
                symbol::dummy_with_index(&name, index, &facts)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// encoding

fn write_expr(out: &mut String, e: &Expr) {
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
        C::Symbol | C::Dummy | C::Wild => {
            let d = e.symbol_data().expect("a symbol");
            out.push_str(e.class_name());
            out.push('(');
            out.push_str(&crate::py::repr_str(&d.name));
            if let Some(w) = &d.wild {
                write_wild_data(out, w);
            }
            for &(f, v) in &d.assumptions_orig {
                out.push_str(&format!(", {}={}", f.name(), py_bool(v)));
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
        c if by_path_only(c) => {
            write_area_node(out, e);
            return;
        }
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            out.push_str(&encode_matrix(e.as_mat().expect("a matrix")));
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
    if !(e.is_Atom() && e.args().is_empty() && !e.is_cls(C::AtomBase) || number_set(e.cls())) {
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
        objects: HashMap::new(),
    };
    let name = p.ident();
    let class = array_class(&name).unwrap_or_else(|| p.fail("an array"));
    let args = p.args();
    p.array(class, args)
}

/// The text of an array: `MutableDenseNDimArray((1, Symbol('x'), ), (2,))`.
pub fn encode_array(a: &NDimArray) -> String {
    let mut out = format!("{}((", a.class().name());
    for o in a.values() {
        match o {
            Obj::Expr(e) => write_expr(&mut out, &e),
            Obj::Int(i) => out.push_str(&i.to_string()),
            o => not_ported(format!("the item {o:?} of an array")),
        }
        out.push_str(", ");
    }
    out.push_str("), ");
    out.push_str(&crate::tensor::array::tuple_text(&a.dims()));
    out.push(')');
    out
}

/// The inverse of `Parser::area_node`.
fn write_area_node(out: &mut String, e: &Expr) {
    if let Data::Attrs(a) = e.data()
        && !matches!(e.cls(), C::BaseVector | C::BaseScalar | C::CoordSys3D)
        && !crate::diffgeom::is_own(e.cls())
    {
        // (all have the number 1: nothing refers to them)
        out.push_str(&format!("New_(1, '{}', (", e.info().path));
        for x in e.args() {
            write_expr(out, x);
            out.push_str(", ");
        }
        out.push_str("), {");
        for (k, v) in &a.0 {
            out.push_str(&format!("{}: ", crate::py::repr_str(k)));
            write_attr(out, v);
            out.push_str(", ");
        }
        out.push_str("})");
        return;
    }
    if e.is_cls(C::CategoryObject) {
        let name = crate::py::repr_str(e.name().expect("a symbol"));
        out.push_str(&format!(
            "New_(1, '{}', (), {{'name': {name}, '_assumptions_orig': {{}}, \
             '_assumptions0': (('commutative', True, ), )}})",
            e.info().path
        ));
        return;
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
            && !VARIABLES.iter().any(|k| v == *k)
        {
            items.push(format!("variable_names={}", text(&v)));
        }
    }
    out.push_str(&items.join(", "));
    out.push(')');
}

/// `below_fermi` and other keywords that SymPy stores without knowing them as
/// facts have no place in a [`Fact`] list.
fn fact(name: &str) -> Fact {
    Fact::from_name(name).unwrap_or_else(|| not_ported(format!("the assumption {name}")))
}

/// A `CoordinateSymbol` with what [`Parser::coordinate_symbol`] reads.
/// (Nothing refers to its number.)
fn write_coordinate_symbol(out: &mut String, e: &Expr) {
    let d = e.symbol_data().expect("a CoordinateSymbol");
    let (sys, index) = crate::diffgeom::coords::system_and_index(e);
    let facts: Vec<String> = (d.assumptions_orig.iter())
        .map(|(f, v)| format!("'{}': {}", f.name(), py_bool(*v)))
        .collect();
    out.push_str(&format!(
        "New_({index}, '{}', (), {{'name': {}, '_assumptions_orig': {{{}}}, 'coord_sys': ",
        e.info().path,
        crate::py::repr_str(&d.name),
        facts.join(", ")
    ));
    write_expr(out, &sys);
    out.push_str(&format!(", 'index': {index}}})"));
}

/// `Function('f', fact=bool, ...)`.
fn write_undef(out: &mut String, u: &crate::expr::UndefData) {
    out.push_str("Function(");
    out.push_str(&crate::py::repr_str(&u.name));
    for (k, v) in crate::functions::application::undefined_kwargs_repr(u) {
        out.push_str(&format!(", {k}={v}"));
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
            }
            out.push_str(", ");
        }
        out.push(')');
    }
    if !w.properties.is_empty() {
        out.push_str(", properties=(");
        for p in &w.properties {
            out.push_str(p.name());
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
    const MARKS: [&str; 4] = ["New_(", "Class_(", "Shared_(", "Ref_("];
    if !MARKS.iter().any(|m| text.contains(m)) {
        return text.to_string();
    }
    let mut seen: std::collections::HashMap<&str, usize> = Default::default();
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Strings printed by SymPy 1.14's `srepr(e, order='none')`.
    const SAMPLES: &[&str] = &[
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

    #[test]
    fn round_trips() {
        for &s in SAMPLES {
            assert_eq!(encode(&parse(s)), s);
        }
    }

    #[test]
    fn builds_raw_nodes() {
        let e = parse("Add(Integer(1), Integer(1))");
        assert!(e.is_Add());
        assert_eq!(e.args().len(), 2);
        let m = parse("Mul(Symbol('A', commutative=False), Symbol('x'))");
        assert_eq!(m.is_commutative(), Some(false));
        assert_eq!(parse("Integer(1)").cls(), C::One);
        assert_eq!(parse("Rational(1, 2)").cls(), C::Half);
    }

    #[test]
    fn function_assumptions() {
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
