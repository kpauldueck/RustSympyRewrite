//! Python objects that are no expressions of the core: a `FreeGroup`, a
//! `Prufer`, a `PermutationGroup`, a `Sieve`, ...
//!
//! An [`Instance`] is what Python has: a class, what the object holds as a
//! tuple, list, dict, ... (a `Basic`'s `args`), and its attributes in the
//! order they were set. The ports of the classes ([`super::objects`]) read
//! and write those, so that an object has the attributes SymPy's has, caches
//! included, and the replay of SymPy's tests can compare all of it.
//!
//! [`parse`] and [`text`] read and write the notation of
//! `oracle/suite/codec.py`:
//!
//! ```text
//! sympy.combinatorics.prufer.Prufer(arg, arg)    an object its args rebuild
//! New_(7, 'path.Class', base, {'attribute': value})     any other one
//! Class_(8, 'Name', ('path.Base', ), {'attribute': value})
//!                                   a class SymPy made as it ran
//! Shared_(9, [...])                 a list, dict or set in several places
//! Ref_(7)                           the object with that number, again
//! ```

use std::any::Any;
use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};

use super::dispatch;
use super::namespace::{NsKind, default_global};
use super::pyobj::{Obj, PyIter};
use super::pyrepr;
use super::pyrun;

/// An object by its class, contents and attributes.
pub struct Instance {
    cls: RefCell<Obj>,
    /// `args` (a tuple) for a `Basic`; the tuple, list, dict, ... that a
    /// subclass of those holds; else `None`.
    base: RefCell<Obj>,
    attributes: RefCell<Vec<(String, Obj)>>,
    /// Written as `path.Class(*args)`: the args say all.
    plain: bool,
    /// What a port computed from the object, for its next use.
    cache: OnceCell<Rc<dyn Any>>,
}

/// A class that SymPy makes as it runs (each `FreeGroup` has its own
/// subclass of `FreeGroupElement`).
pub struct MadeClass {
    pub name: String,
    pub bases: Vec<String>,
    pub attributes: RefCell<Vec<(String, Obj)>>,
}

impl Instance {
    /// An object of the class `path` with these attributes.
    pub fn new(path: &str, base: Obj, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
        Instance::of(dispatch::object(path, true), base, attributes)
    }

    /// The same for a class object.
    pub fn of(cls: Obj, base: Obj, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
        let attributes = attributes
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect();
        Instance::raw(cls, base, attributes, false)
    }

    /// `path(*args)`, an object that its args rebuild.
    pub fn plain(path: &str, args: Vec<Obj>) -> Rc<Instance> {
        let cls = dispatch::object(path, true);
        Instance::raw(cls, Obj::tuple(args), vec![], true)
    }

    fn raw(cls: Obj, base: Obj, attributes: Vec<(String, Obj)>, plain: bool) -> Rc<Instance> {
        Rc::new(Instance {
            cls: RefCell::new(cls),
            base: RefCell::new(base),
            attributes: RefCell::new(attributes),
            plain,
            cache: OnceCell::new(),
        })
    }

    /// `type(self)`.
    pub fn class(&self) -> Obj {
        self.cls.borrow().clone()
    }

    /// The dotted name of the class (of a made class: of its base).
    pub fn path(&self) -> String {
        class_path(&self.cls.borrow())
    }

    /// `type(self).__name__`.
    pub fn class_name(&self) -> String {
        let path = self.path();
        path.rsplit('.').next().unwrap_or(&path).to_string()
    }

    pub fn is(&self, path: &str) -> bool {
        self.path() == path
    }

    pub fn base(&self) -> Obj {
        self.base.borrow().clone()
    }

    pub fn set_base(&self, base: Obj) {
        *self.base.borrow_mut() = base;
    }

    /// `self.args`, or the items of the tuple or list it is.
    pub fn args(&self) -> Vec<Obj> {
        match &*self.base.borrow() {
            Obj::Tuple(t) => t.to_vec(),
            Obj::List(l) => l.borrow().clone(),
            _ => vec![],
        }
    }

    /// All attributes, in the order they were set.
    pub fn attributes(&self) -> Vec<(String, Obj)> {
        self.attributes.borrow().clone()
    }

    /// An attribute that was set on the object.
    pub fn find(&self, name: &str) -> Option<Obj> {
        let attributes = self.attributes.borrow();
        attributes
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.clone())
    }

    /// The same for one that every object of the class has.
    pub fn get(&self, name: &str) -> Obj {
        self.find(name).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '{name}'", self.class_name()),
            )
        })
    }

    /// `self.name = value`.
    pub fn set(&self, name: &str, value: Obj) {
        let mut attributes = self.attributes.borrow_mut();
        match attributes.iter_mut().find(|(k, _)| k == name) {
            Some(slot) => slot.1 = value,
            None => attributes.push((name.to_string(), value)),
        }
    }

    /// `f()`, once for each object. (Only for what no change of the object
    /// makes out of date.)
    pub fn cached<T: 'static>(&self, f: impl FnOnce() -> T) -> Rc<T> {
        let v = self.cache.get_or_init(|| Rc::new(f()));
        v.clone().downcast().expect("one type for each class")
    }
}

/// Whether the object is a `Basic`, which the recordings mark as `expr`.
pub fn is_basic(i: &Instance) -> bool {
    if let Obj::Py(p) = &*i.cls.borrow() {
        return p.class().is_some_and(|c| c.is_basic());
    }
    super::objects::is_basic(&i.path())
}

/// The dotted name of a class object.
pub fn class_path(cls: &Obj) -> String {
    match cls {
        Obj::Entry(e) => e.target.to_string(),
        Obj::MadeClass(c) => c.bases[0].clone(),
        Obj::Py(p) => match p.class() {
            Some(c) => format!("test.{}", c.name),
            None => not_ported("an object of a class of this kind"),
        },
        _ => not_ported("an object of a class of this kind"),
    }
}

// ---------------------------------------------------------------------------
// reading

struct Reader<'a> {
    src: &'a str,
    pos: usize,
    objects: HashMap<u64, Obj>,
}

thread_local! {
    /// The objects read since [`forget`], by number: the texts of a call's
    /// arguments may name one object more than once.
    static READ: RefCell<HashMap<u64, Obj>> = RefCell::default();
}

/// The numbers in the texts that follow are for other objects.
pub fn forget() {
    READ.with(|r| r.borrow_mut().clear());
    super::objects::forget();
}

/// Whether [`parse`] is for this text; the others are expressions
/// ([`crate::testing::parse`]).
pub fn is_instance(text: &str) -> bool {
    ["New_(", "PyFunc_(", "PyClass_(", "Closure_("]
        .iter()
        .any(|m| text.contains(m))
        || constructor(text).is_some()
        || super::objects::PLAIN.iter().any(|p| {
            text.strip_prefix(p)
                .is_some_and(|rest| rest.starts_with('('))
        })
}

/// The name that a text starts with if it is one of the notation's own
/// constructors: `Gen_` of `Gen_([1])`.
fn constructor(text: &str) -> Option<&str> {
    let name = &text[..text.find('(')?];
    let ours = name.ends_with('_')
        && name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    ours.then_some(name)
}

/// Reads the text of an object.
pub fn parse(text: &str) -> Obj {
    let mut r = Reader {
        src: text,
        pos: 0,
        objects: HashMap::new(),
    };
    let v = r.value();
    if r.pos != text.len() {
        r.fail("trailing text");
    }
    let objects = r.objects;
    READ.with(|r| r.borrow_mut().extend(objects));
    v
}

impl Reader<'_> {
    fn fail(&self, what: &str) -> ! {
        let near: String = self.src[self.pos..].chars().take(40).collect();
        raise(ErrorKind::ValueError, format!("{what} at {near:?}"))
    }

    fn rest(&self) -> &str {
        &self.src[self.pos..]
    }

    fn eat(&mut self, t: &str) -> bool {
        let found = self.rest().starts_with(t);
        if found {
            self.pos += t.len();
        }
        found
    }

    fn expect(&mut self, t: &str) {
        if !self.eat(t) {
            self.fail(&format!("expected {t:?}"));
        }
    }

    /// The end of the literal or call that starts here.
    fn end(&self) -> usize {
        let bytes = self.src.as_bytes();
        let mut depth = 0;
        let mut i = self.pos;
        while i < bytes.len() {
            match bytes[i] {
                q @ (b'\'' | b'"') => {
                    i += 1;
                    while bytes[i] != q {
                        i += if bytes[i] == b'\\' { 2 } else { 1 };
                    }
                }
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' if depth == 0 => break,
                b')' | b']' | b'}' => depth -= 1,
                b',' | b':' if depth == 0 => break,
                _ => {}
            }
            i += 1;
        }
        i
    }

    fn number(&mut self) -> u64 {
        let digits = self.rest().chars().take_while(char::is_ascii_digit).count();
        let n = self.rest()[..digits].parse();
        self.pos += digits;
        n.unwrap_or_else(|_| self.fail("expected a number"))
    }

    fn items(&mut self, close: &str) -> Vec<Obj> {
        let mut out = Vec::new();
        while !self.eat(close) {
            out.push(self.value());
            if !self.eat(", ") {
                // (Python's own `(3,)`)
                self.eat(",");
                self.expect(close);
                break;
            }
        }
        out
    }

    /// `{k: v, ...}` after the brace.
    fn pairs(&mut self) -> Vec<(Obj, Obj)> {
        let mut out = Vec::new();
        while !self.eat("}") {
            let k = self.value();
            self.expect(": ");
            out.push((k, self.value()));
            if !self.eat(", ") {
                self.expect("}");
                break;
            }
        }
        out
    }

    fn attributes(&mut self) -> Vec<(String, Obj)> {
        self.expect("{");
        (self.pairs().into_iter())
            .map(|(k, v)| match k {
                Obj::Str(k) => (k.to_string(), v),
                _ => self.fail("an attribute's name"),
            })
            .collect()
    }

    fn string(&mut self) -> String {
        match self.value() {
            Obj::Str(s) => s.to_string(),
            _ => self.fail("expected a string"),
        }
    }

    /// The object `n` if an earlier text had it; its text, from `start` on, is
    /// then passed over.
    fn read_before(&mut self, n: u64, start: usize) -> Option<Obj> {
        let v = READ.with(|r| r.borrow().get(&n).cloned())?;
        self.pos = start;
        self.pos = self.end();
        self.objects.insert(n, v.clone());
        Some(v)
    }

    fn value(&mut self) -> Obj {
        if self.eat("(") {
            return Obj::tuple(self.items(")"));
        }
        if self.eat("[") {
            return Obj::list(self.items("]"));
        }
        if self.eat("{") {
            return Obj::Dict(Rc::new(RefCell::new(self.pairs())));
        }
        if self.eat("Set_([") {
            let v = self.items("]");
            self.expect(")");
            return Obj::Set(Rc::new(v));
        }
        if self.eat("FrozenSet_([") {
            let v = self.items("]");
            self.expect(")");
            return Obj::FrozenSet(Rc::new(v));
        }
        if self.eat("Ref_(") {
            let n = self.number();
            self.expect(")");
            let known = self.objects.get(&n).cloned();
            return match known.or_else(|| READ.with(|r| r.borrow().get(&n).cloned())) {
                Some(v) => v,
                None => not_ported("an object that refers to one written after it"),
            };
        }
        if self.eat("Shared_(") {
            let n = self.number();
            self.expect(", ");
            // (no list, dict or set holds itself)
            let v = self.value();
            self.expect(")");
            self.objects.insert(n, v.clone());
            return v;
        }
        if self.eat("New_(") {
            let start = self.pos - "New_(".len();
            let n = self.number();
            if let Some(v) = self.read_before(n, start) {
                return v;
            }
            self.expect(", ");
            let v = Instance::raw(Obj::None, Obj::None, vec![], false);
            self.objects.insert(n, Obj::Inst(v.clone()));
            let cls = match self.value() {
                Obj::Str(path) => {
                    if !super::objects::known(&path) {
                        let name = path.rsplit('.').next().unwrap_or_default();
                        not_ported(format!("class {name} in an encoded expression"));
                    }
                    dispatch::object(&path, true)
                }
                made => made,
            };
            *v.cls.borrow_mut() = cls;
            self.expect(", ");
            let base = self.value();
            v.set_base(base);
            self.expect(", ");
            let attributes = self.attributes();
            *v.attributes.borrow_mut() = attributes;
            self.expect(")");
            return Obj::Inst(v);
        }
        if self.eat("Class_(") {
            let start = self.pos - "Class_(".len();
            let n = self.number();
            if let Some(v) = self.read_before(n, start) {
                return v;
            }
            self.expect(", ");
            let name = self.string();
            self.expect(", ");
            let Obj::Tuple(bases) = self.value() else {
                self.fail("expected the bases")
            };
            let bases = bases.iter().map(|b| match b {
                Obj::Str(b) => b.to_string(),
                _ => self.fail("expected a base"),
            });
            let c = Rc::new(MadeClass {
                name,
                bases: bases.collect(),
                attributes: RefCell::default(),
            });
            self.objects.insert(n, Obj::MadeClass(c.clone()));
            self.expect(", ");
            let attributes = self.attributes();
            *c.attributes.borrow_mut() = attributes;
            self.expect(")");
            return Obj::MadeClass(c);
        }
        if self.eat("PyFunc_(") {
            let start = self.pos - "PyFunc_(".len();
            let n = self.number();
            if let Some(v) = self.read_before(n, start) {
                return v;
            }
            self.expect(", ");
            let source = self.string();
            self.expect(", ");
            let f = pyrun::function(&source, vec![]);
            self.objects.insert(n, Obj::Lambda(f.clone()));
            let captured = self.attributes();
            f.capture(captured);
            if self.eat(", ") {
                let Obj::Tuple(defaults) = self.value() else {
                    self.fail("expected the default values")
                };
                *f.defaults.borrow_mut() = defaults.to_vec();
            }
            if self.eat(", ") {
                let defaults = self.attributes();
                *f.keyword_defaults.borrow_mut() = defaults;
            }
            self.expect(")");
            return Obj::Lambda(f);
        }
        if self.eat("PyClass_(") {
            let start = self.pos - "PyClass_(".len();
            let n = self.number();
            if let Some(v) = self.read_before(n, start) {
                return v;
            }
            self.expect(", ");
            let source = self.string();
            self.expect(", ");
            let early = self.attributes();
            let c = pyrun::classes::class(&source, early);
            let v = pyrun::classes::object(&c);
            self.objects.insert(n, v.clone());
            self.expect(", ");
            let later = self.attributes();
            c.add_later(later);
            self.expect(")");
            return v;
        }
        if self.eat("Closure_(") {
            let start = self.pos - "Closure_(".len();
            let n = self.number();
            if let Some(v) = self.read_before(n, start) {
                return v;
            }
            self.expect(", ");
            let module = self.string();
            self.expect(", ");
            let name = self.string();
            self.expect(", ");
            // (which of the function objects made there it is)
            let _ = self.number();
            self.expect(", ");
            let captured = self.attributes();
            while self.eat(", ") {
                let _ = self.value();
            }
            self.expect(")");
            if !captured.is_empty() || name.contains('<') {
                not_ported(format!("the function {name} that {module} made"));
            }
            // a function of a module
            let v = pyrun::Native::named(&module, &name)
                .unwrap_or_else(|| dispatch::object(&format!("{module}.{name}"), false));
            self.objects.insert(n, v.clone());
            return v;
        }
        if self.eat("Gen_([") {
            let v = self.items("]");
            self.expect(")");
            return Obj::Iter(Rc::new(PyIter::new(v.into_iter())));
        }
        if self.eat("Cycle_(") {
            let d = self.value();
            self.expect(")");
            return Obj::Inst(Instance::new(super::objects::CYCLE, d, vec![]));
        }
        let end = self.end();
        let text = &self.src[self.pos..end];
        if let Some(name) = constructor(text)
            && name != "Count_"
        {
            not_ported(format!("the encoding {name}"));
        }
        if let Some(rest) = text.strip_prefix("ImmutableDenseNDimArray(") {
            self.pos = end - rest.len();
            let args = self.items(")");
            return Obj::Inst(Instance::plain(super::objects::NDARRAY, args));
        }
        if let Some(path) = super::objects::PLAIN
            .iter()
            .find(|p| text.strip_prefix(**p).is_some_and(|r| r.starts_with('(')))
        {
            self.pos += path.len() + 1;
            let args = self.items(")");
            return Obj::Inst(Instance::plain(path, args));
        }
        self.pos = end;
        match text {
            "None" => Obj::None,
            "True" => Obj::Bool(true),
            "False" => Obj::Bool(false),
            _ if text.starts_with(['\'', '"']) => Obj::str(&unquote(text)),
            _ if text.starts_with(|c: char| c == '-' || c.is_ascii_digit()) => {
                match text.parse::<Int>() {
                    Ok(i) => Obj::Int(i),
                    Err(_) => not_ported("a Python number in an object"),
                }
            }
            // a class or a function by its name
            _ if text.starts_with("sympy.") && !text.contains('(') => {
                let last = text.rsplit('.').next().unwrap_or_default();
                let class = (last.trim_start_matches('_')).starts_with(|c: char| c.is_ascii_uppercase());
                dispatch::object(text, class)
            }
            _ if text.starts_with("builtins.") && !text.contains('(') => {
                let class = default_builtin(text).is_some_and(|e| e.kind == NsKind::Type);
                dispatch::object(text, class)
            }
            _ if default_global(text).is_some_and(|e| e.kind == NsKind::Type) => {
                Obj::Entry(default_global(text).expect("checked"))
            }
            _ => {
                if let Some(x) = text
                    .strip_prefix("float('")
                    .and_then(|t| t.strip_suffix("')"))
                    && let Ok(x) = x.parse()
                {
                    return Obj::Float(x);
                }
                if let Some(f) = (text.starts_with("Function(") && text.ends_with(')'))
                    .then(|| crate::testing::parse_function(text))
                    .flatten()
                {
                    return Obj::UndefFunction(f);
                }
                Obj::Expr(crate::testing::parse(text))
            }
        }
    }
}

fn default_builtin(target: &str) -> Option<&'static super::namespace::NsEntry> {
    super::namespace::builtin(target.strip_prefix("builtins.")?)
}

/// The value of a Python string literal.
fn unquote(text: &str) -> String {
    let inner = &text[1..text.len() - 1];
    if !inner.contains('\\') {
        return inner.to_string();
    }
    // the expression parser knows the escapes
    let e = crate::testing::parse(&format!("Str({text})"));
    e.name().expect("a Str").to_string()
}

// ---------------------------------------------------------------------------
// writing

/// The number of an object: where it is. (The replay numbers them again.)
fn address<T: ?Sized>(rc: &Rc<T>) -> usize {
    Rc::as_ptr(rc).cast::<()>() as usize
}

#[derive(Default)]
struct Writer {
    written: Vec<usize>,
    /// How often each list, dict and set was met.
    places: HashMap<usize, usize>,
    shared: Vec<usize>,
    /// Without numbers or attributes, to sort the items of a set.
    blank: bool,
}

/// The text of an object, or of a value that an attribute may have.
pub fn text(v: &Obj) -> String {
    let mut w = Writer::default();
    let t = w.value(v);
    let mut shared: Vec<usize> = (w.places.iter())
        .filter(|(_, n)| **n > 1)
        .map(|(a, _)| *a)
        .collect();
    if shared.is_empty() {
        return t;
    }
    shared.sort_unstable();
    Writer {
        shared,
        ..Writer::default()
    }
    .value(v)
}

impl Writer {
    fn all(&mut self, items: &[Obj]) -> Vec<String> {
        items.iter().map(|x| self.value(x)).collect()
    }

    /// `Ref_(n)` if the object was written, or else `None`.
    fn seen(&mut self, at: usize) -> Option<String> {
        if self.written.contains(&at) {
            return Some(format!("Ref_({at})"));
        }
        self.written.push(at);
        None
    }

    fn container(&mut self, at: usize, write: impl FnOnce(&mut Writer) -> String) -> String {
        if self.blank {
            return write(self);
        }
        *self.places.entry(at).or_default() += 1;
        if !self.shared.contains(&at) {
            return write(self);
        }
        match self.seen(at) {
            Some(t) => t,
            None => format!("Shared_({at}, {})", write(self)),
        }
    }

    fn tuple(&mut self, items: &[Obj]) -> String {
        let items: String = (self.all(items).iter()).map(|x| format!("{x}, ")).collect();
        format!("({items})")
    }

    fn dict<'a>(&mut self, pairs: impl Iterator<Item = (Obj, &'a Obj)>) -> String {
        let pairs: Vec<String> = pairs
            .map(|(k, v)| format!("{}: {}", self.value(&k), self.value(v)))
            .collect();
        format!("{{{}}}", pairs.join(", "))
    }

    fn attributes(&mut self, attributes: &[(String, Obj)]) -> String {
        self.dict(attributes.iter().map(|(k, v)| (Obj::str(k), v)))
    }

    fn value(&mut self, v: &Obj) -> String {
        match v {
            Obj::None => "None".to_string(),
            Obj::Bool(b) => (if *b { "True" } else { "False" }).to_string(),
            Obj::Int(i) => i.to_string(),
            Obj::Float(x) => format!("float('{}')", pyrepr::float_repr(*x)),
            Obj::Str(s) => pyrepr::str_repr(s),
            Obj::Expr(e) => crate::testing::encode(e),
            Obj::Tuple(t) => self.tuple(t),
            Obj::List(l) => self.container(address(l), |w| {
                format!("[{}]", w.all(&l.borrow()).join(", "))
            }),
            Obj::Dict(d) => self.container(address(d), |w| {
                w.dict(d.borrow().iter().map(|(k, v)| (k.clone(), v)))
            }),
            Obj::Set(s) => self.container(address(s), |w| w.set("Set_", s)),
            Obj::FrozenSet(s) => self.set("FrozenSet_", s),
            // (a class that `from sympy import *` gives has its short name)
            Obj::Entry(e) => match e.target.rsplit('.').next().and_then(default_global) {
                Some(g) if e.kind == NsKind::Type && g.target == e.target => g.name.to_string(),
                _ => e.target.to_string(),
            },
            Obj::MadeClass(c) => {
                if self.blank {
                    return c.bases[0].clone();
                }
                let at = address(c);
                if let Some(t) = self.seen(at) {
                    return t;
                }
                let bases: String = c.bases.iter().map(|b| format!("'{b}', ")).collect();
                let attributes = self.attributes(&c.attributes.borrow());
                format!("Class_({at}, '{}', ({bases}), {attributes})", c.name)
            }
            Obj::Inst(i) => self.instance(i),
            Obj::Lambda(f) => {
                let Some(source) = &f.source else {
                    not_ported("writing a function made as Python code ran")
                };
                let source = pyrepr::str_repr(source);
                if self.blank {
                    return source;
                }
                let at = address(f);
                if let Some(t) = self.seen(at) {
                    return t;
                }
                let mut t = format!("PyFunc_({at}, {source}, {}", self.attributes(&f.captured()));
                let (defaults, keyword) = (f.defaults.borrow(), f.keyword_defaults.borrow());
                if !defaults.is_empty() || !keyword.is_empty() {
                    t += &format!(", {}", self.tuple(&defaults));
                }
                if !keyword.is_empty() {
                    t += &format!(", {}", self.attributes(&keyword));
                }
                t + ")"
            }
            Obj::Py(p) if let pyrun::PyObj::Native(n) = &**p => {
                let (module, name) = n.target.rsplit_once('.').expect("a path");
                if !n.captured.is_empty() {
                    not_ported(format!("writing {v:?}"));
                }
                if self.blank {
                    return format!("Closure_('{module}', '{name}')");
                }
                let at = address(p);
                if let Some(t) = self.seen(at) {
                    return t;
                }
                format!("Closure_({at}, '{module}', '{name}', 0, {{}})")
            }
            Obj::Py(p) => {
                let Some(c) = p.class() else {
                    not_ported(format!("writing {v:?}"))
                };
                let Some((source, early)) = &c.source else {
                    not_ported("writing a class made as Python code ran")
                };
                let source = pyrepr::str_repr(source);
                if self.blank {
                    return source;
                }
                let at = address(c);
                if let Some(t) = self.seen(at) {
                    return t;
                }
                let (early, late) = (self.attributes(early), self.attributes(&c.later()));
                format!("PyClass_({at}, {source}, {early}, {late})")
            }
            _ => not_ported(format!("writing {v:?}")),
        }
    }

    fn set(&mut self, name: &str, items: &[Obj]) -> String {
        let mut items = items.to_vec();
        items.sort_by_cached_key(|x| {
            let mut blank = Writer {
                blank: true,
                ..Writer::default()
            };
            blank.value(x)
        });
        format!("{name}([{}])", self.all(&items).join(", "))
    }

    fn instance(&mut self, i: &Rc<Instance>) -> String {
        let path = i.path();
        if path == super::objects::CYCLE {
            let base = self.value(&i.base());
            return format!("Cycle_({base})");
        }
        if path == super::objects::NDARRAY {
            let args = i.args();
            let shape = self.all(&dispatch::iterate(&args[1]));
            let shape = match &shape[..] {
                [n] => format!("({n},)"),
                v => format!("({})", v.join(", ")),
            };
            return format!("ImmutableDenseNDimArray({}, {shape})", self.value(&args[0]));
        }
        if i.plain {
            return format!("{path}({})", self.all(&i.args()).join(", "));
        }
        if self.blank {
            let name = match i.find("name") {
                Some(Obj::Str(s)) => s.to_string(),
                Some(v) => self.value(&v),
                None => "None".to_string(),
            };
            return format!("{path}({}, {name})", self.value(&i.base()));
        }
        let at = address(i);
        if let Some(t) = self.seen(at) {
            return t;
        }
        let cls = match i.class() {
            Obj::Entry(_) => format!("'{path}'"),
            made => self.value(&made),
        };
        let base = self.value(&i.base());
        let attributes = self.attributes(&i.attributes.borrow());
        format!("New_({at}, {cls}, {base}, {attributes})")
    }
}
