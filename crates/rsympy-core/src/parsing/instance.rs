//! Python objects that are not SymPy expressions: an instance of a class
//! with attributes that methods may change (a `ReferenceFrame`, a
//! `RigidBody`, a `FreeGroup`).
//!
//! An [`Instance`] is what CPython holds: the class, the attributes by name in
//! the order they were set, and for a class that derives from `tuple`,
//! `list`, `dict` or `str`, that value (`base`). Objects are shared by
//! reference and compared as their class says, by identity if it does not
//! say. `list`s and `dict`s in the attributes are shared the same way
//! ([`Obj::List`] and [`Obj::Dict`] are references), so
//! `frame._dlist[0] is frame._dcm_dict` holds here too.
//!
//! Ported classes are Rust functions, one for each Python method, that take
//! the object: [`super::objects`] connects them. The table
//! `generated_objects.rs` knows every class's bases and members, so a member
//! that is not ported says so instead of looking like a missing attribute.
//!
//! The text form is the recorder's (`oracle/suite/codec.py`):
//! `New_(7, 'path.Class', base, {'name': value, ...})`, where 7 is the
//! object's number, and `Ref_(7)` is the same object again. `Shared_(8,
//! {...})` numbers a list, dict or set that is in several places. [`Decoder`]
//! state lasts for one event (until [`reset`]), since a number means the same
//! object in all of its texts.

use rsympy_num::InOrder;
use rsympy_num::{HashMap, HashSet};
use std::any::Any;
use std::cell::{Cell, OnceCell, RefCell};
use std::fmt;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::plotting::numeric;
use crate::polys::options::{Extension, Options, Value};
use crate::py::intern;

use super::eval::type_name;
use super::generated_objects::OBJECT_CLASSES;
use super::namespace::{NsKind, default_global};
use super::pyobj::{Obj, PySet};
use super::pyrun::code::id;
use super::pyrun::{self, Origin, PyClass, PyObj};

/// A row of the table of classes.
pub struct ClassRow {
    /// `module.qualname`.
    pub path: &'static str,
    /// The paths of `cls.__mro__`, itself first, without `object`.
    pub mro: &'static [&'static str],
    /// Whether it has abstract methods, so that it cannot be called.
    pub is_abstract: bool,
    /// The names in the class's own `__dict__`, sorted.
    pub members: &'static [(&'static str, Member)],
}

/// What a name in a class's `__dict__` is.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Member {
    Method,
    Property,
    Static,
    Class,
    /// A `__slots__` attribute.
    Slot,
    /// A named tuple's field.
    Field(usize),
    None,
    Bool(bool),
    Int(i64),
    Str(&'static str),
    /// Another class value.
    Other,
}

/// The table's row of a class.
pub fn class_row(path: &str) -> Option<&'static ClassRow> {
    OBJECT_CLASSES
        .binary_search_by(|r| r.path.cmp(path))
        .ok()
        .map(|i| &OBJECT_CLASSES[i])
}

/// The class of an [`Instance`].
#[derive(Clone)]
pub enum ObjClass {
    Known(&'static ClassRow),
    /// A class outside the table, which has no `Basic` and no `sympy.polys`:
    /// its dotted path.
    Named(&'static str),
    /// A class that SymPy makes as it runs (each `FreeGroup` has its own
    /// class of elements).
    Made(Rc<MadeClass>),
    /// A class that a test's Python code defines.
    Python(Rc<PyClass>),
}

/// A class made at run time by `type(name, bases, attributes)`.
pub struct MadeClass {
    pub name: String,
    pub bases: Vec<String>,
    pub attributes: RefCell<Vec<(String, Obj)>>,
}

impl ObjClass {
    /// The class of this dotted path.
    pub fn of_path(path: &str) -> ObjClass {
        class_row(path).map_or_else(|| ObjClass::Named(intern(path)), ObjClass::Known)
    }

    /// The class that this object is, if it is one.
    pub fn of_object(o: &Obj) -> Option<ObjClass> {
        match o {
            Obj::Entry(e) if e.kind == NsKind::Type => Some(ObjClass::of_path(e.target)),
            Obj::MadeClass(c) => Some(ObjClass::Made(c.clone())),
            Obj::Run(p) => p.class().map(|c| ObjClass::Python(c.clone())),
            _ => None,
        }
    }

    /// `cls.__name__`.
    pub fn name(&self) -> &str {
        match self {
            ObjClass::Known(ClassRow { path, .. }) | ObjClass::Named(path) => {
                path.rsplit('.').next().expect("a name")
            }
            ObjClass::Made(m) => &m.name,
            ObjClass::Python(c) => &c.name,
        }
    }

    /// `module.qualname` (of the first base, for a class made at run time).
    pub fn path(&self) -> &'static str {
        match self {
            ObjClass::Known(r) => r.path,
            ObjClass::Named(path) => path,
            ObjClass::Made(m) => intern(&m.bases[0]),
            ObjClass::Python(c) => c.path(),
        }
    }

    /// `cls.__mro__` without a run-time class itself and without `object`.
    /// (What a class of Python code inherits, [`super::pyrun`] looks up.)
    pub fn mro(&self) -> impl Iterator<Item = &'static str> + '_ {
        let of =
            |path: &str| class_row(path).map_or_else(|| vec![intern(path)], |r| r.mro.to_vec());
        let paths: Vec<&'static str> = match self {
            ObjClass::Known(r) => r.mro.to_vec(),
            ObjClass::Named(path) => vec![path],
            ObjClass::Python(_) => vec![],
            ObjClass::Made(m) => m.bases.iter().flat_map(|b| of(b)).collect(),
        };
        paths.into_iter()
    }

    /// Looks `name` up along the `__mro__`: the path of the class whose
    /// `__dict__` has it, and what it is.
    pub fn lookup(&self, name: &str) -> Option<(&'static str, Member)> {
        let ObjClass::Known(class) = self else {
            return found(&self.mro().collect::<Vec<_>>(), name);
        };
        let place = {
            let first = name
                .bytes()
                .take(6)
                .fold(name.len(), |h, b| h * 31 + b as usize);
            (std::ptr::from_ref(*class).addr() / size_of::<ClassRow>() * 7 + first) % LOOKED_UP
        };
        LOOKUPS.with_borrow_mut(|all| {
            if all.is_empty() {
                all.resize_with(LOOKED_UP, || None);
            }
            if let Some((of, n, member)) = &all[place]
                && std::ptr::eq(*of, *class)
                && **n == *name
            {
                return *member;
            }
            let member = found(class.mro, name);
            all[place] = Some((class, name.into(), member));
            member
        })
    }

    /// Whether this is a class of `sympy.physics.vector` or
    /// `sympy.physics.mechanics`, not one derived from it in Python code.
    pub(super) fn is_mechanics(&self) -> bool {
        let path = match self {
            ObjClass::Known(r) => r.path,
            ObjClass::Named(path) => path,
            _ => return false,
        };
        (path.strip_prefix("sympy.physics."))
            .filter(|p| !p.starts_with("vector.printing."))
            .is_some_and(|p| p.starts_with("vector.") || p.starts_with("mechanics."))
    }

    fn same(&self, other: &ObjClass) -> bool {
        match (self, other) {
            (ObjClass::Known(a), ObjClass::Known(b)) => std::ptr::eq(*a, *b),
            (ObjClass::Named(a), ObjClass::Named(b)) => a == b,
            (ObjClass::Made(a), ObjClass::Made(b)) => Rc::ptr_eq(a, b),
            (ObjClass::Python(a), ObjClass::Python(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// The path of the first of these classes whose `__dict__` has `name`, and
/// what it is.
fn found(mro: &[&'static str], name: &str) -> Lookup {
    mro.iter().find_map(|p| {
        let row = class_row(p)?;
        let i = row.members.binary_search_by(|(n, _)| (*n).cmp(name)).ok()?;
        Some((row.path, row.members[i].1))
    })
}

type Lookup = Option<(&'static str, Member)>;

/// A class, a name and what [`ObjClass::lookup`] says of them.
type LookedUp = (&'static ClassRow, Box<str>, Lookup);

/// How many answers of [`ObjClass::lookup`] are kept.
const LOOKED_UP: usize = 256;

thread_local! {
    /// Answers of [`ObjClass::lookup`], each at the place that its class and
    /// name give. (The table of classes never changes.)
    static LOOKUPS: RefCell<Vec<Option<LookedUp>>> =
        const { RefCell::new(vec![]) };
}

/// An instance of a Python class.
pub struct Instance {
    /// Tells objects apart, like `id(obj)`; never used twice.
    pub id: u64,
    pub class: ObjClass,
    /// What a subclass of `tuple`, `list`, `dict`, `str`, ... holds as one,
    /// and the `args` (a tuple) of a `Basic`; else `None`.
    base: RefCell<Obj>,
    /// (the names are from [`pyrun::code::id`])
    attributes: RefCell<Vec<(&'static str, Obj)>>,
    /// Written as `path.Class(*args)`: the args say all.
    plain: bool,
    /// What a port computed from the object, for its next use.
    cache: OnceCell<Rc<dyn Any>>,
}

pub type Inst = Instance;

impl Instance {
    /// `object.__new__(cls)`.
    pub fn bare(path: &str) -> Rc<Instance> {
        Instance::with_base(path, Obj::None)
    }

    /// `cls.__new__(cls, base)` for a class that derives from `base`'s.
    pub fn with_base(path: &str, base: Obj) -> Rc<Instance> {
        Instance::of_class(ObjClass::of_path(path), base)
    }

    pub fn of_class(class: ObjClass, base: Obj) -> Rc<Instance> {
        Instance::raw(class, base, vec![], false)
    }

    /// An object of the class `path` with these attributes.
    pub fn new(path: &str, base: Obj, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
        Instance::with(ObjClass::of_path(path), base, attributes)
    }

    /// The same for a class object.
    pub fn of(cls: Obj, base: Obj, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
        let class = ObjClass::of_object(&cls)
            .unwrap_or_else(|| not_ported("an object of a class of this kind"));
        Instance::with(class, base, attributes)
    }

    /// `path(*args)`, an object that its args rebuild.
    pub fn plain(path: &str, args: Vec<Obj>) -> Rc<Instance> {
        Instance::raw(ObjClass::of_path(path), Obj::tuple(args), vec![], true)
    }

    /// A number of numpy's: `path(x)`. (No expression holds the number of
    /// this object, for [`Self::by_id`].)
    pub fn number(path: &'static str, x: Obj) -> Rc<Instance> {
        Rc::new(Instance {
            id: next_id(),
            class: ObjClass::Named(path),
            base: RefCell::new(Obj::tuple(vec![x])),
            attributes: RefCell::default(),
            plain: true,
            cache: OnceCell::new(),
        })
    }

    /// `x`, if this is `path(x)`.
    #[inline]
    pub fn only_argument(&self, path: &'static str) -> Option<Obj> {
        match &self.class {
            ObjClass::Named(p) if std::ptr::eq(*p, path) || *p == path => {}
            _ => return None,
        }
        match &*self.base.borrow() {
            Obj::Tuple(t) if let [x] = &t[..] => Some(x.clone()),
            _ => None,
        }
    }

    fn with(class: ObjClass, base: Obj, attributes: Vec<(&str, Obj)>) -> Rc<Instance> {
        let attributes = attributes.into_iter().map(|(k, v)| (id(k), v)).collect();
        Instance::raw(class, base, attributes, false)
    }

    /// `object.__new__(c)` for a class of Python code that derives from
    /// nothing else. (No expression can hold its number, for
    /// [`Self::by_id`].)
    pub(super) fn empty(c: &Rc<pyrun::classes::PyClass>) -> Rc<Instance> {
        Rc::new(Instance {
            id: next_id(),
            class: ObjClass::Python(c.clone()),
            base: RefCell::new(Obj::None),
            attributes: RefCell::default(),
            plain: false,
            cache: OnceCell::new(),
        })
    }

    fn raw(
        class: ObjClass,
        base: Obj,
        attributes: Vec<(&'static str, Obj)>,
        plain: bool,
    ) -> Rc<Instance> {
        let inst = Rc::new(Instance {
            id: next_id(),
            class,
            base: RefCell::new(base),
            attributes: RefCell::new(attributes),
            plain,
            cache: OnceCell::new(),
        });
        INSTANCES.with(|t| t.borrow_mut().insert(inst.id, Rc::downgrade(&inst)));
        inst
    }

    /// The live object whose [`Instance::id`] this is.
    pub fn by_id(id: u64) -> Option<Rc<Instance>> {
        INSTANCES.with(|t| t.borrow().get(&id)?.upgrade())
    }

    /// `type(self)`.
    pub fn class(&self) -> Obj {
        match &self.class {
            ObjClass::Made(c) => Obj::MadeClass(c.clone()),
            ObjClass::Python(c) => pyrun::classes::object(c),
            class => super::dispatch::object(class.path(), true),
        }
    }

    /// The dotted name of the class (of a made class: of its base).
    pub fn path(&self) -> &'static str {
        self.class.path()
    }

    /// `type(self).__name__`.
    pub fn class_name(&self) -> String {
        self.class.name().to_string()
    }

    /// Whether Python code defines the class.
    pub fn is_python(&self) -> bool {
        matches!(self.class, ObjClass::Python(_))
    }

    /// Whether this is the class (not a base of it).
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

    /// `isinstance(self, cls)`, for the class's dotted path.
    pub fn is_instance(&self, path: &str) -> bool {
        if let ObjClass::Python(c) = &self.class {
            let class = super::dispatch::object(path, true);
            return pyrun::issubclass(&pyrun::classes::object(c), &class);
        }
        self.class.mro().any(|p| p == path)
    }

    /// `self.__dict__[name]`.
    pub fn find(&self, name: &str) -> Option<Obj> {
        let attributes = self.attributes.borrow();
        attributes
            .iter()
            .find(|(k, _)| *k == name)
            .map(|(_, v)| v.clone())
    }

    /// [`Self::find`] of an attribute that was at this place the last time.
    pub(super) fn find_near(&self, name: &str, place: &Cell<usize>) -> Option<Obj> {
        let attributes = self.attributes.borrow();
        if let Some((k, v)) = attributes.get(place.get())
            && *k == name
        {
            return Some(v.clone());
        }
        let at = attributes.iter().position(|(k, _)| *k == name)?;
        place.set(at);
        Some(attributes[at].1.clone())
    }

    /// Shows `f` the attribute, if it is at this place.
    #[inline]
    pub(super) fn look(&self, name: &'static str, place: usize, f: &mut dyn FnMut(&Obj)) -> bool {
        match self.attributes.borrow().get(place) {
            Some((k, v)) if std::ptr::eq(*k, name) => {
                f(v);
                true
            }
            _ => false,
        }
    }

    /// [`Self::set`] for a name from [`pyrun::code::id`] and an attribute that
    /// was at this place the last time.
    pub(super) fn set_near(&self, name: &'static str, value: Obj, place: &Cell<usize>) {
        let mut attributes = self.attributes.borrow_mut();
        let at = place.get();
        let near = attributes
            .get(at)
            .is_some_and(|(k, _)| std::ptr::eq(*k, name));
        let at = match near {
            true => Some(at),
            false => attributes.iter().position(|(k, _)| std::ptr::eq(*k, name)),
        };
        let old = match at {
            Some(at) => {
                place.set(at);
                std::mem::replace(&mut attributes[at].1, value)
            }
            None => {
                place.set(attributes.len());
                attributes.push((name, value));
                return;
            }
        };
        // (what it was may look at the object when it goes)
        drop(attributes);
        drop(old);
    }

    /// `self.name` for an attribute the object itself holds; an
    /// `AttributeError` if it was never set.
    pub fn attr(&self, name: &str) -> Obj {
        self.find(name).unwrap_or_else(|| self.no_attribute(name))
    }

    /// The same.
    pub fn get(&self, name: &str) -> Obj {
        self.attr(name)
    }

    /// `self.name = value`, not through a property.
    pub fn set(&self, name: &str, value: Obj) {
        let mut attributes = self.attributes.borrow_mut();
        match attributes.iter_mut().find(|(k, _)| *k == name) {
            Some(slot) => slot.1 = value,
            None => attributes.push((id(name), value)),
        }
    }

    /// Forgets the attributes.
    pub(super) fn clear(&self) {
        self.attributes.borrow_mut().clear();
    }

    /// `del self.name`.
    pub fn delete(&self, name: &str) {
        let mut attributes = self.attributes.borrow_mut();
        match attributes.iter().position(|(k, _)| *k == name) {
            Some(i) => drop(attributes.remove(i)),
            None => {
                drop(attributes);
                self.no_attribute(name)
            }
        }
    }

    /// `list(self.__dict__.items())`.
    pub fn attributes(&self) -> Vec<(String, Obj)> {
        let attributes = self.attributes.borrow();
        let named = attributes.iter().map(|(k, v)| (k.to_string(), v.clone()));
        named.collect()
    }

    /// `f()`, once for each object. (Only for what no change of the object
    /// makes out of date.)
    pub fn cached<T: 'static>(&self, f: impl FnOnce() -> T) -> Rc<T> {
        let v = self.cache.get_or_init(|| Rc::new(f()));
        v.clone().downcast().expect("one type for each class")
    }

    pub fn no_attribute(&self, name: &str) -> ! {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", self.class.name()),
        )
    }
}

impl fmt::Debug for Instance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "<{} object {}>", self.path(), self.id)
    }
}

// ---------------------------------------------------------------------------
// per-thread state

/// Where the numbers of new frames start, above any in a recorded event.
const FIRST_COUNT: i64 = 7_310_000;

thread_local! {
    static NEXT_ID: Cell<u64> = const { Cell::new(1) };
    static INSTANCES: RefCell<HashMap<u64, std::rc::Weak<Instance>>> = RefCell::default();
    /// Objects that an expression refers to ([`keep`]).
    static KEPT: RefCell<HashMap<u64, Rc<Instance>>> = RefCell::default();
    static FRAME_COUNT: Cell<i64> = const { Cell::new(FIRST_COUNT) };
    static DECODED: RefCell<HashMap<u64, Obj>> = RefCell::default();
    static WRITER: RefCell<Writer> = RefCell::default();
}

fn next_id() -> u64 {
    NEXT_ID.with(|c| {
        c.set(c.get() + 1);
        c.get()
    })
}

/// Keeps an object alive until [`reset`]: an [`Expr`] can only hold its
/// number (a `CoordinateSym` names its `ReferenceFrame`), because
/// expressions are shared between threads and these objects are not.
pub fn keep(inst: &Rc<Instance>) {
    KEPT.with(|k| k.borrow_mut().insert(inst.id, inst.clone()));
}

/// `ReferenceFrame._count += 1`, giving the number before.
pub fn next_frame_count() -> i64 {
    FRAME_COUNT.with(|c| c.replace(c.get() + 1))
}

/// Forgets the objects read from texts and the running counts.
pub fn reset() {
    let kept = KEPT.with(|k| std::mem::take(&mut *k.borrow_mut()));
    let decoded = DECODED.with(|d| std::mem::take(&mut *d.borrow_mut()));
    drop((kept, decoded));
    crate::tensor::data::reset();
    crate::algebras::quaternion::reset();
    crate::diffgeom::routes::reset();
    super::modules::reset();
    pyrun::class_nodes::reset();
    pyrun::reset();
    super::printers::reset();
    super::core::sieve::reset();
    INSTANCES.with(|t| t.borrow_mut().retain(|_, v| v.strong_count() > 0));
    FRAME_COUNT.with(|c| c.set(FIRST_COUNT));
    begin_answer();
}

/// Whether the object is a `Basic`, which the recordings mark as `expr`.
pub fn is_basic(i: &Instance) -> bool {
    if let ObjClass::Python(c) = &i.class {
        return c.is_basic();
    }
    super::objects::is_basic(i.path()) || super::matobj::is_other_domain(i.path())
}

/// The dotted name of a class object.
pub fn class_path(cls: &Obj) -> String {
    match cls {
        Obj::Entry(e) => e.target.to_string(),
        Obj::MadeClass(c) => c.bases[0].clone(),
        Obj::Run(p) if let Some(c) = p.class() => format!("test.{}", c.name),
        _ => not_ported("an object of a class of this kind"),
    }
}

// ---------------------------------------------------------------------------
// reading

/// The numbers in the texts that follow are for other objects.
pub fn forget_numbers() {
    let decoded = DECODED.with(|d| std::mem::take(&mut *d.borrow_mut()));
    drop(decoded);
}

/// The same, and what goes with the objects made so far.
pub fn forget() {
    forget_numbers();
    super::objects::forget();
    super::pyrun::nodes::forget();
}

/// The type that the recordings give with an object's text.
pub fn type_path(i: &Instance) -> &'static str {
    match &i.class {
        ObjClass::Python(c) if let Some(path) = c.path_in_sympy() => intern(&path),
        _ => numeric::type_path(i),
    }
}

/// Whether [`crate::testing::parse_object`] is for this text; the others are
/// expressions ([`crate::testing::parse`]).
pub fn is_instance(text: &str) -> bool {
    ["New_(", "Ref_(", "PyFunc_(", "PyClass_(", "Closure_("]
        .iter()
        .any(|m| text.contains(m))
        || text.starts_with("Xml_(")
        || text.starts_with("Gen_(")
        || text.starts_with("numbered_symbols_(")
        || text.starts_with("Random_(")
        || text.starts_with("PuiseuxRing_(")
        || text.starts_with("Method_(")
        || super::core::mpnum::written(text).is_some()
        || text.starts_with("Class_(")
        || text.starts_with("Keys_(")
        || text.starts_with("Values_(")
        || text.starts_with("ItemsView_(")
        || text.starts_with("Tuple(")
        || text.starts_with("Cycle_(")
        || text.starts_with("ImmutableDenseNDimArray(")
        || text
            .split_once('(')
            .is_some_and(|(p, _)| super::objects::PLAIN.contains(&p) || numeric::is_plain(p))
}

/// The object with this number in the texts read since [`reset`].
pub(crate) fn decoded(n: u64) -> Option<Obj> {
    DECODED.with(|d| d.borrow().get(&n).cloned())
}

pub(crate) fn set_decoded(n: u64, o: Obj) {
    DECODED.with(|d| d.borrow_mut().insert(n, o));
}

// ---------------------------------------------------------------------------
// writing

/// The numbers given to objects in the texts of one answer.
#[derive(Default)]
struct Writer {
    /// The attributes of number fields, by address, and what is there: an
    /// address must not get another object while the answer is written.
    fields: super::numberfields::Instances,
    /// Those of modules and quotient rings.
    modules: super::routes_agca::Instances,
    kept: Vec<Obj>,
    numbers: HashMap<(u8, u64), u64>,
    /// What the text at hand added to `numbers`.
    added: Vec<(u8, u64)>,
    /// Written in the text at hand.
    written: HashSet<u64>,
    /// How often each list, dict and set comes in the text at hand; with
    /// `sharing`, those that come more than once are numbered.
    places: HashMap<usize, usize>,
    sharing: bool,
    depth: usize,
    /// Writes objects without numbers, to sort a set by.
    blank: bool,
}

const INSTANCE: u8 = 0;
const CONTAINER: u8 = 1;
const MADE: u8 = 2;
const CODE: u8 = 3;

impl Writer {
    /// The object's number in this answer, and whether the text has it
    /// already.
    fn number(&mut self, kind: u8, id: u64) -> (u64, bool) {
        let next = self.numbers.len() as u64 + 1;
        let n = *self.numbers.entry((kind, id)).or_insert(next);
        if n == next {
            self.added.push((kind, id));
        }
        (n, !self.written.insert(n))
    }
}

fn writer<T>(f: impl FnOnce(&mut Writer) -> T) -> T {
    WRITER.with(|w| f(&mut w.borrow_mut()))
}

/// Replaces the objects read so far that `f` has something else for.
pub(crate) fn complete(f: impl Fn(&Obj) -> Option<Obj>) {
    DECODED.with(|d| {
        for o in d.borrow_mut().values_mut() {
            if let Some(done) = f(o) {
                *o = done;
            }
        }
    });
}

/// Starts the numbers of objects over.
pub fn begin_answer() {
    writer(|w| *w = Writer::default());
}

/// Runs `f`, which writes one text, with the writer set up for it: twice,
/// the first time only to see which containers come more than once.
pub(crate) fn one_text(f: &dyn Fn() -> String) -> String {
    if writer(|w| w.depth) > 0 {
        return f();
    }
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            writer(|w| w.depth = 0);
        }
    }
    let _leave = Leave;
    writer(|w| {
        w.depth = 1;
        w.sharing = false;
        w.blank = false;
        w.places.clear();
        w.written.clear();
        w.added.clear();
    });
    let text = f();
    if !writer(|w| w.places.values().any(|n| *n > 1)) {
        return text;
    }
    writer(|w| {
        for k in std::mem::take(&mut w.added) {
            w.numbers.remove(&k);
        }
        w.written.clear();
        w.sharing = true;
    });
    f()
}

/// The text of an object in the recorder's form.
pub fn encode(o: &Obj) -> String {
    one_text(&|| {
        let mut out = String::new();
        write(&mut out, o);
        out
    })
}

/// Writes `Ref_(n)` if this list, dict or set was in the text before; else
/// `body`, as `Shared_(n, ...)` if it comes again.
fn container(out: &mut String, at: usize, body: impl FnOnce(&mut String)) {
    let shared = writer(|w| {
        if w.blank {
            return None;
        }
        if !w.sharing {
            *w.places.entry(at).or_insert(0) += 1;
            return None;
        }
        (w.places.get(&at).copied() > Some(1)).then(|| w.number(CONTAINER, at as u64))
    });
    match shared {
        Some((n, true)) => out.push_str(&format!("Ref_({n})")),
        Some((n, false)) => {
            out.push_str(&format!("Shared_({n}, "));
            body(out);
            out.push(')');
        }
        None => body(out),
    }
}

fn separated<T>(out: &mut String, items: &[T], mut f: impl FnMut(&mut String, &T)) {
    for (i, x) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        f(out, x);
    }
}

fn write_dict(out: &mut String, items: &[(Obj, Obj)]) {
    out.push('{');
    separated(out, items, |out, (k, v)| {
        write(out, k);
        out.push_str(": ");
        write(out, v);
    });
    out.push('}');
}

/// The dict that `Options` is.
pub(super) fn option_items(opt: &Options) -> Vec<(Obj, Obj)> {
    let value = |v| match v {
        Value::Flag(b) => Obj::Bool(b),
        Value::Gens(v) => Obj::tuple(v.iter().cloned().map(Obj::Expr).collect()),
        Value::Domain(d) => Obj::Domain(d.clone()),
        Value::Names(v) => Obj::list(v.iter().map(|n| Obj::str(n)).collect()),
        Value::Order(o) => Obj::Order(o.clone()),
        Value::Int(n) => Obj::Int(n.clone()),
        Value::Str(t) => Obj::str(t),
        Value::Extension(Extension::True) => Obj::Bool(true),
        Value::Extension(Extension::Of(v)) => Obj::set(v.iter().cloned().map(Obj::Expr).collect()),
    };
    let items = opt.items().into_iter();
    items.map(|(k, v)| (Obj::str(k), value(v))).collect()
}

/// The same as a dict.
pub fn options_dict(opt: &Options) -> Obj {
    Obj::dict(option_items(opt))
}

/// Classes that the recordings (`_namespace` in oracle/exprenc.py) write
/// without their module, although `from sympy import *` does not give them.
const BARE: [&str; 11] = [
    "sympy.core.symbol.Str",
    "sympy.functions.combinatorial.numbers.udivisor_sigma",
    "sympy.functions.elementary.miscellaneous.IdentityFunction",
    "sympy.functions.elementary.piecewise.ExprCondPair",
    "sympy.logic.boolalg.Boolean",
    "sympy.logic.boolalg.Exclusive",
    "sympy.logic.boolalg.Xnor",
    "sympy.sets.fancysets.CartesianComplexRegion",
    "sympy.sets.fancysets.PolarComplexRegion",
    "sympy.sets.ordinals.OrdinalOmega",
    "sympy.sets.setexpr.SetExpr",
];

pub(crate) fn write(out: &mut String, o: &Obj) {
    match o {
        Obj::None => out.push_str("None"),
        Obj::Bool(b) => out.push_str(if *b { "True" } else { "False" }),
        Obj::Int(i) => out.push_str(&i.to_string()),
        Obj::Float(x) => out.push_str(&format!("float('{}')", super::pyrepr::float_repr(*x))),
        Obj::Str(s) => out.push_str(&super::pyrepr::str_repr(s)),
        Obj::PyRange(a, b, 1) => out.push_str(&format!("range({a}, {b})")),
        Obj::PyRange(a, b, c) => out.push_str(&format!("range({a}, {b}, {c})")),
        Obj::Tuple(t) => {
            out.push('(');
            for x in t.iter() {
                write(out, x);
                out.push_str(", ");
            }
            out.push(')');
        }
        Obj::List(l) => container(out, Rc::as_ptr(l) as *const u8 as usize, |out| {
            out.push('[');
            separated(out, &l.borrow(), write);
            out.push(']');
        }),
        Obj::Dict(d) => container(out, Rc::as_ptr(d) as *const u8 as usize, |out| {
            write_dict(out, &d.borrow());
        }),
        Obj::Set(v) => container(out, v.address(), |out| {
            write_set(out, "Set_", v);
        }),
        Obj::FrozenSet(v) => write_set(out, "FrozenSet_", v),
        Obj::Matrix(m) => out.push_str(&crate::testing::encode_matrix(&m.borrow())),
        Obj::Expr(e) => {
            writer(|w| w.modules.of(o));
            out.push_str(&crate::testing::encode(e));
        }
        Obj::UndefFunction(f) => out.push_str(&crate::testing::encode_function(f)),
        Obj::Inst(i) if let Some(m) = super::matobj::shown(i) => write(out, &m),
        Obj::Inst(i) if let Some(name) = super::core::plain::domain_text(i) => {
            out.push_str(name);
        }
        Obj::Inst(i) if i.is(super::objects::MPMATRIX) => {
            out.push_str("mpmatrix_(");
            write(out, &i.base());
            out.push(')');
        }
        Obj::Inst(i) if i.is(super::objects::ARRAY) => {
            out.push_str("Array_(");
            write(out, &i.get("typecode"));
            out.push_str(", ");
            write(out, &i.base());
            out.push(')');
        }
        Obj::Inst(i) if i.is(super::objects::RANDOM) => {
            out.push_str("Random_(");
            write(out, &i.base());
            out.push(')');
        }
        // (see routes_ring_series.rs)
        Obj::Inst(i) if i.is("sympy.polys.rings.PolyElement") => {
            not_ported("an element of a ring with the order of a set of symbols")
        }
        Obj::Inst(i) => write_instance(out, i),
        Obj::Options(opt) => {
            let items = option_items(opt);
            let at = Rc::as_ptr(opt) as *const u8 as usize;
            let (n, _) = writer(|w| w.number(CONTAINER, at as u64));
            out.push_str(&format!("New_({n}, '{}', ", super::objects::OPTIONS));
            write_dict(out, &items);
            out.push_str(", {})");
        }
        Obj::Py(_) if let Some(i) = writer(|w| w.fields.of(o)) => {
            writer(|w| w.kept.push(o.clone()));
            write_instance(out, &i);
        }
        o if let Some(i) = writer(|w| w.modules.of(o)) => {
            writer(|w| w.kept.push(o.clone()));
            write_instance(out, &i);
        }
        Obj::Py(p) if super::minidom::find(o).is_some() => out.push_str(&p.text()),
        Obj::MadeClass(c) => write_made_class(out, c),
        Obj::Lambda(f) if f.origin == Origin::Compiled => {
            let source = f.source.as_deref().expect("it was compiled from it");
            out.push_str(&format!("Lambda_({}, {{", super::pyrepr::str_repr(source)));
            let mut names = f.captured();
            names.in_order_by(|a, b| a.0.cmp(&b.0));
            separated(out, &names, |out, (k, v)| {
                out.push_str(&format!("{}: ", super::pyrepr::str_repr(k)));
                match v {
                    // (also those that `from sympy import *` has)
                    Obj::Entry(e) => out.push_str(e.target),
                    v => write(out, v),
                }
            });
            out.push_str("})");
        }
        Obj::Lambda(f) => write_function(out, f),
        Obj::Run(p) => match &**p {
            PyObj::Class(c) => write_python_class(out, c),
            PyObj::Native(n) => write_native(out, p, n),
            PyObj::Closure(f) => write_closure(out, p, f),
            PyObj::ClassMethod(f) => {
                out.push_str("ClassMethod_(");
                write(out, f);
                out.push(')');
            }
            _ => not_ported(format!("writing a {}", type_name(o))),
        },
        Obj::Method(m) => {
            out.push_str("Method_(");
            write(out, &m.0);
            out.push_str(&format!(", {})", super::pyrepr::str_repr(&m.1)));
        }
        Obj::Entry(e) if e.target == "object:SingletonRegistry" => out.push_str("sympy.S"),
        Obj::Entry(e) if e.target == "sympy.core.basic.Basic.__new__" => {
            let new = super::strategies::shared("sympy.core.basic", "Basic.__new__", 0);
            write(out, &new.expect("known"));
        }
        Obj::Entry(e) if super::lambdify::is_module(e.target) => {
            out.push_str(&format!("Module_('{}')", e.target));
        }
        Obj::Entry(e) if e.target.starts_with("mpmath.") => {
            out.push_str(&format!("mpmath_('{}')", &e.target[7..]));
        }
        Obj::Entry(e) if e.target.starts_with("math.") || e.target.starts_with("cmath.") => {
            out.push_str(e.target);
        }
        Obj::Entry(e)
            if ["sympy.", "builtins.", "numpy."]
                .iter()
                .any(|p| e.target.starts_with(p)) =>
        {
            // a class or function in an attribute: its name, dotted unless
            // `from sympy import *` has it
            match e.target.rsplit('.').next().and_then(default_global) {
                Some(g) if e.kind == NsKind::Type && g.target == e.target => out.push_str(g.name),
                _ if BARE.contains(&e.target) => {
                    out.push_str(e.target.rsplit('.').next().expect("a name"));
                }
                _ => out.push_str(e.target),
            }
        }
        Obj::Order(o) => out.push_str(&format!("sympy.{}", o.name())),
        Obj::Iter(it) if let Some(state) = it.numbered_state() => {
            out.push_str("numbered_symbols_(");
            separated(out, &state, write);
            out.push(')');
        }
        Obj::Py(p) if !p.text().starts_with("New_(") => out.push_str(&p.text()),
        o => match crate::testing::encode_obj(o) {
            Some((_, text)) if let Some(m) = super::domainmatrix::as_matrix(o) => {
                write_matrix(out, m, &text)
            }
            // (its parts have numbers of their own)
            Some((_, text)) if !text.starts_with("New_(") => out.push_str(&text),
            _ => not_ported(format!("writing a {}", type_name(o))),
        },
    }
}

fn write_set(out: &mut String, name: &str, items: &PySet) {
    let mut items: Vec<(String, &Obj)> = items.iter().map(|x| (anonymous(x), x)).collect();
    items.in_order_by(|a, b| a.0.cmp(&b.0));
    out.push_str(name);
    out.push_str("([");
    separated(out, &items, |out, (_, x)| write(out, x));
    out.push_str("])");
}

/// A short text without numbers, to sort by.
fn anonymous(o: &Obj) -> String {
    let old = writer(|w| std::mem::replace(&mut w.blank, true));
    let mut out = String::new();
    write(&mut out, o);
    writer(|w| w.blank = old);
    out
}

/// Writes a DomainMatrix or its `rep`, whose own `text` numbers them from 1.
fn write_matrix(out: &mut String, m: &super::domainmatrix::MatrixObj, text: &str) {
    let parts = text.matches("New_(").count();
    let whole = usize::from(text.starts_with("New_(1, 'sympy.polys.matrices.domainmatrix"));
    if parts == 0 {
        out.push_str(text);
        return;
    }
    if parts != 1 + whole {
        not_ported("writing a DomainMatrix of objects with state");
    }
    // (two numbers, as the matrix does not keep its `rep` as an object)
    let at = std::ptr::from_ref(m).addr() as u64;
    let mut text = text.to_string();
    for part in 0..parts {
        let (n, old) = writer(|w| w.number(CONTAINER, at + part as u64));
        if old {
            out.push_str(&format!("Ref_({n})"));
            return;
        }
        text = text.replacen(&format!("New_({}, ", part + 1), &format!("New#({n}, "), 1);
    }
    out.push_str(&text.replace("New#(", "New_("));
}

fn write_instance(out: &mut String, i: &Rc<Instance>) {
    if let Some((_, t)) = crate::testing::encode_obj(&Obj::Inst(i.clone())) {
        out.push_str(&t);
        return;
    }
    let path = i.path();
    if path == super::objects::CYCLE {
        out.push_str("Cycle_(");
        write(out, &i.base());
        out.push(')');
        return;
    }
    if path == super::objects::MODULE {
        out.push_str("Module_(");
        write(out, &i.base());
        out.push(')');
        return;
    }
    if path == super::objects::NDARRAY {
        let args = i.args();
        out.push_str("ImmutableDenseNDimArray(");
        write(out, &args[0]);
        let shape = super::dispatch::iterate(&args[1]);
        let shape: Vec<String> = shape.iter().map(encode).collect();
        out.push_str(&match &shape[..] {
            [n] => format!(", ({n},))"),
            v => format!(", ({}))", v.join(", ")),
        });
        return;
    }
    if let Some(text) = super::core::mpnum::text(i)
        .or_else(|| super::frontends::pattern::text(i))
        .or_else(|| super::core::views::text(i))
    {
        out.push_str(&text);
        return;
    }
    if i.plain {
        // (`from sympy import *` has Tuple)
        let name = path.rsplit('.').next().and_then(default_global);
        out.push_str(match name {
            Some(g) if g.kind == NsKind::Type && g.target == path => g.name,
            _ => path,
        });
        out.push('(');
        separated(out, &i.args(), write);
        out.push(')');
        return;
    }
    if writer(|w| w.blank) {
        out.push_str(&format!("{}(", i.class.path()));
        write(out, &i.base());
        let name = match i.find("name") {
            Some(Obj::Str(s)) => s.to_string(),
            Some(o) => format!("{o:?}"),
            None => "None".to_string(),
        };
        out.push_str(&format!(", {name})"));
        return;
    }
    let (n, old) = writer(|w| w.number(INSTANCE, i.id));
    if old {
        out.push_str(&format!("Ref_({n})"));
        return;
    }
    out.push_str(&format!("New_({n}, "));
    match &i.class {
        ObjClass::Made(m) => write_made_class(out, m),
        ObjClass::Python(c) => write_python_class(out, c),
        class => out.push_str(&format!("'{}'", class.path())),
    }
    out.push_str(", ");
    write(out, &i.base());
    out.push_str(", {");
    let frame = i.path() == "sympy.physics.vector.frame.ReferenceFrame";
    separated(out, &i.attributes.borrow(), |out, (k, v)| {
        out.push_str(&super::pyrepr::str_repr(k));
        out.push_str(": ");
        match v {
            Obj::Int(c) if frame && *k == "index" => out.push_str(&format!("Count_({c})")),
            v => write(out, v),
        }
    });
    out.push_str("})");
}

/// `New_(...)` or `Ref_(...)` for an expression that has more state than its
/// constructor's text gives. `id` tells the object apart.
pub(crate) fn write_expr_state(
    out: &mut String,
    id: usize,
    path: &str,
    args: &[Expr],
    attributes: &[(&str, Obj)],
) {
    let class = |out: &mut String| out.push_str(&format!("'{path}'"));
    write_state(out, id, &class, args, attributes);
}

/// The same for a node whose class Python code defines.
pub(crate) fn write_node(
    out: &mut String,
    id: usize,
    class: &Obj,
    args: &[Expr],
    attributes: &[(&str, Obj)],
) {
    write_state(out, id, &|out| write(out, class), args, attributes);
}

fn write_state(
    out: &mut String,
    id: usize,
    class: &dyn Fn(&mut String),
    args: &[Expr],
    attributes: &[(&str, Obj)],
) {
    let (n, old) = writer(|w| w.number(CONTAINER, id as u64));
    if old {
        out.push_str(&format!("Ref_({n})"));
        return;
    }
    out.push_str(&format!("New_({n}, "));
    class(out);
    out.push_str(", (");
    for a in args {
        write(out, &Obj::Expr(a.clone()));
        out.push_str(", ");
    }
    out.push_str("), {");
    separated(out, attributes, |out, (k, v)| {
        out.push_str(&format!("'{k}': "));
        match v {
            // The recorder writes a copy, which is never shared. (Here it is
            // made for this text only: another may get its address.)
            Obj::Dict(d) if *k == "_assumptions_orig" => write_dict(out, &d.borrow()),
            v => write(out, v),
        }
    });
    out.push_str("})");
}

/// `Ref_(n)` or `New_(...)` for the object with this id.
pub(crate) fn obj_by_id(id: u64) -> Obj {
    Instance::by_id(id).map_or_else(
        || not_ported("an expression whose object is gone"),
        Obj::Inst,
    )
}

fn write_made_class(out: &mut String, c: &Rc<MadeClass>) {
    if writer(|w| w.blank) {
        out.push_str(&c.name);
        return;
    }
    let (n, old) = writer(|w| w.number(MADE, Rc::as_ptr(c) as usize as u64));
    if old {
        out.push_str(&format!("Ref_({n})"));
        return;
    }
    out.push_str(&format!("Class_({n}, '{}', (", c.name));
    for b in &c.bases {
        out.push_str(&format!("'{b}', "));
    }
    out.push_str("), {");
    let mut attrs = c.attributes.borrow().clone();
    attrs.in_order_by(|a, b| a.0.cmp(&b.0));
    separated(out, &attrs, |out, (k, v)| {
        out.push_str(&format!("{}: ", super::pyrepr::str_repr(k)));
        write(out, v);
    });
    out.push_str("})");
}

/// Writes `Ref_(n)` if the text has the object already, or only `blank` to
/// sort by; else the start, `name(n, `, and the caller goes on (`true`).
fn write_code(out: &mut String, name: &str, id: usize, blank: &str) -> bool {
    if writer(|w| w.blank) {
        out.push_str(blank);
        return false;
    }
    let (n, old) = writer(|w| w.number(CODE, id as u64));
    if old {
        out.push_str(&format!("Ref_({n})"));
        return false;
    }
    out.push_str(&format!("{name}({n}, "));
    true
}

fn write_names(out: &mut String, names: &[(String, Obj)]) {
    out.push('{');
    separated(out, names, |out, (k, v)| {
        out.push_str(&format!("{}: ", super::pyrepr::str_repr(k)));
        write(out, v);
    });
    out.push('}');
}

fn write_function(out: &mut String, f: &Rc<pyrun::Function>) {
    let Some(source) = &f.source else {
        not_ported("writing a function made as Python code ran")
    };
    if let Origin::SymPy(at) = f.origin {
        if write_code(out, "Closure_", Rc::as_ptr(f) as usize, at.name) {
            let (module, name, index) = (at.module, at.name, at.index);
            out.push_str(&format!("'{module}', '{name}', {index}, "));
            write_names(out, &f.captured());
            out.push(')');
        }
        return;
    }
    let source = super::pyrepr::str_repr(source);
    if !write_code(out, "PyFunc_", Rc::as_ptr(f) as usize, &source) {
        return;
    }
    out.push_str(&format!("{source}, "));
    // (`lambdify` always puts the module `builtins` there)
    let builtins = |o: &Obj| matches!(o, Obj::Entry(e) if e.target == "builtins");
    let mut names = f.captured();
    names.retain(|(_, v)| !builtins(v));
    write_names(out, &names);
    let (defaults, keyword) = (f.defaults.borrow(), f.keyword_defaults.borrow());
    // (only `lambdify` sets one)
    let doc = f.attribute("__doc__");
    if !defaults.is_empty() || !keyword.is_empty() || doc.is_some() {
        out.push_str(", ");
        write(out, &Obj::tuple(defaults.clone()));
    }
    if !keyword.is_empty() || doc.is_some() {
        out.push_str(", ");
        write_names(out, &keyword);
    }
    if let Some(doc) = doc {
        out.push_str(", ");
        write(out, &doc);
    }
    out.push(')');
}

fn write_native(out: &mut String, at: &Rc<PyObj>, n: &pyrun::Native) {
    let of_predicate = |o: &Obj| matches!(o, Obj::Expr(p) if p.is_a(Tag::Predicate));
    if n.captured.iter().any(of_predicate) {
        not_ported("writing the handler of a predicate of SymPy's");
    }
    let (module, name) = n.target.rsplit_once('.').expect("a path");
    if let Some((module, name, captured)) = n.place() {
        if write_code(out, "Closure_", Rc::as_ptr(at) as usize, n.target) {
            out.push_str(&format!("'{module}', '{name}', 0, "));
            write_names(out, &captured);
            if !n.defaults().is_empty() {
                out.push_str(", ");
                write(out, &Obj::tuple(n.defaults().to_vec()));
            }
            out.push(')');
        }
        return;
    }
    if !n.captured.is_empty() {
        not_ported(format!("writing what {} returned", n.target));
    }
    if write_code(out, "Closure_", Rc::as_ptr(at) as usize, n.target) {
        // (`Native::lambda`)
        let (name, index) = name.split_once('#').unwrap_or((name, "0"));
        out.push_str(&format!("'{module}', '{name}', {index}, {{}})"));
    }
}

fn write_closure(out: &mut String, at: &Rc<PyObj>, f: &pyrun::Closure) {
    if write_code(out, "Closure_", Rc::as_ptr(at) as usize, &f.name) {
        out.push_str(&format!("'{}', '{}', {}, ", f.module, f.name, f.index));
        let mut captured = f.captured.borrow().clone();
        let defaults = captured
            .iter()
            .position(|(k, _)| k == pyrun::Closure::DEFAULTS);
        let defaults = defaults.map(|i| captured.remove(i).1);
        write_names(out, &captured);
        if let Some(v) = defaults {
            out.push_str(", ");
            write(out, &v);
        }
        out.push(')');
    }
}

fn write_python_class(out: &mut String, c: &Rc<PyClass>) {
    let Some((source, early)) = &c.source else {
        if let Some(path) = c.path_in_sympy() {
            return out.push_str(&format!("'{path}'"));
        }
        not_ported("writing a class made as Python code ran")
    };
    if !write_code(out, "PyClass_", Rc::as_ptr(c) as usize, &c.name) {
        return;
    }
    out.push_str(&format!("{}, ", super::pyrepr::str_repr(source)));
    write_names(out, early);
    out.push_str(", ");
    write_names(out, &c.later());
    out.push(')');
}

/// A class made at run time, before its attributes are set.
pub fn made_class(name: &str, bases: &[String]) -> Rc<MadeClass> {
    Rc::new(MadeClass {
        name: name.to_string(),
        bases: bases.to_vec(),
        attributes: RefCell::default(),
    })
}

/// `type(a) is type(b)`.
pub fn same_class(a: &Instance, b: &Instance) -> bool {
    a.class.same(&b.class)
}

/// A Python `int`.
pub fn int(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}
