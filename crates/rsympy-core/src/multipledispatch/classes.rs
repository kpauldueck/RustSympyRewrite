//! Python's classes, as far as multiple dispatch looks at them: a name, an
//! MRO, `issubclass` and `hash`.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::LazyLock;

use crate::combinatorics::pyset::PyHash;
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::{CLASSES, ClassId};
use crate::parsing::dispatch;
use crate::parsing::instance::MadeClass;
use crate::parsing::namespace::NsKind;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::{self, classes::PyClass};

use super::generated_classes::KNOWN;

/// What `issubclass(_, cls)` goes by.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Check {
    /// The MRO.
    Mro,
    /// An abstract base class: also by what was registered, or by the
    /// methods a class has.
    Abstract,
    /// A protocol that `issubclass` refuses.
    Raises,
}

/// A row of the table of SymPy's classes and Python's builtins.
pub(super) struct KnownClass {
    pub name: &'static str,
    /// `cls.__module__ + '.' + cls.__qualname__`.
    pub path: &'static str,
    /// The rows of `cls.__mro__`.
    pub mro: &'static [u16],
    /// The abstract base classes that count this one as a subclass although
    /// its MRO lacks them.
    pub others: &'static [u16],
    pub check: Check,
}

static BY_PATH: LazyLock<HashMap<&'static str, usize>> =
    LazyLock::new(|| KNOWN.iter().enumerate().map(|(i, c)| (c.path, i)).collect());

/// Whether the table has the class.
pub(crate) fn is_known(path: &str) -> bool {
    BY_PATH.contains_key(path)
}

struct Data {
    name: String,
    /// The row of a class in the table.
    known: Option<usize>,
    /// `cls.__mro__` without the class itself.
    above: Vec<Class>,
    hash: i64,
    /// The class object it was found from.
    made: Option<Made>,
}

/// A class object that is in no table.
#[derive(Clone)]
enum Made {
    /// `type(name, bases, attributes)`.
    Called(Rc<MadeClass>),
    /// By a `class` statement.
    Stated(Rc<PyClass>),
}

impl Made {
    fn is(&self, other: &Made) -> bool {
        match (self, other) {
            (Made::Called(a), Made::Called(b)) => Rc::ptr_eq(a, b),
            (Made::Stated(a), Made::Stated(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// A Python class. Two are equal when they are the same object.
#[derive(Clone)]
pub struct Class(Rc<Data>);

impl PartialEq for Class {
    fn eq(&self, other: &Class) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Class {}

impl Hash for Class {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i64(self.0.hash);
    }
}

impl PyHash for Class {
    fn py_hash(&self) -> u64 {
        self.0.hash as u64
    }
}

impl fmt::Debug for Class {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "<class '{}'>", self.path())
    }
}

thread_local! {
    static OF_ROW: RefCell<HashMap<usize, Class>> = RefCell::default();
    static OF_MADE: RefCell<Vec<Class>> = const { RefCell::new(Vec::new()) };
    static NEXT: Cell<i64> = const { Cell::new(0x07f0_0000_0000) };
}

/// A hash for an object that Python would hash by its address: other than
/// all before it.
pub(super) fn next_hash() -> i64 {
    NEXT.with(|n| n.replace(n.get() + 1))
}

/// Forgets the classes found from the objects of an event.
pub(crate) fn reset() {
    OF_MADE.with_borrow_mut(Vec::clear);
}

impl Class {
    /// `class name(*bases): pass`, for bases that Python lets a class have
    /// together. Raises `TypeError` if they have no consistent MRO.
    pub fn new(name: &str, bases: &[Class]) -> Class {
        Class::with_hash(name, bases, next_hash())
    }

    /// The same for a class whose `hash()` is known.
    pub fn with_hash(name: &str, bases: &[Class], hash: i64) -> Class {
        Class::make(name, bases, hash, None)
    }

    fn make(name: &str, bases: &[Class], hash: i64, made: Option<Made>) -> Class {
        let bases = match bases {
            [] => vec![Class::object()],
            b => b.to_vec(),
        };
        if (bases.iter().enumerate()).any(|(i, b)| bases[..i].contains(b)) {
            raise(ErrorKind::TypeError, "duplicate base class");
        }
        Class(Rc::new(Data {
            name: name.to_string(),
            known: None,
            above: merge(&bases),
            hash,
            made,
        }))
    }

    /// `object`.
    pub fn object() -> Class {
        Class::builtin("object")
    }

    /// `builtins.<name>`, or a type that has no name there (`NoneType`).
    pub fn builtin(name: &str) -> Class {
        Class::known(&format!("builtins.{name}"))
    }

    /// The class of SymPy or `builtins` whose `module.qualname` is `path`.
    pub fn known(path: &str) -> Class {
        match BY_PATH.get(path) {
            Some(&row) => Class::of_row(row),
            None => not_ported(format!("the MRO of the class {path}")),
        }
    }

    fn of_row(row: usize) -> Class {
        if let Some(c) = OF_ROW.with_borrow(|t| t.get(&row).cloned()) {
            return c;
        }
        let above = &KNOWN[row].mro[1..];
        let class = Class(Rc::new(Data {
            name: KNOWN[row].name.to_string(),
            known: Some(row),
            above: above.iter().map(|&r| Class::of_row(r.into())).collect(),
            hash: next_hash(),
            made: None,
        }));
        OF_ROW.with_borrow_mut(|t| t.insert(row, class.clone()));
        class
    }

    /// The class of the nodes with this id.
    pub fn of(id: ClassId) -> Class {
        Class::known(CLASSES[id as usize].path)
    }

    /// The class that `o` is; `None` if `isinstance(o, type)` is false.
    pub fn from_obj(o: &Obj) -> Option<Class> {
        match o {
            Obj::Entry(e) if e.kind == NsKind::Type => Some(Class::known(e.target)),
            Obj::MadeClass(c) => Some(Class::of_made(Made::Called(c.clone()))),
            Obj::Run(p) => p.class().map(|c| Class::of_made(Made::Stated(c.clone()))),
            Obj::UndefFunction(_) => not_ported("multiple dispatch on an undefined function"),
            _ => None,
        }
    }

    fn of_made(made: Made) -> Class {
        let same = |k: &&Class| k.0.made.as_ref().is_some_and(|m| m.is(&made));
        if let Some(k) = OF_MADE.with_borrow(|t| t.iter().find(same).cloned()) {
            return k;
        }
        let (name, bases): (_, Vec<Class>) = match &made {
            Made::Called(c) => (&c.name, c.bases.iter().map(|b| Class::known(b)).collect()),
            Made::Stated(c) => {
                let base = |b| Class::from_obj(b).expect("a base is a class");
                (&c.name, c.bases.iter().map(base).collect())
            }
        };
        let class = Class::make(name, &bases, next_hash(), Some(made.clone()));
        OF_MADE.with_borrow_mut(|t| t.push(class.clone()));
        class
    }

    /// The class object.
    pub fn to_obj(&self) -> Obj {
        match (&self.0.made, self.0.known) {
            (Some(Made::Called(c)), _) => Obj::MadeClass(c.clone()),
            (Some(Made::Stated(c)), _) => pyrun::classes::object(c),
            (_, Some(row)) => dispatch::object(KNOWN[row].path, true),
            _ => not_ported(format!("the class object {}", self.name())),
        }
    }

    /// `type(o)`.
    pub fn type_of(o: &Obj) -> Class {
        let name = match o {
            Obj::None => "NoneType",
            Obj::Bool(_) => "bool",
            Obj::Int(_) => "int",
            Obj::Float(_) => "float",
            Obj::Complex(..) => "complex",
            Obj::Str(_) => "str",
            Obj::Bytes(_) => "bytes",
            Obj::PyRange(..) => "range",
            Obj::Ellipsis => "ellipsis",
            Obj::Tuple(_) => "tuple",
            Obj::List(_) => "list",
            Obj::Dict(_) => "dict",
            Obj::Set(_) => "set",
            Obj::FrozenSet(_) => "frozenset",
            Obj::Slice(_) => "slice",
            Obj::Lambda(_) => "function",
            Obj::MadeClass(_) => "type",
            Obj::Run(p) if p.class().is_some() => "type",
            // (the class of an undefined function's value is that function)
            Obj::Expr(e) if e.cls() != ClassId::AppliedUndef => return Class::of(e.cls()),
            Obj::Inst(i) => {
                let class = i.class();
                return Class::from_obj(&class).expect("the class of an object");
            }
            o => not_ported(format!("type() of {o:?}")),
        };
        Class::builtin(name)
    }

    /// `cls.__name__`.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    fn path(&self) -> &str {
        self.0.known.map_or(self.name(), |row| KNOWN[row].path)
    }

    /// `type.mro(cls)`.
    pub fn mro(&self) -> Vec<Class> {
        let mut mro = vec![self.clone()];
        mro.extend(self.0.above.iter().cloned());
        mro
    }

    /// `hash(cls)`.
    pub fn hash_value(&self) -> i64 {
        self.0.hash
    }

    /// `issubclass(self, other)`.
    pub fn is_subclass(&self, other: &Class) -> bool {
        let refuse = || not_ported(format!("issubclass({}, {})", self.path(), other.path()));
        let check = other.0.known.map_or(Check::Mro, |row| KNOWN[row].check);
        if check == Check::Raises {
            refuse();
        }
        if self == other || self.0.above.contains(other) {
            return true;
        }
        if check == Check::Mro {
            // (a class made below an abstract one is abstract too)
            let below = other.0.known.is_none().then_some(&other.0.above);
            let asks = |c: &Class| c.0.known.is_some_and(|r| KNOWN[r].check != Check::Mro);
            if below.is_some_and(|b| b.iter().any(asks)) {
                refuse();
            }
            return false;
        }
        let counted = |c: &Class| {
            let row = c.0.known.map(|r| KNOWN[r].others);
            let other = other.0.known.map(|r| r as u16);
            matches!((row, other), (Some(row), Some(o)) if row.contains(&o))
        };
        if counted(self) || self.0.above.iter().any(counted) {
            return true;
        }
        if self.0.known.is_none() {
            // (it goes by the methods of the class)
            refuse();
        }
        false
    }
}

/// The C3 linearization of a class with these bases, without the class.
fn merge(bases: &[Class]) -> Vec<Class> {
    let mut lists: Vec<Vec<Class>> = bases.iter().map(Class::mro).collect();
    lists.push(bases.to_vec());
    let mut out = Vec::new();
    loop {
        lists.retain(|l| !l.is_empty());
        if lists.is_empty() {
            return out;
        }
        let good = |c: &&Class| !lists.iter().any(|l| l[1..].contains(c));
        let Some(next) = lists.iter().map(|l| &l[0]).find(good).cloned() else {
            raise(
                ErrorKind::TypeError,
                "Cannot create a consistent method resolution order (MRO) for bases",
            );
        };
        for l in &mut lists {
            if l[0] == next {
                l.remove(0);
            }
        }
        out.push(next);
    }
}
