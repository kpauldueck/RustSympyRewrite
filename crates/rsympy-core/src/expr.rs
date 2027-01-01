//! Expression nodes.
//!
//! An [`Expr`] is a shared, immutable SymPy object: its class (a
//! [`ClassId`]), any atomic payload (an integer's value, a symbol's name)
//! and its `args`. Structural equality and hashing follow `Basic.__eq__`
//! and `_hashable_content`. Each node carries its own `_assumptions`
//! knowledge base, filled in as facts are asked, like SymPy's.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

use rsympy_mpf::Mpf;
use rsympy_num::{Int, Rational};

use crate::facts::{Fact, FactCell, Kb};
use crate::generated::{CLASSES, ClassId, ClassInfo, Flag, Method, NUM_CLASSES, Tag};
use crate::parsing::Obj;

/// A SymPy expression (any `Basic`).
///
/// # In an application
///
/// These look at an expression and are safe: [`args`](Expr::args),
/// [`arg`](Expr::arg), [`class_name`](Expr::class_name),
/// [`free_symbols`](Expr::free_symbols), [`has`](Expr::has),
/// [`preorder`](Expr::preorder), [`name`](Expr::name), `==`, `clone()`.
///
/// The other methods are the engine's own and not shown here. They calculate (`subs`, `diff`,
/// `expand`, `rewrite`, `is_positive`, ...) in the calling thread, without a
/// time limit, and panic where SymPy raises an exception. The functions of
/// the crate `rsympy` with the same names give a `Result` instead:
/// `rsympy::subs(&e, &x, 3)?`, not `e.subs(...)`. Its `run` makes any code
/// safe that uses these methods or the operators `+ - * /`.
#[derive(Clone)]
pub struct Expr(pub(crate) Arc<Node>);

pub(crate) struct Node {
    pub(crate) cls: ClassId,
    pub(crate) data: Data,
    args: Args,
    hash: u64,
    pub(crate) facts: FactCell,
    /// The `is_commutative` slot attribute that `AssocOp._from_args` and
    /// `Pow.__new__` set (`None`: the class has no such slot). It answers
    /// `obj.is_commutative` directly but is not part of `_assumptions`, so
    /// `_ask` still runs the class's commutative handler when another fact
    /// needs it.
    pub(crate) commutative_slot: Option<Option<bool>>,
    /// Which symbols and functions may be in it ([`Expr::lacks`],
    /// [`Expr::cannot_hold`]).
    symbols: u64,
}

/// The args of a node: one or two, as most have, are in the node itself.
enum Args {
    One([Expr; 1]),
    Two([Expr; 2]),
    /// None at all, or more.
    Other(Box<[Expr]>),
    /// Those of a `Data::Poly`, which are made when they are asked for.
    Poly,
}

impl Args {
    fn new(args: Vec<Expr>) -> Args {
        match <[Expr; 2]>::try_from(args) {
            Ok(two) => Args::Two(two),
            Err(args) => match <[Expr; 1]>::try_from(args) {
                Ok(one) => Args::One(one),
                Err(args) => Args::Other(args.into_boxed_slice()),
            },
        }
    }
}

/// A `Poly` with its args: its expression is often never looked at.
pub(crate) struct PolyNode {
    pub(crate) poly: crate::polys::Poly,
    args: OnceLock<Box<[Expr]>>,
}

impl PolyNode {
    pub(crate) fn new(poly: crate::polys::Poly) -> PolyNode {
        PolyNode {
            poly,
            args: OnceLock::new(),
        }
    }

    /// `Poly.args`.
    fn args(&self) -> &[Expr] {
        self.args.get_or_init(|| {
            let gens = self.poly.gens.iter().cloned();
            std::iter::once(self.poly.as_expr()).chain(gens).collect()
        })
    }
}

impl PartialEq for PolyNode {
    fn eq(&self, other: &PolyNode) -> bool {
        self.poly == other.poly
    }
}

impl Eq for PolyNode {}

impl Hash for PolyNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.poly.hash(state);
    }
}

/// The atomic part of a node's `_hashable_content`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Data {
    None,
    /// `Integer.p` (also for `Zero`, `One`, `NegativeOne`).
    Int(Int),
    /// `Rational.p/q`, with `q > 1` (also for `Half`).
    Rat(Box<Rational>),
    /// `Float._mpf_` and `Float._prec`.
    Float(Box<(Mpf, i64)>),
    Sym(Arc<SymbolData>),
    /// An undefined function's name, for `AppliedUndef` nodes.
    Undef(Arc<UndefData>),
    /// A `WildFunction`'s `name` and `nargs` attributes, which its
    /// `__eq__` and `__hash__` ignore (they compare `args` only).
    WildFunction(Arc<WildFunctionData>),
    /// `Str.name`.
    Str(Arc<str>),
    /// `Permutation._array_form`.
    Perm(Arc<Vec<usize>>),
    /// `Subs._hashable_content()`, by which `Subs` compare equal instead of
    /// by their args (see `subs_node`).
    Subs(Arc<Vec<Expr>>),
    /// Python attributes of the object that are neither in its `args` nor in
    /// its `_hashable_content`: how a BaseVector prints, ...
    Attrs(Arc<Attrs>),
    /// What `sympy.tensor.tensor` keeps on an object besides its args
    /// (never part of a comparison).
    Tens(Arc<crate::tensor::tensor::TensState>),
    /// Python's `None` among the args of an object, on a `Str` node (see
    /// [`Expr::py_none`]).
    PyNone,
    /// A `Subs` whose `_hashable_content()` needs unported code: comparing
    /// it with a `Subs` of other args raises `NotPortedYet`.
    SubsUnknown,
    /// What an `IndexedBase` has beside its args.
    IndexedBase(Arc<crate::tensor::indexed::IndexedBaseData>),
    /// A `Poly` or `PurePoly`.
    Poly(Arc<PolyNode>),
    /// A `GroebnerBasis`.
    Groebner(Arc<crate::polys::groebner::GroebnerBasis>),
    /// A `ComplexRootOf`, which its args do not take part in comparing.
    Root(Arc<crate::polys::rootoftools::RootOf>),
    /// A `RootSum`, likewise.
    RootSum(Arc<crate::polys::rootoftools::RootSum>),
    /// The class of the object, if Python code derives it from SymPy's.
    Class(Arc<crate::parsing::pyrun::class_nodes::ClassRef>),
    /// `OracleGateFunction.function`, by its number there.
    Function(u64),
    /// An `AlgebraicNumber`.
    Algebraic(Arc<crate::polys::algebraicnumber::AlgebraicNumber>),
    /// An `ImmutableDenseMatrix` or `ImmutableSparseMatrix`.
    Matrix(crate::matrices::MatData),
    /// An object of a class that Python code derives from the node's class.
    Python(Arc<PythonObject>),
}

/// What a node says of the Python object it stands for (see
/// `parsing::pyrun::nodes`). Two are equal if their classes are, as
/// `Basic.__eq__` has it; the args count besides.
#[derive(Clone, Debug)]
pub struct PythonObject {
    /// `type(obj).__name__`.
    pub name: Arc<str>,
    /// Tells the class from others.
    pub class: u64,
    /// The object.
    pub object: u64,
    /// The class of SymPy that it derives from.
    pub base: ClassId,
    /// Tells objects apart that a `_hashable_content` of Python code does; 0
    /// if there is none.
    pub content: u64,
}

impl PartialEq for PythonObject {
    fn eq(&self, other: &PythonObject) -> bool {
        self.class == other.class && self.content == other.content
    }
}

impl Eq for PythonObject {}

impl Hash for PythonObject {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // (not the class's address, which differs from run to run)
        self.name.hash(state);
    }
}

/// The name of an assumption given to a `Symbol`. SymPy keeps every keyword
/// (`Symbol('i', below_fermi=True)`), also those that no rule knows.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AssumptionKey {
    Fact(Fact),
    Other(Arc<str>),
}

impl AssumptionKey {
    pub fn new(name: &str) -> AssumptionKey {
        match Fact::from_name(name) {
            Some(f) => AssumptionKey::Fact(f),
            None => AssumptionKey::Other(Arc::from(name)),
        }
    }

    pub fn name(&self) -> &str {
        match self {
            AssumptionKey::Fact(f) => f.name(),
            AssumptionKey::Other(name) => name,
        }
    }
}

impl SymbolData {
    /// `_assumptions0`: the items of `assumptions0`, sorted by name.
    pub fn assumptions0_items(&self) -> Vec<(&str, bool)> {
        let mut items: Vec<(&str, bool)> = self
            .assumptions0
            .items(false)
            .into_iter()
            .map(|(f, v)| (f.name(), v.expect("stored facts are True or False")))
            .chain(self.other_assumptions.iter().map(|(k, v)| (&**k, *v)))
            .collect();
        items.sort();
        items
    }
}

/// A `Symbol`, `Dummy` or `Wild`. Two are equal when their
/// `_hashable_content` is: the deduced assumptions count, not the way they
/// were given (`Symbol('x', even=True) == Symbol('x', integer=True,
/// odd=False)`).
#[derive(Clone)]
pub struct SymbolData {
    pub name: Arc<str>,
    /// `_assumptions0`: the deduced assumptions, as stored for hashing.
    pub assumptions0: Kb,
    /// `_assumptions_orig`: the assumptions as passed, for `srepr`.
    pub assumptions_orig: Vec<(AssumptionKey, bool)>,
    /// The items of `_assumptions0` that are not facts, sorted by name.
    pub other_assumptions: Vec<(Arc<str>, bool)>,
    /// `Dummy.dummy_index`.
    pub dummy_index: Option<u64>,
    /// A `Wild`'s `exclude` and `properties` (`None` when both are empty).
    pub wild: Option<Arc<WildData>>,
    /// What an object of a subclass of `Symbol` holds besides.
    pub extra: Option<Arc<SymbolExtra>>,
}

/// The attributes of the classes that derive from `Symbol`, which are part
/// of what makes two of them equal.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymbolExtra {
    /// `CoordinateSym._id`: its `ReferenceFrame`, by
    /// [`crate::parsing::instance::Inst::id`], and 0, 1 or 2.
    Coordinate { frame: u64, index: i64 },
    /// `Pauli.i` and `Pauli.label`.
    Pauli { i: i64, label: Arc<str> },
    /// The `coord_sys` and `index` a `CoordinateSymbol` was made for.
    System { system: Expr, index: i64 },
    /// An object of a class that Python code derives from `Symbol`.
    Python(PythonObject),
}

impl SymbolData {
    /// `CoordinateSym._id`, all that its `__eq__` and `__hash__` look at.
    pub(crate) fn coordinate(&self) -> Option<(u64, i64)> {
        match self.extra.as_deref()? {
            SymbolExtra::Coordinate { frame, index } => Some((*frame, *index)),
            SymbolExtra::Pauli { .. } | SymbolExtra::System { .. } | SymbolExtra::Python(_) => None,
        }
    }
}

impl PartialEq for SymbolData {
    fn eq(&self, other: &SymbolData) -> bool {
        if let (Some(a), Some(b)) = (self.coordinate(), other.coordinate()) {
            return a == b;
        }
        self.name == other.name
            && self.assumptions0 == other.assumptions0
            && self.other_assumptions == other.other_assumptions
            && self.dummy_index == other.dummy_index
            && self.wild == other.wild
            && match (self.extra.as_deref(), other.extra.as_deref()) {
                // Symbol.__new__ caches: symbols made with the same
                // assumptions are one object, whatever their systems
                (Some(SymbolExtra::System { .. }), Some(SymbolExtra::System { .. })) => {
                    self.extra == other.extra || self.assumptions_orig == other.assumptions_orig
                }
                (a, b) => a == b,
            }
    }
}

impl Eq for SymbolData {}

impl Hash for SymbolData {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Some(id) = self.coordinate() {
            return id.hash(state);
        }
        self.name.hash(state);
        self.assumptions0.hash(state);
        self.other_assumptions.hash(state);
        self.dummy_index.hash(state);
        self.wild.hash(state);
        match self.extra.as_deref() {
            // (equal symbols can have different systems)
            Some(SymbolExtra::System { .. }) => {}
            extra => extra.hash(state),
        }
    }
}

/// `Wild.exclude` and `Wild.properties`, which are part of its
/// `_hashable_content`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WildData {
    /// What the wild may not contain: expressions or classes.
    pub exclude: Vec<crate::basic::Pattern>,
    /// What must hold of anything the wild matches.
    pub properties: Vec<WildProperty>,
}

/// One of a `Wild`'s `properties`: a Python function object. Like those, two
/// properties are equal only if they are the same object (clones of one
/// [`WildProperty::new`]), whatever the functions do.
#[derive(Clone)]
pub struct WildProperty(Arc<WildPropertyFn>);

struct WildPropertyFn {
    name: String,
    f: Box<dyn Fn(&Expr) -> bool + Send + Sync>,
}

impl WildProperty {
    /// A new function object; `name` is only for display.
    pub fn new(name: &str, f: impl Fn(&Expr) -> bool + Send + Sync + 'static) -> WildProperty {
        WildProperty(Arc::new(WildPropertyFn {
            name: name.to_string(),
            f: Box::new(f),
        }))
    }

    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// `f(expr)`.
    pub fn call(&self, expr: &Expr) -> bool {
        (self.0.f)(expr)
    }
}

impl fmt::Debug for WildProperty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "WildProperty({})", self.0.name)
    }
}

impl PartialEq for WildProperty {
    fn eq(&self, other: &WildProperty) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for WildProperty {}

impl Hash for WildProperty {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (Arc::as_ptr(&self.0) as usize).hash(state);
    }
}

/// An `UndefinedFunction` (the class of `f(x)` for `f = Function('f')`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UndefData {
    pub name: Arc<str>,
    /// `_kwargs`: the sanitized assumptions given to
    /// `Function('f', **assumptions)`, which `__eq__` and `__hash__` use.
    pub kwargs: Kb,
    /// The class's `default_assumptions`, which each `f(x)` starts from.
    pub assumptions: Kb,
    /// The `nargs` keyword as given to `Function(name, nargs=...)` (`None`
    /// when not given). It is part of `_kwargs`, so `__eq__` compares it as
    /// given: `nargs=1` and `nargs=(1,)` make different functions.
    pub nargs: Option<crate::functions::NargsArg>,
    /// The other keywords given to `Function(name, ...)`, sorted by name:
    /// attributes of the class, and part of `_kwargs`.
    pub attributes: Vec<(Arc<str>, bool)>,
    /// `_imp_`, which `implemented_function` gives: part of `_kwargs` too.
    pub imp: Option<crate::functions::imp::Imp>,
    /// The keywords that are functions or classmethods, sorted by name:
    /// `eval`, `fdiff`, ..., which the class then has.
    pub methods: Vec<(Arc<str>, crate::functions::imp::ClassFunction)>,
    /// The keyword `args`, which hides the args that an application is
    /// given.
    pub args: Option<Vec<Expr>>,
}

/// The value of one of the [`Attrs`].
#[derive(Clone, Debug, PartialEq)]
pub enum AttrValue {
    None,
    Bool(bool),
    Int(Int),
    Str(Arc<str>),
    Expr(Expr),
    Tuple(Vec<AttrValue>),
    List(Vec<AttrValue>),
    /// A `dict`, in insertion order.
    Dict(Vec<(AttrValue, AttrValue)>),
    /// A function of Python code, by the number `pyrun::nodes` keeps it under.
    Function(u64),
}

impl AttrValue {
    /// The Python object.
    pub fn to_obj(&self) -> Obj {
        let all = |v: &[AttrValue]| v.iter().map(AttrValue::to_obj).collect();
        match self {
            AttrValue::None => Obj::None,
            AttrValue::Bool(b) => Obj::Bool(*b),
            AttrValue::Int(i) => Obj::Int(i.clone()),
            AttrValue::Str(s) => Obj::str(s),
            AttrValue::Expr(e) => Obj::Expr(e.clone()),
            AttrValue::Tuple(v) => Obj::tuple(all(v)),
            AttrValue::List(v) => Obj::list(all(v)),
            AttrValue::Dict(v) => {
                Obj::dict(v.iter().map(|(k, v)| (k.to_obj(), v.to_obj())).collect())
            }
            AttrValue::Function(at) => crate::parsing::pyrun::nodes::kept(*at),
        }
    }

    /// The inverse of [`AttrValue::to_obj`], for the values an expression
    /// can hold.
    pub fn from_obj(o: &Obj) -> AttrValue {
        match o {
            Obj::None => AttrValue::None,
            Obj::Bool(b) => AttrValue::Bool(*b),
            Obj::Int(i) => AttrValue::Int(i.clone()),
            Obj::Str(s) => AttrValue::Str(Arc::from(&**s)),
            Obj::Expr(e) => AttrValue::Expr(e.clone()),
            Obj::Tuple(v) => AttrValue::Tuple(v.iter().map(AttrValue::from_obj).collect()),
            Obj::List(v) => AttrValue::List(v.borrow().iter().map(AttrValue::from_obj).collect()),
            Obj::Dict(v) => AttrValue::Dict(
                v.borrow()
                    .iter()
                    .map(|(k, v)| (AttrValue::from_obj(k), AttrValue::from_obj(v)))
                    .collect(),
            ),
            Obj::Lambda(_) => AttrValue::Function(crate::parsing::pyrun::nodes::keep(o)),
            o => crate::error::not_ported(format!("{o:?} as an attribute of an expression")),
        }
    }
}

/// Attributes set on an object, by name, in the order they were set. They
/// never make two objects unequal: `Basic.__eq__` does not see them.
#[derive(Clone, Debug, Default)]
pub struct Attrs(pub Vec<(&'static str, AttrValue)>);

impl PartialEq for Attrs {
    fn eq(&self, _: &Attrs) -> bool {
        true
    }
}

impl Eq for Attrs {}

impl Hash for Attrs {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// The attributes `WildFunction.__init__` sets on an instance: `name` (the
/// string given) and `nargs` (`None`: not set, for a node built with
/// `Basic.__new__`). Neither is part of `_hashable_content`, so they never
/// make two `WildFunction`s unequal.
#[derive(Clone, Debug)]
pub struct WildFunctionData {
    pub name: WildFunctionName,
    pub nargs: Option<crate::functions::Nargs>,
}

/// A `WildFunction`'s `name` attribute: the string `WildFunction(name)` was
/// given, or the expression a rebuild `WildFunction(*args)` passed to
/// `__init__`, or none at all.
#[derive(Clone, Debug)]
pub enum WildFunctionName {
    Str(Arc<str>),
    Expr(Expr),
    Unset,
}

impl PartialEq for WildFunctionData {
    fn eq(&self, _: &WildFunctionData) -> bool {
        true
    }
}

impl Eq for WildFunctionData {}

impl Hash for WildFunctionData {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Node {
    #[inline]
    fn args(&self) -> &[Expr] {
        match &self.args {
            Args::One(a) => a,
            Args::Two(a) => a,
            Args::Other(a) => a,
            Args::Poly => self.poly_args(),
        }
    }

    // (out of the way: `args` is read more than anything else)
    #[cold]
    #[inline(never)]
    fn poly_args(&self) -> &[Expr] {
        match &self.data {
            Data::Poly(p) => p.args(),
            _ => unreachable!("only a Poly has these args"),
        }
    }

    fn compute_hash(cls: ClassId, data: &Data, args: &[Expr]) -> u64 {
        if cls == ClassId::Reals {
            // Reals.__hash__: hash(Interval(-oo, oo))
            return crate::sets::whole_interval().0.hash;
        }
        if let Data::Matrix(m) = data {
            return m.node_hash();
        }
        let mut h = FxHasher::default();
        (cls as u16).hash(&mut h);
        if matches!(cls, ClassId::Polygon | ClassId::Triangle) {
            // the same for every order of the vertices that is equal
            h.write_u64(crate::geometry::polygon::ring_hash(args));
            return h.finish();
        }
        // the Attrs are no part of the hash
        match &data {
            Data::Attrs(_) => Data::None.hash(&mut h),
            data => data.hash(&mut h),
        }
        if !matches!(
            data,
            Data::Subs(_) | Data::SubsUnknown | Data::Root(_) | Data::RootSum(_)
        ) {
            for a in args {
                h.write_u64(a.0.hash);
            }
        }
        h.finish()
    }
}

/// The classes with nothing but their args, whose `_eval_subs` leaves alone
/// what has none of the replaced symbols.
static OF_ARGS: [bool; NUM_CLASSES] = {
    use crate::generated::Tag;
    let mut all = [false; NUM_CLASSES];
    let mut i = 0;
    while i < NUM_CLASSES {
        let c = &CLASSES[i];
        all[i] = !c.area && c.tags >> Tag::Function as u8 & 1 == 1;
        i += 1;
    }
    all[ClassId::Add as usize] = true;
    all[ClassId::Mul as usize] = true;
    all[ClassId::Pow as usize] = true;
    all[ClassId::Tuple as usize] = true;
    // (cot makes a new one each time)
    all[ClassId::Cot as usize] = false;
    all[ClassId::Piecewise as usize] = false;
    all
};

/// The bit of a symbol with this hash, or of an applied undefined function,
/// in [`Node::symbols`].
fn symbol_bit(hash: u64) -> u64 {
    1 << (((hash >> 32) * 63) >> 32)
}

/// The bit of every `Derivative` in [`Node::symbols`].
const DERIVATIVE_BIT: u64 = 1 << 63;

fn symbols_in(cls: ClassId, data: &Data, args: &[Expr], hash: u64) -> u64 {
    let all = |args: &[Expr]| args.iter().fold(0, |s, a| s | a.0.symbols);
    match data {
        Data::Int(_) | Data::Rat(_) | Data::Float(_) => 0,
        Data::Sym(s) if s.extra.is_none() && s.wild.is_none() => symbol_bit(hash),
        Data::None if cls == ClassId::Derivative => all(args) | DERIVATIVE_BIT,
        Data::None if OF_ARGS[cls as usize] => all(args),
        Data::None => match cls {
            ClassId::Pi | ClassId::Exp1 | ClassId::ImaginaryUnit => 0,
            _ => u64::MAX,
        },
        Data::Undef(f) if f.args.is_none() && f.methods.is_empty() => all(args) | symbol_bit(hash),
        _ => u64::MAX,
    }
}

/// One bit of [`Node::symbols`] for each of some parts: an expression with one
/// of the parts has its bit.
#[derive(Clone, Copy)]
pub(crate) struct AnyOf(u64);

impl AnyOf {
    /// For each part the bit that the fewest of them have. (A part without a
    /// symbol, as a number, may be anywhere.)
    pub(crate) fn of<'a>(parts: impl Iterator<Item = &'a Expr>) -> AnyOf {
        fn bits(of: u64) -> impl Iterator<Item = usize> {
            (0..64).filter(move |i| of >> i & 1 == 1)
        }
        let parts: Vec<u64> = parts.map(|e| e.0.symbols).collect();
        let mut count = [0_u32; 64];
        for part in &parts {
            bits(*part).for_each(|i| count[i] += 1);
        }
        let one = |part: u64| bits(part).min_by_key(|&i| count[i]);
        AnyOf((parts.iter()).fold(0, |all, e| all | one(*e).map_or(u64::MAX, |i| 1 << i)))
    }
}

/// Every expression is made of these: what it costs is worth watching.
const _: () = assert!(size_of::<Node>() <= 88);

/// The class-level `default_assumptions` of each class, as a KB.
static CLASS_DEFAULTS: [Kb; NUM_CLASSES] = {
    let mut all = [Kb::EMPTY; NUM_CLASSES];
    let mut i = 0;
    while i < NUM_CLASSES {
        let c = &CLASSES[i];
        all[i] = Kb::from_masks(c.default_known, c.default_true, c.default_none);
        i += 1;
    }
    all
};

pub(crate) fn class_defaults(cls: ClassId) -> Kb {
    CLASS_DEFAULTS[cls as usize]
}

#[cold]
fn no_arg() -> ! {
    crate::error::raise(
        crate::error::ErrorKind::IndexError,
        "tuple index out of range",
    )
}

impl Expr {
    /// Whether code of an area, or the Python code of a test, may define
    /// methods of the class.
    #[doc(hidden)]
    pub fn has_hooks(&self) -> bool {
        self.info().area || self.python().is_some()
    }

    /// The Python object that the node stands for.
    pub(crate) fn python(&self) -> Option<&PythonObject> {
        match &self.0.data {
            Data::Python(p) => Some(p),
            Data::Sym(s) => match s.extra.as_deref() {
                Some(SymbolExtra::Python(p)) => Some(p),
                _ => None,
            },
            _ => None,
        }
    }

    /// Builds a node with its class's default assumptions.
    pub(crate) fn make(cls: ClassId, data: Data, args: Vec<Expr>) -> Expr {
        let kb = CLASS_DEFAULTS[cls as usize];
        Expr::make_with_kb(cls, data, args, kb)
    }

    pub(crate) fn make_with_kb(cls: ClassId, data: Data, args: Vec<Expr>, kb: Kb) -> Expr {
        Expr::make_full(cls, data, args, kb, None)
    }

    /// A node with its class's default assumptions and `is_commutative`
    /// set as a slot attribute (Add, Mul and Pow).
    pub(crate) fn make_with_commutative_slot(
        cls: ClassId,
        args: Vec<Expr>,
        commutative: Option<bool>,
    ) -> Expr {
        let kb = CLASS_DEFAULTS[cls as usize];
        Expr::make_full(cls, Data::None, args, kb, Some(commutative))
    }

    /// A node of a class whose `is_commutative` is a property that is True.
    pub(crate) fn make_commuting(cls: ClassId, data: Data, args: Vec<Expr>) -> Expr {
        let kb = CLASS_DEFAULTS[cls as usize];
        Expr::make_full(cls, data, args, kb, Some(Some(true)))
    }

    pub(crate) fn make_full(
        cls: ClassId,
        data: Data,
        args: Vec<Expr>,
        kb: Kb,
        commutative_slot: Option<Option<bool>>,
    ) -> Expr {
        crate::stack::check();
        crate::memo::note(&data);
        let hash = Node::compute_hash(cls, &data, &args);
        let symbols = symbols_in(cls, &data, &args, hash);
        Expr(Arc::new(Node {
            cls,
            symbols,
            args: match data {
                Data::Poly(_) => Args::Poly,
                _ => Args::new(args),
            },
            data,
            hash,
            facts: FactCell::new(kb),
            commutative_slot,
        }))
    }

    /// Whether this is a `Symbol` or `Dummy` that holds nothing else.
    #[inline]
    pub(crate) fn is_plain_symbol(&self) -> bool {
        matches!(&self.0.data, Data::Sym(s) if s.extra.is_none() && s.wild.is_none())
    }

    /// Whether the expression is made of numbers, plain symbols and the
    /// core's functions, sums, products and powers alone.
    #[inline]
    pub(crate) fn is_plain(&self) -> bool {
        self.0.symbols != u64::MAX
    }

    /// Whether the plain symbol `symbol` surely is nowhere in the
    /// expression, nor in anything it holds besides its args. (`false` says
    /// nothing, also for all that are no plain symbols.)
    #[inline]
    pub(crate) fn lacks(&self, symbol: &Expr) -> bool {
        self.is_plain() && symbol.is_plain_symbol() && self.0.symbols & symbol.0.symbols == 0
    }

    /// Whether `part` surely is no part of the expression, nor of anything
    /// it holds besides its args. (`false` says nothing.)
    #[inline]
    pub(crate) fn cannot_hold(&self, part: &Expr) -> bool {
        self.is_plain() && part.0.symbols & !self.0.symbols != 0
    }

    /// [`Self::lacks`] for substitution of an applied undefined function or a
    /// derivative too: whether `_subs` surely leaves the expression as it is.
    #[inline]
    pub(crate) fn untouched(&self, old: &Expr) -> bool {
        self.lacks(old)
            || matches!(old.0.cls, ClassId::AppliedUndef | ClassId::Derivative)
                && old.is_plain()
                && self.cannot_hold(old)
    }

    /// Whether surely no `Derivative` is in the expression.
    #[inline]
    pub(crate) fn lacks_derivatives(&self) -> bool {
        self.is_plain() && self.0.symbols & DERIVATIVE_BIT == 0
    }

    /// Whether the expression surely has none of the parts that `any` is
    /// made for.
    #[inline]
    pub(crate) fn cannot_hold_any(&self, any: AnyOf) -> bool {
        any.0 != u64::MAX && self.0.symbols & any.0 == 0
    }

    #[doc(hidden)]
    pub fn cls(&self) -> ClassId {
        self.0.cls
    }

    pub(crate) fn info(&self) -> &'static ClassInfo {
        &CLASSES[self.0.cls as usize]
    }

    pub(crate) fn data(&self) -> &Data {
        &self.0.data
    }

    /// `self.args`.
    #[inline]
    pub fn args(&self) -> &[Expr] {
        self.0.args()
    }

    /// `self.args[i]`, with Python's error where there is none: a class of
    /// fixed arity can be made with too few arguments.
    pub fn arg(&self, i: usize) -> &Expr {
        match self.0.args().get(i) {
            Some(a) => a,
            None => no_arg(),
        }
    }

    /// `self.func(*args)`: rebuilds a node of the same class (and payload)
    /// with new args, evaluating as the class constructor does.
    #[doc(hidden)]
    pub fn func(&self, args: Vec<Expr>) -> Expr {
        crate::construct::rebuild(self, args)
    }

    /// The `Class._eval_is_<fact>` that `type(self)._prop_handler[fact]`
    /// calls, if the class has one.
    #[doc(hidden)]
    pub fn handler_owner(&self, fact: Fact) -> Option<&'static str> {
        self.info().handler_owner(fact)
    }

    /// `type(self).__name__`.
    pub fn class_name(&self) -> &str {
        if let Some(p) = self.python() {
            return &p.name;
        }
        match &self.0.data {
            Data::Undef(u) if self.0.cls == ClassId::AppliedUndef => &u.name,
            Data::Class(c) => &c.name,
            _ if self.0.cls == ClassId::Adjoint && crate::ctx::adjoint_is_dagger() => "Dagger",
            _ => self.info().name,
        }
    }

    /// The class that defines `method` for this node's class (`""` when
    /// no class in the MRO has it, so calling it raises `AttributeError`).
    #[doc(hidden)]
    pub fn method_owner(&self, method: Method) -> &'static str {
        self.info().method_owner(method)
    }

    /// `isinstance(self, tag)`.
    #[doc(hidden)]
    pub fn is_a(&self, tag: Tag) -> bool {
        self.info().tags >> tag as u8 & 1 == 1
    }

    /// `isinstance(self, cls)` for the SymPy class whose `module.qualname` is
    /// `path`. For classes that have no [`Tag`].
    #[doc(hidden)]
    pub fn is_instance(&self, path: &str) -> bool {
        self.info().mro().contains(path)
    }

    /// Whether the node's class is one of an area (`oracle/core_classes`)
    /// that has its own version of the method or attribute `name`.
    #[doc(hidden)]
    pub fn has_own(&self, name: &str) -> bool {
        let info = self.info();
        // (the methods of `Function` are the defaults of a `Head`)
        let function = matches!(self.cls(), ClassId::FunctionBase | ClassId::DefinedFunction);
        info.area
            && !function
            && (info.own().has(name)
                || matches!(self.0.data, Data::Class(_))
                    && crate::parsing::pyrun::class_nodes::own(self, name).is_some())
    }

    /// Raises `NotPortedYet` if [`Expr::has_own`]: for core code about to
    /// answer `name` the way the core's classes do.
    #[doc(hidden)]
    pub fn check_own(&self, name: &str) {
        if self.has_own(name) {
            crate::error::not_ported(format!("{}.{name}", self.class_name()));
        }
    }

    /// The class-level `is_<Flag>` attribute.
    #[doc(hidden)]
    pub fn flag(&self, flag: Flag) -> bool {
        self.info().flags >> flag as u8 & 1 == 1
    }

    /// `a is b`: the same node.
    #[doc(hidden)]
    pub fn ptr_eq(&self, other: &Expr) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// How many places hold this node.
    pub(crate) fn holders(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    /// `id(self)`.
    pub(crate) fn address(&self) -> usize {
        Arc::as_ptr(&self.0) as *const u8 as usize
    }

    pub(crate) fn hash_value(&self) -> u64 {
        self.0.hash
    }

    /// The node's `_assumptions` as known so far.
    #[doc(hidden)]
    pub fn assumptions_kb(&self) -> Kb {
        self.0.facts.load()
    }

    pub(crate) fn merge_kb(&self, kb: Kb) {
        self.0.facts.merge(kb);
    }

    // ----- payload accessors -----

    /// `Integer.p` for integers.
    pub fn as_int(&self) -> Option<&Int> {
        match &self.0.data {
            Data::Int(i) => Some(i),
            _ => None,
        }
    }

    /// `(p, q)` for any `Rational` (including integers).
    pub fn as_rational(&self) -> Option<Rational> {
        match &self.0.data {
            Data::Int(i) => Some(Rational::from_int(i.clone())),
            Data::Rat(r) => Some((**r).clone()),
            _ => None,
        }
    }

    /// `Rational.p`.
    #[doc(hidden)]
    pub fn p(&self) -> Int {
        match &self.0.data {
            Data::Int(i) => i.clone(),
            Data::Rat(r) => r.numer().clone(),
            _ => panic!("{} has no .p", self.class_name()),
        }
    }

    /// `Rational.q`.
    #[doc(hidden)]
    pub fn q(&self) -> Int {
        match &self.0.data {
            Data::Int(_) => Int::ONE,
            Data::Rat(r) => r.denom().clone(),
            _ => panic!("{} has no .q", self.class_name()),
        }
    }

    /// `Float._mpf_` and `Float._prec`.
    #[doc(hidden)]
    pub fn as_float(&self) -> Option<(&Mpf, i64)> {
        match &self.0.data {
            Data::Float(f) => Some((&f.0, f.1)),
            _ => None,
        }
    }

    /// A node with [`Attrs`].
    pub(crate) fn make_with_attrs(
        cls: ClassId,
        args: Vec<Expr>,
        attrs: Vec<(&'static str, AttrValue)>,
    ) -> Expr {
        let data = Data::Attrs(Arc::new(Attrs(attrs)));
        if let (ClassId::IndexedIntegral, [f, ..]) = (cls, args.as_slice()) {
            // (AddWithLimits.__new__ sets it, as `construct::raw` does)
            let c = f.is_commutative();
            return Expr::make_full(cls, data, args, CLASS_DEFAULTS[cls as usize], Some(c));
        }
        Expr::make(cls, data, args)
    }

    /// All the [`Attrs`], if it is a node that can have them.
    pub(crate) fn attrs(&self) -> Option<&[(&'static str, AttrValue)]> {
        match &self.0.data {
            Data::Attrs(a) => Some(&a.0),
            _ => None,
        }
    }

    /// The [`Attrs`] entry `name`, if the object has it.
    #[doc(hidden)]
    pub fn attr(&self, name: &str) -> Option<&AttrValue> {
        match &self.0.data {
            Data::Attrs(a) => a.0.iter().find(|(n, _)| *n == name).map(|(_, v)| v),
            _ => None,
        }
    }

    /// The [`Attrs`] entry `name`, if it is a string.
    #[doc(hidden)]
    pub fn attr_str(&self, name: &str) -> Option<&str> {
        match self.attr(name)? {
            AttrValue::Str(s) => Some(s),
            _ => None,
        }
    }

    /// Python's `None` where it stands among the `args` of an object
    /// (`TensorHead(..., comm=None)`). It prints as `None` and equals only
    /// itself.
    #[doc(hidden)]
    pub fn py_none() -> Expr {
        Expr::make(ClassId::Str, Data::PyNone, vec![])
    }

    /// Whether this is [`Expr::py_none`].
    #[doc(hidden)]
    pub fn is_py_none(&self) -> bool {
        matches!(self.0.data, Data::PyNone)
    }

    /// `self.assumptions0.get(name)` for a `name` that is no fact
    /// (`below_fermi`).
    #[doc(hidden)]
    pub fn other_assumption(&self, name: &str) -> Option<bool> {
        let other = &self.symbol_data()?.other_assumptions;
        other.iter().find(|(k, _)| **k == *name).map(|(_, v)| *v)
    }

    #[doc(hidden)]
    pub fn symbol_data(&self) -> Option<&SymbolData> {
        match &self.0.data {
            Data::Sym(s) => Some(s),
            _ => None,
        }
    }

    /// A `Wild`'s `exclude` and `properties`, unless both are empty.
    #[doc(hidden)]
    pub fn wild_data(&self) -> Option<&WildData> {
        self.symbol_data()?.wild.as_deref()
    }

    /// `Symbol.name`.
    pub fn name(&self) -> Option<&str> {
        match &self.0.data {
            Data::Sym(s) => Some(&s.name),
            Data::Undef(u) => Some(&u.name),
            Data::Str(s) => Some(s),
            Data::PyNone => Some("None"),
            Data::WildFunction(w) => match &w.name {
                WildFunctionName::Str(s) => Some(s),
                _ => None,
            },
            _ => None,
        }
    }

    /// `Permutation.array_form`.
    #[doc(hidden)]
    pub fn permutation(&self) -> Option<&[usize]> {
        match &self.0.data {
            Data::Perm(a) => Some(a),
            _ => None,
        }
    }

    #[doc(hidden)]
    pub fn undef_data(&self) -> Option<&Arc<UndefData>> {
        match &self.0.data {
            Data::Undef(u) => Some(u),
            _ => None,
        }
    }

    /// A `Subs`'s `_hashable_content()`.
    pub(crate) fn subs_content(&self) -> Option<&[Expr]> {
        match &self.0.data {
            Data::Subs(v) => Some(v),
            _ => None,
        }
    }

    pub(crate) fn wild_function_data(&self) -> Option<&Arc<WildFunctionData>> {
        match &self.0.data {
            Data::WildFunction(w) => Some(w),
            _ => None,
        }
    }
}

// ----- SymPy's class-level `is_Foo` flags -----

#[allow(non_snake_case)]
#[doc(hidden)]
impl Expr {
    pub fn is_Atom(&self) -> bool {
        self.flag(Flag::Atom)
    }
    pub fn is_Number(&self) -> bool {
        self.flag(Flag::Number)
    }
    pub fn is_Integer(&self) -> bool {
        self.flag(Flag::Integer)
    }
    pub fn is_Rational(&self) -> bool {
        self.flag(Flag::Rational)
    }
    pub fn is_Float(&self) -> bool {
        self.flag(Flag::Float)
    }
    pub fn is_NumberSymbol(&self) -> bool {
        self.flag(Flag::NumberSymbol)
    }
    pub fn is_Symbol(&self) -> bool {
        self.flag(Flag::Symbol)
    }
    pub fn is_Dummy(&self) -> bool {
        self.flag(Flag::Dummy)
    }
    pub fn is_Wild(&self) -> bool {
        self.flag(Flag::Wild)
    }
    pub fn is_Add(&self) -> bool {
        self.flag(Flag::Add)
    }
    pub fn is_Mul(&self) -> bool {
        self.flag(Flag::Mul)
    }
    pub fn is_Pow(&self) -> bool {
        self.flag(Flag::Pow)
    }
    pub fn is_Function(&self) -> bool {
        self.flag(Flag::Function)
    }
    pub fn is_Order(&self) -> bool {
        self.flag(Flag::Order)
    }
    pub fn is_Relational(&self) -> bool {
        self.flag(Flag::Relational)
    }
    pub fn is_Boolean(&self) -> bool {
        self.flag(Flag::Boolean)
    }
    pub fn is_Piecewise(&self) -> bool {
        self.flag(Flag::Piecewise)
    }
    pub fn is_Derivative(&self) -> bool {
        self.flag(Flag::Derivative)
    }
    pub fn is_Matrix(&self) -> bool {
        self.flag(Flag::Matrix)
    }
    /// `is_symbol` (lower case): true for symbols and other "symbol-like"
    /// atoms.
    pub fn is_symbol(&self) -> bool {
        self.info().is_symbol
    }
}

#[doc(hidden)]
impl Expr {
    /// `self.is_number`.
    pub fn is_number(&self) -> bool {
        match self.info().is_number {
            Some(v) => v,
            // ExprWithLimits.is_number, meijerg.is_number
            None if matches!(
                self.cls(),
                ClassId::Integral
                    | ClassId::NonElementaryIntegral
                    | ClassId::IndexedIntegral
                    | ClassId::Sum
                    | ClassId::Product
                    | ClassId::Meijerg
            ) =>
            {
                self.free_symbols().is_empty()
            }
            None => self.args().iter().all(Expr::is_number),
        }
    }

    /// `self is S.<cls>` for a singleton class.
    pub fn is_cls(&self, cls: ClassId) -> bool {
        self.0.cls == cls
    }
}

impl PartialEq for Expr {
    /// `Basic.__eq__`: structural equality.
    fn eq(&self, other: &Expr) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        let (a, b) = (&*self.0, &*other.0);
        if a.hash != b.hash {
            return false;
        }
        if let (Data::Matrix(a), Data::Matrix(b)) = (&a.data, &b.data) {
            return a == b;
        }
        if a.cls != b.cls && (a.cls == ClassId::Reals || b.cls == ClassId::Reals) {
            // Reals.__eq__: other == Interval(-oo, oo), whichever side
            // Reals is on (it is a subclass of Interval)
            let other = if a.cls == ClassId::Reals { other } else { self };
            return *other == crate::sets::whole_interval();
        }
        a.cls == b.cls
            && (a.data == b.data
                || matches!(
                    (&a.data, &b.data),
                    (Data::None, Data::Attrs(_)) | (Data::Attrs(_), Data::None)
                ))
            && (matches!(
                a.data,
                Data::Subs(_) | Data::Root(_) | Data::RootSum(_) | Data::Poly(_)
            ) || a.args() == b.args()
                && (!matches!(a.cls, ClassId::Indexed | ClassId::IndexedBase)
                    || a.facts.load().items(false) == b.facts.load().items(false))
                || matches!(a.cls, ClassId::Polygon | ClassId::Triangle)
                    && crate::geometry::polygon::same_ring(a.args(), b.args())
                || matches!(a.data, Data::SubsUnknown)
                    && crate::error::not_ported("Subs._hashable_content of an unported function"))
    }
}

impl Eq for Expr {}

impl Hash for Expr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

/// So that a function that takes `impl Into<Expr>` also takes `&x` and `2`.
impl From<&Expr> for Expr {
    fn from(e: &Expr) -> Expr {
        e.clone()
    }
}

impl From<i64> for Expr {
    fn from(n: i64) -> Expr {
        Expr::integer(n)
    }
}

/// `Float(x)`.
impl From<f64> for Expr {
    fn from(x: f64) -> Expr {
        crate::numbers::float_from_f64(x)
    }
}

impl From<i32> for Expr {
    fn from(n: i32) -> Expr {
        Expr::integer(i64::from(n))
    }
}

impl fmt::Display for Expr {
    /// `str(self)`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&crate::printing::str::sstr(self))
    }
}

impl fmt::Debug for Expr {
    /// The oracle's lossless encoding ([`crate::testing::encode`]): `srepr`
    /// with args in storage order. `str(self)` for what has none, such as an
    /// object of a class that Python code defined.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match crate::error::catch(|| crate::testing::encode(self)) {
            Ok(text) => f.write_str(&text),
            Err(_) => fmt::Display::fmt(self, f),
        }
    }
}

/// A table by names or paths: the standard hash takes longer than the look-up.
pub(crate) type NameMap<K, V> = rsympy_num::HashMap<K, V>;

/// FxHash: fast and good enough for structural hashes.
#[derive(Default)]
pub(crate) struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut buf = [0u8; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(buf));
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }

    fn write_u16(&mut self, n: u16) {
        self.write_u64(n as u64);
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }

    fn write_i64(&mut self, n: i64) {
        self.write_u64(n as u64);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}
