//! What the objects of [`super::instance`] do: their methods, attributes and
//! operators, and the functions of number theory and combinatorics that take
//! or make them.
//!
//! Each submodule has the classes and functions of one SymPy package. This
//! one finds the submodule by the dotted name of the class or function.

mod arrays;
mod atom;
mod elliptic;
mod factors;
pub(in crate::parsing) mod facts;
mod fp;
mod free;
pub(crate) mod groups;
mod lie;
pub(in crate::parsing) mod logic;
pub(in crate::parsing) use logic::global_context;
mod nt;
pub(crate) mod perm;
pub(crate) mod printing_helpers;
mod random;
mod sat;
mod small;
pub(crate) mod stringpict;
pub(crate) mod tableform;
pub(super) mod unify;
pub(super) use unify::assoc;

pub(super) use factors::divmod;
pub(super) use logic::{clauses, to_encoded};
pub(super) use nt::{factor_product, visual_factors};

use crate::stats::routes::FINITE_DENSITY;
use crate::utilities::codegen::printers;
use rsympy_ntheory::{NtError, NtResult};
use rsympy_num::{Int, Rational};
use rsympy_poly::El;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::plotting::array::NdArray;
use crate::relational::CmpOp;

use super::ast::Kind;
use super::eval::{Args, index, type_error, type_name};
use super::instance::Instance;
use super::namespace::NsKind;
use super::protocol;
use super::pyobj::Obj;
use super::{routes_crypto, routes_discrete};

/// The classes whose objects are written as `path(*args)`.
pub(crate) const PLAIN: &[&str] = &[
    groups::GROUP,
    groups::COSET,
    groups::SYMMETRIC,
    small::INTEGER_PARTITION,
    small::PARTITION,
    small::PRUFER,
    small::SCHUR,
];

/// A number of mpmath, with its `_mpf_`.
pub(super) const MPF: &str = "mpmath.ctx_mp_python.mpf";
/// A `Tuple` that holds Python objects (`Tuple(x, "a", sympify=False)`), which
/// no expression can: see [`tuple_of`].
pub(crate) const TUPLE: &str = "sympy.core.containers.Tuple";

/// `Tuple(*items, sympify=False)`: an expression if all of the items are.
pub(crate) fn tuple_of(items: Vec<Obj>) -> Obj {
    let exprs: Option<Vec<crate::expr::Expr>> = items
        .iter()
        .map(|x| match x {
            Obj::Expr(e) => Some(e.clone()),
            _ => None,
        })
        .collect();
    match exprs {
        Some(v) => Obj::Expr(crate::construct::raw(crate::generated::ClassId::Tuple, v)),
        None => Obj::Inst(Instance::plain(TUPLE, items)),
    }
}

/// `self.args` of a `Tuple` that holds Python objects.
fn raw_tuple(o: &Obj) -> Option<Obj> {
    match o {
        Obj::Inst(i) if i.is(TUPLE) => Some(i.base()),
        _ => None,
    }
}

/// A Python module, among the names that a lambda can see.
pub(crate) const MODULE: &str = "builtins.module";

pub(crate) fn module(name: &str) -> Obj {
    Obj::Inst(Instance::with_base(MODULE, Obj::str(name)))
}

/// The path of a module.
pub(crate) fn module_name(o: &Obj) -> Option<Rc<str>> {
    match o {
        Obj::Inst(i) if i.is(MODULE) => match i.base() {
            Obj::Str(path) => Some(path),
            _ => None,
        },
        _ => None,
    }
}

/// `module.name`
fn module_attribute(module: &str, name: &str) -> Obj {
    match (module, name) {
        (_, "__dict__") => Obj::Py(Rc::new(ModuleDict(module.into()))),
        ("numpy", name) if super::numpy::on() => super::modules::attribute("numpy", name),
        ("math" | "cmath" | "numpy", "pi") => Obj::Float(std::f64::consts::PI),
        ("math" | "cmath" | "numpy", "e") => Obj::Float(std::f64::consts::E),
        ("math" | "cmath" | "numpy", "inf") => Obj::Float(f64::INFINITY),
        ("sympy.plotting.intervalmath", name) => super::dispatch::object(
            &format!("sympy.plotting.intervalmath.lib_interval.{name}"),
            false,
        ),
        _ => super::modules::attribute(module, name),
    }
}

/// `module.__dict__`: which names it has and what they are.
struct ModuleDict(Rc<str>);

impl super::ext::PyObject for ModuleDict {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the __dict__ of a module")
    }

    fn eq(&self, other: &Obj) -> bool {
        match other {
            Obj::Py(o) => o.as_any().downcast_ref::<Self>().map_or_else(
                || not_ported("comparing the __dict__ of a module"),
                |o| o.0 == self.0,
            ),
            _ => not_ported("comparing the __dict__ of a module"),
        }
    }

    fn truthy(&self) -> bool {
        true
    }

    fn contains(&self, item: &Obj) -> Option<bool> {
        let Obj::Str(name) = item else {
            return Some(false);
        };
        let there = super::modules::member(&self.0, name).is_some();
        // (all names of numpy and scipy are known)
        if super::numpy::lacks(&self.0, name) {
            return Some(false);
        }
        // (the table of the names is not complete)
        Some(there || not_ported(format!("whether the module {} has {name}", self.0)))
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        match idx {
            Obj::Str(name) => super::modules::attribute(&self.0, name),
            _ => not_ported("indexing the __dict__ of a module"),
        }
    }
}

/// Arrays, which only `Prufer` holds here: their items and shape.
pub(crate) const NDARRAY: &str = "sympy.tensor.array.dense_ndim_array.ImmutableDenseNDimArray";

/// Python's array: a list as the base, and its `typecode`.
pub(crate) const ARRAY: &str = "array.array";

pub(crate) const MPMATRIX: &str = "mpmath.matrices.matrices.matrix";

/// Python's random numbers: the state, `(3, words, None)`, as the base.
pub(crate) const RANDOM: &str = "random.Random";

pub(crate) const CYCLE: &str = "sympy.combinatorics.permutations.Cycle";

/// A `dict` that makes the entries it is asked for.
pub(super) const DEFAULTDICT: &str = facts::DEFAULT_DICT;
/// Read as `Obj::Options`.
pub(crate) const OPTIONS: &str = "sympy.polys.polyoptions.Options";

/// What SymPy's own `raises` gives.
const FAILED: &str = "sympy.testing.pytest.Failed";
const LRA_RATIONAL: &str = "sympy.logic.algorithms.lra_theory.LRARational";
const PRINT_ERROR: &str = "sympy.printing.codeprinter.PrintMethodNotImplementedError";
pub(super) const EXCEPTION_INFO: &str = "sympy.testing.pytest.ExceptionInfo";

/// The classes with state that the submodules know.
static STATEFUL: &[&str] = &[
    super::utilities::PART,
    super::utilities::TRAVERSER,
    "collections.defaultdict",
    facts::DEFAULT_DICT,
    facts::AND,
    facts::OR,
    facts::NOT,
    facts::RULES,
    facts::KB,
    factors::FACTORS,
    factors::TERM,
    "collections.defaultdict",
    facts::ORDERED_DICT,
    facts::CHAIN_MAP,
    ARRAY,
    MPMATRIX,
    RANDOM,
    EXCEPTION_INFO,
    FAILED,
    // (what an ExceptionInfo holds)
    "builtins.NotImplementedError",
    "builtins.ValueError",
    logic::CNF,
    logic::CONTEXT,
    logic::ENCODED_CNF,
    logic::LITERAL,
    logic::OR,
    logic::AND,
    logic::PROP_KB,
    unify::COMPOUND,
    unify::VARIABLE,
    unify::COND_VARIABLE,
    "sympy.ntheory.ecm.Point",
    "sympy.ntheory.qs.FactorBaseElem",
    "sympy.ntheory.qs.SievePolynomial",
    small::GRAY,
    small::POLYHEDRON,
    small::SUBSET,
    free::GROUP,
    free::ELEMENT,
    crate::codegen::routes::SUM_APPROX,
    crate::codegen::routes::SERIES_APPROX,
    crate::codegen::routes::REPLACE_OPTIM,
    crate::codegen::routes::MINUS_ONE_OPTIM,
    "sympy.integrals.risch.DifferentialExtension",
    "sympy.polys.polymatrix.MutablePolyDenseMatrix",
];

/// Those of them that are `Basic`.
const BASIC: &[&str] = &[small::GRAY, small::POLYHEDRON];

/// Whether objects of this class are modelled.
pub(crate) fn known(path: &str) -> bool {
    // (what an ExceptionInfo holds)
    let exception = |n: &str| n.ends_with("Error") || n == "Exception";
    let warning = super::pyrun::warns::is_warning(path) || path == "warnings.WarningMessage";
    path.strip_prefix("builtins.").is_some_and(exception)
        || path == PRINT_ERROR
        || super::pyrun::is_plain_exception(path)
        || warning
        || STATEFUL.contains(&path)
        || path.starts_with(crate::diffgeom::DEPRECATED)
        || crate::categories::grids::CLASSES.contains(&path)
        || arrays::OURS.contains(&path)
        || super::routes_roots::OURS.contains(&path)
        || super::core::known(path)
        || path == super::routes_monomials::MONOMIAL
        || super::routes_sdm::known(path)
        || super::routes_polyoptions::known(path)
        || super::routes_resultants::known(path)
        || fp::OURS.contains(&path)
        || lie::OURS.contains(&path)
        || super::routes_roots::OURS.contains(&path)
        || path == super::routes_monomials::MONOMIAL
        || super::routes_integrals::known_object(path)
        || crate::holonomic::CLASSES.contains(&path)
        || path == FINITE_DENSITY
        || super::pyrun::DISPATCH_CLASSES.contains(&path)
        || printers::is_printer(path)
}

/// A `Partition` as the `FiniteSet` that it is.
pub(super) fn as_finite_set(o: &Obj) -> Option<crate::Expr> {
    match o {
        Obj::Inst(i) if i.is(small::PARTITION) => Some(small::partition_set(i)),
        _ => None,
    }
}

/// Forgets the objects that SymPy keeps one of.
pub(super) fn forget() {
    free::forget();
}

pub(super) fn is_basic(path: &str) -> bool {
    path == TUPLE
        || PLAIN.contains(&path)
        || BASIC.contains(&path)
        || lie::is_basic(path)
        || super::core::is_basic(path)
}

/// `sympy.sieve` or `sympy.factor_cache`.
fn global(o: &Obj) -> Option<&'static str> {
    match o {
        Obj::Entry(e) if matches!(e.target, "object:Sieve" | "sympy.sieve") => Some("Sieve"),
        Obj::Entry(e) if matches!(e.target, "object:FactorCache" | "sympy.factor_cache") => {
            Some("FactorCache")
        }
        _ => None,
    }
}

/// Whether the submodules answer for this object.
pub(super) fn involved(o: &Obj) -> bool {
    match o {
        Obj::Inst(_) | Obj::MadeClass(_) => true,
        Obj::Entry(_) => global(o).is_some(),
        Obj::Expr(e) => e.permutation().is_some(),
        _ => false,
    }
}

/// Whether `o` is a class of a submodule, whose functions are called by the
/// name of the class (`Permutation.rmul`).
pub(super) fn has_static(o: &Obj, name: &str) -> bool {
    if protocol::handled_class(o).is_some() {
        return true;
    }
    if matches!(o, Obj::Entry(e) if logic::has_static(e.target, name)) {
        return true;
    }
    matches!(o, Obj::Entry(e) if e.kind == NsKind::Type
        && e.target.starts_with("sympy.combinatorics."))
        || is_galois(o)
}

/// Whether `o` is a member of an enumeration of `galois`.
fn is_galois(o: &Obj) -> bool {
    matches!(o, Obj::Entry(e) if e.target.starts_with("sympy.combinatorics.galois."))
}

// ---------------------------------------------------------------------------
// helpers of the submodules

fn ok<T>(r: NtResult<T>) -> T {
    r.unwrap_or_else(|e| {
        let kind = match e {
            NtError::Value(_) => ErrorKind::ValueError,
            NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
        };
        raise(kind, e.to_string())
    })
}

fn int(i: impl Into<Int>) -> Obj {
    Obj::Int(i.into())
}

fn ints<T: Into<Int>>(v: impl IntoIterator<Item = T>) -> Vec<Obj> {
    v.into_iter().map(int).collect()
}

fn int_list<T: Into<Int>>(v: impl IntoIterator<Item = T>) -> Obj {
    Obj::list(ints(v))
}

pub(crate) fn dict(pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(pairs.into())))
}

/// The items of a list, tuple, set or other container.
fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        o => super::dispatch::iterate(o),
    }
}

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}

pub(in crate::parsing) fn attribute_error(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// A Python int.
fn given_int(o: &Obj) -> Int {
    index(o).unwrap_or_else(|| not_ported(format!("a {} as an int", type_name(o))))
}

/// A machine integer.
fn small(o: &Obj) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) => i,
        None => not_ported(format!("a {} of this size as an index", type_name(o))),
    }
}

// ---------------------------------------------------------------------------
// dispatch

/// `default_sort_key(o, order)`.
pub(super) fn default_sort_key(o: &Obj, order: Option<&str>) -> Obj {
    small::default_sort_key(o, order)
}

/// Calls the function or class `target`; gives the arguments back if no
/// submodule has it.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    let args = match protocol::call_class(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match protocol::call_function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    if target == "sympy.core.sorting.default_sort_key" {
        let mut args = args;
        let [item, order] = args.bind(["item", "order"], 1);
        let order = match order {
            Some(Obj::Str(s)) => Some(s.to_string()),
            None | Some(Obj::None) => None,
            Some(_) => not_ported("default_sort_key with this order"),
        };
        return Ok(default_sort_key(&required(item), order.as_deref()));
    }
    if let Some(name) = target.strip_prefix("sympy.core.") {
        let mut args = args;
        return match facts::call(name, &mut args).or_else(|| factors::call(name, &mut args)) {
            Some(v) => {
                args.no_more_keywords();
                Ok(v)
            }
            None => Err(args),
        };
    }
    if target.starts_with("sympy.ntheory.") {
        return nt::call(target, args);
    }
    if let Some(name) = target.strip_prefix("sympy.discrete.") {
        return routes_discrete::call(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.crypto.crypto.") {
        return routes_crypto::call(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.combinatorics.permutations.") {
        return perm::call(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.combinatorics.") {
        let mut args = args;
        if let Some((module, f)) = name.split_once('.') {
            let v = match module {
                "free_groups" => free::call(f, &mut args),
                "fp_groups" | "coset_table" | "homomorphisms" | "pc_groups" => {
                    fp::call(module, f, &mut args)
                }
                _ => None,
            };
            if let Some(v) = v {
                args.no_more_keywords();
                return Ok(v);
            }
        }
        return small::call(name, args).or_else(|args| groups::call(name, args));
    }
    if let Some(name) = target.strip_prefix("sympy.liealgebras.") {
        let mut args = args;
        if let Some(v) = lie::call(name, &mut args) {
            args.no_more_keywords();
            return Ok(v);
        }
        return Err(args);
    }
    if target.starts_with("sympy.tensor.array.") {
        return arrays::call(target, args);
    }
    let mut args = args;
    if let Some(v) = sat::call(target, &mut args) {
        return Ok(v);
    }
    logic::call(target, args).or_else(|args| unify::call(target, args))
}

pub(super) use small::{kind_dispatcher, solid};

/// `f(*args)` for an object that is called.
pub(super) fn call(f: &Obj, args: Args) -> Obj {
    if let Some(i) = protocol::handles(f) {
        return protocol::call_method(i, "__call__", args);
    }
    match f {
        Obj::Expr(e) => return perm::call_perm(e, &args),
        Obj::Inst(i) if i.is(CYCLE) => return perm::cycle_call(i, &args),
        Obj::Inst(i) if fp::ours(i) => return fp::call_inst(i, &args),
        Obj::Inst(i) if elliptic::ours(i) => return elliptic::call_inst(i, args),
        // (the old names of `preorder_traversal`: `deprecated` derives a class
        // from it that warns)
        Obj::MadeClass(c) if c.bases[0] == "sympy.core.traversal.preorder_traversal" => {
            crate::ctx::warn_deprecated();
            let base = super::dispatch::object("sympy.core.traversal.preorder_traversal", true);
            return super::dispatch::call(&base, args.pos, args.kw);
        }
        Obj::MadeClass(_) => return free::make(f, args),
        Obj::Inst(i) if lie::ours(i) => {
            if let Some(v) = lie::call_inst(i, &args) {
                return v;
            }
        }
        Obj::Inst(i) => {
            if let Some(v) = small::call_dispatcher(i, &args) {
                return v;
            }
        }
        _ => {}
    }
    if let Obj::Inst(i) = f
        && i.is(logic::CLASS_FACT_REGISTRY)
    {
        return super::core::registry::call_registry(f, args);
    }
    let kind = type_name(f);
    crate::codegen::routes::call_optim(f, args)
        .unwrap_or_else(|| not_ported(format!("calling a {kind}")))
}

pub(super) fn call_method(o: &Obj, name: &str, args: Args) -> Obj {
    if let Some(i) = protocol::handles(o) {
        return protocol::call_method(i, name, args);
    }
    if let Some(path) = protocol::handled_class(o) {
        return protocol::call_on_class(path, name, args);
    }
    if let Obj::Expr(e) = o {
        return perm::perm_method(e, name, args);
    }
    if let Obj::Entry(e) = o
        && let Some(class) = e.target.strip_prefix("sympy.combinatorics.")
    {
        let target = format!("sympy.combinatorics.{class}.{name}");
        return call_function(&target, args)
            .unwrap_or_else(|_| not_ported(format!("the function {target}")));
    }
    if let Obj::Inst(i) = o
        && printers::ours(i)
    {
        let mut args = args;
        let v = printers::method(i, name, &mut args);
        args.no_more_keywords();
        return v.unwrap_or_else(|| not_ported(format!("the method {}.{name}", type_name(o))));
    }
    let r = match o {
        Obj::Entry(e) if logic::has_static(e.target, name) => {
            return logic::static_method(name, args);
        }
        _ if global(o).is_some() => nt::global_method(global(o).unwrap_or(""), name, args),
        Obj::Inst(i) if elliptic::ours(i) => elliptic::method(i, name, args),
        Obj::Inst(i) if i.path().starts_with("sympy.ntheory.") => nt::method(i, name, args),
        Obj::Inst(i) if i.is(CYCLE) => perm::method(i, name, args),
        Obj::Inst(i) if i.path().starts_with("sympy.combinatorics.perm_groups.") => {
            let mut args = args;
            match i
                .is(groups::GROUP)
                .then(|| fp::group_method(i, name, &mut args))
            {
                Some(Some(v)) => Some(v),
                _ => groups::method(i, name, args),
            }
        }
        Obj::Inst(i) if small::ours(i) => small::method(i, name, args),
        Obj::Inst(i) if i.is(super::routes_cse::EPATH) => {
            let mut args = args;
            super::routes_cse::epath_method(i, name, &mut args)
        }
        Obj::Inst(i) if i.is(super::routes_cse::UNEVALUATED) => {
            super::routes_cse::unevaluated_method(i, name, &args)
        }
        Obj::Inst(i) if free::ours(i) => free::method(i, name, args),
        Obj::Inst(i) if fp::ours(i) => fp::method(i, name, args),
        Obj::Inst(i) if arrays::ours(i) => arrays::method(i, name, args),
        Obj::Inst(i) if lie::ours(i) => {
            let mut args = args;
            if is_basic(i.path()) {
                match atom::method(o, i, name, args) {
                    Ok(v) => return v,
                    Err(back) => args = back,
                }
            }
            let v = lie::method(i, name, &mut args);
            args.no_more_keywords();
            v
        }
        Obj::Inst(i) if i.path().starts_with("sympy.core.") || i.is(facts::DEFAULT_DICT) => {
            let mut args = args;
            let v = if factors::ours(i) {
                factors::method(i, name, &mut args)
            } else {
                facts::method(i, name, &mut args)
            };
            args.no_more_keywords();
            v
        }
        Obj::Inst(i) => logic::method(i, name, args),
        _ => None,
    };
    r.unwrap_or_else(|| not_ported(format!("the method {}.{name}", type_name(o))))
}

/// `o.name`; `None` if the general code answers.
pub(super) fn getattr(o: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Inst(i) = o
        && i.is(MODULE)
    {
        let Obj::Str(module) = i.base() else {
            unreachable!("module() stores the name")
        };
        return Some(module_attribute(&module, name));
    }
    if let Some(i) = protocol::handles(o) {
        return Some(protocol::getattr(i, name));
    }
    if let Some(path) = protocol::handled_class(o) {
        return protocol::class_attribute(o, path, name);
    }
    if !involved(o) && !has_static(o, name) {
        return None;
    }
    if let Obj::Inst(i) = o
        && is_basic(i.path())
    {
        match name {
            "func" | "__class__" => return Some(super::dispatch::object(i.path(), true)),
            "args" => return Some(Obj::tuple(i.args())),
            _ => {}
        }
    }
    if let Obj::Expr(e) = o {
        return perm::attribute(e, name);
    }
    if let Obj::Entry(e) = o
        && e.target == "sympy.combinatorics.permutations.Permutation"
    {
        if name == "print_cyclic" {
            return Some(perm::print_cyclic());
        }
        if perm::STATIC.contains(&name) {
            let path = format!("{}.{name}", e.target);
            return Some(super::dispatch::object(&path, false));
        }
    }
    if let Obj::Entry(e) = o
        && e.target == "sympy.combinatorics.coset_table.CosetTable"
        && name == "max_stack_size"
    {
        return Some(int(crate::combinatorics::coset::max_stack() as i64));
    }
    if global(o) == Some("FactorCache") && name == "maxsize" {
        return nt::global_method("FactorCache", name, Args::new(vec![], vec![]));
    }
    if global(o) == Some("Sieve")
        && let Some(v) = super::core::sieve::shared_attribute(name)
    {
        return Some(v);
    }
    if let Obj::Entry(e) = o
        && e.kind == NsKind::Type
        && !name.starts_with("__")
        && super::members::is_function(e.target, name)
    {
        return Some(Obj::Method(Rc::new((o.clone(), name.to_string()))));
    }
    if let Obj::Entry(e) = o
        && is_galois(o)
        && let Some(class) = e.target.split('.').nth(3)
        && crate::combinatorics::named::galois(class, name).is_some()
    {
        return Some(super::dispatch::object(
            &format!("{}.{name}", e.target),
            false,
        ));
    }
    if let Obj::Inst(i) = o
        && i.is(CYCLE)
        && name == "size"
    {
        return Some(int(perm::Cycle::read(i).size() as i64));
    }
    if let Obj::Inst(i) = o
        && i.path().starts_with("sympy.combinatorics.perm_groups.")
        && let Some(v) = groups::attribute(i, name)
    {
        return Some(v);
    }
    if let Obj::Inst(i) = o
        && small::ours(i)
        && let Some(v) = small::attribute(i, name)
    {
        return Some(v);
    }
    if let Obj::Inst(i) = o
        && let Some(v) = match () {
            () if free::ours(i) => free::attribute(i, name),
            () if fp::ours(i) => fp::attribute(i, name),
            () if arrays::ours(i) => arrays::attribute(i, name),
            () if printers::ours(i) => printers::attribute(i, name),
            () if elliptic::ours(i) => elliptic::attribute(i, name),
            () if lie::ours(i) && is_basic(i.path()) => atom::attribute(name),
            () => None,
        }
    {
        return Some(v);
    }
    if let Obj::Inst(i) = o
        && let Some(v) = i.find(name)
    {
        return Some(v);
    }
    if let Obj::Inst(i) = o
        && name == "free_symbols"
        && i.is(super::routes_cse::UNEVALUATED)
    {
        return Some(super::routes_cse::unevaluated_free_symbols(i));
    }
    if let Obj::Inst(i) = o
        && i.is(facts::NOT)
        && name == "arg"
    {
        return items(&i.get("args")).first().cloned();
    }
    if let Obj::Inst(i) = o
        && let Some(v) = logic::property(i, name).or_else(|| factors::property(i, name))
    {
        return Some(v);
    }
    if name == "__doc__"
        && let Some(v) = super::pyrun::dispatcher_doc(o)
    {
        return Some(v);
    }
    if super::pyrun::is_dispatcher_method(o, name) {
        return Some(Obj::Method(Rc::new((o.clone(), name.to_string()))));
    }
    not_ported(format!("the attribute {}.{name}", type_name(o)))
}

pub(super) fn subscript(o: &Obj, i: &Obj) -> Obj {
    if let Some(o) = protocol::handles(o) {
        return protocol::subscript(o, i);
    }
    if let Some(args) = raw_tuple(o) {
        return match i {
            // Tuple.__getitem__ of a slice: Tuple(*...), which sympifies
            Obj::Slice(_) => not_ported("a slice of a Tuple of Python objects"),
            i => super::eval::subscript(&args, i),
        };
    }
    if let Obj::Inst(c) = o
        && c.is(CYCLE)
    {
        return perm::cycle_item(c, i);
    }
    if let Obj::Inst(w) = o
        && free::ours(w)
    {
        return free::item(w, i);
    }
    if let Obj::Inst(d) = o
        && (d.is(facts::DEFAULT_DICT) || d.is(facts::KB))
    {
        return facts::item(d, i);
    }
    if let Obj::Inst(r) = o
        && r.is(logic::CLASS_FACT_REGISTRY)
    {
        return logic::facts_of_class(r, i);
    }
    if groups::is_group(o) {
        return super::eval::subscript(&Obj::list(items(o)), i);
    }
    if let Obj::Expr(_) = o {
        type_error("'Permutation' object is not subscriptable");
    }
    match global(o) {
        Some("Sieve") => nt::sieve_item(i),
        Some(_) => nt::cache_item(i),
        // LRARational.__getitem__
        None if matches!(o, Obj::Inst(i) if i.is(LRA_RATIONAL)) => {
            super::eval::subscript(&super::dispatch::attribute(o, "value"), i)
        }
        None => not_ported(format!("indexing a {}", type_name(o))),
    }
}

/// `Class.name = v` or `sympy.factor_cache.maxsize = v`, if it is known here.
pub(super) fn set_shared_attribute(o: &Obj, name: &str, v: &Obj) -> bool {
    let Obj::Entry(e) = o else { return false };
    match (e.target, name) {
        ("sympy.combinatorics.permutations.Permutation", "print_cyclic") => {
            let v = (!matches!(v, Obj::None)).then(|| v.truthy());
            crate::ctx::set_print_cyclic(v);
        }
        ("sympy.combinatorics.coset_table.CosetTable", "max_stack_size") => {
            crate::combinatorics::coset::set_max_stack(perm::point(v));
        }
        _ if global(o) == Some("FactorCache") && name == "maxsize" => nt::set_cache_size(v),
        _ => return false,
    }
    true
}

/// Whether `o` is an element of a free group.
pub(super) fn is_word(o: &Obj) -> bool {
    free::word(o).is_some()
}

/// `o[i] = v`, if the object can do it.
pub(super) fn set_subscript(o: &Obj, i: &Obj, v: &Obj) -> bool {
    if let Obj::Inst(d) = o
        && d.is("sympy.diffgeom.diffgeom._deprecated_dict")
    {
        crate::ctx::warn_deprecated();
        super::dispatch::set_subscript(&d.base(), i, v);
        return true;
    }
    if super::areas::set_subscript(o, i, v) {
        return true;
    }
    if protocol::handles(o).is_some() {
        protocol::setitem(o, i, v.clone());
        return true;
    }
    if global(o) == Some("FactorCache") {
        nt::cache_set(i, v);
        return true;
    }
    false
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if protocol::handles(a).or(protocol::handles(b)).is_some() {
        return Some(protocol::binop(super::eval::op_symbol(op), a, b));
    }
    if (perm::array_form(a).is_some() || perm::array_form(b).is_some())
        && !matches!((a, b), (_, Obj::Inst(_)) | (Obj::Inst(_), _))
    {
        return perm::binop(op, a, b);
    }
    if let Some(v) = factors::binop(op, a, b)
        .or_else(|| free::binop(op, a, b))
        .or_else(|| elliptic::binop(op, a, b))
        .or_else(|| super::lambdify::mpmatrix::binop(op, a, b))
    {
        return Some(v);
    }
    if let Some(v) = small::binop(op, a, b) {
        return Some(v);
    }
    if op == Kind::Mult && (groups::is_group(a) || groups::is_group(b)) {
        return Some(groups::mul(a, b));
    }
    // (a set does not take `object()`, and neither does it a set)
    let nothing = |o: &Obj| matches!(o, Obj::Inst(i) if i.is("builtins.object"));
    let set = |o: &Obj| {
        matches!(o, Obj::Set(_) | Obj::FrozenSet(_)) || o.as_expr().is_some_and(crate::sets::is_set)
    };
    if nothing(a) && set(b) || nothing(b) && set(a) {
        type_error(format!(
            "unsupported operand type(s): '{}' and '{}'",
            type_name(a),
            type_name(b)
        ));
    }
    let dicts = |o: &Obj| matches!(o, Obj::Dict(_)) || matches!(o, Obj::Inst(i) if i.is(CYCLE));
    if dicts(a) && dicts(b) && op != Kind::BitOr {
        type_error("unsupported operand type(s): 'Cycle' and 'dict'");
    }
    not_ported(format!(
        "{op:?} of a {} and a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn unary(op: Kind, a: &Obj) -> Obj {
    if let Some(i) = protocol::handles(a) {
        let name = match op {
            Kind::USub => "__neg__",
            Kind::UAdd => "__pos__",
            Kind::Invert => "__invert__",
            _ => not_ported(format!("{op:?} of a {}", type_name(a))),
        };
        return protocol::unary(name, i);
    }
    if let Obj::Expr(e) = a {
        return perm::unary(op, e);
    }
    if let Some(v) = elliptic::unary(op, a).or_else(|| super::lambdify::mpmatrix::unary(op, a)) {
        return v;
    }
    not_ported(format!("{op:?} of a {}", type_name(a)))
}

pub(super) fn same_object(a: &Rc<Instance>, b: &Rc<Instance>) -> bool {
    Rc::ptr_eq(a, b)
}

pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    if protocol::handles(a).or(protocol::handles(b)).is_some() {
        return protocol::eq(a, b);
    }
    if !matches!((a, b), (_, Obj::Inst(_)) | (Obj::Inst(_), _)) {
        return perm::eq(a, b);
    }
    if let Some(v) = facts::eq(a, b).or_else(|| factors::eq(a, b)) {
        return v;
    }
    for (x, y) in [(a, b), (b, a)] {
        if let Obj::Inst(x) = x
            && free::ours(x)
        {
            return free::eq(x, y);
        }
    }
    // Tuple.__eq__: self.args == other, or Basic.__eq__
    if let Some(x) = raw_tuple(a).or_else(|| raw_tuple(b)) {
        let other = if raw_tuple(a).is_some() { b } else { a };
        return match raw_tuple(other) {
            Some(y) => super::eval::py_eq(&x, &y),
            None => matches!(other, Obj::Tuple(_)) && super::eval::py_eq(&x, other),
        };
    }
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b) {
        if Rc::ptr_eq(x, y) {
            return true;
        }
        if x.path() != y.path() && is_basic(x.path()) && is_basic(y.path()) {
            return false;
        }
        if x.is("sympy.ntheory.ecm.Point") && y.is("sympy.ntheory.ecm.Point") {
            return nt::point_eq(x, y);
        }
        if x.path() == y.path()
            && let Some(same) = logic::eq(x, y).or_else(|| unify::eq(x, y))
        {
            return same;
        }
        if let (Some(x), Some(y)) = (module_name(a), module_name(b)) {
            return x == y;
        }
        if x.is(CYCLE) && y.is(CYCLE) {
            return super::eval::py_eq(&x.base(), &y.base());
        }
        if small::ours(x) && small::ours(y) {
            return small::eq(x, y);
        }
        // (Basic.__eq__: these have no args)
        if lie::ours(x) && lie::ours(y) && is_basic(x.path()) {
            return x.path() == y.path();
        }
        if is_basic(x.path()) && PLAIN.contains(&x.path()) {
            return x.path() == y.path() && super::eval::py_eq(&x.base(), &y.base());
        }
    }
    if let ("dict_keys", "dict_keys") | ("dict_items", "dict_items") =
        (&*type_name(a), &*type_name(b))
    {
        let [x, y] = [a, b].map(super::dispatch::iterate);
        return x.len() == y.len() && x.iter().all(|x| y.iter().any(|y| super::eval::py_eq(x, y)));
    }
    // Compound.__eq__, Variable.__eq__: `type(self) is type(other) and ...`
    for (x, y) in [(a, b), (b, a)] {
        if let Obj::Inst(x) = x
            && unify::ours(x)
            && !matches!(y, Obj::Inst(y) if !unify::ours(y) || x.path() == y.path())
        {
            return false;
        }
    }
    // Basic.__eq__ and PermutationGroup.__eq__ of a number, string or None
    if let (Obj::Inst(i), o) | (o, Obj::Inst(i)) = (a, b)
        && is_basic(i.path())
        && matches!(
            o,
            Obj::None
                | Obj::Bool(_)
                | Obj::Int(_)
                | Obj::Float(_)
                | Obj::Str(_)
                | Obj::Expr(_)
                | Obj::Matrix(_)
        )
    {
        return false;
    }
    // (Compound.__eq__ and Variable.__eq__ compare the types first)
    if let (Obj::Inst(i), Obj::Int(_)) | (Obj::Int(_), Obj::Inst(i)) = (a, b)
        && (i.is(unify::COMPOUND) || i.is(unify::VARIABLE))
    {
        return false;
    }
    not_ported(format!(
        "comparing a {} with a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Obj {
    if protocol::handles(a).or(protocol::handles(b)).is_some() {
        let sign = op.symbol();
        return protocol::order(sign, a, b).unwrap_or_else(|| {
            type_error(format!(
                "'{sign}' not supported between instances of '{}' and '{}'",
                type_name(a),
                type_name(b)
            ))
        });
    }
    if let Some(v) = logic::order(op, a, b) {
        return v;
    }
    if let Some(v) = free::order(op, a, b) {
        return v;
    }
    if let Some(v) = small::order(op, a, b) {
        return v;
    }
    // (neither side knows the other)
    let nothing = |o: &Obj| matches!(o, Obj::Inst(i) if i.is("builtins.object"));
    if (nothing(a) && matches!(b, Obj::Expr(_))) || (nothing(b) && matches!(a, Obj::Expr(_))) {
        type_error(format!(
            "'{}' not supported between instances of '{}' and '{}'",
            op.symbol(),
            type_name(a),
            type_name(b)
        ))
    }
    not_ported(format!(
        "{op:?} of a {} and a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn contains(o: &Obj, x: &Obj) -> bool {
    if let Some(i) = protocol::handles(o) {
        return protocol::contains(i, x);
    }
    if let Some(args) = raw_tuple(o) {
        return super::eval::contains(&args, x);
    }
    if perm::array_form(o).is_some() {
        return iterate(o).iter().any(|i| super::eval::py_eq(i, x));
    }
    if let Obj::Inst(i) = o
        && i.path().starts_with("sympy.combinatorics.perm_groups.")
    {
        return groups::contains(i, x);
    }
    if let Obj::Inst(i) = o
        && free::ours(i)
    {
        return free::contains(i, x);
    }
    if let Obj::Inst(i) = o
        && fp::ours(i)
    {
        return fp::contains(i, x);
    }
    if let Obj::Inst(i) = o
        && elliptic::ours(i)
    {
        return elliptic::contains(i, x);
    }
    match global(o) {
        Some("Sieve") => nt::sieve_contains(x),
        Some(_) => nt::cache_contains(x),
        None if holds_set(o) => items(o).iter().any(|y| super::eval::py_eq(y, x)),
        None => not_ported(format!("in for a {}", type_name(o))),
    }
}

/// Whether `o` is an object of a subclass of `set`.
fn holds_set(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.is(logic::CONTEXT) || i.is(facts::DEFAULT_DICT) || i.is(facts::KB))
}

pub(super) fn iterate(o: &Obj) -> Vec<Obj> {
    if let Obj::Inst(i) = o
        && i.is(ARRAY)
    {
        return super::dispatch::iterate(&i.base());
    }
    if let Some(i) = protocol::handles(o) {
        return protocol::iterate(i);
    }
    if let Some(args) = raw_tuple(o) {
        return super::dispatch::iterate(&args);
    }
    if let Obj::Inst(i) = o
        && holds_set(o)
    {
        return super::dispatch::iterate(&i.base());
    }
    if let Some(set) = as_finite_set(o) {
        return super::dispatch::iterate(&Obj::Expr(set));
    }
    if let Some(a) = perm::array_form(o) {
        return ints(a.iter().map(|&i| i as i64));
    }
    if let Obj::Inst(i) = o
        && i.is(CYCLE)
    {
        return ints(perm::Cycle::read(i).list(None).iter().map(|&i| i as i64));
    }
    if let Obj::Inst(i) = o
        && i.path().starts_with("sympy.combinatorics.perm_groups.")
    {
        return groups::iterate(i);
    }
    if let Obj::Inst(i) = o
        && free::ours(i)
    {
        return free::iterate(i);
    }
    if let Obj::Inst(i) = o
        && arrays::ours(i)
        && let Some(v) = arrays::iterate(i)
    {
        return v;
    }
    if global(o) == Some("Sieve") {
        // (it never ends)
        return ints(rsympy_ntheory::primerange(
            &Int::from(2),
            &Int::from(10_000),
        ));
    }
    match o {
        // (derived from `tuple`)
        Obj::Inst(i)
            if matches!(i.base(), Obj::Tuple(_))
                && super::members::derives(i.path(), "builtins.tuple") == Some(true) =>
        {
            super::dispatch::iterate(&i.base())
        }
        _ => not_ported(format!("iterating over a {}", type_name(o))),
    }
}

pub(super) fn len(o: &Obj) -> Obj {
    if let Some(i) = protocol::handles(o) {
        return protocol::special(i, "__len__", vec![]).unwrap_or_else(|| match i.base() {
            Obj::Tuple(v) => int(v.len() as i64),
            Obj::List(v) => int(v.borrow().len() as i64),
            Obj::Dict(v) => int(v.borrow().len() as i64),
            Obj::None => type_error(format!("object of type '{}' has no len()", type_name(o))),
            _ => not_ported(format!("len() of a {}", type_name(o))),
        });
    }
    if raw_tuple(o).is_some() {
        return int(iterate(o).len() as i64);
    }
    if matches!(o, Obj::Inst(i) if i.is(ARRAY)) {
        return int(iterate(o).len() as i64);
    }
    match global(o) {
        Some("FactorCache") => int(crate::ctx::with_nt(|nt| nt.factor_cache.len()) as i64),
        _ if matches!(o, Obj::Inst(i) if i.is(logic::CONTEXT)) => int(items(o).len() as i64),
        _ if matches!(o, Obj::Expr(_)) => type_error("object of type 'Permutation' has no len()"),
        _ if groups::is_group(o) => int(items(o).len() as i64),
        _ if matches!(o, Obj::Inst(i) if free::ours(i)) => match o {
            Obj::Inst(i) => int(free::len(i) as i64),
            _ => unreachable!(),
        },
        _ if matches!(o, Obj::Inst(i) if i.is(small::PARTITION)) => match o {
            Obj::Inst(i) => int(i.args().len() as i64),
            _ => unreachable!(),
        },
        _ if matches!(o, Obj::Inst(i) if i.is(CYCLE)) => match o {
            Obj::Inst(i) => int(items(&i.base()).len() as i64),
            _ => unreachable!(),
        },
        _ if matches!(o, Obj::Inst(i) if i.is(FINITE_DENSITY)) => {
            int(super::dispatch::iterate(o).len() as i64)
        }
        _ => not_ported(format!("len() of a {}", type_name(o))),
    }
}

pub(super) fn truthy(o: &Obj) -> bool {
    if let Some(i) = protocol::handles(o) {
        return protocol::truthy(i);
    }
    if let Some(args) = raw_tuple(o) {
        return args.truthy();
    }
    match o {
        Obj::Inst(i) if holds_set(o) || i.is(FINITE_DENSITY) => return i.base().truthy(),
        // (they have no `__bool__` and no `__len__`)
        Obj::Inst(i)
            if [
                EXCEPTION_INFO,
                RANDOM,
                logic::CNF,
                logic::ENCODED_CNF,
                logic::LITERAL,
                logic::PROP_KB,
            ]
            .iter()
            .any(|c| i.is(c)) =>
        {
            return true;
        }
        _ => {}
    }
    if let Obj::Inst(i) = o
        && i.is(CYCLE)
    {
        return i.base().truthy();
    }
    if let Obj::Inst(i) = o
        && free::ours(i)
    {
        return free::len(i) != 0;
    }
    if matches!(o, Obj::Inst(i) if printers::ours(i) || arrays::ours(i)) {
        return true;
    }
    if groups::is_group(o) || matches!(o, Obj::MadeClass(_)) || module_name(o).is_some() {
        return true;
    }
    if matches!(o, Obj::Inst(i) if fp::ours(i) && !i.is(fp::DEQUE)) {
        return true;
    }
    if let Obj::Inst(i) = o
        && matches!(&*i.class_name(), "dict_keys" | "dict_values" | "dict_items")
    {
        return super::core::views::len(i) > 0;
    }
    // (what has neither method is true)
    if let Obj::Inst(i) = o
        && let [Some(false), Some(false)] =
            ["__bool__", "__len__"].map(|n| super::members::class_has(i.path(), n))
    {
        return true;
    }
    not_ported(format!("bool() of a {}", type_name(o)))
}

/// Whether an object of these is in the tuple or list `o`.
pub(super) fn holds(o: &Obj) -> bool {
    match o {
        Obj::Tuple(v) => v.iter().any(holds),
        Obj::List(v) => v.borrow().iter().any(holds),
        Obj::Dict(d) => d.borrow().iter().any(|(k, v)| holds(k) || holds(v)),
        Obj::Elem(e) => matches!(e.1, El::Rat(_) | El::GaussZ(_) | El::GaussQ(_)),
        o => matches!(o, Obj::Inst(_)),
    }
}

/// A `PythonMPQ`.
fn as_mpq(o: &Obj) -> Option<&Rational> {
    match o {
        Obj::Elem(e) => match &e.1 {
            El::Rat(q) => Some(q),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn py_str(o: &Obj, repr: bool) -> String {
    if super::numpy::on()
        && let Some(t) = super::numpy::text(o, repr)
    {
        return t;
    }
    if let Some(q) = as_mpq(o) {
        return match repr {
            true => format!("MPQ({},{})", q.numer(), q.denom()),
            false => q.to_string(),
        };
    }
    if let Obj::Elem(e) = o {
        match &e.1 {
            El::GaussZ(_) | El::GaussQ(_) if !repr => {
                return crate::polys::domains::to_sympy(&e.0, &e.1).to_string();
            }
            El::GaussZ(z) => return format!("ZZ_I({}, {})", z.0, z.1),
            El::GaussQ(z) => return format!("QQ_I({}, {})", z.0, z.1),
            _ => {}
        }
    }
    if let Some(i) = protocol::handles(o) {
        return match protocol::text(i, if repr { "__repr__" } else { "__str__" }) {
            Obj::Str(s) => s.to_string(),
            _ => type_error("__str__ returned non-string"),
        };
    }
    if let Obj::Inst(i) = o
        && let Some(t) = logic::text(i).or_else(|| crate::holonomic::text(i))
    {
        return t;
    }
    if let Obj::Inst(i) = o
        && let Some(t) = (super::core::lra::repr(i)
            .or_else(|| super::routes_integrals::text(i, repr)))
        .or_else(|| super::routes_roots::text(&Obj::Inst(i.clone())))
    {
        return t;
    }
    if let Some(t) = super::routes_sdm::order_text(o, repr) {
        return t;
    }
    if super::pyrun::is_dispatcher_method(o, "add")
        && let Obj::Str(name) = super::dispatch::attribute(o, "name")
    {
        return format!("<dispatched {name}>");
    }
    match o {
        // (that of a KeyError is the repr of its argument)
        Obj::Inst(i)
            if !repr
                && i.path().starts_with("builtins.")
                && i.path().ends_with("Error")
                && !i.path().ends_with(".KeyError")
                && matches!(items(&i.base()).as_slice(), [Obj::Str(_)]) =>
        {
            return py_str(&items(&i.base())[0], false);
        }
        Obj::Inst(i) if !repr && super::pyrun::is_plain_exception(i.path()) => {
            let args = items(&i.base());
            return match args.as_slice() {
                [] => String::new(),
                [x] => py_str(x, false),
                _ => py_str(&i.base(), true),
            };
        }
        // LRARational.__repr__
        Obj::Inst(i) if i.is(LRA_RATIONAL) => {
            return py_str(&i.get("value"), true);
        }
        // BaseException.__repr__
        Obj::Inst(i) if repr && super::pyrun::is_exception_object(i) => {
            let args: Vec<String> = items(&i.base()).iter().map(|o| py_str(o, true)).collect();
            return format!("{}({})", i.class_name(), args.join(", "));
        }
        Obj::Inst(i) if (i.is(FAILED) || super::pyrun::warns::is_warning(i.path())) && !repr => {
            let args = items(&i.base());
            let [Obj::Str(text)] = args.as_slice() else {
                not_ported("the text of an exception with these args");
            };
            return match i.is(super::pyrun::warns::CIPHER) {
                true => format!("\n\t{text}"),
                false => text.to_string(),
            };
        }
        Obj::Inst(i) if i.is(PRINT_ERROR) => {
            let args = items(&i.base());
            return match (repr, args.as_slice()) {
                (true, [x]) => format!("{}({})", i.class_name(), py_str(x, true)),
                (false, [x]) => py_str(x, false),
                _ => not_ported("the text of an exception with these args"),
            };
        }
        Obj::Inst(i) if i.is(super::routes_cse::UNEVALUATED) => {
            return super::routes_cse::unevaluated_text(i);
        }
        Obj::Inst(i) if i.is(super::routes_cse::EPATH) => {
            return format!(
                "EPath({})",
                crate::parsing::instance::encode(&i.get("_path"))
            );
        }
        Obj::Expr(e) if repr && perm::array_form(o).is_some() => {
            return crate::printing::repr::srepr(e);
        }
        Obj::Expr(e) => return e.to_string(),
        Obj::Inst(_) if let Some(t) = super::core::mpnum::py_str(o, repr) => return t,
        Obj::Inst(_) if let Some(t) = super::lambdify::mpmatrix::py_str(o, repr) => return t,
        Obj::Inst(i) if i.is(CYCLE) && repr => return perm::cycle_repr(i),
        Obj::Inst(i) if i.is(CYCLE) => return perm::cycle_str(i),
        o if groups::is_group(o) => {
            let gens: Vec<String> = items(o)
                .iter()
                .map(|g| format!("    {}", py_str(g, false)))
                .collect();
            return format!("PermutationGroup([\n{}])", gens.join(",\n"));
        }
        Obj::Inst(i) if i.is(super::routes_monomials::MONOMIAL) && !repr => {
            return super::routes_monomials::py_str(i);
        }
        Obj::Inst(i) if free::ours(i) => return free::py_str(i),
        Obj::Inst(i) if !repr && let Some(t) = unify::py_str(i) => return t,
        // (Atoms without args)
        Obj::Inst(i) if lie::ours(i) => return format!("{}()", i.class_name()),
        Obj::Inst(i) if factors::py_str(i).is_some() => {
            return factors::py_str(i).unwrap_or_default();
        }
        Obj::Inst(i) if fp::ours(i) && fp::py_str(i).is_some() => {
            return fp::py_str(i).unwrap_or_default();
        }
        Obj::Inst(i) if let Some(t) = factors::py_str(i) => return t,
        Obj::Inst(i) if let Some(t) = super::routes_integrals::operator_text(i) => return t,
        Obj::Inst(i) if arrays::ours(i) && arrays::py_str(i).is_some() => {
            return arrays::py_str(i).unwrap_or_default();
        }
        Obj::Inst(i)
            if small::py_str(i).is_some()
                && (!repr || i.is(small::PRUFER) || i.is(small::PARTITION)) =>
        {
            return small::py_str(i).unwrap_or_default();
        }
        _ => {}
    }
    let all = |v: &[Obj]| -> Vec<String> { v.iter().map(|x| py_str(x, true)).collect() };
    match o {
        Obj::Complex(re, im) => super::pyrepr::complex_repr(*re, *im),
        Obj::Inst(_) if !repr && let Some(a) = NdArray::read(o) => a.text(),
        Obj::Tuple(v) if v.len() == 1 => format!("({},)", py_str(&v[0], true)),
        Obj::Tuple(v) => format!("({})", all(v).join(", ")),
        Obj::List(v) => format!("[{}]", all(&v.borrow()).join(", ")),
        Obj::Dict(d) => {
            let item = |(k, v): &(Obj, Obj)| format!("{}: {}", py_str(k, true), py_str(v, true));
            let items: Vec<String> = d.borrow().iter().map(item).collect();
            format!("{{{}}}", items.join(", "))
        }
        Obj::Int(i) => i.to_string(),
        Obj::Float(x) => super::pyrepr::float_repr(*x),
        Obj::Str(t) if repr => super::pyrepr::str_repr(t),
        Obj::Bool(true) => "True".to_string(),
        Obj::Bool(false) => "False".to_string(),
        Obj::None => "None".to_string(),
        Obj::Inst(i) if i.path() == "sympy.ntheory.generate.Sieve" => super::core::sieve::text(i),
        Obj::Inst(i) if i.path() == "sympy.combinatorics.perm_groups.Coset" => {
            crate::printing::obj_from_py(o).py_str()
        }
        // _WildAbstract.__str__
        Obj::Inst(i)
            if i.path()
                .starts_with("sympy.utilities.matchpy_connector.Wild") =>
        {
            match i.get("name") {
                Obj::Str(name) => name.to_string(),
                _ => unreachable!("its name is a text"),
            }
        }
        Obj::Inst(i) if i.path() == "sympy.simplify.epathtools.EPath" => match i.get("_path") {
            Obj::Str(path) => format!("EPath({})", crate::py::repr_str(&path)),
            _ => not_ported("an EPath of no string"),
        },
        Obj::Inst(i) if i.is(small::GRAY) || i.is(small::SCHUR) => {
            let args: Vec<String> = i.args().iter().map(|a| py_str(a, false)).collect();
            format!("{}({})", i.class_name(), args.join(", "))
        }
        Obj::Expr(e) => e.to_string(),
        Obj::Inst(i)
            if matches!(
                &*i.class_name(),
                "SymmetricPermutationGroup" | "Polyhedron" | "PermutationGroup"
            ) =>
        {
            crate::printing::obj_from_py(o).py_str()
        }
        Obj::Inst(i)
            if [facts::AND, facts::OR, facts::NOT, "sympy.core.logic.Logic"]
                .contains(&i.path()) =>
        {
            let args: Vec<String> = items(&i.get("args"))
                .iter()
                .map(|a| match a {
                    Obj::Str(s) => s.to_string(),
                    a => py_str(a, false),
                })
                .collect();
            format!("{}({})", i.class_name(), args.join(", "))
        }
        Obj::Inst(i) if lie::is_type(i) => format!("{}()", i.class_name()),
        Obj::Inst(i)
            if i.path().starts_with("sympy.physics.quantum.kind.")
                && let Some(k) = crate::kind::Kind::from_obj(o) =>
        {
            k.to_string()
        }
        Obj::Inst(i) if i.path() == "sympy.tensor.tensor._IndexStructure" => {
            let [free, dum] = ["free", "dum"].map(|name| py_str(&i.get(name), false));
            // (the types by their name, as in `repr`)
            let types: Vec<String> = items(&i.get("index_types"))
                .iter()
                .map(|t| {
                    crate::tensor::tensor::type_name(&crate::parsing::eval::sympify_expr(t))
                        .to_string()
                })
                .collect();
            format!("_IndexStructure({free}, {dum}, [{}])", types.join(", "))
        }
        Obj::Inst(i) if matches!(&*i.class_name(), "dict_keys" | "dict_values" | "dict_items") => {
            super::core::views::repr(i)
        }
        o if let Some((text, _)) = facts::text_and_hash(o) => text,
        _ if global(o) == Some("Sieve") => super::core::sieve::shared_text(),
        _ => not_ported(format!("str() of a {}", type_name(o))),
    }
}
