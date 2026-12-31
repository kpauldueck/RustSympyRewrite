//! The module-level state of `sympy.physics.units`: the quantities that
//! importing the package defines, and the class attributes that its functions
//! change (`UnitSystem._unit_systems`, `_QuantityMapper`'s global maps).
//!
//! It is built from `generated_units.rs` on first use, once for each thread,
//! and lives until [`reset`]: like SymPy's, it outlasts `ctx::reset`.

use rsympy_num::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;
use crate::symbol::symbol;
use crate::testing::parse;

use super::dimensions::new_dimension;
use super::generated_units as table;
use super::quantities::new_quantity;

/// What a name of the module `sympy.physics.units` is.
#[derive(Clone, Copy)]
pub(super) enum Name {
    /// By its row in `QUANTITIES`.
    Quantity(usize),
    Dimension(&'static str),
    /// By its name.
    Prefix(&'static str),
    /// A class, function, submodule, ...
    Other,
}

/// A row of `UNIT_SYSTEMS`. Quantities are rows of `QUANTITIES`.
pub(super) struct System {
    pub name: &'static str,
    pub descr: &'static str,
    pub base_units: &'static [usize],
    /// The rest of `_units`.
    pub other_units: &'static [usize],
    /// A row of `DIMENSION_SYSTEMS`.
    pub dimension_system: Option<usize>,
    pub derived_units: &'static [(&'static str, &'static str)],
    pub dimension_map: &'static [(usize, &'static str)],
    pub scale_factors: &'static [(usize, &'static str)],
}

/// `_quantity_dimension_map` and `_quantity_scale_factors` of a mapper, each
/// a dict that is shared with it.
#[derive(Clone)]
pub(super) struct Maps {
    pub dimensions: Obj,
    pub scale_factors: Obj,
}

impl Maps {
    pub fn new() -> Maps {
        Maps {
            dimensions: Obj::dict(vec![]),
            scale_factors: Obj::dict(vec![]),
        }
    }
}

struct State {
    quantities: Vec<Expr>,
    /// `UnitSystem._unit_systems`.
    systems: Vec<(Obj, Rc<Inst>)>,
    /// Those that the package's modules hold.
    imported: Vec<(&'static str, Rc<Inst>)>,
    /// `_quantity_scale_factors_global`: the factor and the other quantity.
    global_scales: HashMap<Expr, (Expr, Expr)>,
    /// `_quantity_dimensional_equivalence_map_global`.
    global_equivalences: HashMap<Expr, Expr>,
    /// `_quantity_dimension_global`.
    global_dimensions: HashMap<Expr, Expr>,
    /// The maps of the `DimensionSystem`s that have any, by the object's
    /// address. (An expression's attributes cannot change; the object is kept
    /// so that no other gets its address.)
    dimension_systems: HashMap<usize, (Expr, Maps)>,
    /// The quantities whose `_is_prefixed` was set later, likewise.
    prefixed: HashMap<usize, Expr>,
    /// `PREFIXES`, by its keys.
    prefixes: Vec<(&'static str, Expr)>,
    binary_prefixes: Vec<(&'static str, Expr)>,
}

thread_local! {
    static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
}

fn with<T>(f: impl FnOnce(&mut State) -> T) -> T {
    if STATE.with(|s| s.borrow().is_none()) {
        let new = State::new();
        STATE.with(|s| *s.borrow_mut() = Some(new));
    }
    STATE.with(|s| f(s.borrow_mut().as_mut().expect("just made")))
}

/// The state as it is after `import sympy.physics.units`.
pub(crate) fn reset() {
    let old = STATE.with(|s| s.borrow_mut().take());
    drop(old);
}

impl State {
    fn new() -> State {
        let quantities: Vec<Expr> = table::QUANTITIES
            .iter()
            .map(|(constant, name, abbrev, latex, prefixed)| {
                let cls = if *constant {
                    C::PhysicalConstant
                } else {
                    C::Quantity
                };
                let latex = latex.map_or(Obj::None, Obj::str);
                let texts = [latex, Obj::None, Obj::None, Obj::None];
                new_quantity(
                    cls,
                    symbol(name),
                    symbol(abbrev),
                    texts,
                    Obj::Bool(*prefixed),
                )
            })
            .collect();
        let known: HashMap<Expr, Expr> =
            quantities.iter().map(|q| (q.clone(), q.clone())).collect();
        let read = |text: &str| own(&parse(text), &known);
        let map = |rows: &[(usize, &str)]| {
            Obj::dict(
                rows.iter()
                    .map(|(q, v)| (Obj::Expr(quantities[*q].clone()), Obj::Expr(read(v))))
                    .collect(),
            )
        };
        let dims: Vec<(Expr, Maps)> = table::DIMENSION_SYSTEMS
            .iter()
            .map(|(text, dimensions, scales)| {
                let maps = Maps {
                    dimensions: map(dimensions),
                    scale_factors: map(scales),
                };
                (read(text), maps)
            })
            .collect();
        let systems: Vec<(&str, Rc<Inst>)> = table::UNIT_SYSTEMS
            .iter()
            .map(|s| {
                let units = |rows: &[usize]| -> Vec<Obj> {
                    rows.iter()
                        .map(|q| Obj::Expr(quantities[*q].clone()))
                        .collect()
                };
                let base = units(s.base_units);
                let mut all = base.clone();
                all.extend(units(s.other_units));
                let derived = s
                    .derived_units
                    .iter()
                    .map(|(d, u)| (Obj::Expr(read(d)), Obj::Expr(read(u))));
                let i = Inst::bare(super::unitsystem::PATH);
                i.set("name", Obj::str(s.name));
                i.set("descr", Obj::str(s.descr));
                i.set("_base_units", Obj::tuple(base));
                i.set(
                    "_dimension_system",
                    s.dimension_system
                        .map_or(Obj::None, |d| Obj::Expr(dims[d].0.clone())),
                );
                i.set("_units", Obj::tuple(all));
                i.set("_derived_units", Obj::dict(derived.collect()));
                i.set("_quantity_dimension_map", map(s.dimension_map));
                i.set("_quantity_scale_factors", map(s.scale_factors));
                (s.name, i)
            })
            .collect();
        let prefixes = |rows: &'static [(&'static str, &'static str, Option<&'static str>)]| {
            rows.iter()
                .map(|(key, text, latex)| {
                    let args = parse(text).args().to_vec();
                    let latex = latex.map_or(Obj::None, Obj::str);
                    (*key, super::prefixes::make(args, &latex))
                })
                .collect()
        };
        State {
            systems: systems
                .iter()
                .map(|(name, s)| (Obj::str(name), s.clone()))
                .collect(),
            imported: systems,
            global_scales: table::GLOBAL_SCALES
                .iter()
                .map(|(q, f, other)| (quantities[*q].clone(), (read(f), read(other))))
                .collect(),
            global_equivalences: table::GLOBAL_EQUIVALENCES
                .iter()
                .map(|(q, other)| (quantities[*q].clone(), read(other)))
                .collect(),
            global_dimensions: table::GLOBAL_DIMENSIONS
                .iter()
                .map(|(q, d)| (quantities[*q].clone(), read(d)))
                .collect(),
            dimension_systems: dims
                .into_iter()
                .map(|(e, maps)| (e.address(), (e, maps)))
                .collect(),
            prefixed: HashMap::default(),
            prefixes: prefixes(table::PREFIXES),
            binary_prefixes: prefixes(table::BIN_PREFIXES),
            quantities,
        }
    }
}

/// `e`, read from the table, with the package's own quantities in it, and
/// its dimensions' symbols (written as a second arg) as attributes.
fn own(e: &Expr, known: &HashMap<Expr, Expr>) -> Expr {
    match e.cls() {
        C::Quantity | C::PhysicalConstant => return known[e].clone(),
        C::Dimension => return new_dimension(e.arg(0), e.args().get(1)),
        _ => {}
    }
    if e.args().is_empty() {
        return e.clone();
    }
    let args: Vec<Expr> = e.args().iter().map(|a| own(a, known)).collect();
    if args
        .iter()
        .zip(e.args())
        .all(|(a, b)| a.address() == b.address())
    {
        return e.clone();
    }
    if e.is_cls(C::Dict) {
        // (the table has the items in the order of its dict)
        return crate::containers::dict(args);
    }
    crate::construct::raw(e.cls(), args)
}

// ---------------------------------------------------------------------------
// names

/// `getattr(sympy.physics.units, name)`, `None` if there is no such name.
pub(super) fn name(name: &str) -> Option<Name> {
    table::NAMES
        .binary_search_by(|(n, _)| (*n).cmp(name))
        .ok()
        .map(|i| table::NAMES[i].1)
}

/// The quantities among `dir(sympy.physics.units)`.
pub(super) fn named_quantities() -> Vec<(&'static str, Expr)> {
    with(|s| {
        table::NAMES
            .iter()
            .filter_map(|(n, what)| match what {
                Name::Quantity(q) => Some((*n, s.quantities[*q].clone())),
                _ => None,
            })
            .collect()
    })
}

/// `sympy.physics.units.<name>`, if it is a quantity, dimension or prefix.
pub fn unit(text: &str) -> Option<Expr> {
    match name(text)? {
        Name::Quantity(q) => Some(with(|s| s.quantities[q].clone())),
        Name::Dimension(d) => Some(own(&parse(d), &HashMap::default())),
        Name::Prefix(p) => with(|s| {
            let mut all = s.prefixes.iter().chain(&s.binary_prefixes);
            all.find(|(_, e)| e.arg(0).name() == Some(p))
                .map(|(_, e)| e.clone())
        }),
        Name::Other => None,
    }
}

/// `PREFIXES.values()`.
pub(super) fn prefixes() -> Vec<Expr> {
    with(|s| s.prefixes.iter().map(|(_, p)| p.clone()).collect())
}

/// SymPy's own object for this prefix.
pub(crate) fn known_prefix(prefix: &Expr) -> Option<Expr> {
    prefixes().into_iter().find(|p| p == prefix)
}

// ---------------------------------------------------------------------------
// the global maps

/// `_quantity_scale_factors_global.get(unit)`.
pub(super) fn global_scale(unit: &Expr) -> Option<(Expr, Expr)> {
    with(|s| s.global_scales.get(unit).cloned())
}

/// `_quantity_dimensional_equivalence_map_global.get(unit)`.
pub(super) fn global_equivalence(unit: &Expr) -> Option<Expr> {
    with(|s| s.global_equivalences.get(unit).cloned())
}

/// `_quantity_dimension_global.get(unit)`.
pub(super) fn global_dimension(unit: &Expr) -> Option<Expr> {
    with(|s| s.global_dimensions.get(unit).cloned())
}

/// Sets a quantity's entries in the first two of these maps.
pub(super) fn set_global_scale(quantity: &Expr, factor: Expr, other: Expr) {
    with(|s| {
        s.global_scales
            .insert(quantity.clone(), (factor, other.clone()));
        s.global_equivalences.insert(quantity.clone(), other);
    });
}

/// `_quantity_dimension_global[quantity] = dimension`.
pub(super) fn set_global_dimension(quantity: &Expr, dimension: Expr) {
    with(|s| s.global_dimensions.insert(quantity.clone(), dimension));
}

/// The maps of this `DimensionSystem` object.
pub(super) fn dimension_system_maps(e: &Expr) -> Option<Maps> {
    with(|s| s.dimension_systems.get(&e.address()).map(|x| x.1.clone()))
}

pub(super) fn set_dimension_system_maps(e: &Expr, maps: Maps) {
    with(|s| s.dimension_systems.insert(e.address(), (e.clone(), maps)));
}

/// `quantity._is_prefixed`.
pub(super) fn is_prefixed(quantity: &Expr) -> Obj {
    if with(|s| s.prefixed.contains_key(&quantity.address())) {
        return Obj::Bool(true);
    }
    quantity
        .attr("_is_prefixed")
        .map_or(Obj::Bool(false), AttrValue::to_obj)
}

/// `quantity._is_prefixed = True`.
pub(super) fn set_prefixed(quantity: &Expr) {
    with(|s| s.prefixed.insert(quantity.address(), quantity.clone()));
}

// ---------------------------------------------------------------------------
// UnitSystem._unit_systems

pub(super) fn unit_systems() -> Vec<(Obj, Rc<Inst>)> {
    with(|s| s.systems.clone())
}

/// The unit system of this name that the package made.
pub(super) fn imported_system(name: &str) -> Rc<Inst> {
    with(|s| {
        let mut all = s.imported.iter();
        let found = all.find(|(n, _)| *n == name).expect("one of the table's");
        found.1.clone()
    })
}

/// Where a module holds this unit system.
pub(super) fn module_path(system: &Rc<Inst>) -> Option<&'static str> {
    let name = with(|s| {
        let mut all = s.imported.iter();
        all.find(|(_, i)| Rc::ptr_eq(i, system)).map(|(n, _)| *n)
    })?;
    Some(match name {
        "SI" => "sympy.physics.units.systems.SI",
        "MKS" => "sympy.physics.units.systems.MKS",
        "MKSA" => "sympy.physics.units.systems.MKSA",
        "cgs_gauss" => "sympy.physics.units.systems.cgs.cgs_gauss",
        _ => "sympy.physics.units.systems.natural",
    })
}

/// `UnitSystem._unit_systems[name] = system`.
pub(super) fn set_unit_system(name: &Obj, system: &Rc<Inst>) {
    let at = unit_systems()
        .iter()
        .position(|(k, _)| crate::parsing::eval::py_eq(k, name));
    with(|s| match at {
        Some(i) => s.systems[i].1 = system.clone(),
        None => s.systems.push((name.clone(), system.clone())),
    });
}
