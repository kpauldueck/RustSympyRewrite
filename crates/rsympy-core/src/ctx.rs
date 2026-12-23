//! SymPy's process-global state, kept per thread.
//!
//! - `global_parameters` (`evaluate`, `distribute`, `exp_is_pow`);
//! - `sympy.core.random.rng` and `factor_cache`, shared with ntheory as an
//!   [`NtCtx`];
//! - `Dummy._count`.
//!
//! [`reset`] puts everything back to the state the oracle records SymPy in
//! (`fresh_state()`: caches cleared, random streams seeded with 0).

use std::cell::{Cell, RefCell};

use rsympy_ntheory::NtCtx;

thread_local! {
    static EVALUATE: Cell<bool> = const { Cell::new(true) };
    static DISTRIBUTE: Cell<bool> = const { Cell::new(true) };
    static EXP_IS_POW: Cell<bool> = const { Cell::new(false) };
    static NT: RefCell<NtCtx> = RefCell::new(NtCtx::default());
    static ADJOINT_IS_DAGGER: Cell<bool> = const { Cell::new(false) };
    static WARNED: Cell<bool> = const { Cell::new(false) };
    static DUMMY_COUNT: Cell<u64> = const { Cell::new(0) };
}

/// `global_parameters.evaluate`.
pub fn evaluate() -> bool {
    EVALUATE.with(Cell::get)
}

/// `global_parameters.distribute`.
pub fn distribute() -> bool {
    DISTRIBUTE.with(Cell::get)
}

/// `global_parameters.exp_is_pow`.
pub fn exp_is_pow() -> bool {
    EXP_IS_POW.with(Cell::get)
}

struct Restore<'a>(
    &'static std::thread::LocalKey<Cell<bool>>,
    bool,
    std::marker::PhantomData<&'a ()>,
);

impl Drop for Restore<'_> {
    fn drop(&mut self) {
        let v = self.1;
        self.0.with(|c| c.set(v));
    }
}

fn with_flag<T>(
    key: &'static std::thread::LocalKey<Cell<bool>>,
    value: bool,
    f: impl FnOnce() -> T,
) -> T {
    let old = key.with(|c| c.replace(value));
    let _restore = Restore(key, old, std::marker::PhantomData);
    f()
}

/// `with evaluate(value): f()`.
pub fn with_evaluate<T>(value: bool, f: impl FnOnce() -> T) -> T {
    with_flag(&EVALUATE, value, f)
}

/// `with distribute(value): f()`.
pub fn with_distribute<T>(value: bool, f: impl FnOnce() -> T) -> T {
    with_flag(&DISTRIBUTE, value, f)
}

/// `with _exp_is_pow(value): f()`.
pub fn with_exp_is_pow<T>(value: bool, f: impl FnOnce() -> T) -> T {
    with_flag(&EXP_IS_POW, value, f)
}

/// Whether `sympy.physics.quantum.dagger` has been imported, which renames
/// the class `adjoint` to `Dagger` and has it print itself so.
pub fn adjoint_is_dagger() -> bool {
    ADJOINT_IS_DAGGER.with(Cell::get)
}

/// `with` the modules of `sympy.physics.quantum` imported or not: `f()`.
pub fn with_adjoint_is_dagger<T>(value: bool, f: impl FnOnce() -> T) -> T {
    with_flag(&ADJOINT_IS_DAGGER, value, f)
}

/// Python's `sympy_deprecation_warning(...)`: only that there was one.
pub(crate) fn warn_deprecated() {
    WARNED.with(|c| c.set(true));
}

/// Whether [`warn_deprecated`] was called since this was last asked.
pub fn take_deprecation_warning() -> bool {
    WARNED.with(|c| c.replace(false))
}

/// Runs `f` on this thread's ntheory state (`rng` and `factor_cache`).
pub fn with_nt<T>(f: impl FnOnce(&mut NtCtx) -> T) -> T {
    NT.with(|nt| f(&mut nt.borrow_mut()))
}

/// Sets `Dummy._count`, which names the next `Dummy()` (`Dummy_7`).
pub fn set_dummy_count(n: u64) {
    DUMMY_COUNT.with(|c| c.set(n));
}

/// Sets an attribute that SymPy's code sets on one of its classes as it runs
/// (`FockStateFermionKet.fermi_level = 4`), given as text; false if this
/// attribute is not ported.
pub fn set_class_attribute(name: &str, value: &str) -> bool {
    crate::physics::secondquant::set_class_attribute(name, value)
}

/// The next `Dummy.dummy_index` (`Dummy._count += 1`).
pub(crate) fn next_dummy_index() -> u64 {
    DUMMY_COUNT.with(|c| {
        let v = c.get();
        c.set(v + 1);
        v
    })
}

/// The oracle's `fresh_state()`: default parameters, `factor_cache`
/// cleared, `sympy.core.random.seed(0)`, and mpmath's constant memo and
/// the shared facts cleared as in a new process.
pub fn reset() {
    EVALUATE.with(|c| c.set(true));
    DISTRIBUTE.with(|c| c.set(true));
    EXP_IS_POW.with(|c| c.set(false));
    DUMMY_COUNT.with(|c| c.set(0));
    WARNED.with(|c| c.set(false));
    NT.with(|nt| *nt.borrow_mut() = NtCtx::default());
    rsympy_mpf::clear_constant_cache();
    crate::assume::clear_shared_nodes();
    crate::parsing::instance::reset();
    crate::physics::paulialgebra::reset();
    crate::physics::secondquant::reset();
}

/// Undoes what earlier calls changed in SymPy's modules and classes, which
/// [`reset`] keeps as `fresh_state()` does: the scale factors and unit
/// systems of `sympy.physics.units`. As in a new process.
pub fn reset_modules() {
    crate::physics::units::state::reset();
}
