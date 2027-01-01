//! SymPy's process-global state, kept per thread.
//!
//! - `global_parameters` (`evaluate`, `distribute`, `exp_is_pow`);
//! - `sympy.core.random.rng` and `factor_cache`, shared with ntheory as an
//!   [`rsympy_ntheory::NtCtx`];
//! - `Dummy._count`.
//!
//! [`reset`] puts everything back to the state the oracle records SymPy in
//! (`fresh_state()`: caches cleared, random streams seeded with 0).

use std::cell::{Cell, RefCell};

pub use rsympy_ntheory::with_nt;

thread_local! {
    static EVALUATE: Cell<bool> = const { Cell::new(true) };
    static DISTRIBUTE: Cell<bool> = const { Cell::new(true) };
    static EXP_IS_POW: Cell<bool> = const { Cell::new(false) };
    static PY_RANDOM: RefCell<rsympy_num::PyRandom> =
        RefCell::new(rsympy_num::PyRandom::new(&rsympy_num::Int::ZERO));
    static ADJOINT_IS_DAGGER: Cell<bool> = const { Cell::new(false) };
    static ANY_SET_ORDER: Cell<bool> = const { Cell::new(false) };
    /// What `print` printed, while someone asks for it.
    static PRINTED: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// `Permutation.print_cyclic`.
    static PRINT_CYCLIC: Cell<Option<bool>> = const { Cell::new(None) };
    static NO_FILES: Cell<bool> = const { Cell::new(false) };
    static WARNED: Cell<bool> = const { Cell::new(false) };
    static DUMMY_COUNT: Cell<u64> = const { Cell::new(0) };
}

/// `global_parameters.evaluate`.
pub fn evaluate() -> bool {
    EVALUATE.with(Cell::get)
}

thread_local! {
    /// `sympy.core.numbers._errdict["divide"]`.
    static DIVIDE_ERROR: Cell<bool> = const { Cell::new(false) };
}

/// Whether `seterr(divide=True)` was called.
pub fn divide_error() -> bool {
    DIVIDE_ERROR.with(Cell::get)
}

/// `seterr(divide)`.
pub fn seterr(divide: bool) {
    DIVIDE_ERROR.with(|c| c.set(divide));
}

/// `mpmath.mp.prec = prec`, or its usual 53.
pub fn set_mp_prec(prec: Option<i64>) {
    rsympy_mpf::ctx::set_prec(prec.unwrap_or(53));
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

/// `global_parameters.evaluate = value`.
pub fn set_evaluate(value: bool) {
    EVALUATE.set(value);
}

/// `global_parameters.distribute = value`.
pub fn set_distribute(value: bool) {
    DISTRIBUTE.set(value);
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

/// Modules that import `sympy.physics.quantum`.
const IMPORT_QUANTUM: [&str; 5] = [
    "sympy.physics.quantum",
    "sympy.physics.optics",
    "sympy.physics.paulialgebra",
    "sympy.physics.pring",
    "sympy.physics.qho_1d",
];

/// Notes that a module is imported.
pub fn note_import(path: &str) {
    let quantum = |m: &str| {
        path.strip_prefix(m)
            .is_some_and(|r| r.is_empty() || r.starts_with('.'))
    };
    if IMPORT_QUANTUM.into_iter().any(quantum) || path == "sympy.core.trace" {
        ADJOINT_IS_DAGGER.set(true);
    }
}

/// Whether an answer may depend on the order of a set, which Python changes
/// from process to process. SymPy's own tests pass with any order, so
/// `oracle/direct.py` allows it; a comparison of answers does not.
pub fn any_set_order() -> bool {
    ANY_SET_ORDER.get()
}

/// Until the next [`reset`].
pub fn allow_any_set_order() {
    ANY_SET_ORDER.set(true);
}

/// Runs `f` on the generator of Python's `random` module, which a few
/// functions of `combinatorics` use instead of SymPy's own.
pub fn with_py_random<T>(f: impl FnOnce(&mut rsympy_num::PyRandom) -> T) -> T {
    PY_RANDOM.with(|r| f(&mut r.borrow_mut()))
}

/// Writes to `sys.stdout` if a [`capture_output`] is open.
pub fn write_out(text: &str) -> bool {
    PRINTED.with_borrow_mut(|p| p.last_mut().map(|all| all.push_str(text)).is_some())
}

/// Runs `f`, and gives what it printed too.
pub fn capture_output<T>(f: impl FnOnce() -> T) -> (T, String) {
    /// Closes it, also when `f` raises.
    struct Open(usize);
    impl Drop for Open {
        fn drop(&mut self) {
            PRINTED.with_borrow_mut(|p| p.truncate(self.0));
        }
    }
    let open = Open(PRINTED.with_borrow(Vec::len));
    PRINTED.with_borrow_mut(|p| p.push(String::new()));
    let answer = f();
    let printed = PRINTED.with_borrow_mut(|p| p.pop());
    drop(open);
    (answer, printed.expect("open until here"))
}

/// `Permutation.print_cyclic`.
pub fn print_cyclic() -> Option<bool> {
    PRINT_CYCLIC.get()
}

/// Sets `Permutation.print_cyclic`.
pub fn set_print_cyclic(v: Option<bool>) {
    PRINT_CYCLIC.set(v);
}

/// `perm_cyclic` of the printers for a printer with this setting:
/// `Permutation.print_cyclic` goes first.
pub fn perm_cyclic(setting: bool) -> bool {
    match print_cyclic() {
        Some(v) => {
            warn_deprecated();
            v
        }
        None => setting,
    }
}

/// `sympy_deprecation_warning(...)`: only that there was one is kept.
pub fn warn_deprecated() {
    WARNED.with(|w| w.set(true));
    crate::warnings::give(crate::warnings::Warning {
        category: crate::error::ErrorKind::SymPyDeprecationWarning,
        message: None,
        of_user: true,
        object: None,
    });
}

/// Runs `f`, which stands for no Python call: its warnings do not count.
pub fn without_warnings<T>(f: impl FnOnce() -> T) -> T {
    let before = warned();
    let answer = crate::warnings::muted(f);
    WARNED.with(|w| w.set(before));
    answer
}

/// Whether what runs in this thread may read and write files (it may, unless
/// it is told otherwise): `sympify("open('notes.txt').read()")` does.
pub fn allow_files(allowed: bool) {
    NO_FILES.set(!allowed);
}

/// Called before anything that reads or writes files, or looks for them.
pub(crate) fn need_files() {
    if NO_FILES.get() {
        crate::error::raise(
            crate::error::ErrorKind::RuntimeError,
            "files are not allowed here",
        );
    }
}

/// Whether [`warn_deprecated`] was called since [`reset`].
pub fn warned() -> bool {
    WARNED.with(Cell::get)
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

/// `Dummy._count`.
pub fn dummy_count() -> u64 {
    DUMMY_COUNT.get()
}

/// Counts Dummies that were not made again.
pub(crate) fn skip_dummies(n: u64) {
    DUMMY_COUNT.set(DUMMY_COUNT.get() + n);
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
    ANY_SET_ORDER.set(false);
    WARNED.with(|w| w.set(false));
    crate::utilities::codegen::routine::allow_complex(false);
    crate::warnings::reset();
    DUMMY_COUNT.with(|c| c.set(0));
    rsympy_ntheory::reset_nt();
    rsympy_poly::config::setup(|c| *c = rsympy_poly::config::Config::default());
    with_py_random(|r| r.seed(&rsympy_num::Int::ZERO));
    rsympy_mpf::clear_constant_cache();
    set_mp_prec(None);
    crate::parsing::mpcontext::reset();
    seterr(false);
    rsympy_numpy::set_settings(rsympy_numpy::SETTINGS);
    crate::memo::clear();
    crate::assume::clear_shared_nodes();
    crate::diffgeom::coords::reset();
    crate::basic::clear_subs_cache();
    crate::derivative::clear_cache();
    crate::compare::clear_sort_keys();
    crate::functions::complexes::clear_parts();
    crate::functions::application::clear_eval_memo();
    crate::numbers::clear_power_factors();
    crate::power::clear_cache();
    crate::matrices::expressions::matpow::clear_cache();
    crate::series::gruntz::clear_cache();
    crate::series::expr::clear_cache();
    crate::assumptions::set_global_assumptions(Vec::new());
    crate::parsing::instance::reset();
    crate::combinatorics::coset::set_max_stack(100);
    set_print_cyclic(None);
    crate::physics::paulialgebra::reset();
    crate::physics::secondquant::reset();
    crate::physics::vector::functions::reset();
    crate::integrals::manual::reset();
}

/// Forgets what this thread keeps to be fast, if that is much. A thread that
/// only prints and adds never calls [`reset`]: what it keeps would grow to
/// 18 MB, for expressions that an application has long dropped.
pub fn trim() {
    const MUCH: usize = 1000;
    if crate::compare::sort_keys_kept() > MUCH {
        crate::memo::forget();
        crate::assume::clear_shared_nodes();
        crate::functions::application::clear_eval_memo();
        crate::compare::clear_sort_keys();
    }
}

/// Whether SymPy's mistakes are repaired on this thread
/// (`docs/SYMPY_MISTAKES.md`). Forgets the answers that were kept if that
/// changes; an expression that exists already keeps what it knows of itself.
pub fn set_fixes(on: bool) {
    if rsympy_num::fixes::on() != on {
        let dummies = dummy_count();
        reset();
        set_dummy_count(dummies);
        rsympy_num::fixes::set(on);
    }
}

/// Undoes what earlier calls changed in SymPy's modules and classes, which
/// [`reset`] keeps as `fresh_state()` does: the scale factors and unit
/// systems of `sympy.physics.units`. As in a new process.
pub fn reset_modules() {
    crate::physics::units::state::reset();
}
