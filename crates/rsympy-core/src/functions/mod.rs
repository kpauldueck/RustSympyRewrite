//! `sympy.core.function` (the function framework: `Application`,
//! `Function`, `AppliedUndef`, `UndefinedFunction`, `WildFunction`,
//! `Lambda`), `sympy.core.mod.Mod`, and the `functions.elementary` kernel.
//!
//! # The `Head` trait
//!
//! Every SymPy function class is a *head*: the object that builds
//! `cls(*args)`, evaluates it, and answers questions about the applied
//! expressions of its class. That covers every `Application` subclass:
//! `Function` and its defined subclasses (`Mod`, `sin`, ...), each undefined
//! function `Function('f')` (a class of its own in SymPy), `WildFunction`,
//! and the `Application`s that are not `Function`s (`Min`, `Max`, `And`,
//! `Not`, ...). [`Head`] is the trait; a class used as a value (what
//! `f(x).func` returns) is a [`FunctionClass`].
//!
//! ## Who implements it
//!
//! - **Defined classes** (a [`ClassId`]): one zero-sized struct per ported
//!   class (`core_mod::ModHead`, `application::WildFunctionHead`), returned
//!   by [`head`]. A class with no port yet gets [`GenericHead`], whose
//!   methods are all the inherited defaults, each guarded by the table
//!   below, so using it raises `NotPortedYet` naming the first SymPy method
//!   that is missing (`sin.eval`).
//! - **Undefined functions**: `Arc<UndefData>` (the class
//!   `Function('f', **kwargs)`, stored in each `f(x)` node's payload)
//!   implements `Head` itself, so `f`'s name, assumptions and `nargs`
//!   travel with the node.
//! - **Foreign heads** (for `rsympy-py`): users' own `Function` subclasses,
//!   and SymPy classes not ported yet while Python serves them, will be an
//!   `Arc<dyn Head>` whose methods call back into Python. They sit in the
//!   node's payload exactly like `UndefData` (a new `Data` variant), and
//!   [`head_of`] returns them; nothing else changes, because all of core
//!   reaches a head through [`head_of`] (an applied expression) or
//!   [`FunctionClass::head`] (a class used as a value). A foreign head
//!   overrides [`Head::class_id`] with the nearest ported base class (for
//!   the class table) and every method Python defines.
//!
//! ## Inheritance by table
//!
//! Each trait method's default is what SymPy's MRO runs when the class does
//! not override the method (the `Function`, `Application`, `Expr` or
//! `Basic` version). Before running it, the default looks up which class
//! defines the method for this class: `FUNCTION_INFO[cls].hooks` in
//! `generated_function.rs` (written by `oracle/gen_tables_function.py` from
//! the live classes) and, for assumptions, `ClassInfo::handler_owners`.
//! When SymPy would find an override that the Rust impl does not provide,
//! the default raises `NotPortedYet` naming it (`sin.eval`,
//! `TrigonometricFunction._eval_is_rational`). So porting a class means
//! implementing the methods its table row names, and a forgotten one fails
//! loudly rather than answering with the base class's behaviour.
//! Intermediate bases (`ExpBase`, `TrigonometricFunction`, `RoundFunction`,
//! `MinMaxBase`) are free functions that each subclass's impl calls for the
//! hooks whose owner is that base. Every default is also a free function
//! (`default_eval_is`, `default_fdiff`, ...), which is how an override calls
//! `super()`.
//!
//! ## The hooks
//!
//! | SymPy | `Head` method | default |
//! |---|---|---|
//! | `cls.__name__`, `cls.class_key()` | [`Head::name`], [`Head::class_key`] | table; `Function.class_key` |
//! | `cls._nargs`, `cls.nargs`, `cls._valid_nargs(n)` | [`Head::class_nargs`], [`Head::nargs`], [`Head::valid_nargs`] | table |
//! | `obj.nargs` (set by `Application.__new__`) | [`Head::instance_nargs`] | table |
//! | `cls(*args, evaluate=...)` | [`Head::new`] | `Function._new_` + `Application.__new__` ([`application::function_new`]) |
//! | `cls.eval(*args)` | [`Head::eval`] | `Application.eval`: `None` |
//! | `cls._should_evalf(arg)` | [`Head::should_evalf`] | `Function._should_evalf` |
//! | `Basic.__new__(cls, *args)` | [`Head::raw`] | the node with the class's assumptions |
//! | `isinstance(e, cls)` | [`Head::is_instance`] | table (`supers`) |
//! | `_eval_is_<fact>` (the `_prop_handler`) | [`Head::eval_is`] | `Function._eval_is_commutative`, `Expr._eval_is_extended_positive`/`negative` |
//! | `fdiff(argindex)` | [`Head::fdiff`] | `Function.fdiff`: a `Derivative` or a `Subs` |
//! | `inverse(argindex)` | [`Head::inverse`] | `AttributeError` (no base class has it) |
//! | `_eval_subs(old, new)` | [`Head::eval_subs`] | `Application._eval_subs` |
//! | `_eval_evalf(prec)` | [`Head::eval_evalf`] | `Function._eval_evalf` |
//! | `_eval_conjugate`, `_eval_transpose`, `_eval_adjoint` | [`Head::eval_conjugate`], ... | `Expr`'s |
//! | `_eval_power(e)` | [`Head::eval_power`] | `Expr._eval_power`: `None` |
//! | `_eval_Mod(q)`, `_eval_Abs()` | [`Head::eval_mod`], [`Head::eval_abs`] | none (`hasattr` is false) |
//! | `as_base_exp()`, `as_numer_denom()` | [`Head::as_base_exp`], [`Head::as_numer_denom`] | `Expr`'s: `(self, 1)` |
//! | `as_real_imag(deep, **hints)` | [`Head::as_real_imag`] | `Expr`'s: `(re(self), im(self))` |
//! | `_eval_derivative(s)` | [`Head::eval_derivative`] | `Function._eval_derivative`, the chain rule |
//! | `_eval_nseries`, `_eval_as_leading_term`, `_eval_aseries`, `taylor_term` | same names | `Function`'s, in `series::function` |
//! | `_eval_simplify` | same name | not ported yet |
//! | `_eval_rewrite(rule, args)` | [`Head::eval_rewrite`] | `Basic._eval_rewrite`: `None` |
//! | `_eval_rewrite_as_<target>` | [`Head::eval_rewrite_as`] | the rewrite registry |
//! | `_eval_expand_<hint>` | [`Head::eval_expand`] | the expand registry |
//! | `_sympystr` (later `_latex`, `_pretty`, ...) | [`Head::sympystr`] | none: the printer's `_print_<Class>` |
//!
//! The evalf call that `Function._new_` makes when every argument is a
//! Float is `crate::evalf::evalf`, which so far only has the path for
//! classes `evalf_table` has no entry for.
//!
//! ## Open registries
//!
//! `_eval_rewrite_as_<target>` and `_eval_expand_<hint>` are entries of two
//! registries keyed by *(defining class, target or hint)*, which is how
//! Python finds them through the MRO: the table says which class defines
//! the method for a given class (`FUNCTION_INFO[cls].rewrites`), and the
//! registry maps that owner to the Rust function. Ported methods are listed
//! in [`BUILTIN_REWRITES`] and [`BUILTIN_EXPANDS`]; crates outside core (and
//! `rsympy-py`) add theirs at startup with [`register_rewrite`] and
//! [`register_expand`]. A method SymPy has but nobody registered raises
//! `NotPortedYet`.
//!
//! ## Who calls the heads
//!
//! `assume.rs` sends the `_eval_is_*` handlers of every class it does not
//! own to [`handler`]; `construct.rs` rebuilds applied expressions through
//! [`call`] and [`call_undefined`]; `methods.rs` (`as_base_exp`,
//! `as_numer_denom`) and `power.rs` (`_eval_power`, through [`eval_power`])
//! dispatch Application instances to their head.
//!
//! Submodules mirror SymPy's files:
//! - `application`: `core.function`'s `FunctionClass`, `Application`,
//!   `Function`, `UndefinedFunction`, `AppliedUndef`, `WildFunction`;
//! - `lambda`: `core.function.Lambda`;
//! - `core_mod`: `core.mod.Mod`;
//! - `misc`: `functions.elementary.miscellaneous` (`IdentityFunction`,
//!   `sqrt`, `root`, `real_root`, `Rem`), with `Min` and `Max` in `minmax`;
//! - `piecewise`: `Piecewise`, `ExprCondPair`, `piecewise_fold`;
//! - `exponential`: `exp`, `exp_polar`, `log`, `LambertW`;
//! - `complexes`: `re`, `im`, `sign`, `Abs`, `arg`, `conjugate`,
//!   `transpose`, `adjoint`, the polar numbers;
//! - `trigonometric`: the trigonometric functions and their inverses;
//! - `hyperbolic`: the hyperbolic functions and their inverses;
//! - `integers`: `floor`, `ceiling`, `frac`;
//! - `factorials`: `functions.combinatorial.factorials`;
//! - `combnumbers`: `functions.combinatorial.numbers`;
//! - `gamma`, `zeta`, `delta`, `tensor`, `chebyshev`: the classes of
//!   `functions.special`'s `gamma_functions`, `zeta_functions` (`zeta`),
//!   `delta_functions`, `tensor_functions` and `polynomials` (`chebyshevt`,
//!   `chebyshevu`); `polys::specialpolys` has the polynomials they evaluate to;
//! - `special`: the rest of `functions.special`.

pub mod application;
pub mod chebyshev;
pub mod combnumbers;
pub mod complexes;
pub mod core_mod;
pub mod delta;
pub mod exponential;
pub mod factorials;
pub mod gamma;
pub mod hyperbolic;
pub mod imp;
pub mod integers;
pub mod lambda;
pub mod minmax;
pub mod misc;
pub mod named_polys;
pub mod partitions;
pub mod piecewise;
mod piecewise_simplify;
pub mod special;
pub mod tensor;
pub mod trigonometric;
pub mod zeta;

use std::sync::{Arc, LazyLock, RwLock};

use rsympy_num::Int;

use crate::assume::{fuzzy_and, torf};
use crate::codegen::cfunctions;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::{Data, Expr, UndefData};
use crate::facts::Fact;
use crate::generated::{CLASSES, ClassId, ClassInfo, Method, NUM_CLASSES, Tag};
use crate::generated_function::{FUNCTION_INFO, FunctionInfo, Hook};
use crate::logic::boolmap;
use crate::names::ClassAnswers;
use crate::numbers::{num_prec, s};

pub use application::{FunctionClass, Nargs, NargsArg};

// ---------------------------------------------------------------------------
// the trait

/// A SymPy function class: see the module docs.
///
/// Methods without an instance argument are class methods (`&self` is the
/// class); the others take the applied expression `e`, an instance of the
/// class.
pub trait Head: Send + Sync {
    /// The class in the class table. Undefined functions are
    /// `ClassId::AppliedUndef`.
    fn class_id(&self) -> ClassId;

    /// `cls.__name__`.
    fn name(&self) -> &str {
        CLASSES[self.class_id() as usize].name
    }

    /// `cls._nargs`, as `FunctionClass.__init__` canonicalized it: the
    /// allowed numbers of arguments, sorted, or `None` for any number.
    fn class_nargs(&self) -> Option<Vec<i64>> {
        info(self).nargs.map(<[i64]>::to_vec)
    }

    /// `cls.nargs` (`FunctionClass.nargs`): `FiniteSet(*cls._nargs)`, or
    /// `Naturals0` when `_nargs` is empty or `None`.
    fn nargs(&self) -> Nargs {
        Nargs::from_canonical(self.class_nargs())
    }

    /// The `nargs` that `Application.__new__` gives each instance.
    fn instance_nargs(&self) -> Nargs {
        Nargs::from_canonical(info(self).instance_nargs.map(<[i64]>::to_vec))
    }

    /// `cls._valid_nargs(n)`.
    fn valid_nargs(&self, n: usize) -> bool {
        match self.class_nargs() {
            Some(v) if !v.is_empty() => v.contains(&(n as i64)),
            // nargs is S.Naturals0
            _ => true,
        }
    }

    /// `cls.class_key()`.
    fn class_key(&self) -> (i32, i32, String) {
        default_class_key(self)
    }

    /// `cls(*args, evaluate=evaluate)`; `None` uses `global_parameters`.
    /// (Named after `__new__`; it builds an instance of the class, which
    /// is an `Expr`, not a `Head`.)
    #[allow(clippy::new_ret_no_self, clippy::wrong_self_convention)]
    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        match hook_owner(self, Hook::New) {
            "DefinedFunction" | "Function" => application::function_new(self, args, evaluate),
            "Application" => application::application_new(self, args, evaluate),
            o => not_ported(format!("{o}.__new__")),
        }
    }

    /// `cls.eval(*args)`: the canonical form, or `None` to leave
    /// `cls(*args)` unevaluated.
    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let _ = args;
        match hook_owner(self, Hook::Eval) {
            "Application" => None,
            o => not_ported(format!("{o}.eval")),
        }
    }

    /// `cls._should_evalf(arg)`: the precision to evalf `cls(*args)` to, or
    /// a value `<= 0` for no evalf.
    fn should_evalf(&self, arg: &Expr) -> i64 {
        match hook_owner(self, Hook::ShouldEvalf) {
            "Function" => application::function_should_evalf(arg),
            o => not_ported(format!("{o}._should_evalf")),
        }
    }

    /// `Basic.__new__(cls, *args)`: the node, with the class's
    /// `default_assumptions` and no evaluation.
    fn raw(&self, args: Vec<Expr>) -> Expr {
        crate::construct::raw(self.class_id(), args)
    }

    /// `isinstance(e, cls)`.
    fn is_instance(&self, e: &Expr) -> bool {
        FUNCTION_INFO[e.cls() as usize].derives(self.class_id())
    }

    /// `e._eval_is_<fact>()`, for a fact the class has a handler for.
    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        default_eval_is(e, fact)
    }

    /// `e.fdiff(argindex)`.
    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        default_fdiff(self, e, argindex)
    }

    /// `e.inverse(argindex)`.
    fn inverse(&self, e: &Expr, argindex: usize) -> FunctionClass {
        let _ = argindex;
        match hook_owner(self, Hook::Inverse) {
            "" => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'inverse'", e.class_name()),
            ),
            o => not_ported(format!("{o}.inverse")),
        }
    }

    /// `e._eval_subs(old, new)`.
    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        default_eval_subs(self, e, old, new)
    }

    /// `e._eval_evalf(prec)` (binary precision).
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        default_eval_evalf(self, e, prec)
    }

    /// `e._eval_conjugate()`.
    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        match hook_owner(self, Hook::EvalConjugate) {
            "Expr" => expr_eval_conjugate(e),
            o => not_ported(format!("{o}._eval_conjugate")),
        }
    }

    /// `e._eval_transpose()`.
    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        match hook_owner(self, Hook::EvalTranspose) {
            "Expr" => expr_eval_transpose(e),
            o => not_ported(format!("{o}._eval_transpose")),
        }
    }

    /// `e._eval_adjoint()`.
    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        match hook_owner(self, Hook::EvalAdjoint) {
            "Expr" => expr_eval_adjoint(self, e),
            o => not_ported(format!("{o}._eval_adjoint")),
        }
    }

    /// `e._eval_power(exp)`: `None` leaves `Pow(e, exp)` unevaluated.
    fn eval_power(&self, e: &Expr, exp: &Expr) -> Option<Expr> {
        let _ = (e, exp);
        match hook_owner(self, Hook::EvalPower) {
            "Expr" => None,
            o => not_ported(format!("{o}._eval_power")),
        }
    }

    /// `e._eval_Mod(q)`, which `Mod.eval` calls when `e` has it: `None`
    /// both when the class has no such method and when it returns `None`.
    fn eval_mod(&self, e: &Expr, q: &Expr) -> Option<Expr> {
        let _ = (e, q);
        match hook_owner(self, Hook::Eval_Mod) {
            "" => None,
            o => not_ported(format!("{o}._eval_Mod")),
        }
    }

    /// `e._eval_Abs()`, which `Abs.eval` calls when `e` has it (`None` as
    /// for [`Head::eval_mod`]).
    fn eval_abs(&self, e: &Expr) -> Option<Expr> {
        let _ = e;
        match hook_owner(self, Hook::Eval_Abs) {
            "" => None,
            o => not_ported(format!("{o}._eval_Abs")),
        }
    }

    /// `e.as_base_exp()`.
    fn as_base_exp(&self, e: &Expr) -> (Expr, Expr) {
        match hook_owner(self, Hook::AsBaseExp) {
            "Expr" => (e.clone(), s::one()),
            "" => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'as_base_exp'", e.class_name()),
            ),
            o => not_ported(format!("{o}.as_base_exp")),
        }
    }

    /// `e.as_numer_denom()`.
    fn as_numer_denom(&self, e: &Expr) -> (Expr, Expr) {
        match hook_owner(self, Hook::AsNumerDenom) {
            "Expr" => (e.clone(), s::one()),
            o => not_ported(format!("{o}.as_numer_denom")),
        }
    }

    /// `e.as_real_imag(deep, **hints)`: `None` when the hint `ignore` is `e`.
    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        let _ = deep;
        match e.method_owner(Method::AsRealImag) {
            "Expr" => crate::complexparts::expr_as_real_imag(e, hints),
            o => not_ported(format!("{o}.as_real_imag")),
        }
    }

    /// `e._eval_derivative(s)`: `None` leaves the derivative unevaluated.
    /// The default is `Function`'s, the chain rule over [`Head::fdiff`].
    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        match hook_owner(self, Hook::EvalDerivative) {
            // (`MinMaxBase`'s is the same)
            "Function" | "MinMaxBase" => {
                Some(crate::derivative::function_eval_derivative(self, e, sym))
            }
            "BooleanFunction" => crate::derivative::boolean_eval_derivative(e, sym),
            o => not_ported(format!("{o}._eval_derivative")),
        }
    }

    /// `e._eval_nseries(x, n, logx, cdir)`; the default is `Function`'s.
    fn eval_nseries(&self, e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
        match hook_owner(self, Hook::EvalNseries) {
            "Function" => crate::series::protocol::function_eval_nseries(e, x, n, logx, cdir),
            o => not_ported(format!("{o}._eval_nseries")),
        }
    }

    /// `e._eval_as_leading_term(x, logx, cdir)`; the default is
    /// `Function`'s.
    fn eval_as_leading_term(&self, e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
        let _ = cdir;
        match hook_owner(self, Hook::EvalAsLeadingTerm) {
            "Function" => crate::series::protocol::function_eval_as_leading_term(e, x, logx),
            o => not_ported(format!("{o}._eval_as_leading_term")),
        }
    }

    /// `e._eval_aseries(n, args0, x, logx)`; the default is `Function`'s.
    fn eval_aseries(
        &self,
        e: &Expr,
        n: &Expr,
        args0: &[Expr],
        x: &Expr,
        logx: Option<&Expr>,
    ) -> Expr {
        let _ = (n, x, logx);
        match hook_owner(self, Hook::EvalAseries) {
            "Function" => crate::series::protocol::function_eval_aseries(e, args0),
            o => not_ported(format!("{o}._eval_aseries")),
        }
    }

    /// `cls.taylor_term(n, x, *previous_terms)`, for the classes that define
    /// it (`Expr`'s needs the expression: see
    /// [`crate::series::protocol::taylor_term`]).
    fn taylor_term(&self, n: i64, x: &Expr, previous_terms: &[Expr]) -> Expr {
        let _ = (n, x, previous_terms);
        not_ported(format!(
            "{}.taylor_term",
            hook_owner(self, Hook::TaylorTerm)
        ))
    }

    /// `e._eval_simplify(**kwargs)`.
    fn eval_simplify(&self, e: &Expr, opts: &crate::simplify::SimplifyOptions) -> Expr {
        let _ = opts;
        let owner = hook_owner(self, Hook::EvalSimplify);
        not_ported(format!("{owner}._eval_simplify ({})", e.class_name()))
    }

    /// `e._eval_rewrite(rule, args, **hints)`, the hook `Basic._rewrite`
    /// tries when the class has no `_eval_rewrite_as_<rule>` method.
    fn eval_rewrite(&self, e: &Expr, rule: &str, args: &[Expr], hints: &Hints) -> Option<Expr> {
        default_eval_rewrite(e, rule, args, hints)
    }

    /// `e._eval_rewrite_as_<target>(*args, **hints)`: `None` when the class
    /// has no such method, else what it returned.
    fn eval_rewrite_as(
        &self,
        e: &Expr,
        target: &str,
        args: &[Expr],
        hints: &Hints,
    ) -> Option<Option<Expr>> {
        default_eval_rewrite_as(e, target, args, hints)
    }

    /// `e._eval_expand_<hint>(**hints)`: `None` when the class has no such
    /// method, else what it returned.
    fn eval_expand(&self, e: &Expr, hint: &str, hints: &Hints) -> Option<Expr> {
        default_eval_expand(e, hint, hints)
    }

    /// `e._sympystr(printer)`: `None` when the class does not print itself
    /// (the printer then uses its `_print_<Class>` method).
    fn sympystr(&self, e: &Expr, printer: &crate::printing::str::StrPrinter) -> Option<String> {
        let _ = (e, printer);
        match hook_owner(self, Hook::Sympystr) {
            "" => None,
            o => not_ported(format!("{o}._sympystr")),
        }
    }
}

fn info<H: Head + ?Sized>(h: &H) -> &'static FunctionInfo {
    &FUNCTION_INFO[h.class_id() as usize]
}

/// The class that defines `hook` for `h`'s class ("" if none).
pub fn hook_owner<H: Head + ?Sized>(h: &H, hook: Hook) -> &'static str {
    info(h).hook(hook)
}

// ---------------------------------------------------------------------------
// the registry of heads

/// The head of a class with no Rust port yet: everything it inherits from
/// `Function`/`Application`/`Expr`, and `NotPortedYet` for anything the
/// class overrides.
pub struct GenericHead(pub ClassId);

impl Head for GenericHead {
    fn class_id(&self) -> ClassId {
        self.0
    }
}

static GENERIC: LazyLock<Vec<GenericHead>> = LazyLock::new(|| {
    crate::generated::ALL_CLASSES
        .iter()
        .map(|&c| GenericHead(c))
        .collect()
});

/// The head of a defined class.
pub fn head(cls: ClassId) -> &'static dyn Head {
    match cls {
        ClassId::Mod => &core_mod::ModHead,
        ClassId::Min => &minmax::MinHead,
        ClassId::Max => &minmax::MaxHead,
        ClassId::Rem => &misc::RemHead,
        ClassId::Piecewise => &piecewise::PiecewiseHead,
        ClassId::WildFunction => &application::WildFunctionHead,
        ClassId::Exp => &exponential::ExpHead,
        ClassId::ExpPolar => &exponential::ExpPolarHead,
        ClassId::Log => &exponential::LogHead,
        ClassId::LambertW => &exponential::LambertWHead,
        ClassId::Re => &complexes::ReHead,
        ClassId::Im => &complexes::ImHead,
        ClassId::Sign => &complexes::SignHead,
        ClassId::Abs => &complexes::AbsHead,
        ClassId::Arg => &complexes::ArgHead,
        ClassId::Conjugate => &complexes::ConjugateHead,
        ClassId::Transpose => &complexes::TransposeHead,
        ClassId::Adjoint => &complexes::AdjointHead,
        ClassId::Dagger => &crate::physics::quantum::dagger::DaggerHead,
        ClassId::Wavefunction => &crate::physics::quantum::state::WavefunctionHead,
        ClassId::PolarLift => &complexes::PolarLiftHead,
        ClassId::PeriodicArgument => &complexes::PeriodicArgumentHead,
        ClassId::PrincipalBranch => &complexes::PrincipalBranchHead,
        ClassId::Sin => &trigonometric::SinHead,
        ClassId::Cos => &trigonometric::CosHead,
        ClassId::Tan => &trigonometric::TanHead,
        ClassId::Cot => &trigonometric::CotHead,
        ClassId::Sec => &trigonometric::ReciprocalHead(ClassId::Sec),
        ClassId::Csc => &trigonometric::ReciprocalHead(ClassId::Csc),
        ClassId::Sinc => &trigonometric::SincHead,
        ClassId::Asin => &trigonometric::InverseHead(ClassId::Asin),
        ClassId::Acos => &trigonometric::InverseHead(ClassId::Acos),
        ClassId::Atan => &trigonometric::InverseHead(ClassId::Atan),
        ClassId::Acot => &trigonometric::InverseHead(ClassId::Acot),
        ClassId::Asec => &trigonometric::InverseHead(ClassId::Asec),
        ClassId::Acsc => &trigonometric::InverseHead(ClassId::Acsc),
        ClassId::Atan2 => &trigonometric::Atan2Head,
        ClassId::Sinh => &hyperbolic::SinhHead,
        ClassId::Cosh => &hyperbolic::CoshHead,
        ClassId::Tanh => &hyperbolic::TanhHead,
        ClassId::Coth => &hyperbolic::CothHead,
        ClassId::Csch => &hyperbolic::CschHead,
        ClassId::Sech => &hyperbolic::SechHead,
        ClassId::Asinh => &hyperbolic::AsinhHead,
        ClassId::Acosh => &hyperbolic::AcoshHead,
        ClassId::Atanh => &hyperbolic::AtanhHead,
        ClassId::Acoth => &hyperbolic::AcothHead,
        ClassId::Asech => &hyperbolic::AsechHead,
        ClassId::Acsch => &hyperbolic::AcschHead,
        ClassId::Floor => &integers::FloorHead,
        ClassId::FloatFloor => &crate::printing::rust::FloatFloorHead,
        ClassId::FloatCeiling => &crate::printing::rust::FloatCeilingHead,
        ClassId::Ceiling => &integers::CeilingHead,
        ClassId::Frac => &integers::frac::FracHead,
        ClassId::Factorial => &factorials::FactorialHead,
        ClassId::Subfactorial => &factorials::SubfactorialHead,
        ClassId::Factorial2 => &factorials::Factorial2Head,
        ClassId::RisingFactorial => &factorials::RisingFactorialHead,
        ClassId::FallingFactorial => &factorials::FallingFactorialHead,
        ClassId::Binomial => &factorials::BinomialHead,
        ClassId::Gamma => &gamma::GammaHead,
        ClassId::Loggamma => &gamma::LoggammaHead,
        ClassId::Polygamma => &gamma::PolygammaHead,
        ClassId::Digamma => &gamma::GammaOrderHead(ClassId::Digamma),
        ClassId::Trigamma => &gamma::GammaOrderHead(ClassId::Trigamma),
        ClassId::Lowergamma => &gamma::LowergammaHead,
        ClassId::Uppergamma => &gamma::UppergammaHead,
        ClassId::Multigamma => &gamma::MultigammaHead,
        ClassId::Zeta => &zeta::ZetaHead,
        ClassId::DiracDelta => &delta::DiracDeltaHead,
        ClassId::Heaviside => &delta::HeavisideHead,
        ClassId::KroneckerDelta => &tensor::KroneckerDeltaHead,
        ClassId::LeviCivita => &tensor::LeviCivitaHead,
        ClassId::Wigner3j => &crate::physics::wigner::Wigner3jHead,
        ClassId::SqCommutator => &crate::physics::secondquant::wick::CommutatorHead,
        ClassId::Coeff => &crate::series::formal::CoeffHead,
        ClassId::Chebyshevt => &chebyshev::ChebyshevHead(ClassId::Chebyshevt),
        ClassId::Chebyshevu => &chebyshev::ChebyshevHead(ClassId::Chebyshevu),
        ClassId::Fibonacci => &combnumbers::NumberHead(ClassId::Fibonacci),
        ClassId::Lucas => &combnumbers::NumberHead(ClassId::Lucas),
        ClassId::Tribonacci => &combnumbers::NumberHead(ClassId::Tribonacci),
        ClassId::Bernoulli => &combnumbers::NumberHead(ClassId::Bernoulli),
        ClassId::Bell => &combnumbers::NumberHead(ClassId::Bell),
        ClassId::Harmonic => &combnumbers::NumberHead(ClassId::Harmonic),
        ClassId::Euler => &combnumbers::NumberHead(ClassId::Euler),
        ClassId::CatalanNumber => &combnumbers::NumberHead(ClassId::CatalanNumber),
        ClassId::Genocchi => &combnumbers::NumberHead(ClassId::Genocchi),
        ClassId::Andre => &combnumbers::NumberHead(ClassId::Andre),
        ClassId::Partition => &combnumbers::NumberHead(ClassId::Partition),
        ClassId::Motzkin => &combnumbers::NumberHead(ClassId::Motzkin),
        ClassId::DivisorSigma => &combnumbers::NumberHead(ClassId::DivisorSigma),
        ClassId::UdivisorSigma => &combnumbers::NumberHead(ClassId::UdivisorSigma),
        ClassId::LegendreSymbol => &combnumbers::NumberHead(ClassId::LegendreSymbol),
        ClassId::JacobiSymbol => &combnumbers::NumberHead(ClassId::JacobiSymbol),
        ClassId::KroneckerSymbol => &combnumbers::NumberHead(ClassId::KroneckerSymbol),
        ClassId::Mobius => &combnumbers::NumberHead(ClassId::Mobius),
        ClassId::Primenu => &combnumbers::NumberHead(ClassId::Primenu),
        ClassId::Primeomega => &combnumbers::NumberHead(ClassId::Primeomega),
        ClassId::Totient => &combnumbers::NumberHead(ClassId::Totient),
        ClassId::ReducedTotient => &combnumbers::NumberHead(ClassId::ReducedTotient),
        ClassId::Primepi => &combnumbers::NumberHead(ClassId::Primepi),
        ClassId::InverseLaplaceTransform => {
            &crate::integrals::transforms::InverseHead(ClassId::InverseLaplaceTransform)
        }
        ClassId::InverseMellinTransform => {
            &crate::integrals::transforms::InverseHead(ClassId::InverseMellinTransform)
        }
        ClassId::Rf => &crate::simplify::gammasimp::RfHead,
        _ if CLASSES[cls as usize].area => {
            crate::parsing::areas::head(cls).unwrap_or(&GENERIC[cls as usize])
        }
        _ => special::head(cls)
            .or_else(|| crate::logic::boolmap::head(cls))
            .unwrap_or(&GENERIC[cls as usize]),
    }
}

/// The head of an applied expression's class: its undefined function, or
/// its defined class's head.
pub fn head_of(e: &Expr) -> &dyn Head {
    match e.data() {
        Data::Undef(u) => u,
        Data::Python(p) => &**p,
        _ => head(e.cls()),
    }
}

const _: () = assert!(NUM_CLASSES == crate::generated::ALL_CLASSES.len());

// ---------------------------------------------------------------------------
// the entry points other modules call

/// `cls(*args)`: `Function.__new__` for a defined function class, including
/// its `eval`.
pub fn call(cls: ClassId, args: Vec<Expr>) -> Expr {
    crate::memo::call(crate::memo::Call::New(cls), args, |args| {
        head(cls).new(args, None)
    })
}

/// `cls(*args, evaluate=evaluate)` (`None`: `global_parameters.evaluate`).
pub fn call_with(cls: ClassId, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
    head(cls).new(args, evaluate)
}

/// `Function(name, **assumptions)` (`UndefinedFunction.__new__` for a
/// string name).
pub fn undefined_function(name: &str, assumptions: &[(Fact, bool)]) -> Arc<UndefData> {
    application::undefined_function(name, assumptions, None)
}

/// `f(*args)` for an undefined function `f = Function(name)`.
pub fn call_undefined(f: &Arc<UndefData>, args: Vec<Expr>) -> Expr {
    f.new(args, None)
}

/// `f(*args, evaluate=evaluate)` for an undefined function.
pub fn call_undefined_with(f: &Arc<UndefData>, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
    f.new(args, evaluate)
}

/// `Mod(p, q)`.
pub fn mod_(p: &Expr, q: &Expr) -> Expr {
    call(ClassId::Mod, vec![p.clone(), q.clone()])
}

macro_rules! one_argument {
    ($($(#[$doc:meta])* $name:ident => $cls:ident),* $(,)?) => {
        $($(#[$doc])* pub fn $name(x: &Expr) -> Expr {
            call(ClassId::$cls, vec![x.clone()])
        })*
    };
}

one_argument! {
    /// `exp(x)`.
    exp => Exp,
    /// `log(x)`.
    log => Log,
    /// `re(x)`.
    re => Re,
    /// `im(x)`.
    im => Im,
    /// `sign(x)`.
    sign => Sign,
    /// `Abs(x)`.
    abs => Abs,
    /// `arg(x)`.
    arg => Arg,
    /// `conjugate(x)`.
    conjugate => Conjugate,
    /// `transpose(x)`.
    transpose => Transpose,
    /// `adjoint(x)`.
    adjoint => Adjoint,
    /// `sin(x)`.
    sin => Sin,
    /// `cos(x)`.
    cos => Cos,
    /// `tan(x)`.
    tan => Tan,
    /// `cot(x)`.
    cot => Cot,
    /// `sinh(x)`.
    sinh => Sinh,
    /// `cosh(x)`.
    cosh => Cosh,
    /// `tanh(x)`.
    tanh => Tanh,
    /// `coth(x)`.
    coth => Coth,
    /// `floor(x)`.
    floor => Floor,
    /// `ceiling(x)`.
    ceiling => Ceiling,
}

/// `exp.as_base_exp()`.
pub fn exp_as_base_exp(e: &Expr) -> (Expr, Expr) {
    exponential::ExpHead.as_base_exp(e)
}

/// `exp.as_numer_denom()`.
pub fn exp_as_numer_denom(e: &Expr) -> (Expr, Expr) {
    exponential::ExpHead.as_numer_denom(e)
}

/// `base._eval_power(exp)` for a class outside `core` that defines it
/// (`owner` is that class: `ExpBase`, `Abs`, `sign`, `Piecewise`, ...).
pub fn eval_power(owner: &str, base: &Expr, exp: &Expr) -> Option<Expr> {
    if base.is_a(Tag::Application) {
        return head_of(base).eval_power(base, exp);
    }
    if base.is_cls(ClassId::Order) {
        return crate::order::eval_power(base, exp);
    }
    if owner == "Dimension" {
        return Some(crate::physics::units::dimensions::eval_power(base, exp));
    }
    not_ported(format!("{owner}._eval_power"))
}

/// The `_eval_is_<fact>` handlers of every class not dispatched in
/// `assume.rs` (functions, `Lambda`, the numeric singletons, Derivative,
/// Sum, ...), picked by the class that defines the handler.
pub(crate) fn handler(e: &Expr, fact: Fact) -> Option<bool> {
    use ClassId as C;
    if e.is_a(Tag::Number) || e.is_a(Tag::NumberSymbol) {
        // Their only handlers are Expr's, answered from their known values.
        return crate::numbers::singleton_handler(e, fact);
    }
    if e.is_a(Tag::Application) {
        return head_of(e).eval_is(e, fact);
    }
    match e.cls() {
        C::Lambda | C::IdentityFunction => lambda::eval_is(e, fact),
        // Derivative._eval_is_commutative
        C::Derivative if fact == Fact::Commutative => e.arg(0).is_commutative(),
        C::Integral | C::NonElementaryIntegral | C::IndexedIntegral if fact == Fact::Zero => {
            crate::integrals::eval_is_zero(e)
        }
        C::Sum | C::Product => match e.handler_owner(fact) {
            Some(o) if !o.starts_with("Expr.") => crate::concrete::eval_is(e, fact, o),
            _ => default_eval_is(e, fact),
        },
        _ => default_eval_is(e, fact),
    }
}

// ---------------------------------------------------------------------------
// the inherited methods (the trait's defaults, callable as "super")

/// `Function.class_key()` for a `Function` subclass, else the class
/// table's key.
pub fn default_class_key<H: Head + ?Sized>(h: &H) -> (i32, i32, String) {
    match hook_owner(h, Hook::ClassKey) {
        "Function" => application::function_class_key(h.name(), &h.nargs()),
        _ => {
            let (a, b) = CLASSES[h.class_id() as usize].class_key;
            let name = crate::generated_compare::COMPARE_INFO[h.class_id() as usize]
                .class_key()
                .2;
            (a, b, name.to_string())
        }
    }
}

/// The `_eval_is_<fact>` handler SymPy's `_prop_handler` holds for `e`'s
/// class, when it is one every function (and every `Expr`) inherits.
pub fn default_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    match e.handler_owner(fact) {
        Some("Function._eval_is_commutative") => function_eval_is_commutative(e),
        Some("Expr._eval_is_extended_positive" | "Expr._eval_is_extended_negative") => {
            expr_eval_is_extended_positive_negative(e, fact == Fact::ExtendedPositive)
        }
        Some("Derivative._eval_is_commutative" | "Subs._eval_is_commutative") => {
            e.arg(0).is_commutative()
        }
        // `_eval_is_<fact> = lambda s: _torf(i.is_<fact> for i in s.args)`
        Some("MinMaxBase.<lambda>") => torf(e.args().iter().map(|a| a.is(fact))),
        // Piecewise._eval_template_is_attr('is_<fact>')
        Some("Piecewise.<lambda>") if !e.args().is_empty() => {
            torf(e.args().iter().map(|ec| ec.arg(0).is(fact)))
        }
        Some("Piecewise.<lambda>") => None,
        Some("Quantity._eval_is_positive") => Some(true),
        Some("AccumulationBounds._eval_is_real") => crate::accumbounds::eval_is_real(e),
        Some(owner) if e.info().area => crate::stats::rv::eval_is(owner, e),
        Some(owner) => not_ported(owner),
        None => unreachable!("{} has no handler for {fact:?}", e.class_name()),
    }
}

/// `Function._eval_is_commutative`.
pub fn function_eval_is_commutative(e: &Expr) -> Option<bool> {
    fuzzy_and(e.args().iter().map(Expr::is_commutative))
}

/// `Expr._eval_is_extended_positive_negative(positive)`: only numbers
/// (decided by evaluating them) get an answer.
pub(crate) fn expr_eval_is_extended_positive_negative(e: &Expr, positive: bool) -> Option<bool> {
    if !e.is_number() {
        return None;
    }
    // check to see that we can get a value
    // (`?`: the ValueError is caught and gives None, and so does n2 None)
    // XXX: This shouldn't be caught here
    // Catches ValueError: hypsum() failed to converge to the requested
    // number of digits
    let n2 = catch_kind(ErrorKind::ValueError, || eval_evalf_of(e, 2))??;
    if n2.is_Number() {
        if num_prec(&n2) == 1 {
            // no significance
            return None;
        }
    } else {
        // getattr(n2, '_prec', 1) of an object without a _prec
        return None;
    }
    if n2.is_cls(ClassId::NaN) {
        return None;
    }

    let f = crate::evalf::evalf(e, 2);
    let (r, i) = if f.is_Float() {
        (f, s::zero())
    } else {
        match crate::evalf::pure_complex(&f, false) {
            Some(m) => m,
            None => return Some(false),
        }
    };
    // (r and i are Numbers)
    if num_prec(&r) != 1 && num_prec(&i) != 1 {
        let zero = s::zero();
        return Some(
            !i.truthy()
                && if positive {
                    crate::numbers::number_gt(&r, &zero)
                } else {
                    crate::numbers::number_lt(&r, &zero)
                },
        );
    } else if num_prec(&r) == 1 && (!i.truthy() || num_prec(&i) == 1) {
        if e.handler_owner(Fact::Algebraic).is_none() {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_eval_is_algebraic'",
                    e.class_name()
                ),
            );
        }
        if crate::assume::handler(e, Fact::Algebraic) == Some(true)
            && !e.has_a(Tag::Function)
            && crate::polyhooks::minimal_polynomial_is_symbol(e) == Some(true)
        {
            return Some(false);
        }
    }
    None
}

/// `e._eval_evalf(prec)` for any expression: the head's for applied
/// functions and `Lambda`, `core.evalf`'s otherwise.
pub fn eval_evalf_of(e: &Expr, prec: i64) -> Option<Expr> {
    if e.python().is_some() {
        let prec = crate::parsing::Obj::Int(prec.into());
        if let Some(v) = crate::parsing::pyrun::nodes::own_expr(e, "_eval_evalf", vec![prec]) {
            return v;
        }
    }
    if e.is_a(Tag::Application) {
        return head_of(e).eval_evalf(e, prec);
    }
    match e.cls() {
        ClassId::Lambda | ClassId::IdentityFunction => lambda::eval_evalf(e, prec),
        _ => crate::evalf::eval_evalf(e, prec),
    }
}

/// `Function.fdiff(argindex)` (and the `ArgumentIndexError` every
/// override starts with).
pub fn default_fdiff<H: Head + ?Sized>(h: &H, e: &Expr, argindex: usize) -> Expr {
    match hook_owner(h, Hook::Fdiff) {
        "Function" => crate::derivative::function_fdiff(e, argindex),
        o => not_ported(format!("{o}.fdiff")),
    }
}

/// `Application._eval_subs(old, new)`, or `Basic._eval_subs` (`None`).
///
/// `Application._eval_subs` only fires when `old` is the function class
/// itself (`f(x).subs(f, g)`): `old == self.func` is false for any
/// expression `old` (an `Expr` never equals a class), so with expressions
/// for `old` and `new` it is always `None`. Substituting function classes
/// (which are not expressions) is not ported yet.
pub fn default_eval_subs<H: Head + ?Sized>(
    h: &H,
    e: &Expr,
    old: &Expr,
    new: &Expr,
) -> Option<Expr> {
    let _ = (e, old, new);
    match hook_owner(h, Hook::EvalSubs) {
        "Application" | "Basic" => None,
        o => not_ported(format!("{o}._eval_subs")),
    }
}

/// `Function._eval_evalf(prec)`, or the class's override.
pub fn default_eval_evalf<H: Head + ?Sized>(h: &H, e: &Expr, prec: i64) -> Option<Expr> {
    match hook_owner(h, Hook::EvalEvalf) {
        "Function" => application::function_eval_evalf(h, e, prec),
        "atan2" => {
            let real = |x: &Expr| x.is_extended_real() == Some(true);
            if real(e.arg(1)) && real(e.arg(0)) {
                application::function_eval_evalf(h, e, prec)
            } else {
                None
            }
        }
        o => not_ported(format!("{o}._eval_evalf")),
    }
}

/// `Expr._eval_conjugate()`.
pub fn expr_eval_conjugate(e: &Expr) -> Option<Expr> {
    if e.is_extended_real() == Some(true) {
        Some(e.clone())
    } else if e.is_imaginary() == Some(true) {
        Some(-e)
    } else {
        None
    }
}

/// `Expr._eval_transpose()`.
pub fn expr_eval_transpose(e: &Expr) -> Option<Expr> {
    if e.is_commutative() == Some(true) {
        Some(e.clone())
    } else if e.is_hermitian() == Some(true) {
        Some(call(ClassId::Conjugate, vec![e.clone()]))
    } else if e.is_antihermitian() == Some(true) {
        Some(-call(ClassId::Conjugate, vec![e.clone()]))
    } else {
        None
    }
}

/// `Expr._eval_adjoint()`.
pub fn expr_eval_adjoint<H: Head + ?Sized>(h: &H, e: &Expr) -> Option<Expr> {
    expr_eval_adjoint_with(e, |e| h.eval_conjugate(e), |e| h.eval_transpose(e))
}

/// `Expr._eval_adjoint()`, with the class's `_eval_conjugate` and
/// `_eval_transpose`.
fn expr_eval_adjoint_with(
    e: &Expr,
    eval_conjugate: impl Fn(&Expr) -> Option<Expr>,
    eval_transpose: impl Fn(&Expr) -> Option<Expr>,
) -> Option<Expr> {
    if e.is_hermitian() == Some(true) {
        return Some(e.clone());
    } else if e.is_antihermitian() == Some(true) {
        return Some(-e);
    }
    if let Some(obj) = eval_conjugate(e) {
        return Some(transpose(&obj));
    }
    if let Some(obj) = eval_transpose(e) {
        return Some(call(ClassId::Conjugate, vec![obj]));
    }
    None
}

/// The class that defines `hook` for `e`'s class, raising
/// `AttributeError` when none does (a `Basic` that is not an `Expr`).
fn instance_hook_owner(e: &Expr, hook: Hook, name: &str) -> &'static str {
    match FUNCTION_INFO[e.cls() as usize].hook(hook) {
        "" => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        ),
        o => o,
    }
}

/// `e._eval_conjugate()` for any expression: the head's for applied
/// functions, `Expr._eval_conjugate` for classes that inherit it.
pub fn eval_conjugate_of(e: &Expr) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_conjugate(e);
    }
    if let Some(v) = crate::parsing::areas::overridden_expr(e, "_eval_conjugate", &[]) {
        return v;
    }
    match instance_hook_owner(e, Hook::EvalConjugate, "_eval_conjugate") {
        "Expr" => expr_eval_conjugate(e),
        o => crate::complexparts::eval_conjugate(e, o),
    }
}

/// `e._eval_transpose()` for any expression (as [`eval_conjugate_of`]).
pub fn eval_transpose_of(e: &Expr) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_transpose(e);
    }
    if let Some(v) = crate::parsing::areas::overridden_expr(e, "_eval_transpose", &[]) {
        return v;
    }
    match instance_hook_owner(e, Hook::EvalTranspose, "_eval_transpose") {
        "Expr" => expr_eval_transpose(e),
        o => crate::complexparts::eval_transpose(e, o),
    }
}

/// `e._eval_adjoint()` for any expression (as [`eval_conjugate_of`]).
pub fn eval_adjoint_of(e: &Expr) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_adjoint(e);
    }
    if let Some(v) = crate::parsing::areas::overridden_expr(e, "_eval_adjoint", &[]) {
        return v;
    }
    match instance_hook_owner(e, Hook::EvalAdjoint, "_eval_adjoint") {
        "Expr" => expr_eval_adjoint_of(e),
        o => crate::complexparts::eval_adjoint(e, o),
    }
}

/// `Expr._eval_adjoint(e)` for any expression.
pub(crate) fn expr_eval_adjoint_of(e: &Expr) -> Option<Expr> {
    expr_eval_adjoint_with(e, eval_conjugate_of, eval_transpose_of)
}

/// `e._eval_subs(old, new)` for any expression: the head's for applied
/// functions, `Basic._eval_subs` (`None`) for classes that inherit it.
pub fn eval_subs_of(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_subs(e, old, new);
    }
    if let Some(v) = crate::parsing::areas::overridden_expr(e, "_eval_subs", &[old, new]) {
        return v;
    }
    match instance_hook_owner(e, Hook::EvalSubs, "_eval_subs") {
        "Basic" => None,
        o => not_ported(format!("{o}._eval_subs")),
    }
}

// ---------------------------------------------------------------------------
// rewrite and expand registries

/// Keyword arguments passed through `rewrite(**hints)` and
/// `expand(**hints)`, in the order given.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Hints(pub Vec<(String, HintValue)>);

impl Hints {
    /// Python's keyword arguments.
    pub fn from_kwargs(kw: &[(String, crate::parsing::Obj)]) -> Hints {
        let value = |k: &str, v| {
            HintValue::from_obj(v)
                .unwrap_or_else(|| not_ported(format!("the hint {k} with this value")))
        };
        Hints(kw.iter().map(|(k, v)| (k.clone(), value(k, v))).collect())
    }
}

/// A hint's value.
#[derive(Clone, Debug, PartialEq)]
pub enum HintValue {
    Bool(bool),
    Int(Int),
    Expr(Expr),
    Str(std::sync::Arc<str>),
    None,
}

impl Hints {
    /// `hints.get(key)`.
    pub fn get(&self, key: &str) -> Option<&HintValue> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// `hints[key] = value`, keeping an existing key's position.
    pub fn set(&mut self, key: &str, value: HintValue) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some((_, v)) => *v = value,
            None => self.0.push((key.to_string(), value)),
        }
    }

    /// `hints.pop(key, None)`.
    pub fn pop(&mut self, key: &str) -> Option<HintValue> {
        let i = self.0.iter().position(|(k, _)| k == key)?;
        Some(self.0.remove(i).1)
    }
}

impl HintValue {
    /// The inverse of [`HintValue::to_obj`]: `None` for other objects.
    pub fn from_obj(o: &crate::parsing::Obj) -> Option<HintValue> {
        use crate::parsing::Obj;
        Some(match o {
            Obj::None => HintValue::None,
            Obj::Bool(b) => HintValue::Bool(*b),
            Obj::Int(i) => HintValue::Int(i.clone()),
            Obj::Expr(e) => HintValue::Expr(e.clone()),
            _ => return None,
        })
    }

    /// The Python object.
    pub fn to_obj(&self) -> crate::parsing::Obj {
        use crate::parsing::Obj;
        match self {
            HintValue::None => Obj::None,
            HintValue::Bool(b) => Obj::Bool(*b),
            HintValue::Int(i) => Obj::Int(i.clone()),
            HintValue::Expr(e) => Obj::Expr(e.clone()),
            HintValue::Str(s) => Obj::str(s),
        }
    }
}

/// `Class._eval_rewrite_as_<target>(self, *args, **hints)`.
pub type RewriteFn = fn(e: &Expr, args: &[Expr], hints: &Hints) -> Option<Expr>;

/// `Class._eval_expand_<hint>(self, **hints)`.
pub type ExpandFn = fn(e: &Expr, hints: &Hints) -> Expr;

/// The ported `_eval_rewrite_as_<target>` methods: (defining class,
/// target, function).
pub static BUILTIN_REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("Mod", "floor", core_mod::eval_rewrite_as_floor),
    (
        "Tensor",
        "Indexed",
        crate::tensor::tensor::tensor_rewrite_indexed,
    ),
    (
        "TensMul",
        "Indexed",
        crate::tensor::tensor::mul_rewrite_indexed,
    ),
    (
        "TensAdd",
        "Indexed",
        crate::tensor::tensor::add_rewrite_indexed,
    ),
    (
        "Sum",
        "Product",
        crate::concrete::summations::rewrite_product,
    ),
    ("Product", "Sum", crate::concrete::products::rewrite_sum),
    ("Equality", "Add", crate::rewrite::equality_rewrite_add),
    ("Pow", "exp", crate::rewrite::pow_rewrite_exp),
    ("Exp1", "sin", crate::rewrite::exp1_rewrite_sin),
    ("Exp1", "cos", crate::rewrite::exp1_rewrite_cos),
    ("Pow", "sin", crate::rewrite::pow_rewrite_sin),
    ("Pow", "cos", crate::rewrite::pow_rewrite_cos),
    ("Pow", "tanh", crate::rewrite::pow_rewrite_tanh),
    ("Pow", "sqrt", crate::rewrite::pow_rewrite_sqrt),
    ("MinMaxBase", "Abs", minmax::rewrite_abs),
    ("Min", "Heaviside", minmax::rewrite_heaviside),
    ("Max", "Heaviside", minmax::rewrite_heaviside),
    ("Min", "Piecewise", minmax::rewrite_piecewise),
    ("Max", "Piecewise", minmax::rewrite_piecewise),
    ("Piecewise", "ITE", piecewise::rewrite_ite),
    (
        "Piecewise",
        "KroneckerDelta",
        piecewise::rewrite_kronecker_delta,
    ),
    (
        "PowerSet",
        "FiniteSet",
        crate::sets::power_set_rewrite_finite_set,
    ),
    (
        "FiniteSet",
        "PowerSet",
        crate::sets::finite_set_rewrite_power_set,
    ),
    ("And", "Nor", boolmap::and_rewrite_nor),
    ("Or", "Nand", boolmap::or_rewrite_nand),
    ("Xor", "Or", boolmap::xor_rewrite_or),
    ("Xor", "And", boolmap::xor_rewrite_and),
    ("ITE", "Piecewise", boolmap::ite_rewrite_piecewise),
    ("exp", "sin", exponential::exp_rewrite_sin),
    ("exp", "cos", exponential::exp_rewrite_cos),
    ("exp", "tanh", exponential::exp_rewrite_tanh),
    ("exp", "sqrt", exponential::exp_rewrite_sqrt),
    ("exp", "Pow", exponential::exp_rewrite_pow),
    ("re", "im", complexes::re_rewrite_im),
    ("im", "re", complexes::im_rewrite_re),
    ("sign", "Piecewise", complexes::sign_rewrite_piecewise),
    ("sign", "Abs", complexes::sign_rewrite_abs),
    ("sign", "Heaviside", complexes::sign_rewrite_heaviside),
    ("Abs", "Heaviside", complexes::abs_rewrite_heaviside),
    ("Abs", "Piecewise", complexes::abs_rewrite_piecewise),
    ("Abs", "sign", complexes::abs_rewrite_sign),
    ("Abs", "conjugate", complexes::abs_rewrite_conjugate),
    ("arg", "atan2", complexes::arg_rewrite_atan2),
    // (the rest of `trigonometric` is in `trigonometric::REWRITES`)
    ("atan2", "log", trigonometric::atan2_rewrite_log),
    ("atan2", "atan", trigonometric::atan2_rewrite_atan),
    ("Equality", "Add", crate::relational::eq_rewrite_add),
    ("atan2", "arg", trigonometric::atan2_rewrite_arg),
    ("atan2", "atan", trigonometric::atan2_rewrite_atan),
    ("floor", "ceiling", integers::rewrite_as_other),
    ("ceiling", "floor", integers::rewrite_as_other),
    ("floor", "frac", integers::frac::floor_as_frac),
    ("ceiling", "frac", integers::frac::ceiling_as_frac),
    ("frac", "floor", integers::frac::rewrite_as_floor),
    ("frac", "ceiling", integers::frac::rewrite_as_ceiling),
    ("factorial", "gamma", factorials::factorial_rewrite_gamma),
    (
        "factorial",
        "Product",
        factorials::factorial_rewrite_product,
    ),
    ("catalan", "Product", combnumbers::catalan_rewrite_product),
    ("bell", "Sum", combnumbers::bell_rewrite_sum),
    ("euler", "Sum", combnumbers::euler_rewrite_sum),
    (
        "subfactorial",
        "gamma",
        factorials::subfactorial_rewrite_gamma,
    ),
    (
        "subfactorial",
        "uppergamma",
        factorials::subfactorial_rewrite_uppergamma,
    ),
    ("factorial2", "gamma", factorials::factorial2_rewrite_gamma),
    ("RisingFactorial", "gamma", factorials::rf_rewrite_gamma),
    (
        "RisingFactorial",
        "FallingFactorial",
        factorials::rf_rewrite_ff,
    ),
    (
        "RisingFactorial",
        "factorial",
        factorials::rf_rewrite_factorial,
    ),
    (
        "RisingFactorial",
        "binomial",
        factorials::rf_rewrite_binomial,
    ),
    ("FallingFactorial", "gamma", factorials::ff_rewrite_gamma),
    (
        "FallingFactorial",
        "RisingFactorial",
        factorials::ff_rewrite_rf,
    ),
    (
        "FallingFactorial",
        "binomial",
        factorials::ff_rewrite_binomial,
    ),
    (
        "FallingFactorial",
        "factorial",
        factorials::ff_rewrite_factorial,
    ),
    (
        "binomial",
        "factorial",
        factorials::binomial_rewrite_factorial,
    ),
    ("binomial", "gamma", factorials::binomial_rewrite_gamma),
    (
        "binomial",
        "FallingFactorial",
        factorials::binomial_rewrite_ff,
    ),
    ("gamma", "tractable", gamma::gamma_rewrite_tractable),
    ("gamma", "factorial", gamma::gamma_rewrite_factorial),
    (
        "lowergamma",
        "uppergamma",
        gamma::lowergamma_rewrite_uppergamma,
    ),
    ("lowergamma", "expint", gamma::lowergamma_rewrite_expint),
    ("uppergamma", "expint", gamma::uppergamma_rewrite_expint),
    (
        "uppergamma",
        "lowergamma",
        gamma::uppergamma_rewrite_lowergamma,
    ),
    (
        "uppergamma",
        "tractable",
        gamma::uppergamma_rewrite_tractable,
    ),
    ("polygamma", "zeta", gamma::polygamma_rewrite_zeta),
    ("polygamma", "harmonic", gamma::polygamma_rewrite_harmonic),
    ("digamma", "polygamma", gamma::digamma_rewrite_polygamma),
    ("digamma", "harmonic", gamma::digamma_rewrite_harmonic),
    ("trigamma", "zeta", gamma::trigamma_rewrite_zeta),
    ("trigamma", "harmonic", gamma::trigamma_rewrite_harmonic),
    (
        "loggamma",
        "intractable",
        gamma::loggamma_rewrite_intractable,
    ),
    ("zeta", "bernoulli", zeta::zeta_rewrite_bernoulli),
    ("DiracDelta", "Piecewise", delta::dirac_rewrite_piecewise),
    (
        "DiracDelta",
        "SingularityFunction",
        delta::dirac_rewrite_singularity,
    ),
    (
        "Heaviside",
        "SingularityFunction",
        delta::heaviside_rewrite_singularity,
    ),
    ("Heaviside", "Piecewise", delta::heaviside_rewrite_piecewise),
    ("Heaviside", "sign", delta::heaviside_rewrite_sign),
    (
        "DiracDelta",
        "SingularityFunction",
        delta::dirac_rewrite_singularity,
    ),
    (
        "Heaviside",
        "SingularityFunction",
        delta::heaviside_rewrite_singularity,
    ),
    (
        "KroneckerDelta",
        "Piecewise",
        tensor::kronecker_rewrite_piecewise,
    ),
    ("fibonacci", "sqrt", combnumbers::fibonacci_rewrite_sqrt),
    (
        "fibonacci",
        "GoldenRatio",
        combnumbers::fibonacci_rewrite_golden_ratio,
    ),
    (
        "fibonacci",
        "tractable",
        combnumbers::fibonacci_rewrite_tractable,
    ),
    ("lucas", "sqrt", combnumbers::lucas_rewrite_sqrt),
    ("tribonacci", "sqrt", combnumbers::tribonacci_rewrite_sqrt),
    (
        "tribonacci",
        "TribonacciConstant",
        combnumbers::tribonacci_rewrite_constant,
    ),
    ("bernoulli", "zeta", combnumbers::bernoulli_rewrite_zeta),
    ("euler", "genocchi", combnumbers::euler_rewrite_genocchi),
    (
        "genocchi",
        "bernoulli",
        combnumbers::genocchi_rewrite_bernoulli,
    ),
    ("andre", "zeta", combnumbers::andre_rewrite_zeta),
    ("andre", "polylog", combnumbers::andre_rewrite_polylog),
    (
        "genocchi",
        "dirichlet_eta",
        combnumbers::genocchi_rewrite_eta,
    ),
    ("harmonic", "Sum", combnumbers::harmonic_rewrite_sum),
    ("catalan", "binomial", combnumbers::catalan_rewrite_binomial),
    (
        "catalan",
        "factorial",
        combnumbers::catalan_rewrite_factorial,
    ),
    ("catalan", "gamma", combnumbers::catalan_rewrite_gamma),
    ("catalan", "hyper", combnumbers::catalan_rewrite_hyper),
    (
        "harmonic",
        "polygamma",
        combnumbers::harmonic_rewrite_polygamma,
    ),
    ("harmonic", "zeta", combnumbers::harmonic_rewrite_zeta),
    (
        "RisingFactorial",
        "tractable",
        factorials::via_gamma_rewrite_tractable,
    ),
    (
        "FallingFactorial",
        "tractable",
        factorials::via_gamma_rewrite_tractable,
    ),
    (
        "binomial",
        "tractable",
        factorials::binomial_rewrite_tractable,
    ),
    (
        "harmonic",
        "digamma",
        combnumbers::harmonic_rewrite_via_polygamma,
    ),
    (
        "harmonic",
        "trigamma",
        combnumbers::harmonic_rewrite_via_polygamma,
    ),
    (
        "harmonic",
        "tractable",
        combnumbers::harmonic_rewrite_tractable,
    ),
    ("trigamma", "polygamma", gamma::digamma_rewrite_polygamma),
    (
        "IntegralTransform",
        "Integral",
        crate::integrals::transforms::rewrite_integral,
    ),
];

/// The ported `_eval_expand_<hint>` methods: (defining class, hint,
/// function).
pub static BUILTIN_EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("AddWithLimits", "basic", crate::concrete::expand_basic),
    ("Expr", "complex", crate::expand::expr_eval_expand_complex),
    ("Mul", "mul", crate::expand::mul_eval_expand_mul),
    (
        "TensMul",
        "mul",
        crate::tensor::tensor::eval_expand_mul_hints,
    ),
    (
        "Pow",
        "multinomial",
        crate::expand::pow_eval_expand_multinomial,
    ),
    ("Pow", "power_exp", crate::expand::pow_eval_expand_power_exp),
    (
        "Pow",
        "power_base",
        crate::expand::pow_eval_expand_power_base,
    ),
    ("ExpBase", "power_exp", exponential::eval_expand_power_exp),
    ("log", "log", exponential::eval_expand_log),
    (
        "TrigonometricFunction",
        "complex",
        trigonometric::trig_expand_complex,
    ),
    ("binomial", "func", factorials::binomial_expand_func),
    (
        "DiracDelta",
        "diracdelta",
        crate::integrals::deltafunctions::expand_diracdelta,
    ),
    ("gamma", "func", gamma::gamma_expand_func),
    ("polygamma", "func", gamma::polygamma_expand_func),
    ("digamma", "func", gamma::digamma_expand_func),
    ("trigamma", "func", gamma::digamma_expand_func),
    ("loggamma", "func", gamma::loggamma_expand_func),
    ("DiracDelta", "diracdelta", delta::dirac_expand_diracdelta),
    ("zeta", "func", zeta::zeta_expand_func),
    ("harmonic", "func", combnumbers::harmonic_expand_func),
    ("expm1", "func", cfunctions::expand_func),
    ("log1p", "func", cfunctions::expand_func),
    ("exp2", "func", cfunctions::expand_func),
    ("log2", "func", cfunctions::expand_func),
    ("fma", "func", cfunctions::expand_func),
    ("log10", "func", cfunctions::expand_func),
    ("Sqrt", "func", cfunctions::expand_func),
    ("Cbrt", "func", cfunctions::expand_func),
    ("hypot", "func", cfunctions::expand_func),
];

type Registry<F> = RwLock<Vec<(&'static str, &'static str, F)>>;

static EXTRA_REWRITES: Registry<RewriteFn> = RwLock::new(Vec::new());
static EXTRA_EXPANDS: Registry<ExpandFn> = RwLock::new(Vec::new());

/// Registers `owner._eval_rewrite_as_<target>` (for every class whose MRO
/// finds the method in `owner`).
pub fn register_rewrite(owner: &'static str, target: &'static str, f: RewriteFn) {
    EXTRA_REWRITES
        .write()
        .expect("rewrite registry")
        .push((owner, target, f));
}

/// Registers `owner._eval_expand_<hint>`.
pub fn register_expand(owner: &'static str, hint: &'static str, f: ExpandFn) {
    EXTRA_EXPANDS
        .write()
        .expect("expand registry")
        .push((owner, hint, f));
}

fn lookup<F: Copy>(
    builtin: &[&[(&str, &str, F)]],
    extra: &Registry<F>,
    owner: &str,
    name: &str,
) -> Option<F> {
    let mut builtin = builtin.iter().flat_map(|t| t.iter());
    if let Some(&(_, _, f)) = builtin.find(|(o, n, _)| *o == owner && *n == name) {
        return Some(f);
    }
    let extra = extra.read().expect("registry");
    extra
        .iter()
        .find(|(o, n, _)| *o == owner && *n == name)
        .map(|&(_, _, f)| f)
}

/// `getattr(e, "_eval_rewrite_as_" + target, None)(*args, **hints)`, for
/// any expression: `None` when its class has no such method.
pub fn default_eval_rewrite_as(
    e: &Expr,
    target: &str,
    args: &[Expr],
    hints: &Hints,
) -> Option<Option<Expr>> {
    if e.has_hooks() {
        let args = args
            .iter()
            .cloned()
            .map(crate::parsing::Obj::Expr)
            .collect();
        let name = format!("_eval_rewrite_as_{target}");
        if let Some(v) = crate::parsing::areas::overridden(e, &name, args, hints) {
            return Some(crate::parsing::areas::optional(v, &name));
        }
    }
    let mut rewrites = FUNCTION_INFO[e.cls() as usize].rewrites();
    let (_, owner) = rewrites.find(|(t, _)| *t == target)?;
    let builtin = &[
        BUILTIN_REWRITES,
        trigonometric::REWRITES,
        crate::codegen::REWRITES,
        hyperbolic::REWRITES,
        crate::stats::symbolic_probability::REWRITES,
        crate::rewrite_sums::REWRITES,
    ];
    let found = lookup(builtin, &EXTRA_REWRITES, owner, target);
    match found.or_else(|| lookup(special::REWRITES, &EXTRA_REWRITES, owner, target)) {
        Some(f) => Some(f(e, args, hints)),
        None => not_ported(format!("{owner}._eval_rewrite_as_{target}")),
    }
}

/// `Basic._eval_rewrite(rule, args, **hints)` (`None`), for any
/// expression whose class does not override it.
pub fn default_eval_rewrite(e: &Expr, rule: &str, args: &[Expr], hints: &Hints) -> Option<Expr> {
    if e.has_hooks() {
        use crate::parsing::{Obj, areas};
        let args = args.iter().cloned().map(Obj::Expr).collect();
        let args = vec![crate::rewrite::rule_object(rule), Obj::tuple(args)];
        if let Some(v) = areas::overridden(e, "_eval_rewrite", args, hints) {
            return areas::optional(v, "_eval_rewrite");
        }
    }
    match FUNCTION_INFO[e.cls() as usize].hook(Hook::EvalRewrite) {
        // (the second one has a case for a `CoordSystem`)
        "Basic" | "CoordinateSymbol" => None,
        o => not_ported(format!("{o}._eval_rewrite")),
    }
}

/// `getattr(e, "_eval_expand_" + hint, None)(**hints)`, for any
/// expression: `None` when its class has no such method.
pub fn default_eval_expand(e: &Expr, hint: &str, hints: &Hints) -> Option<Expr> {
    static EXPANDS: ClassAnswers = ClassAnswers::new();
    let own = |class: &ClassInfo| class.own().iter().any(|n| n.starts_with("_eval_expand_"));
    // (Python code can add methods to a class)
    let of_python = || e.python().is_some() || matches!(e.data(), Data::Class(_));
    if e.has_hooks() && (EXPANDS.get(e.cls(), own) || of_python()) {
        let name = format!("_eval_expand_{hint}");
        if let Some(v) = crate::parsing::areas::overridden(e, &name, vec![], hints) {
            return crate::parsing::areas::optional(v, &name);
        }
    }
    let mut expands = FUNCTION_INFO[e.cls() as usize].expand_hints();
    let (_, owner) = expands.find(|(h, _)| *h == hint)?;
    let builtin = &[
        BUILTIN_EXPANDS,
        trigonometric::EXPANDS,
        hyperbolic::EXPANDS,
        crate::rewrite_sums::EXPANDS,
    ];
    let found = lookup(builtin, &EXTRA_EXPANDS, owner, hint);
    match found.or_else(|| lookup(special::EXPANDS, &EXTRA_EXPANDS, owner, hint)) {
        Some(f) => Some(f(e, hints)),
        None => not_ported(format!("{owner}._eval_expand_{hint}")),
    }
}

/// `e._eval_rewrite_as_<target>(...)` through `e`'s head for applied
/// functions, else the registry.
pub fn eval_rewrite_as_of(
    e: &Expr,
    target: &str,
    args: &[Expr],
    hints: &Hints,
) -> Option<Option<Expr>> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_rewrite_as(e, target, args, hints);
    }
    default_eval_rewrite_as(e, target, args, hints)
}

/// `e._eval_rewrite(rule, args, **hints)` through `e`'s head for applied
/// functions.
pub fn eval_rewrite_of(e: &Expr, rule: &str, args: &[Expr], hints: &Hints) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_rewrite(e, rule, args, hints);
    }
    default_eval_rewrite(e, rule, args, hints)
}

/// `e.rewrite(rule, deep=deep, **hints)` for the class name `rule` (without
/// patterns).
pub fn rewrite(e: &Expr, rule: &str, deep: bool, hints: &Hints) -> Expr {
    let args: Vec<Expr> = if deep {
        // (`deep` is popped: the recursion is always deep)
        e.args()
            .iter()
            .map(|a| rewrite(a, rule, true, hints))
            .collect()
    } else {
        e.args().to_vec()
    };
    let rewritten = eval_rewrite_as_of(e, rule, &args, hints)
        .unwrap_or_else(|| eval_rewrite_of(e, rule, &args, hints));
    match rewritten {
        Some(r) => r,
        None if args.is_empty() => e.clone(),
        None => crate::construct::rebuild(e, args),
    }
}

/// `e._eval_expand_<hint>(**hints)` through `e`'s head for applied
/// functions, else the registry.
pub fn eval_expand_of(e: &Expr, hint: &str, hints: &Hints) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_expand(e, hint, hints);
    }
    default_eval_expand(e, hint, hints)
}
