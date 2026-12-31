//! What is asked of plain expressions most: calls of the elementary functions
//! and operators by name, `args`, flags and facts.
//!
//! The long way asks every area whether a name or an object is one of its
//! own, before what the core has. No area knows better than the core about
//! the objects that are [`plain`], so these go to the core at once.

use std::sync::OnceLock;

use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{CLASSES, ClassId, NUM_CLASSES};

use super::calls::{class_flag, class_has};
use super::eval;
use super::namespace::{NsEntry, NsKind};
use super::pyobj::Obj;
use super::pyrun::nodes;

/// What a class is for here.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    /// Its objects are [`plain`].
    Plain,
    /// So they are, and it is a function of one argument.
    Function,
    None,
}

/// The functions of one argument that no area makes itself.
static FUNCTIONS: [&str; 41] = [
    "combinatorial.factorials.factorial",
    "elementary.complexes.Abs",
    "elementary.complexes.arg",
    "elementary.complexes.conjugate",
    "elementary.complexes.im",
    "elementary.complexes.re",
    "elementary.complexes.sign",
    "elementary.exponential.exp",
    "elementary.exponential.log",
    "elementary.hyperbolic.acosh",
    "elementary.hyperbolic.acoth",
    "elementary.hyperbolic.asinh",
    "elementary.hyperbolic.atanh",
    "elementary.hyperbolic.cosh",
    "elementary.hyperbolic.coth",
    "elementary.hyperbolic.csch",
    "elementary.hyperbolic.sech",
    "elementary.hyperbolic.sinh",
    "elementary.hyperbolic.tanh",
    "elementary.integers.ceiling",
    "elementary.integers.floor",
    "elementary.integers.frac",
    "elementary.trigonometric.acos",
    "elementary.trigonometric.acot",
    "elementary.trigonometric.acsc",
    "elementary.trigonometric.asec",
    "elementary.trigonometric.asin",
    "elementary.trigonometric.atan",
    "elementary.trigonometric.cos",
    "elementary.trigonometric.cot",
    "elementary.trigonometric.csc",
    "elementary.trigonometric.sec",
    "elementary.trigonometric.sin",
    "elementary.trigonometric.sinc",
    "elementary.trigonometric.tan",
    "special.error_functions.erf",
    "special.error_functions.erfc",
    "special.gamma_functions.gamma",
    "special.gamma_functions.loggamma",
    "special.zeta_functions.zeta",
    "special.error_functions.erfi",
];

/// What `role` found for each class, found when it is first asked for.
static ROLES: [OnceLock<Role>; NUM_CLASSES] = [const { OnceLock::new() }; NUM_CLASSES];

fn role(c: ClassId) -> Role {
    let plain = [
        "sympy.core.add.",
        "sympy.core.mul.",
        "sympy.core.power.",
        "sympy.core.numbers.",
        "sympy.core.symbol.Symbol",
        "sympy.core.symbol.Dummy",
    ];
    *ROLES[c as usize].get_or_init(|| {
        let path = CLASSES[c as usize].path;
        match path.strip_prefix("sympy.functions.") {
            Some(name) if FUNCTIONS.contains(&name) => Role::Function,
            None if plain.iter().any(|p| path.starts_with(p)) => Role::Plain,
            _ => Role::None,
        }
    })
}

/// Whether `e` is a number, a symbol, a sum, a product, a power or an
/// elementary function, and not of a class of the running script. (Once the
/// script has a class of numbers, any expression may hold one.)
fn plain(e: &Expr) -> bool {
    role(e.cls()) != Role::None && e.python().is_none() && !nodes::any_numbers()
}

/// `f(*args)` for a class or function of SymPy and plain arguments; gives the
/// arguments back if this is not one of those calls.
pub(super) fn call(f: &NsEntry, args: Vec<Obj>) -> Result<Obj, Vec<Obj>> {
    let known = |o: &Obj| match o {
        Obj::Expr(e) => plain(e),
        o => matches!(o, Obj::Int(_)),
    };
    if !f.target.starts_with("sympy.") || !args.iter().all(known) {
        return Err(args);
    }
    let sympify = |o: &Obj| match o {
        Obj::Expr(e) => e.clone(),
        o => eval::sympify_expr(o),
    };
    let evaluate = crate::ctx::evaluate;
    Ok(Obj::Expr(match f.target {
        "sympy.functions.elementary.miscellaneous.sqrt" if args.len() == 1 => {
            eval::new_pow(&sympify(&args[0]), &crate::s::half(), None)
        }
        "sympy.core.power.Pow" if args.len() == 2 => {
            eval::new_pow(&sympify(&args[0]), &sympify(&args[1]), None)
        }
        "sympy.core.add.Add" => {
            crate::add::add_with(args.iter().map(sympify).collect(), evaluate())
        }
        "sympy.core.mul.Mul" => {
            crate::mul::mul_with(args.iter().map(sympify).collect(), evaluate())
        }
        "sympy.core.numbers.Rational"
            if let [Obj::Int(p), Obj::Int(q)] = &*args
                && !q.is_zero() =>
        {
            Expr::rational(p.clone(), q.clone())
        }
        "sympy.core.function.expand" if let [Obj::Expr(e)] = &*args => {
            e.expand(true, &crate::functions::Hints::default())
        }
        "sympy.core.function.diff"
            if let [Obj::Expr(f), symbols @ ..] = &*args
                && !symbols.is_empty() =>
        {
            let symbols: Vec<Expr> = symbols.iter().map(sympify).collect();
            crate::derivative::diff_function(f, &symbols, crate::derivative::EVALUATED)
        }
        path if f.kind == NsKind::Type
            && args.len() == 1
            && path.starts_with("sympy.functions.")
            && let Some(c) = crate::testing::class_by_path(path)
            && role(c) == Role::Function =>
        {
            let args = eval::Args {
                name: f.name.to_string(),
                pos: args,
                kw: vec![],
            };
            eval::new_node(c, args)
        }
        _ => return Err(args),
    }))
}

/// The numbers and sets that `S` has.
const SINGLETONS: [&str; 18] = [
    "Complexes",
    "ComplexInfinity",
    "EmptySet",
    "Exp1",
    "Half",
    "ImaginaryUnit",
    "Infinity",
    "Integers",
    "NaN",
    "Naturals",
    "Naturals0",
    "NegativeInfinity",
    "NegativeOne",
    "One",
    "Pi",
    "Rationals",
    "Reals",
    "Zero",
];

/// `o.name` for a plain expression or `S`, where the core knows it.
pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let e = match o {
        Obj::Expr(e) => e,
        // `S.One`
        Obj::Entry(e) if e.target == "object:SingletonRegistry" && SINGLETONS.contains(&name) => {
            return Some(eval::singleton(name));
        }
        _ => return None,
    };
    if !plain(e) {
        return None;
    }
    match name {
        "args" => Some(Obj::tuple(
            e.args().iter().cloned().map(Obj::Expr).collect(),
        )),
        "func" => Some(super::routes::class_of(e)),
        "free_symbols" => {
            let free = e.free_symbols().into_iter().map(Obj::Expr);
            Some(Obj::set(free.collect()))
        }
        _ if name.starts_with("is_") => {
            if let Some(yes) = class_flag(e.cls(), name) {
                return Some(Obj::Bool(yes));
            }
            let fact = Fact::from_name(&name[3..])?;
            Some(e.is(fact).map_or(Obj::None, Obj::Bool))
        }
        _ => None,
    }
}

/// Whether a plain expression surely has no attribute `name`.
/// (`Application.__new__` sets `nargs`.)
pub(super) fn lacks(e: &Expr, name: &str) -> bool {
    plain(e) && !name.starts_with('_') && name != "nargs" && !class_has(e.cls(), name)
}

/// [`plain`] for an object.
pub(super) fn is_plain(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if plain(e))
}

/// Whether `o` is a plain expression or a value of Python without objects of
/// other classes in it.
pub(super) fn is_simple(o: &Obj) -> bool {
    rsympy_num::limit::tick();
    match o {
        Obj::Expr(e) => plain(e),
        Obj::Tuple(v) => v.iter().all(is_simple),
        Obj::List(v) => v.borrow().iter().all(is_simple),
        o => matches!(
            o,
            Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Str(_)
        ),
    }
}

/// The methods of `Expr` that are called most.
const METHODS: [&str; 28] = [
    "as_base_exp",
    "as_coeff_Add",
    "as_coeff_Mul",
    "as_coefficients_dict",
    "as_independent",
    "as_numer_denom",
    "as_ordered_factors",
    "as_ordered_terms",
    "as_powers_dict",
    "as_real_imag",
    "atoms",
    "coeff",
    "count_ops",
    "diff",
    "doit",
    "evalf",
    "expand",
    "factor",
    "has",
    "match",
    "n",
    "replace",
    "rewrite",
    "simplify",
    "sort_key",
    "subs",
    "together",
    "xreplace",
];

/// Whether `o.name` is a method that every plain expression has.
pub(super) fn is_method(o: &Obj, name: &str) -> bool {
    is_plain(o) && METHODS.contains(&name)
}

/// Whether `o` is such a method.
pub(super) fn is_plain_method(o: &Obj) -> bool {
    matches!(o, Obj::Method(m) if is_method(&m.0, &m.1))
}
