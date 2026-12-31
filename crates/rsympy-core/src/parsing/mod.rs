//! `sympy.parsing.sympy_parser`: tokenizing, the token transformations and
//! evaluating the resulting code without Python's `eval`.
//!
//! The pipeline is SymPy's:
//!
//! 1. [`tokenize`]: `generate_tokens` (a port of CPython 3.13's C
//!    tokenizer in `tokenize` mode, [`lexer`]) and `untokenize`;
//! 2. [`transform`]: the transformations and `stringify_expr`;
//! 3. for `evaluate=False`, `evaluateFalse`: `ast.parse` ([`parser`], a
//!    port of CPython's PEG grammar for the statements SymPy's code can
//!    be), `EvaluateFalseTransformer` ([`evaluate_false`]);
//! 4. `eval_expr`: Python's `eval` of the code ([`eval`]), which knows
//!    the default namespace's objects by identity ([`namespace`]) and
//!    builds rsympy objects where SymPy builds SymPy objects.

pub(crate) mod anp;
pub(crate) mod areas;
pub(crate) mod calls;
mod code_printer_members;
pub(crate) mod code_printers;
pub(crate) mod core;
pub mod domainmatrix;
mod generated_attributes;
mod generated_grammar;
mod generated_members;
mod generated_modules;
mod generated_namespace;
mod generated_objects;
mod generated_signatures;
pub(crate) mod lambdify;
mod lexer;
mod mateig;
pub mod matobj;
mod matobj_more;
pub mod matplotlib;
mod matrix_tools;
pub(crate) mod members;
pub(crate) use members::bound_method;
pub(crate) mod modules;
pub(crate) mod mpcontext;
pub(crate) mod numberfields;
pub mod numpy;
mod poly_dense;
mod polymatrix;
pub(crate) mod polyobj;
pub(crate) mod printers;
pub(crate) mod pyop;
pub(crate) mod quick;
pub(crate) mod routes;
pub(crate) mod routes_agca;
mod routes_algnum;
pub(crate) mod routes_array;
mod routes_assumptions;
mod routes_calculus;
mod routes_classes;
mod routes_core;
mod routes_crypto;
mod routes_cse;
pub(crate) mod routes_discrete;
mod routes_domain_methods;
pub(crate) use routes_domain_methods::{FF_CLASS_TEXT, ff_class_name};
mod routes_domains;
pub(crate) mod routes_galois;
mod routes_gaps;
mod routes_groebner;
mod routes_helpers;
mod routes_hooks;
pub(crate) mod routes_integrals;
mod routes_isolation;
mod routes_limits;
pub(crate) mod routes_matrices;
mod routes_misc;
pub(crate) mod routes_modules;
mod routes_monomials;
mod routes_numbers;
mod routes_poly;
mod routes_poly_helpers;
mod routes_poly_methods;
mod routes_polymisc;
mod routes_polyoptions;
mod routes_polyrings;
mod routes_polys;
mod routes_powrad;
pub(crate) mod routes_printing;
pub(crate) mod routes_puiseux;
mod routes_resultants;
mod routes_ring_series;
mod routes_roots;
mod routes_sdm;
mod routes_sequences;
mod routes_series;
mod routes_sets;
pub(crate) mod routes_simp;
mod routes_special;
mod routes_subresultants;
mod routes_trig;
mod routes_util;
pub mod scipy;
mod shortcuts;
mod signatures;

pub mod alike;
pub mod ast;
pub(crate) mod direct;
pub mod dispatch;
pub mod eval;
pub mod evaluate_false;
pub mod ext;
pub mod frontends;
pub mod instance;
pub mod minidom;
mod mixins;
pub mod namespace;
pub mod objects;
pub mod parser;
pub mod protocol;
pub mod pydict;
pub(crate) mod pyfunc;
pub mod pyobj;
pub mod pyrepr;
pub mod pyrun;
pub mod pyset;
pub(crate) mod strategies;
pub mod stringio;
pub mod tokenize;
pub mod transform;
pub mod utilities;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::py::PyDict;

pub(crate) use calls::class_has_attribute as has_attribute;
pub use eval::call_global;
pub use modules::{import_from, object_at};
pub use namespace::Namespace;
pub use pyobj::{Obj, PyIter};
pub(crate) use pyrun::print;
pub use routes::latex_printer;
pub(crate) use routes_polyoptions::options_items;
pub use routes_printing::doprint;
pub(crate) use routes_printing::printer_object;
pub(crate) use routes_sdm::order_option;

/// `repr(o)` or `str(o)`.
pub(crate) fn py_text(o: &Obj, repr: bool) -> String {
    if let Obj::Str(s) = o
        && !repr
    {
        return s.to_string();
    }
    objects::py_str(o, repr)
}

/// `sympify(text)` of a Python string.
pub(crate) fn sympify_text(text: &str) -> crate::expr::Expr {
    eval::sympify_expr(&Obj::str(text))
}

/// `sympify(obj)`.
pub fn sympify_obj(o: &Obj) -> Obj {
    eval::sympify(o)
}

/// The transformations of `sympy_parser`, by their SymPy names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transformation {
    LambdaNotation,
    AutoSymbol,
    RepeatedDecimals,
    AutoNumber,
    FactorialNotation,
    ImplicitMultiplicationApplication,
    ImplicitMultiplication,
    ImplicitApplication,
    SplitSymbols,
    /// `split_symbols_custom(predicate)` with the predicate of its
    /// docstring: split a name unless it is one of these, then as
    /// `_token_splittable` says.
    SplitSymbolsCustom(&'static [&'static str]),
    ConvertXor,
    ConvertEqualsSigns,
    Rationalize,
    FunctionExponentiation,
}

/// `standard_transformations`.
pub const STANDARD_TRANSFORMATIONS: [Transformation; 5] = [
    Transformation::LambdaNotation,
    Transformation::AutoSymbol,
    Transformation::RepeatedDecimals,
    Transformation::AutoNumber,
    Transformation::FactorialNotation,
];

/// `_transformation`, in its order: `T[:]`.
pub const TRANSFORMATIONS: [Transformation; 12] = [
    Transformation::LambdaNotation,
    Transformation::AutoSymbol,
    Transformation::RepeatedDecimals,
    Transformation::AutoNumber,
    Transformation::FactorialNotation,
    Transformation::ImplicitMultiplicationApplication,
    Transformation::ConvertXor,
    Transformation::ImplicitApplication,
    Transformation::ImplicitMultiplication,
    Transformation::ConvertEqualsSigns,
    Transformation::FunctionExponentiation,
    Transformation::Rationalize,
];

/// The functions of `sympy_parser` that these are.
const TRANSFORMATION_NAMES: [(&str, Transformation); 13] = [
    ("lambda_notation", Transformation::LambdaNotation),
    ("auto_symbol", Transformation::AutoSymbol),
    ("repeated_decimals", Transformation::RepeatedDecimals),
    ("auto_number", Transformation::AutoNumber),
    ("factorial_notation", Transformation::FactorialNotation),
    (
        "implicit_multiplication_application",
        Transformation::ImplicitMultiplicationApplication,
    ),
    ("convert_xor", Transformation::ConvertXor),
    ("implicit_application", Transformation::ImplicitApplication),
    (
        "implicit_multiplication",
        Transformation::ImplicitMultiplication,
    ),
    ("convert_equals_signs", Transformation::ConvertEqualsSigns),
    (
        "function_exponentiation",
        Transformation::FunctionExponentiation,
    ),
    ("rationalize", Transformation::Rationalize),
    ("split_symbols", Transformation::SplitSymbols),
];

/// `sympy_parser.transformations`, which is also `str(T)`.
pub(crate) fn transformations_text() -> String {
    let line = |(i, t): (usize, &Transformation)| {
        let name = TRANSFORMATION_NAMES.iter().find(|(_, of)| of == t);
        format!("{i}: {}", name.expect("all have a name").0)
    };
    let lines: Vec<String> = TRANSFORMATIONS.iter().enumerate().map(line).collect();
    lines.join("\n")
}

/// The transformation that is the function `name` of `sympy_parser`.
pub fn transformation(name: &str) -> Option<Transformation> {
    let found = TRANSFORMATION_NAMES.iter().find(|(n, _)| *n == name);
    found.map(|(_, t)| *t)
}

/// `parse_expr`'s `transformations` given as a group name: `'all'` is
/// `T[:]` and `'implicit'` is `T[:6]`.
pub fn transformation_group(name: &str) -> &'static [Transformation] {
    match name {
        "all" => &TRANSFORMATIONS,
        "implicit" => &TRANSFORMATIONS[..6],
        _ => raise(ErrorKind::ValueError, "unknown transformation group name"),
    }
}

/// `stringify_expr(s, local_dict, global_dict, transformations)`.
pub use transform::stringify_expr;

/// `evaluateFalse(s)`, as `ast.dump` of the `Expression` it returns.
pub use evaluate_false::evaluate_false_dump;

/// `parse_expr(s, local_dict, transformations, global_dict, evaluate)`.
///
/// `local_dict` and `global_dict` are `None` for SymPy's defaults (an
/// empty dict and `from sympy import *` with the builtins). The result is
/// whatever Python object the code evaluates to.
pub fn parse_expr_with(
    s: &str,
    local_dict: Option<PyDict<String, Obj>>,
    transformations: &[Transformation],
    global_dict: Option<PyDict<String, Obj>>,
    evaluate: bool,
) -> Obj {
    let mut ns = Namespace::new();
    if let Some(local) = local_dict {
        if local.contains_key("") {
            raise(ErrorKind::ValueError, "cannot use \"\" in local_dict");
        }
        ns.local = local;
    }
    if let Some(global) = global_dict {
        ns.global = namespace::Globals::Custom(global);
    }
    parse_expr_ns(s, &mut ns, transformations, evaluate)
}

/// `parse_expr` with its dicts already set up (and kept by the caller,
/// who sees `auto_symbol`'s changes to `local_dict`).
pub fn parse_expr_ns(
    s: &str,
    ns: &mut Namespace,
    transformations: &[Transformation],
    evaluate: bool,
) -> Obj {
    if evaluate && let Some(v) = direct::evaluate(s, ns, transformations) {
        return v;
    }
    let code = stringify_expr(s, ns, transformations);
    evaluate_code(&code, ns, evaluate)
}

/// The rest of `parse_expr`, once the transformations have made code.
fn evaluate_code(code: &str, ns: &mut Namespace, evaluate: bool) -> Obj {
    let compiled = if evaluate {
        eval::compile_eval_str(code)
    } else {
        // code = compile(evaluateFalse(code), '<string>', 'eval')
        eval::compile_expression(evaluate_false::evaluate_false(code))
    };
    let rv = crate::error::catch(|| eval::eval_expr(&compiled, ns));
    // restore neutral definitions for names
    ns.restore_null_names();
    match rv {
        Ok(v) => v,
        Err(e) => crate::error::reraise(e),
    }
}

/// `parse_expr(s, transformations=..., evaluate=...)` with SymPy's default
/// global namespace (`from sympy import *`). A result that is not a SymPy
/// object (code evaluating to a Python `int`, say) raises `NotPortedYet`.
pub fn parse_expr(s: &str, transformations: &[Transformation], evaluate: bool) -> Expr {
    match parse_expr_with(s, None, transformations, None, evaluate) {
        Obj::Expr(e) => e,
        other => not_ported(format!(
            "parse_expr returning a non-Basic object ({other:?})"
        )),
    }
}
