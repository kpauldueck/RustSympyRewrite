//! Classes that Python code derives from SymPy's own classes: what the
//! base's constructor, `==`, printing and the functions that ask an object
//! for its methods do with an object of such a class.
//!
//! The object is an [`Instance`]: its base are the args. A method that the
//! Python class defines is asked first, as Python would; what no arm here
//! knows is `NotPortedYet`.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::functions;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Obj, PrinterObj};
use crate::parsing::routes_printing;
use crate::printing::codeprinter::CodePrinter;

use super::classes::{self, PyClass};
use super::predicates::{PREDICATE, RELATION};
use super::{Native, PyObj, class_nodes, multidispatch, nodes};

const FUNCTION: &str = "sympy.core.function.Function";
const DEFINED: &str = "sympy.core.function.DefinedFunction";
const EXPR: &str = "sympy.core.expr.Expr";
const TOKEN: &str = "sympy.codegen.ast.Token";
const STRING: &str = "sympy.codegen.ast.String";
const ELEMENT: &str = "sympy.codegen.ast.Element";
const BOOLEAN: &str = "sympy.logic.boolalg.Boolean";
pub(super) const HYPER_REP: &str = "sympy.functions.special.hyper.HyperRep";
const LATTICE: &str = "sympy.core.operations.LatticeOp";
const ADD: &str = "sympy.core.add.Add";
const MUL: &str = "sympy.core.mul.Mul";
const POW: &str = "sympy.core.power.Pow";
const ASSOC: &str = "sympy.core.operations.AssocOp";
const INTEGER: &str = "sympy.core.numbers.Integer";

/// The class of SymPy that comes first in the bases of `c`.
pub(super) fn base(c: &Rc<PyClass>) -> Option<&'static str> {
    c.inherited().iter().find_map(|b| match b {
        Obj::Entry(e) => Some(e.target),
        _ => None,
    })
}

/// The function class that `target` names, other than `Function`.
pub(super) fn function_class(target: &str) -> Option<C> {
    let Obj::Entry(e) = dispatch::object(target, true) else {
        return None;
    };
    let c = eval::basic_class(e)?;
    // (those whose `__new__` is Function's)
    matches!(
        c,
        C::Abs | C::Re | C::Im | C::Sign | C::Tanh | C::Sin | C::Cos | C::Gamma | C::Mod
    )
    .then_some(c)
}

fn sympified(o: &Obj) -> Obj {
    if classes::is_basic_object(o) {
        return o.clone();
    }
    Obj::Expr(eval::sympify_expr(o))
}

/// `Base.__new__(cls, *args, **kwargs)` for the bases that do more than
/// `Basic.__new__`.
pub(super) fn new(target: &str, class: &Obj, args: &mut Args) -> Option<Obj> {
    let c = match class {
        Obj::Run(p) => p.class()?.clone(),
        _ => return None,
    };
    if let Some(cls) = class_nodes::base(&c) {
        if target != crate::generated::CLASSES[cls as usize].path {
            not_ported(format!("{target}.__new__ of a {}", c.name));
        }
        return Some(if crate::physics::quantum::derivable(cls) {
            crate::physics::quantum::construct_derived(cls, &c, args)
        } else if cls == C::Lowergamma {
            new_same(target, &c, args)
        } else {
            new_curve(&c, class, args)
        });
    }
    if target == EXPR && args.pos.is_empty() && args.kw.is_empty() && base(&c) == Some(INTEGER) {
        // (`q` is an attribute of the class)
        let q = vec![("q", Obj::Int(Int::from(1)))];
        return Some(Obj::Inst(Instance::of(
            class.clone(),
            Obj::tuple(vec![]),
            q,
        )));
    }
    if matches!(target, EXPR | "sympy.core.basic.Basic") && classes::derives_from_operation(&c) {
        // (their slots show in what the test sees)
        not_ported(format!(
            "{target}.__new__ for a class derived from Add, Mul or Pow"
        ));
    }
    if target == "sympy.core.symbol.Symbol" {
        return Some(new_symbol(class, args));
    }
    if target == HYPER_REP && args.pos.len() > 1 {
        not_ported("a HyperRep of Python code with parameters"); // (unpolarify)
    }
    if matches!(target, FUNCTION | DEFINED | HYPER_REP) || function_class(target).is_some() {
        return Some(new_function(target, &c, class, args));
    }
    if target == INTEGER && args.kw.is_empty() && args.pos.len() == 1 {
        // (`Integer.__new__` gives the singletons whatever the class)
        let made = eval::call(&dispatch::object(target, true), args.pos.clone(), vec![]);
        return match &made {
            Obj::Expr(e) if matches!(e.cls(), C::One | C::Zero | C::NegativeOne) => Some(made),
            _ => None,
        };
    }
    match target {
        TOKEN | STRING => Some(new_token(target, &c, class, args)),
        ELEMENT => Some(new_element(&c, class, args)),
        // (what Boolean's class gives: Basic.__new__)
        PREDICATE | RELATION | BOOLEAN => Some(Obj::Inst(Instance::of(
            class.clone(),
            Obj::tuple(std::mem::take(&mut args.pos)),
            vec![],
        ))),
        LATTICE => Some(new_lattice(&c, class, args)),
        ASSOC => Some(new_assoc(&c, class, args)),
        ADD | MUL | POW => new_operation(target, class, args),
        _ => None,
    }
}

/// `Token.__new__(cls, *args)` for a class with the fields of its base:
/// none for `Token`, the text for `String`.
fn new_token(target: &str, c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    let changes = |name| classes::own_attribute(c, name).is_some();
    if [
        "__slots__",
        "_fields",
        "_construct_text",
        "defaults",
        "not_in_args",
    ]
    .into_iter()
    .any(changes)
    {
        not_ported(format!("{target}.__new__ for a class with fields"));
    }
    let pos = std::mem::take(&mut args.pos);
    if let [o] = pos.as_slice()
        && args.kw.is_empty()
        && classes::known_instance(o, class) == Some(true)
    {
        return o.clone();
    }
    let fields = usize::from(target == STRING);
    if pos.len() > fields {
        raise(
            ErrorKind::ValueError,
            format!(
                "Too many arguments ({}), expected at most {fields}",
                pos.len()
            ),
        );
    }
    let mut attributes = vec![];
    if fields == 1 {
        let Some(text) = pos.into_iter().next().or_else(|| args.take("text")) else {
            type_error("No value for 'text' given and attribute has no default");
        };
        if !matches!(text, Obj::Str(_)) {
            type_error("Argument text is not of type str.");
        }
        attributes.push(("text", text));
    }
    if let Some((k, _)) = args.kw.first() {
        raise(
            ErrorKind::ValueError,
            format!("Unknown keyword arguments: {k}"),
        );
    }
    Obj::Inst(Instance::of(class.clone(), Obj::tuple(vec![]), attributes))
}

/// Whether `c` is `class C(Element, Expr)`, the only use of `Element` as a
/// base whose objects can be in an expression.
pub(super) fn is_element_expr(c: &Rc<PyClass>) -> bool {
    let entries = |b: &Obj| match b {
        Obj::Entry(e) => Some(e.target),
        _ => None,
    };
    let mro = classes::mro(c);
    let bases: Vec<_> = mro.iter().filter_map(entries).collect();
    bases.contains(&ELEMENT) && bases.contains(&EXPR)
}

/// `Element.__new__(cls, symbol, indices, strides, offset)`, for a class that
/// adds nothing.
fn new_element(c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    if c.attributes().iter().any(|(n, _)| !n.starts_with("__")) {
        not_ported(format!("a {}, derived from Element", c.name));
    }
    let same = |o: &Obj| classes::known_instance(o, class) == Some(true);
    if args.kw.is_empty() && matches!(args.pos.as_slice(), [o] if same(o)) {
        return args.pos[0].clone();
    }
    let element = dispatch::object(ELEMENT, true);
    let pos = std::mem::take(&mut args.pos);
    let Obj::Expr(e) = eval::call(&element, pos, std::mem::take(&mut args.kw)) else {
        unreachable!("a Token")
    };
    let items: Vec<_> = e.args().iter().cloned().map(Obj::Expr).collect();
    let names = ["symbol", "indices", "strides", "offset"];
    let fields = names.into_iter().zip(items.iter().cloned()).collect();
    Obj::Inst(Instance::of(class.clone(), Obj::tuple(items), fields))
}

/// The handler that `PredicateMeta` gives each class.
pub(super) fn handler(c: &Rc<PyClass>) -> Obj {
    match c.own("handler") {
        Some(made) => made,
        None => {
            // clsname.capitalize()
            let mut letters = c.name.chars();
            let first = letters.next().map(|l| l.to_uppercase().to_string());
            let rest = letters.as_str().to_lowercase();
            let name = format!("Ask{}{rest}Handler", first.unwrap_or_default());
            let handler = Obj::Inst(Instance::new(
                super::multidispatch::DISPATCHER,
                Obj::None,
                vec![
                    ("__name__", Obj::str(&name)),
                    ("name", Obj::str(&name)),
                    ("funcs", Obj::dict(vec![])),
                    ("ordering", Obj::list(vec![])),
                    ("_cache", Obj::dict(vec![])),
                    ("doc", Obj::str(&format!("Handler for key {name}"))),
                ],
            ));
            classes::set_attribute(&classes::object(c), "handler", handler.clone());
            handler
        }
    }
}

/// `Symbol.__new__(cls, name, **assumptions)`.
fn new_symbol(class: &Obj, args: &mut Args) -> Obj {
    let symbol = dispatch::object("sympy.core.symbol.Symbol", true);
    let pos = std::mem::take(&mut args.pos);
    let made = eval::call(&symbol, pos, std::mem::take(&mut args.kw));
    let Obj::Expr(made) = made else {
        unreachable!("a Symbol")
    };
    let attributes = crate::testing::symbol_state(made.symbol_data().expect("a Symbol"));
    Obj::Inst(Instance::of(class.clone(), Obj::tuple(vec![]), attributes))
}

/// `Function.__new__` of a class that adds nothing to the function `target`,
/// whose `eval` names SymPy's own class and not `cls`.
fn new_same(target: &str, c: &Rc<PyClass>, args: &mut Args) -> Obj {
    if !args.kw.is_empty() {
        not_ported(format!("a {} with keyword arguments", c.name));
    }
    let given: Vec<_> = args.pos.iter().map(eval::sympify_expr).collect();
    let plain = given.iter().cloned().map(Obj::Expr).collect();
    let made = eval::call(&dispatch::object(target, true), plain, vec![]);
    let Obj::Expr(e) = &made else { return made };
    // (`eval` gave None)
    if e.is_cls(C::Lowergamma) && e.args() == given {
        return Obj::Expr(class_nodes::node(c, given));
    }
    made
}

/// `CharacteristicCurveFunction.__new__`, which is `Function.__new__`.
fn new_curve(c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    let n = args.pos.len();
    let own = classes::own_attribute(c, "eval");
    let arity = own.as_ref().and_then(function_of).and_then(|f| f.arity());
    let (Some(arity), true) = (arity, args.kw.is_empty()) else {
        not_ported("this curve of Python code");
    };
    if n != arity {
        type_error(format!("{} takes {arity} arguments ({n} given)", c.name));
    }
    let given: Vec<_> = args.pos.iter().map(eval::sympify_expr).collect();
    if evaluate {
        if given.iter().any(|e| e.has_cls(C::Float)) {
            not_ported("a function of Python code at a Float");
        }
        let given = given.iter().cloned().map(Obj::Expr).collect();
        let v = dispatch::method(class, "eval", given, vec![]);
        if !matches!(v, Obj::None) {
            return Obj::Expr(eval::sympify_strict(&v));
        }
    }
    Obj::Expr(class_nodes::node(c, given))
}

/// `module.qualname` of a code printer.
pub(crate) fn printer_target(name: &str) -> String {
    let module = match name {
        "RCodePrinter" => "rcode",
        "RustCodePrinter" => "rust",
        "FCodePrinter" => "fortran",
        "NumPyPrinter" | "SciPyPrinter" | "CuPyPrinter" | "JaxPrinter" => "numpy",
        "MpmathPrinter" | "CmathPrinter" | "SymPyPrinter" | "PythonCodePrinter" => "pycode",
        "LambdaPrinter" | "NumExprPrinter" | "IntervalPrinter" => "lambdarepr",
        "TensorflowPrinter" => "tensorflow",
        "TorchPrinter" => "pytorch",
        "JuliaCodePrinter" => "julia",
        "OctaveCodePrinter" => "octave",
        "MCodePrinter" => "mathematica",
        "MapleCodePrinter" => "maple",
        "JavascriptCodePrinter" => "jscode",
        "GLSLPrinter" => "glsl",
        "CodePrinter" => "codeprinter",
        n if n.starts_with("CXX") => "cxx",
        _ => "c",
    };
    format!("sympy.printing.{module}.{name}")
}

/// `cls._nargs` of a class derived from Function: what
/// `FunctionClass.__init__` found (its own `nargs`, the signature of `eval`,
/// or what the class it derives from has).
pub(super) fn nargs(c: &Rc<PyClass>) -> Option<Vec<i64>> {
    if classes::own_attribute(c, "_nargs").is_some() {
        not_ported("a function class with _nargs of its own");
    }
    let int = |o: &Obj| match o {
        Obj::Int(n) => n.as_i64(),
        _ => None,
    };
    let of_base = function_class(base(c)?);
    let eval = classes::own_attribute(c, "eval");
    if let Some(v) = classes::own_attribute(c, "nargs") {
        if c.own("nargs").is_none() && (eval.is_some() || of_base.is_some()) {
            // (its objects have another `nargs` then)
            not_ported("a function class with an inherited nargs and an eval");
        }
        let read = match &v {
            Obj::None => return None,
            Obj::Tuple(t) if !t.is_empty() => t.iter().map(int).collect(),
            v => int(v).map(|n| vec![n]),
        };
        let Some(mut v): Option<Vec<i64>> = read else {
            not_ported("a function class with this nargs");
        };
        v.sort_unstable();
        v.dedup();
        return Some(v);
    }
    let Some(eval) = eval else {
        return of_base.and_then(|t| functions::head(t).class_nargs());
    };
    let Some(f) = function_of(&eval) else {
        not_ported("an eval that is no function");
    };
    if f.takes_any() && of_base.is_none() {
        return None;
    }
    let Some(n) = f.arity() else {
        // (the arguments without and with a default value, and `cls`)
        let numbers = match f.sympy_arity() {
            Obj::Tuple(t) => t.iter().map(int).collect::<Option<Vec<i64>>>(),
            _ => None,
        };
        let Some(numbers) = numbers.filter(|v| v[0] > 0) else {
            not_ported("the nargs of this eval");
        };
        return Some(numbers.iter().map(|n| n - 1).collect());
    };
    Some(vec![n as i64])
}

/// `FunctionClass.nargs`.
fn nargs_set(nargs: Option<Vec<i64>>) -> Obj {
    match nargs {
        Some(v) => {
            let v = v.iter().map(|n| Obj::Int(Int::from(*n))).collect();
            eval::call_global("FiniteSet", v, vec![])
        }
        None => Obj::Expr(crate::sets::singleton(C::Naturals0).expect("a set")),
    }
}

/// `cls.name` where the metaclass of the classes derived from Function
/// defines it.
pub(super) fn class_property(c: &Rc<PyClass>, name: &str) -> Option<Obj> {
    let is_function =
        || base(c).is_some_and(|t| matches!(t, FUNCTION | DEFINED) || function_class(t).is_some());
    (name == "nargs" && is_function()).then(|| nargs_set(nargs(c)))
}

/// `Function.__new__` and `Application.__new__`.
fn new_function(target: &str, c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    if !args.kw.is_empty() {
        not_ported("a function with other keywords");
    }
    if classes::own_attribute(c, "_should_evalf").is_some() {
        not_ported("a function class with evalf of its own");
    }
    let own_eval = classes::own_attribute(c, "eval");
    let head = function_class(target).map(functions::head);
    let nargs = nargs(c);
    let n = args.pos.len();
    if let Some(v) = &nargs
        && !v.contains(&(n as i64))
    {
        type_error(format!("{} takes {v:?} arguments ({n} given)", c.name));
    }
    let args: Vec<Obj> = args.pos.iter().map(sympified).collect();
    // (`_should_evalf` looks into a sum only)
    let is_float = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_cls(C::Float) || e.is_Add() && e.has_cls(C::Float));
    let of_function = matches!(target, FUNCTION | DEFINED) || function_class(target).is_some();
    if evaluate && !of_function && args.iter().any(is_float) {
        not_ported("a function of Python code at a Float");
    }
    if evaluate {
        let value = match (own_eval, head) {
            (Some(_), _) => {
                let v = dispatch::method(class, "eval", args.clone(), vec![]);
                (!matches!(v, Obj::None)).then_some(v)
            }
            (None, Some(h)) => {
                let expr = |a: &Obj| a.as_expr().cloned().or_else(|| super::nodes::node(a));
                let plain: Option<Vec<_>> = args.iter().map(expr).collect();
                let Some(plain) = plain else {
                    not_ported(format!("{}.eval of this", c.name));
                };
                let mut v = h.eval(&plain);
                if h.class_id() == C::Mod {
                    let other = |e: &crate::Expr| {
                        e.is_cls(C::Mod)
                            && super::nodes::object(e)
                                .is_none_or(|o| classes::known_instance(&o, class) != Some(true))
                    };
                    // (it looks for objects of `cls`)
                    if plain.iter().any(|e| e.args().iter().chain([e]).any(other)) {
                        not_ported(format!("{}.eval of another Mod", c.name));
                    }
                    // (and makes them: here one with these args)
                    v = v.filter(|e| !(e.is_cls(C::Mod) && e.args() == plain));
                    if v.as_ref().is_some_and(|e| e.has_cls(C::Mod)) {
                        not_ported(format!("{}.eval that gives a Mod", c.name));
                    }
                }
                v.map(Obj::Expr)
            }
            (None, None) => None,
        };
        if let Some(v) = value {
            // `_sympify(result)`, in Function's __new__ and not Application's
            return match of_function && !classes::is_basic_object(&v) {
                true => Obj::Expr(eval::sympify_strict(&v)),
                false => v,
            };
        }
    }
    let precisions: Option<Vec<i64>> = (args.iter())
        .map(|a| Some(functions::application::function_should_evalf(a.as_expr()?)))
        .collect();
    let nargs = nargs_set(nargs);
    let made = Obj::Inst(Instance::of(
        class.clone(),
        Obj::tuple(args),
        vec![("nargs", nargs)],
    ));
    // `result.evalf(prec_to_dps(max(precisions)))`
    match precisions {
        Some(p) if evaluate && of_function && p.iter().min().is_some_and(|p| *p > 0) => {
            let dps = rsympy_mpf::prec_to_dps(*p.iter().max().expect("not empty"));
            let e = super::nodes::node(&made)
                .unwrap_or_else(|| not_ported("a function of Python code at a Float"));
            let v = crate::evalf::evalf(&e, dps);
            super::nodes::object(&v).unwrap_or(Obj::Expr(v))
        }
        _ => made,
    }
}

fn function_of(o: &Obj) -> Option<&super::Function> {
    match o {
        Obj::Lambda(f) => Some(f),
        Obj::Run(p) => match &**p {
            PyObj::ClassMethod(f) => function_of(f),
            _ => None,
        },
        _ => None,
    }
}

fn is_true(o: &Obj) -> Option<bool> {
    match o {
        Obj::Bool(b) => Some(*b),
        _ => None,
    }
}

/// `LatticeOp.__new__`.
fn new_lattice(c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    if classes::own_attribute(c, "_new_args_filter").is_some() {
        not_ported("a _new_args_filter of Python code");
    }
    let constant = |name: &str| {
        classes::own_attribute(c, name)
            .unwrap_or_else(|| not_ported(format!("a LatticeOp without {name}")))
    };
    let (zero, identity) = (constant("zero"), constant("identity"));
    let mut found = Vec::new();
    for arg in &args.pos {
        // (the arguments are sympified one by one)
        let arg = if classes::is_basic_object(arg) {
            arg.clone()
        } else {
            Obj::Expr(eval::sympify_strict(arg))
        };
        if eval::py_eq(&arg, &zero) {
            return zero;
        }
        if eval::py_eq(&arg, &identity) {
            continue;
        }
        match &arg {
            Obj::Inst(i) if classes::class_of(&arg).is_some_and(|k| Rc::ptr_eq(&k, c)) => {
                found.extend(i.args());
            }
            _ => found.push(arg),
        }
    }
    let Obj::Set(set) = eval::new_set(found) else {
        unreachable!("new_set makes a set")
    };
    let items = set.to_vec();
    match items.as_slice() {
        [] => return identity,
        [one] => return one.clone(),
        _ => {}
    }
    let ordered = dispatch::object("sympy.core.sorting.ordered", false);
    let base = dispatch::iterate(&eval::call(
        &ordered,
        vec![Obj::list(items.clone())],
        vec![],
    ));
    let attributes = vec![
        ("is_commutative", Obj::Bool(true)),
        ("_argset", Obj::frozenset(items)),
    ];
    Obj::Inst(Instance::of(class.clone(), Obj::tuple(base), attributes))
}

/// `AssocOp.__new__` with `AssocOp.flatten`.
fn new_assoc(c: &Rc<PyClass>, class: &Obj, args: &mut Args) -> Obj {
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    if !args.kw.is_empty() || classes::own_attribute(c, "flatten").is_some() {
        not_ported("this AssocOp of Python code");
    }
    let identity = classes::own_attribute(c, "identity")
        .unwrap_or_else(|| not_ported("an AssocOp without identity"));
    let args: Vec<Obj> = args.pos.iter().map(sympified).collect();
    let made = |args: Vec<Obj>, commutative: bool| {
        let attributes = vec![("is_commutative", Obj::Bool(commutative))];
        Obj::Inst(Instance::of(class.clone(), Obj::tuple(args), attributes))
    };
    if !evaluate {
        return match args.as_slice() {
            [] => identity,
            [one] => one.clone(),
            _ => {
                let all: Vec<Option<bool>> = args
                    .iter()
                    .map(|a| is_true(&dispatch::attribute(a, "is_commutative")))
                    .collect();
                if all.contains(&Some(false)) {
                    made(args, false)
                } else if all.contains(&None) {
                    not_ported("an is_commutative of None")
                } else {
                    made(args, true)
                }
            }
        };
    }
    let args: Vec<Obj> = args
        .into_iter()
        .filter(|a| !eval::is_same_object(a, &identity))
        .collect();
    match args.as_slice() {
        [] => return identity,
        [one] => return one.clone(),
        _ => {}
    }
    let mut stack = args;
    let mut flat = Vec::new();
    while let Some(o) = stack.pop() {
        match &o {
            Obj::Inst(i) if classes::class_of(&o).is_some_and(|k| Rc::ptr_eq(&k, c)) => {
                stack.extend(i.args());
            }
            _ => flat.push(o),
        }
    }
    flat.reverse();
    made(flat, false)
}

/// `Add.__new__`, `Mul.__new__` or `Pow.__new__` of a class of Python code
/// that adds nothing to it. Objects of Python code among the arguments are
/// like Symbols to it: it only looks whether they commute.
fn new_operation(target: &str, class: &Obj, args: &mut Args) -> Option<Obj> {
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    let _ = args.take("_sympify");
    if !args.kw.is_empty() {
        return None;
    }
    let mut held: Vec<(Obj, crate::expr::Expr)> = Vec::new();
    let mut given = Vec::new();
    for a in std::mem::take(&mut args.pos).iter().map(sympified) {
        given.push(match &a {
            Obj::Expr(e) => e.clone(),
            a => match held.iter().find(|(o, _)| eval::py_eq(o, a)) {
                Some((_, e)) => e.clone(),
                None => {
                    let commutes = is_true(&dispatch::attribute(a, "is_commutative")) == Some(true);
                    let known = [(crate::facts::Fact::Commutative, commutes)];
                    let e = crate::symbol::dummy(Some("held"), &known);
                    held.push((a.clone(), e.clone()));
                    e
                }
            },
        });
    }
    let (cls, made) = match (target, given.as_slice()) {
        (ADD, _) => (C::Add, crate::add::add_with(given, evaluate)),
        (MUL, _) => (C::Mul, crate::mul::mul_with(given, evaluate)),
        (_, [b, e]) => (C::Pow, crate::power::pow_with(b, e, evaluate)),
        _ => type_error("Pow takes 2 arguments"),
    };
    let back = |e: &crate::expr::Expr| match held.iter().find(|(_, d)| d == e) {
        Some((o, _)) => o.clone(),
        None if held.iter().any(|(_, d)| e.has(d)) => {
            not_ported("an object of Python code inside another term")
        }
        None => Obj::Expr(e.clone()),
    };
    if !made.is_cls(cls) {
        return Some(back(&made));
    }
    let mut parts: Vec<Obj> = made.args().iter().map(back).collect();
    if cls == C::Add {
        // (a class without a place in `ordering_of_classes` comes last)
        if held.len() > 1 {
            not_ported("the order of objects of Python code in a sum");
        }
        parts.in_order_by_key(|o| !matches!(o, Obj::Expr(_)));
    }
    let commutes = if cls == C::Pow {
        // (b.is_commutative and e.is_commutative)
        let of = |o: &Obj| dispatch::attribute(o, "is_commutative");
        match of(&parts[0]) {
            Obj::Bool(true) => of(&parts[1]),
            no => no,
        }
    } else {
        Obj::Bool(made.is_commutative() == Some(true))
    };
    Some(Obj::Inst(Instance::of(
        class.clone(),
        Obj::tuple(parts),
        vec![("is_commutative", commutes)],
    )))
}

/// The bases whose `__eq__` is that of `Basic` or `Expr`.
fn plain_eq(target: &str) -> bool {
    matches!(
        target,
        "sympy.core.basic.Basic" | EXPR | LATTICE | ASSOC | FUNCTION | ADD | MUL | POW
    ) || function_class(target).is_some()
}

/// A special method that a base of the class defines: `None` if it is not
/// known here, `Some(None)` for `NotImplemented`.
pub(super) fn special(o: &Obj, base_class: &Obj, name: &str, args: &[Obj]) -> Option<Option<Obj>> {
    let c = classes::class_of(o)?;
    let Obj::Entry(b) = base_class else {
        return None;
    };
    match (name, args) {
        ("__sub__" | "__pow__", [other]) if base(&c) == Some(INTEGER) => {
            let op = if name == "__sub__" {
                Kind::Sub
            } else {
                Kind::Pow
            };
            nodes::held_binop(op, o, other).map(Some)
        }
        // isinstance(other, self.__class__), and the fields
        ("__eq__", [other]) if matches!(b.target, TOKEN | STRING) => {
            let same = match (o, classes::known_instance(other, &classes::object(&c))) {
                (Obj::Inst(me), Some(true)) if b.target == STRING => {
                    let theirs = classes::attribute(other, "text")?;
                    eval::py_eq(&me.get("text"), &theirs)
                }
                (_, Some(same)) => same,
                (_, None) => return None,
            };
            Some(Some(Obj::Bool(same)))
        }
        ("__eq__", [other]) if plain_eq(b.target) => {
            let (Obj::Inst(me), Some(d)) = (o, classes::class_of(other)) else {
                return match other {
                    Obj::Inst(_) | Obj::Run(_) | Obj::Matrix(_) => None,
                    // (another type, or nothing that sympify takes)
                    _ => Some(Some(Obj::Bool(false))),
                };
            };
            if !d.is_basic() {
                return Some(None);
            }
            if !Rc::ptr_eq(&c, &d) {
                return same_source(&c, &d).then_some(None);
            }
            let Obj::Inst(them) = other else {
                return None;
            };
            let content = |i: &Rc<Instance>, o| own_content(&c, o).unwrap_or_else(|| i.args());
            let (a, b) = (content(me, o), content(them, other));
            let same = a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| eval::py_eq(x, y));
            Some(Some(Obj::Bool(same)))
        }
        // hash((type(self).__name__,) + self._hashable_content())
        ("__hash__", []) if plain_eq(b.target) => {
            let Obj::Inst(me) = o else { return None };
            if let Some(v) = own_content(&c, o) {
                let whole = [vec![Obj::str(&c.current_name())], v].concat();
                return Some(Some(super::methods::hash(&Obj::tuple(whole))));
            }
            let mut content = vec![Obj::str(&c.current_name())];
            content.extend(me.args());
            Some(Some(super::methods::hash(&Obj::tuple(content))))
        }
        ("__str__" | "__repr__", []) => {
            let text = print("sympy.printing.str.StrPrinter", "_sympystr", o)?;
            Some(Some(Obj::str(&text)))
        }
        _ => None,
    }
}

/// `o._hashable_content()`, if Python code defines it.
pub(super) fn own_content(c: &Rc<PyClass>, o: &Obj) -> Option<Vec<Obj>> {
    classes::own_attribute(c, "_hashable_content")?;
    match dispatch::method(o, "_hashable_content", vec![], vec![]) {
        Obj::Tuple(t) => Some(t.to_vec()),
        _ => not_ported("a _hashable_content that is no tuple"),
    }
}

/// Whether the two are certainly different classes.
fn same_source(a: &PyClass, b: &PyClass) -> bool {
    a.name != b.name
}

/// `cls.name(*args)` for a class method of a base.
pub(super) fn class_method(class: &Obj, name: &str, args: &Args) -> Option<Obj> {
    let Obj::Run(p) = class else {
        return None;
    };
    let c = p.class()?;
    match (name, args.pos.as_slice()) {
        ("make_args", [o]) if base(c) == Some(LATTICE) && args.kw.is_empty() => Some(match o {
            Obj::Inst(i) if classes::known_instance(o, class) == Some(true) => i.get("_argset"),
            o => Obj::frozenset(vec![sympified(o)]),
        }),
        _ => None,
    }
}

/// Whether [`class_method`] knows the name for some class.
pub(super) fn has_class_method(c: &Rc<PyClass>, name: &str) -> bool {
    name == "make_args" && base(c) == Some(LATTICE)
}

/// What the object's own method `method` writes for the printer.
fn own_text(printer: Rc<PrinterObj>, method: &str, o: &Obj) -> Option<String> {
    classes::own_attribute(&classes::class_of(o)?, method)?;
    match dispatch::method(o, method, vec![Obj::Printer(printer)], vec![]) {
        Obj::Str(t) => Some(t.to_string()),
        _ => not_ported("a print method that returns no str"),
    }
}

/// `StrPrinter()._print(o)` and `ReprPrinter()._print(o)`.
pub(super) fn print(printer: &str, method: &str, o: &Obj) -> Option<String> {
    let c = classes::class_of(o)?;
    if classes::own_attribute(&c, method).is_some() {
        let p = PrinterObj::with_settings(printer, vec![]);
        p.level.set(1);
        return own_text(p, method, o);
    }
    if super::predicates::is_predicate(&c) {
        // _print_Predicate
        return Some(crate::assumptions::name(&nodes::node(o)?)).map(|n| format!("Q.{n}"));
    }
    if method != "_sympystr" {
        return None;
    }
    // StrPrinter._print_LatticeOp, _print_Function and _print_Basic
    let Obj::Inst(i) = o else {
        return None;
    };
    let args = i.args();
    let known = match base(&c)? {
        LATTICE => true,
        "sympy.core.basic.Basic" | "sympy.core.expr.Expr" => true,
        t => matches!(t, FUNCTION | DEFINED) || function_class(t).is_some(),
    };
    if !known || classes::own_attribute(&c, "func").is_some() {
        return None;
    }
    let shown: Vec<String> = args
        .iter()
        .map(|a| super::methods::text(a, "str"))
        .collect();
    Some(format!("{}({})", c.name, shown.join(", ")))
}

/// SymPy's functions that ask their argument for a method.
pub(super) fn call(target: &str, args: &Args) -> Option<Obj> {
    let o = args.pos.first()?;
    let c = classes::class_of(o)?;
    if !c.is_basic() {
        return None;
    }
    if target.starts_with("sympy.")
        && let Some(v) = routes_printing::print_by_function(target, args)
    {
        return Some(v);
    }
    if !args.kw.is_empty() {
        return None;
    }
    let text = |printer: &str, method: &str| {
        (args.pos.len() == 1)
            .then(|| print(printer, method, o))
            .flatten()
    };
    Some(match target {
        "sympy.sstr" | "sympy.printing.str.sstr" => {
            Obj::str(&text("sympy.printing.str.StrPrinter", "_sympystr")?)
        }
        "sympy.srepr" | "sympy.printing.repr.srepr" => {
            Obj::str(&text("sympy.printing.repr.ReprPrinter", "_sympyrepr")?)
        }
        "sympy.refine" | "sympy.assumptions.refine.refine" => {
            let assumptions = args.pos.get(1).cloned().unwrap_or(Obj::Bool(true));
            refine(o, &assumptions)?
        }
        "sympy.physics.quantum.dagger.Dagger" | "sympy.physics.quantum.Dagger" => {
            // Expr.adjoint: adjoint.eval asks for `_eval_adjoint`
            classes::own_attribute(&c, "_eval_adjoint")?;
            if ["adjoint", "conjugate", "transpose"]
                .iter()
                .any(|n| classes::own_attribute(&c, n).is_some())
            {
                return None;
            }
            match dispatch::method(o, "_eval_adjoint", vec![], vec![]) {
                Obj::None => return None,
                v => v,
            }
        }
        _ => return None,
    })
}

/// `printer.doprint(o)` or `printer._print(o)` for a code printer.
pub(in crate::parsing) fn print_object(printer: &Obj, name: &str, args: &Args) -> Option<Obj> {
    let (Obj::Printer(p), [o]) = (printer, args.pos.as_slice()) else {
        return None;
    };
    if !args.kw.is_empty() || !classes::is_basic_object(o) {
        return None;
    }
    if p.python.is_some() || !CodePrinter::exists(p.code_name()) {
        return None;
    }
    let code = p.code_printer();
    match name {
        "_print" => own_text(p.clone(), code.printmethod(), o).map(|t| Obj::str(&t)),
        "doprint" => {
            let print = || own_text(p.clone(), code.printmethod(), o);
            let text = p.within_doprint(print)?;
            let result = code.doprint_printed(text);
            p.keep_modules(&code);
            Some(routes_printing::py_from_obj(&result))
        }
        _ => None,
    }
}

/// `printer(settings).doprint(o)`.
pub(in crate::parsing) fn doprint(
    class: &str,
    settings: Vec<(String, Obj)>,
    o: &Obj,
) -> Option<Obj> {
    let settings = settings.into_iter().map(|(k, v)| (Obj::str(&k), v));
    let printer = dispatch::call(
        &dispatch::object(&printer_target(class), true),
        vec![Obj::dict(settings.collect())],
        vec![],
    );
    let args = Args {
        name: "doprint".to_string(),
        pos: vec![o.clone()],
        kw: vec![],
    };
    print_object(&printer, "doprint", &args)
}

/// `refine(o, assumptions)`.
fn refine(o: &Obj, assumptions: &Obj) -> Option<Obj> {
    const HANDLED: &[&str] = &[
        "Abs",
        "Pow",
        "atan2",
        "re",
        "im",
        "arg",
        "sign",
        "MatrixElement",
        "Piecewise",
    ];
    let args = dispatch::iterate(&dispatch::attribute(o, "args"));
    let f = dispatch::object("sympy.assumptions.refine.refine", false);
    let args = args
        .into_iter()
        .map(|a| eval::call(&f, vec![a, assumptions.clone()], vec![]))
        .collect();
    let o = eval::call(&dispatch::attribute(o, "func"), args, vec![]);
    let c = classes::class_of(&o)?;
    if classes::own_attribute(&c, "_eval_refine").is_some() {
        let v = dispatch::method(&o, "_eval_refine", vec![assumptions.clone()], vec![]);
        if !matches!(v, Obj::None) {
            return Some(v);
        }
    }
    (!HANDLED.contains(&c.name.as_str())).then_some(o)
}

// ---------------------------------------------------------------------------
// operators

/// `o._op_priority` of an `Expr` that Python code's class derives from.
fn priority(c: &Rc<PyClass>) -> f64 {
    match classes::own_attribute(c, "_op_priority") {
        Some(Obj::Float(x)) => x,
        Some(Obj::Int(n)) => n.to_f64().unwrap_or(f64::MAX),
        Some(_) => not_ported("an _op_priority that is no number"),
        None => 10.0,
    }
}

/// Whether `Add` keeps the number as it is: next to a `Mul` it does not
/// combine anything.
fn kept_in_sum(op: Kind, number_is_left: bool, other: &Obj) -> bool {
    match (op, other) {
        (Kind::Add, Obj::Expr(e)) => e.is_cls(C::Mul),
        (Kind::Sub, Obj::Expr(e)) => number_is_left || e.is_cls(C::Mul),
        _ => false,
    }
}

/// The value of an object of a class derived from `Integer` that leaves
/// `==` to it.
pub(super) fn integer_value(o: &Obj) -> Option<Int> {
    let Obj::Inst(i) = o else {
        return None;
    };
    let c = classes::class_of(o)?;
    if base(&c) != Some(INTEGER) || classes::own_attribute(&c, "__eq__").is_some() {
        return None;
    }
    match i.find("p") {
        Some(Obj::Int(p)) => Some(p),
        _ => None,
    }
}

/// What the operator `op` of a plain expression makes of an object of a
/// class derived from `Integer`: `None` if its reflected operator is asked.
/// (`Err`: not known.)
pub(super) fn operand(op: Kind, o: &Obj, other: &Obj) -> Result<Option<Obj>, ()> {
    let c = classes::class_of(o).ok_or(())?;
    if base(&c) != Some(INTEGER) {
        return Err(());
    }
    if priority(&c) > 10.0 {
        return Ok(None);
    }
    if kept_in_sum(op, false, other) {
        return Err(());
    }
    integer(op, o).map(Some).ok_or(())
}

/// `x**number` with an object of a class derived from `Integer` that does
/// not come first by its priority.
pub(super) fn power_operand(a: &Obj, b: &Obj) -> Option<Obj> {
    let c = classes::class_of(b)?;
    let first = classes::class_of(a).is_some() || base(&c) != Some(INTEGER) || priority(&c) > 10.0;
    (!first)
        .then(|| nodes::held_binop(Kind::Pow, a, b))
        .flatten()
}

/// The number: the arithmetic of `Integer` makes a plain one of it, except
/// that a power keeps the object as its argument.
fn integer(op: Kind, o: &Obj) -> Option<Obj> {
    let (Obj::Inst(i), false) = (o, matches!(op, Kind::Pow)) else {
        return None;
    };
    match i.find("p") {
        Some(Obj::Int(p)) => Some(Obj::Expr(eval::sympify_expr(&Obj::Int(p)))),
        _ => None,
    }
}

const SIGNS: &[(&str, Kind)] = &[
    ("__radd__", Kind::Add),
    ("__rsub__", Kind::Sub),
    ("__rmul__", Kind::Mult),
    ("__rtruediv__", Kind::Div),
    ("__rmod__", Kind::Mod),
    ("__rfloordiv__", Kind::FloorDiv),
    ("__rpow__", Kind::Pow),
    ("__add__", Kind::Add),
    ("__sub__", Kind::Sub),
    ("__mul__", Kind::Mult),
    ("__truediv__", Kind::Div),
    ("__mod__", Kind::Mod),
    ("__floordiv__", Kind::FloorDiv),
    ("__pow__", Kind::Pow),
];

/// The `binary_op_wrapper` of `call_highest_priority(name)(f)`.
fn by_priority(name: &str, f: &Obj, me: &Obj, other: &Obj) -> Obj {
    let Some(c) = classes::class_of(me) else {
        // (both are SymPy's own)
        if classes::class_of(other).is_some() {
            not_ported("call_highest_priority for an object of SymPy's");
        }
        let [x, y] = [me, other].map(|o| eval::getattr(o, "_op_priority"));
        return match eval::binop(Kind::Sub, &y, &x) {
            Obj::Float(d) if d > 0.0 => dispatch::method(other, name, vec![me.clone()], vec![]),
            Obj::Float(_) => dispatch::call(f, vec![me.clone(), other.clone()], vec![]),
            _ => not_ported("priorities that are no floats"),
        };
    };
    let mine = priority(&c);
    if let Some(d) = classes::class_of(other) {
        if d.is_basic() && priority(&d) > mine {
            return dispatch::method(other, name, vec![me.clone()], vec![]);
        }
        if !d.is_basic() {
            not_ported("call_highest_priority with an object of another class");
        }
    } else {
        match other {
            Obj::Expr(e) if eval::is_plain(e) => {
                if 10.0 > mine {
                    let (_, op) = SIGNS
                        .iter()
                        .find(|(n, _)| *n == name)
                        .unwrap_or_else(|| not_ported(format!("{name} by priority")));
                    let (left, right) = match name.starts_with("__r") {
                        true => (me, other),
                        false => (other, me),
                    };
                    if let Some(v) = nodes::held_binop(*op, left, right) {
                        return v;
                    }
                    if kept_in_sum(*op, name.starts_with("__r"), other) {
                        not_ported("a sum that holds a number of Python code's class");
                    }
                    let me = integer(*op, me)
                        .unwrap_or_else(|| not_ported("an operator of an expression on this"));
                    return if name.starts_with("__r") {
                        eval::binop(*op, &me, other)
                    } else {
                        eval::binop(*op, other, &me)
                    };
                }
            }
            Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Str(_) | Obj::None => {}
            _ => not_ported("the _op_priority of this object"),
        }
    }
    eval::call(f, vec![me.clone(), other.clone()], vec![])
}

/// A call of one of the decorators of SymPy that a class body uses, or of
/// what it returned.
/// The mark of `abc.abstractmethod`.
pub(super) const ABSTRACT: &str = "__isabstractmethod__";

pub(super) fn call_native(n: &Native, mut args: Args) -> Obj {
    let given = |k: usize, args: &Args| {
        if args.pos.len() != k || !args.kw.is_empty() {
            type_error(format!("{} takes {k} arguments", n.target));
        }
    };
    let more = |x: Obj| {
        let mut captured = n.captured.clone();
        captured.push(x);
        Obj::Run(Rc::new(PyObj::Native(Native {
            target: n.target,
            captured,
        })))
    };
    match (n.target, n.captured.as_slice()) {
        ("property.getter" | "property.setter" | "property.deleter", [get, set, del]) => {
            given(1, &args);
            let f = args.pos.remove(0);
            let (mut get, mut others) = (get.clone(), [set.clone(), del.clone()]);
            match n.target {
                "property.getter" => get = f,
                "property.setter" => others[0] = f,
                _ => others[1] = f,
            }
            Obj::Run(Rc::new(PyObj::Property(get, others)))
        }
        (Native::ABSTRACT, []) => {
            given(1, &args);
            let f = args.pos.remove(0);
            classes::set_attribute(&f, ABSTRACT, Obj::Bool(true));
            f
        }
        (Native::PRIORITY, [] | [_]) => {
            given(1, &args);
            more(args.pos.remove(0))
        }
        (Native::PRIORITY, [Obj::Str(name), f]) => {
            given(2, &args);
            by_priority(name, f, &args.pos[0], &args.pos[1])
        }
        (Native::CACHED | Native::MEMOIZE, []) => {
            given(1, &args);
            // (the name is asked for first)
            crate::parsing::members::attribute(&args.pos[0], "__name__");
            Obj::Run(Rc::new(PyObj::Property(
                more(args.pos.remove(0)),
                [Obj::None, Obj::None],
            )))
        }
        (Native::CACHED | Native::MEMOIZE, [f]) => {
            given(1, &args);
            let me = &args.pos[0];
            let Obj::Lambda(function) = f else {
                not_ported("a cached property of this object")
            };
            let mark = if n.target == Native::CACHED {
                "__"
            } else {
                "_"
            };
            let name = format!("{mark}{}", function.name);
            let kept = crate::error::catch_kind(ErrorKind::AttributeError, || {
                dispatch::attribute(me, &name)
            });
            kept.unwrap_or_else(|| {
                let v = eval::call(f, vec![me.clone()], vec![]);
                classes::set_attribute(me, &name, v.clone());
                v
            })
        }
        (Native::MONOMIAL_KEY, [gens, order]) => {
            // order(expr.as_poly(*gens).degree_list())
            given(1, &args);
            let gens = dispatch::iterate(gens);
            let p = dispatch::method(&args.pos[0], "as_poly", gens, vec![]);
            let degrees = dispatch::method(&p, "degree_list", vec![], vec![]);
            eval::call(order, vec![degrees], vec![])
        }
        (Native::SOLVER, [method]) => {
            // Matrix.solve(A, b, method=linear_solver)
            given(2, &args);
            let (a, b) = (args.pos.remove(0), args.pos.remove(0));
            dispatch::method(
                &a,
                "solve",
                vec![b],
                vec![("method".into(), method.clone())],
            )
        }
        (Native::CONTROLLED, [gate]) => {
            let [ctrls, target] = args.bind(["ctrls", "target"], 2);
            crate::physics::quantum::circuitplot::controlled_gate(
                gate,
                &ctrls.expect("required"),
                target.expect("required"),
            )
        }
        (Native::WRAPS, [f]) => {
            given(1, &args);
            let g = args.pos.remove(0);
            let Obj::Lambda(function) = &g else {
                not_ported("functools.wraps for what is no Python function");
            };
            function.set_attribute("__name__", dispatch::attribute(f, "__name__"));
            function.wrap(f);
            g
        }
        (Native::REPLACE, [reps]) => {
            given(1, &args);
            crate::parsing::utilities::replaced(reps, args.pos.remove(0))
        }
        (Native::REGISTER | Native::DISPATCH, _) => {
            given(1, &args);
            multidispatch::decorate(n, args.pos.remove(0))
        }
        _ => not_ported(format!("{} with these arguments", n.target)),
    }
}
