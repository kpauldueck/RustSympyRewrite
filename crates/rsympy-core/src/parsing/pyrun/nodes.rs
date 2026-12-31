//! Objects of Python code's classes inside expressions.
//!
//! An object of a class derived from `Expr`, `Function`, `Symbol`, ... is an
//! [`Instance`]. In an expression it is a node of the class of SymPy that it
//! derives from, which names the instance ([`PythonObject`]). The engine
//! treats it as any node of that class; what the Python class defines is
//! asked first, through the hooks of [`super::super::areas`].

use rsympy_num::HashMap;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr, PythonObject, SymbolExtra, WildProperty};
use crate::facts::{Fact, Kb};
use crate::functions::{self, FunctionClass, Head, Hints, Nargs};
use crate::generated::{ALL_FACTS, ClassId as C};
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, Args};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Obj, PrinterObj};
use crate::printing::latex::LatexPrinter;
use crate::printing::str::StrPrinter;
use crate::relational::CmpOp;

use super::classes::{self, PyClass};
use super::{derived, predicates};

pub(in crate::parsing) const LATEX_PRINTER: &str = "sympy.printing.latex.LatexPrinter";

thread_local! {
    /// The instances that nodes name, by [`Instance::id`].
    static NAMED: RefCell<HashMap<u64, Rc<Instance>>> = RefCell::default();
    /// The functions among the `properties` of a `Wild`, by their address.
    static PROPERTIES: RefCell<HashMap<u64, (Obj, WildProperty)>> = RefCell::default();
    /// The functions among the attributes of expressions, by their address.
    static FUNCTIONS: RefCell<HashMap<u64, Obj>> = RefCell::default();
    /// Whether an expression holds an object of a class derived from
    /// `Integer`: see [`number_node`].
    static NUMBERS: Cell<bool> = const { Cell::new(false) };
    /// The objects and the names of their methods that [`inherited`] calls.
    static PASSED: RefCell<Vec<(u64, String)>> = const { RefCell::new(Vec::new()) };
    /// What `_hashable_content` of Python code gave for each class: see
    /// [`content`].
    static CONTENTS: RefCell<HashMap<u64, Vec<Vec<Obj>>>> = RefCell::default();
}

/// Lets go of the objects of the expressions made so far.
pub(in crate::parsing) fn forget() {
    NUMBERS.set(false);
    let contents = CONTENTS.with(|t| std::mem::take(&mut *t.borrow_mut()));
    drop(contents);
    predicates::forget();
    let named = NAMED.with(|t| std::mem::take(&mut *t.borrow_mut()));
    drop(named);
    let properties = PROPERTIES.with(|t| std::mem::take(&mut *t.borrow_mut()));
    drop(properties);
    let functions = FUNCTIONS.with(|t| std::mem::take(&mut *t.borrow_mut()));
    drop(functions);
    crate::parsing::routes::forget_patterns();
}

/// Keeps a function that an expression has as an attribute.
pub(crate) fn keep(f: &Obj) -> u64 {
    let Obj::Lambda(function) = f else {
        not_ported("an attribute that is no function of Python code");
    };
    let at = Rc::as_ptr(function) as *const u8 as u64;
    FUNCTIONS.with(|t| t.borrow_mut().insert(at, f.clone()));
    at
}

/// The function that [`keep`] was given.
pub(crate) fn kept(at: u64) -> Obj {
    let f = FUNCTIONS.with(|t| t.borrow().get(&at).cloned());
    f.unwrap_or_else(|| not_ported("a function of Python code after its test"))
}

/// The function `f` of Python code as a property of a `Wild`.
pub(crate) fn property(f: &Obj) -> WildProperty {
    let Obj::Lambda(function) = f else {
        not_ported("a Wild with a property that is no function of the test's code");
    };
    let at = Rc::as_ptr(function) as *const u8 as u64;
    let call = move |e: &Expr| {
        let f = PROPERTIES.with(|t| t.borrow().get(&at).map(|(f, _)| f.clone()));
        let f = f.unwrap_or_else(|| not_ported("a function of Python code after its test"));
        eval::call(&f, vec![Obj::Expr(e.clone())], vec![]).truthy()
    };
    PROPERTIES.with(|t| {
        let mut t = t.borrow_mut();
        let made = || (f.clone(), WildProperty::new(&format!("{at}"), call));
        t.entry(at).or_insert_with(made).1.clone()
    })
}

/// The function that [`property`] was given.
pub(crate) fn property_function(p: &WildProperty) -> Option<Obj> {
    let at = p.name().parse().ok()?;
    PROPERTIES.with(|t| t.borrow().get(&at).map(|(f, _)| f.clone()))
}

thread_local! {
    /// `Basic._constructor_postprocessor_mapping`, once Python code asks for
    /// it. (What is there from SymPy is in `postprocess.rs`.)
    static POSTPROCESSORS: RefCell<Option<Obj>> = const { RefCell::new(None) };
}

pub(super) fn postprocessors() -> Obj {
    POSTPROCESSORS.with_borrow_mut(|p| p.get_or_insert_with(|| eval::new_dict(vec![])).clone())
}

pub(super) fn forget_postprocessors() {
    POSTPROCESSORS.take();
}

pub(super) fn postprocess(e: Expr) -> Expr {
    let Some(Obj::Dict(mapping)) = POSTPROCESSORS.with_borrow(Clone::clone) else {
        return e;
    };
    let mut functions: Vec<Obj> = vec![];
    for a in e.args().iter().filter(|a| a.python().is_some()) {
        let Some(c) = object(a).as_ref().and_then(classes::class_of) else {
            continue;
        };
        for class in classes::mro(&c) {
            for (_, by_name) in mapping
                .borrow()
                .iter()
                .filter(|(k, _)| classes::same_class(k, &class))
            {
                let Obj::Dict(by_name) = by_name else {
                    continue;
                };
                for (_, new) in by_name
                    .borrow()
                    .iter()
                    .filter(|(n, _)| matches!(n, Obj::Str(n) if **n == *e.class_name()))
                {
                    for f in crate::parsing::dispatch::iterate(new) {
                        if !functions.iter().any(|g| eval::py_eq(g, &f)) {
                            functions.push(f);
                        }
                    }
                }
            }
        }
    }
    functions.iter().fold(e, |e, f| {
        eval::sympify_expr(&eval::call(f, vec![Obj::Expr(e)], vec![]))
    })
}

/// The Python object that a node stands for.
pub(crate) fn object(e: &Expr) -> Option<Obj> {
    let id = e.python()?.object;
    let i = NAMED.with(|t| t.borrow().get(&id).cloned());
    match i {
        Some(i) => Some(Obj::Inst(i)),
        None => not_ported("an object of Python code after its test"),
    }
}

/// `o`, as the Python object if it is a node that stands for one.
pub(crate) fn plain(o: &Obj) -> Option<Obj> {
    match o {
        Obj::Expr(e) => object(e),
        _ => None,
    }
}

/// The class whose nodes objects of `c` are.
fn node_class(c: &Rc<PyClass>) -> Option<C> {
    c.node_class()
}

/// What [`PyClass::node_class`] keeps.
pub(super) fn class_of_nodes(c: &Rc<PyClass>) -> Option<C> {
    if derived::is_element_expr(c) {
        return Some(C::ExprBase);
    }
    let target = derived::base(c)?;
    Some(match target {
        "sympy.core.basic.Basic" => C::Basic,
        "sympy.core.expr.Expr" => C::ExprBase,
        "sympy.core.function.Function" => C::FunctionBase,
        "sympy.core.function.DefinedFunction" => C::DefinedFunction,
        "sympy.core.symbol.Symbol" => C::Symbol,
        predicates::PREDICATE | predicates::RELATION => C::UndefinedPredicate,
        t => derived::function_class(t)?,
    })
}

/// Whether objects of `c` have nodes.
pub(super) fn has_node(c: &Rc<PyClass>) -> bool {
    node_class(c).is_some()
}

/// The facts among the attributes of the class: `is_real = True`, ...
fn class_facts(c: &Rc<PyClass>, base: C) -> Kb {
    let mut facts: Vec<(Fact, Option<bool>)> = Vec::new();
    for f in ALL_FACTS {
        match classes::own_attribute(c, &format!("is_{}", f.name())) {
            Some(Obj::Bool(b)) => facts.push((f, Some(b))),
            Some(Obj::None) => facts.push((f, None)),
            _ => {}
        }
    }
    let defaults = crate::expr::class_defaults(base);
    if facts.is_empty() {
        return defaults;
    }
    for (f, v) in defaults.items(true) {
        if !facts.iter().any(|(g, _)| *g == f) {
            facts.push((f, v));
        }
    }
    Kb::deduced(&facts)
}

/// The node for an object whose class derives from one of SymPy's that has
/// nodes: `None` for the others.
pub(crate) fn node(o: &Obj) -> Option<Expr> {
    let Obj::Inst(i) = o else {
        return None;
    };
    if i.path() == crate::parsing::objects::TUPLE {
        // (a Tuple of nodes is one)
        let items = i.args().into_iter().map(|x| match x {
            Obj::Expr(e) => Some(e),
            x => node(&x),
        });
        return Some(crate::containers::tuple(items.collect::<Option<_>>()?));
    }
    let c = classes::class_of(o)?;
    node_of(i, &c, node_class(&c)?)
}

/// The node for an object of a class derived from `Integer`, which few
/// operations keep as it is (`Symbol('x')**number`). The engine does not see
/// a number in it, so what can be asked of an expression that holds one is
/// only what [`check_numbers`] lets through.
pub(crate) fn number_node(o: &Obj) -> Option<Expr> {
    let Obj::Inst(i) = o else {
        return None;
    };
    let c = classes::class_of(o)?;
    derived::integer_value(o)?;
    NUMBERS.set(true);
    node_of(i, &c, C::ExprBase)
}

/// Whether there is a [`number_node`].
pub(in crate::parsing) fn any_numbers() -> bool {
    NUMBERS.get()
}

/// Whether `e` holds a [`number_node`].
fn holds_number(e: &Expr) -> bool {
    any_numbers()
        && (e.python().is_some() && object(e).is_some_and(|o| derived::integer_value(&o).is_some())
            || e.args().iter().any(holds_number))
}

/// The args and the class of an expression that holds a [`number_node`] are
/// known, and nothing else.
fn check_numbers(o: &Obj, name: &str) {
    if let Obj::Expr(e) = o
        && !matches!(name, "args" | "func" | "is_Pow" | "is_Add" | "is_Mul")
        && holds_number(e)
    {
        not_ported(format!(
            "{name} of an expression with a number of Python code's class"
        ));
    }
}

/// `-(number - x)`: the sum with each term negated.
pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let Obj::Expr(e) = a else {
        return None;
    };
    if !holds_number(e) {
        return None;
    }
    if !matches!(op, Kind::USub) || !e.is_cls(C::Add) || e.args().len() != 2 {
        not_ported("a unary operator of an expression with a number of Python code's class");
    }
    // (Integer.__neg__ gives a plain one)
    let plain = e.args().iter().map(|x| {
        let number = object_if_python(x).and_then(|o| derived::integer_value(&o));
        match number {
            Some(n) => Expr::integer(n),
            None if holds_number(x) => not_ported("a term with a number of Python code's class"),
            None => x.clone(),
        }
    });
    let sum = crate::construct::raw(C::Add, plain.collect());
    Some(eval::unary(op, &Obj::Expr(sum)))
}

fn object_if_python(e: &Expr) -> Option<Obj> {
    e.python().and_then(|_| object(e))
}

/// `a op b` where one is an object of a class derived from `Integer` that
/// the result keeps: a power, or `number - x`.
pub(super) fn held_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let symbol = |o: &Obj| match o {
        Obj::Expr(e) if e.is_cls(C::Symbol) && e.python().is_none() => {
            // (what `Pow` and `Integer._eval_power` look at)
            let plain = e.is_commutative() == Some(true)
                && e.is_integer().is_none()
                && e.is_even().is_none();
            plain.then(|| e.clone())
        }
        _ => None,
    };
    let e = match op {
        Kind::Pow => match (symbol(a), symbol(b)) {
            (Some(x), None) => crate::construct::raw(C::Pow, vec![x, number_node(b)?]),
            (None, Some(x)) => crate::construct::raw(C::Pow, vec![number_node(a)?, x]),
            _ => return None,
        },
        Kind::Sub => {
            let term = symbol(b)?;
            let term = crate::ops::neg(&term);
            crate::construct::raw(C::Add, vec![number_node(a)?, term])
        }
        _ => return None,
    };
    Some(Obj::Expr(e))
}

/// A number for what `_hashable_content` gives, if Python code defines it:
/// the same for equal ones.
fn content(i: &Rc<Instance>, c: &Rc<PyClass>) -> u64 {
    if classes::own_attribute(c, "_hashable_content").is_none() {
        return 0;
    }
    let class = Rc::as_ptr(c) as *const u8 as u64;
    let v = derived::own_content(c, &Obj::Inst(i.clone())).unwrap_or_default();
    let known = CONTENTS.with(|t| t.borrow().get(&class).cloned().unwrap_or_default());
    let same =
        |x: &Vec<Obj>| x.len() == v.len() && x.iter().zip(&v).all(|(a, b)| eval::py_eq(a, b));
    let at = known.iter().position(same).unwrap_or_else(|| {
        CONTENTS.with(|t| t.borrow_mut().entry(class).or_default().push(v.clone()));
        known.len()
    });
    at as u64 + 1
}

fn node_of(i: &Rc<Instance>, c: &Rc<PyClass>, cls: C) -> Option<Expr> {
    NAMED.with(|t| {
        t.borrow_mut().entry(i.id).or_insert_with(|| i.clone());
    });
    let names = PythonObject {
        name: c.current_name(),
        class: Rc::as_ptr(c) as *const u8 as u64,
        object: i.id,
        base: cls,
        content: content(i, c),
    };
    let kb = class_facts(c, cls);
    if cls == C::Symbol {
        let Obj::Str(name) = i.get("name") else {
            not_ported("a Symbol whose name is no str");
        };
        let mut given = Vec::new();
        if let Obj::Dict(d) = i.get("_assumptions_orig") {
            for (k, v) in d.borrow().iter() {
                match (k, v) {
                    (Obj::Str(k), Obj::Bool(v)) => given.push((k.to_string(), *v)),
                    _ => not_ported("an assumption that is no bool"),
                }
            }
        }
        return Some(crate::symbol::python_symbol(
            &name,
            &given,
            SymbolExtra::Python(names),
            kb,
        ));
    }
    let args = i.args().iter().map(eval::sympify_expr).collect();
    Some(Expr::make_with_kb(
        cls,
        Data::Python(Arc::new(names)),
        args,
        kb,
    ))
}

/// A class derived from `Function`, as `e.func` and `f.inverse()` give it.
pub(in crate::parsing) fn function_class(o: &Obj) -> Option<FunctionClass> {
    let Obj::Run(p) = o else {
        return None;
    };
    let c = p.class()?;
    let base = node_class(c)?;
    let function = crate::generated::CLASSES[base as usize].tags;
    if function >> crate::generated::Tag::Application as u8 & 1 == 0 {
        return None;
    }
    // (an object that only has the class)
    let i = Instance::of(o.clone(), Obj::tuple(vec![]), vec![]);
    NAMED.with(|t| t.borrow_mut().insert(i.id, i.clone()));
    Some(FunctionClass::Python(Arc::new(PythonObject {
        name: c.current_name(),
        class: Rc::as_ptr(c) as *const u8 as u64,
        object: i.id,
        base,
        content: 0,
    })))
}

/// `cls.is_real` and the like for a class derived from `Basic`, if its
/// attributes decide that.
pub(super) fn class_fact(c: &Rc<PyClass>, name: &str) -> Option<Obj> {
    let name = name.strip_prefix("is_")?;
    let kb = class_facts(c, node_class(c)?);
    let (_, v) = (kb.items(true).into_iter()).find(|(f, _)| f.name() == name)?;
    Some(v.map_or(Obj::None, Obj::Bool))
}

/// The class itself.
pub(in crate::parsing) fn class_of_function(p: &PythonObject) -> Obj {
    classes::object(&p.python_class())
}

/// What the class of the node defines in Python code under this name.
pub(crate) fn has_own(e: &Expr, name: &str) -> bool {
    e.python().is_some_and(|p| !is_passed(p, name))
        && object(e)
            .and_then(|o| classes::class_of(&o))
            .is_some_and(|c| classes::own_attribute(&c, name).is_some())
}

/// Whether [`inherited`] looks past what Python code defines as `name`.
fn is_passed(p: &PythonObject, name: &str) -> bool {
    PASSED.with(|t| {
        t.borrow()
            .iter()
            .any(|(id, n)| *id == p.object && n == name)
    })
}

/// What `f` makes of the node of the object, which has none of Python code's
/// `name` for so long: `super().name`.
pub(super) fn inherited(me: &Obj, name: &str, f: impl FnOnce(&Obj) -> Obj) -> Obj {
    if let ("_hashable_content", Obj::Inst(i)) = (name, me) {
        if classes::class_of(me).and_then(|c| node_class(&c)) == Some(C::Symbol) {
            not_ported("Symbol._hashable_content");
        }
        return Obj::tuple(i.args());
    }
    struct Passed;
    impl Drop for Passed {
        fn drop(&mut self) {
            PASSED.with(|t| t.borrow_mut().pop());
        }
    }
    let e = node(me).expect("asked before");
    let id = e.python().expect("a node of a Python object").object;
    PASSED.with(|t| t.borrow_mut().push((id, name.to_string())));
    let _passed = Passed;
    let v = f(&Obj::Expr(e));
    plain(&v).unwrap_or(v)
}

/// The attribute `name` that Python code gives the class of the node.
pub(crate) fn own_value(e: &Expr, name: &str) -> Option<Obj> {
    if is_passed(e.python()?, name) {
        return None;
    }
    classes::own_attribute(&classes::class_of(&object(e)?)?, name)
}

/// `e.name(*args)`, if Python code defines it for the class of the node.
pub(in crate::parsing) fn own_call(e: &Expr, name: &str, args: Vec<Obj>) -> Option<Obj> {
    if !has_own(e, name) {
        return None;
    }
    let o = object(e)?;
    let f = classes::attribute(&o, name)?;
    Some(match f.callable() {
        true => eval::call(&f, args, vec![]),
        false => f,
    })
}

/// `e.name(*args, **kwargs)`, which Python code defines and gives an
/// expression.
pub(crate) fn own_method(e: &Expr, name: &str, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Expr {
    let f = object(e).and_then(|o| classes::attribute(&o, name));
    eval::sympify_expr(&eval::call(&f.expect("asked before"), args, kw))
}

/// The same for a method that gives an expression or `None`.
pub(crate) fn own_expr(e: &Expr, name: &str, args: Vec<Obj>) -> Option<Option<Expr>> {
    own_call(e, name, args).map(|v| match v {
        Obj::None => None,
        v => Some(eval::sympify_expr(&v)),
    })
}

/// `type(e)(*args)`.
pub(crate) fn rebuild(e: &Expr, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
    let o = object(e).expect("a node of a Python object");
    let class = classes::object(&classes::class_of(&o).expect("it has a class"));
    let args = args.into_iter().map(Obj::Expr).collect();
    let kw = evaluate.map(|v| ("evaluate".to_string(), Obj::Bool(v)));
    eval::sympify_expr(&eval::call(&class, args, kw.into_iter().collect()))
}

/// A class that Python code derives from `Function` or one of the functions.
impl Head for PythonObject {
    fn class_id(&self) -> C {
        self.base
    }

    fn name(&self) -> &str {
        &self.name
    }

    fn class_nargs(&self) -> Option<Vec<i64>> {
        derived::nargs(&self.python_class())
    }

    fn instance_nargs(&self) -> Nargs {
        self.nargs()
    }

    fn class_key(&self) -> (i32, i32, String) {
        functions::application::function_class_key(&self.name, &self.nargs())
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        let args = args.into_iter().map(Obj::Expr).collect();
        let kw = evaluate.map(|v| ("evaluate".to_string(), Obj::Bool(v)));
        let class = classes::object(&self.python_class());
        eval::sympify_expr(&eval::call(&class, args, kw.into_iter().collect()))
    }

    fn raw(&self, args: Vec<Expr>) -> Expr {
        self.new(args, Some(false))
    }

    fn is_instance(&self, e: &Expr) -> bool {
        e.python().is_some_and(|p| p == self)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match own_call(e, &format!("_eval_is_{}", fact.name()), vec![]) {
            Some(Obj::Bool(b)) => Some(b),
            Some(_) => None,
            None if self.is_plain_function() => functions::default_eval_is(e, fact),
            None => functions::head(self.base).eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let i = Obj::Int((argindex as i64).into());
        match own_expr(e, "fdiff", vec![i]) {
            Some(Some(v)) => v,
            Some(None) => not_ported("an fdiff that returns None"),
            None if self.is_plain_function() => functions::default_fdiff(self, e, argindex),
            None => functions::head(self.base).fdiff(e, argindex),
        }
    }

    fn inverse(&self, e: &Expr, argindex: usize) -> FunctionClass {
        let i = Obj::Int((argindex as i64).into());
        match own_call(e, "inverse", vec![i]) {
            Some(f) => crate::parsing::routes_core::function_class(&f)
                .unwrap_or_else(|| not_ported("an inverse that is no function class")),
            None if self.is_plain_function() => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'inverse'", self.name),
            ),
            None => functions::head(self.base).inverse(e, argindex),
        }
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        if !has_own(e, "as_real_imag") {
            return match self.is_plain_function() {
                true => crate::complexparts::expr_as_real_imag(e, hints),
                false => functions::head(self.base).as_real_imag(e, deep, hints),
            };
        }
        let args = vec![Obj::Bool(deep)];
        let v = crate::parsing::areas::overridden(e, "as_real_imag", args, hints)?;
        match v {
            Obj::Tuple(t) if t.len() == 2 => {
                Some((eval::sympify_expr(&t[0]), eval::sympify_expr(&t[1])))
            }
            _ => not_ported("an as_real_imag that gives no pair"),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        match own_expr(e, "_eval_evalf", vec![Obj::Int(prec.into())]) {
            Some(v) => v,
            // (no function of mpmath has the name, and there is no `_imp_`)
            None if self.is_plain_function() => None,
            None => functions::head(self.base).eval_evalf(e, prec),
        }
    }
}

impl PythonObject {
    fn python_class(&self) -> Rc<PyClass> {
        let i = NAMED.with(|t| t.borrow().get(&self.object).cloned());
        i.and_then(|i| classes::class_of(&Obj::Inst(i)))
            .unwrap_or_else(|| not_ported("an object of Python code after its test"))
    }

    /// Whether it derives from `Function` itself.
    fn is_plain_function(&self) -> bool {
        matches!(self.base, C::FunctionBase | C::DefinedFunction)
    }
}

// ---------------------------------------------------------------------------
// hooks

/// `o.name` for a node: only what Python code defines; the rest is the
/// engine's.
fn own_of(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = o else {
        return None;
    };
    e.python()?;
    let me = object(e)?;
    let own = has_own(e, name) || matches!(name, "func" | "__class__");
    own.then(|| classes::attribute(&me, name)).flatten()
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    check_numbers(o, name);
    own_of(o, name).or_else(|| classes::attribute(o, name))
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if let Some(v) = crate::parsing::routes_galois::native_method(o, name, &args) {
        return Ok(v);
    }
    check_numbers(o, name);
    match own_of(o, name) {
        Some(f) => Ok(eval::call(&f, args.pos, args.kw)),
        None if let Obj::Expr(p) = o
            && let Some(v) = predicates::own_method(p, name, &args) =>
        {
            Ok(v)
        }
        None => classes::method(o, name, args),
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let number = |o: &Obj| match o {
        Obj::Expr(e) if NUMBERS.get() => object_if_python(e),
        o => Some(o.clone()),
    };
    let number = |o: &Obj| number(o).as_ref().and_then(derived::integer_value);
    match (number(a), number(b), a, b) {
        (None, None, ..) => {}
        (Some(x), Some(y), ..) => return Some(x == y),
        // Integer.__eq__
        (Some(x), None, _, other) | (None, Some(x), other, _) => match other {
            Obj::Int(y) => return Some(x == *y),
            Obj::Expr(e) if e.is_Integer() => return Some(*e == Expr::integer(x)),
            Obj::Expr(e) if e.is_cls(C::Symbol) && e.python().is_none() => return Some(false),
            _ => {}
        },
    }
    let own = |o: &Obj| match o {
        Obj::Expr(e) if has_own(e, "__eq__") => object(e),
        _ => None,
    };
    if let (Some(x), Some(y)) = (as_node(a), as_node(b))
        && (x.python().is_some() || y.python().is_some())
        && !["__eq__", "_hashable_content"]
            .iter()
            .any(|n| has_own(&x, n) || has_own(&y, n))
    {
        return Some(x == y);
    }
    let (x, y) = (own(a), own(b));
    classes::eq(x.as_ref().unwrap_or(a), y.as_ref().unwrap_or(b))
}

/// The expression that `o` is, or is a node of.
fn as_node(o: &Obj) -> Option<Expr> {
    match o {
        Obj::Expr(e) => Some(e.clone()),
        o => node(o),
    }
}

/// Both operands with the nodes for the objects, if there is one and the
/// classes define none of `names`.
fn as_nodes(a: &Obj, b: &Obj, names: &[&str]) -> Option<(Obj, Obj)> {
    // (an object of a class that is no SymPy's has operators of its own)
    let other = |o: &Obj| classes::class_of(o).is_some_and(|c| node_class(&c).is_none());
    if other(a) || other(b) {
        return None;
    }
    let (x, y) = (node(a), node(b));
    let defines =
        |e: &Option<Expr>| (e.as_ref()).is_some_and(|e| names.iter().any(|n| has_own(e, n)));
    let foreign = |o: &Obj, e: &Option<Expr>| e.is_none() && classes::class_of(o).is_some();
    if x.is_none() && y.is_none() || defines(&x) || defines(&y) || foreign(a, &x) || foreign(b, &y)
    {
        return None;
    }
    let x = x.map_or_else(|| a.clone(), Obj::Expr);
    let y = y.map_or_else(|| b.clone(), Obj::Expr);
    Some((x, y))
}

/// `a op b` between nodes, whose classes leave the operator to `Expr`.
pub(in crate::parsing) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (left, right) = classes::special_names(op);
    let (x, y) = as_nodes(a, b, &[left, right, "_op_priority"])?;
    Some(eval::binop(op, &x, &y))
}

/// `a < b` and the others, likewise.
pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = as_nodes(a, b, &["__lt__", "__le__", "__gt__", "__ge__"])?;
    Some(eval::order(op, &x, &y))
}

/// The str that an object of a class derived from `str` is.
fn text_of(o: &Obj) -> Option<Obj> {
    let Obj::Inst(i) = o else { return None };
    match i.base() {
        s @ Obj::Str(_) if classes::class_of(o).is_some() => Some(s),
        _ => None,
    }
}

/// The functions of `builtins` that look at the object itself get it; the
/// functions of SymPy get the node.
pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let args = match super::warns::call(target, args) {
        Err(args) => args,
        done => return done,
    };
    match target {
        "sympy.assumptions.ask.register_handler" => return Ok(predicates::register_handler(args)),
        "sympy.assumptions.ask.remove_handler" => return Ok(predicates::remove_handler(args)),
        _ => {}
    }
    if let ("builtins.type", [o]) = (target, args.pos.as_slice())
        && let Some(c) = plain(o).and_then(|o| classes::class_of(&o))
    {
        return Ok(classes::object(&c));
    }
    let to_object = target.starts_with("builtins.");
    if !to_object {
        args.pos.iter().for_each(|o| check_numbers(o, target));
    }
    let change = |o: &Obj| match to_object {
        true => plain(o),
        false => node(o).map(Obj::Expr).or_else(|| text_of(o)),
    };
    if !args.pos.iter().any(|o| change(o).is_some()) {
        return super::methods::call(target, args);
    }
    if !to_object && let Some(v) = derived::call(target, &args) {
        return Ok(v);
    }
    let changed = Args {
        name: args.name.clone(),
        pos: args
            .pos
            .iter()
            .map(|o| change(o).unwrap_or_else(|| o.clone()))
            .collect(),
        kw: args.kw.clone(),
    };
    match super::methods::call(target, changed) {
        Err(_) if to_object => Err(args),
        v => v,
    }
}

thread_local! {
    /// The `LatexPrinter`s that a `_latex` method has at the moment.
    static LATEX: RefCell<Vec<LatexPrinter>> = RefCell::default();
}

/// `printer._print(e)` where Python code has the method `_latex`.
pub(super) fn latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if !has_own(e, "_latex") {
        return None;
    }
    LATEX.with(|t| t.borrow_mut().push(p.clone()));
    // (without settings: `latex_printed` answers for it)
    let printer = Obj::Printer(PrinterObj::new(LATEX_PRINTER, None));
    let kw = exp.map(|t| ("exp".to_string(), Obj::str(t)));
    let v = crate::error::catch(|| {
        let f = object(e).and_then(|o| classes::attribute(&o, "_latex"));
        f.map(|f| eval::call(&f, vec![printer], kw.into_iter().collect()))
    });
    LATEX.with(|t| t.borrow_mut().pop());
    match v {
        Ok(Some(Obj::Str(t))) => Some(t.to_string()),
        Ok(_) => not_ported("a _latex that returns no str"),
        Err(e) => crate::error::reraise(e),
    }
}

/// `printer._print(o)` of the printer that [`latex`] gave a method.
pub(in crate::parsing) fn latex_printed(name: &str, args: &Args) -> Obj {
    let p = LATEX.with(|t| t.borrow().last().cloned());
    let e = match args.pos.as_slice() {
        [Obj::Expr(e)] if args.kw.is_empty() => Some(e.clone()),
        [o] if args.kw.is_empty() => node(o),
        _ => None,
    };
    match (p, name, e) {
        (Some(p), "_print", Some(e)) => Obj::str(&p.print(&e)),
        (Some(p), "doprint", Some(e)) => Obj::str(&p.doprint(&e)),
        _ => not_ported(format!("{name} of a LatexPrinter with these arguments")),
    }
}

/// `printer._print(e)` where Python code has the method.
pub(super) fn sympystr(_: &StrPrinter, e: &Expr) -> Option<String> {
    let o = object(e)?;
    derived::print("sympy.printing.str.StrPrinter", "_sympystr", &o)
}
