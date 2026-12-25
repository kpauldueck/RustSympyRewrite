//! `sympy.codegen.ast`: the nodes of a program's syntax tree.
//!
//! A [`token`] (SymPy's `Token` and its subclasses) is a node whose args are
//! the values of its `_fields`, in order. The exception is `String`, an atom
//! that holds its text. A `CodeBlock`'s `left_hand_sides` and
//! `right_hand_sides` are read off its args.
//!
//! The constructors process what they are given (`_construct_<field>`), which
//! may be a Python string or list, so they take [`Obj`]s.

use std::sync::Arc;

use rsympy_num::Int;

use super::generated_tokens::{Field, TOKENS, TokenInfo};
use crate::construct;
use crate::containers;
use crate::error::{ErrorKind, needs_set_order, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions;
use crate::generated::{CLASSES, ClassId as C, Flag, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, sympify_expr, sympify_strict, type_error};
use crate::parsing::pyobj::Obj as PyObj;

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// The class attributes of a `Token`.
pub(crate) fn info(cls: C) -> &'static TokenInfo {
    TOKENS
        .iter()
        .find(|t| t.cls == cls)
        .unwrap_or_else(|| panic!("{} is no Token", CLASSES[cls as usize].name))
}

/// Whether `cls` is a subclass of `sympy.codegen.ast.Token`.
pub(crate) fn is_token_class(cls: C) -> bool {
    CLASSES[cls as usize].tags >> Tag::Token as u8 & 1 == 1
}

/// Whether `e` is a `String`, `QuotedString` or `Comment`.
pub fn is_string(e: &Expr) -> bool {
    matches!(e.cls(), C::StringToken | C::QuotedString | C::Comment)
}

/// `cls(text)` for a `String` class.
pub fn string_node(cls: C, text: &str) -> Expr {
    Expr::make(cls, Data::Str(Arc::from(text)), vec![])
}

/// `String(text)`.
pub fn string(text: &str) -> Expr {
    string_node(C::StringToken, text)
}

/// `NoneToken()`.
pub fn none() -> Expr {
    construct::raw(C::NoneToken, vec![])
}

/// `obj == None`, which holds for `NoneToken()` too.
fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None) || matches!(o, Obj::Expr(e) if e.is_cls(C::NoneToken))
}

/// `getattr(e, name)` for a name in `_fields`.
pub fn field<'a>(e: &'a Expr, name: &str) -> Option<&'a Expr> {
    if !is_token_class(e.cls()) || is_string(e) {
        return None;
    }
    let i = info(e.cls()).fields.iter().position(|f| f.name == name)?;
    e.args().get(i)
}

/// [`field`] of a class that has it.
pub(crate) fn get<'a>(e: &'a Expr, name: &str) -> &'a Expr {
    field(e, name).unwrap_or_else(|| panic!("{} has no field {name}", e.class_name()))
}

/// `e.text` of a `String`.
pub fn text(e: &Expr) -> &str {
    match e.data() {
        Data::Str(t) if is_string(e) => t,
        _ => panic!("a {} has no text", e.class_name()),
    }
}

/// `cls.defaults[field.name]`.
pub(crate) fn default(f: &Field) -> Option<Expr> {
    f.default.map(crate::testing::parse)
}

/// `Type(name)`: a class of one field, a `String`.
fn named(cls: C, name: &str) -> Expr {
    construct::raw(cls, vec![string(name)])
}

/// `real`.
pub fn real() -> Expr {
    named(C::FloatBaseType, "real")
}

/// `integer`.
pub fn integer() -> Expr {
    named(C::IntBaseType, "integer")
}

/// `complex_`.
pub fn complex_() -> Expr {
    named(C::ComplexBaseType, "complex")
}

/// `bool_`.
pub fn bool_() -> Expr {
    named(C::TypeToken, "bool")
}

/// `untyped`.
pub fn untyped() -> Expr {
    named(C::TypeToken, "untyped")
}

/// `Attribute(name)`.
pub fn attribute(name: &str, parameters: Vec<Expr>) -> Expr {
    construct::raw(
        C::Attribute,
        vec![string(name), containers::tuple(parameters)],
    )
}

// ---------------------------------------------------------------------------
// construction

/// `list(o)`.
pub(crate) fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Str(t) => t.chars().map(|c| Obj::str(&c.to_string())).collect(),
        Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => {
            type_error(format!("'{}' object is not iterable", eval::type_name(o)))
        }
        // (the order of a larger one is Python's)
        Obj::Set(v) | Obj::FrozenSet(v) => {
            if v.len() > 1 {
                needs_set_order("the order of a set in a node");
            }
            v.to_vec()
        }
        o => dispatch::iterate(o),
    }
}

/// `Tuple(*args)`.
fn tuple_of(args: &[Obj]) -> Expr {
    containers::tuple(args.iter().map(sympify_expr).collect())
}

/// `_mk_Tuple(args)`.
pub(crate) fn mk_tuple(args: &Obj) -> Expr {
    let args = items(args).iter().map(printable).collect();
    containers::tuple(args)
}

/// `String(arg) if isinstance(arg, str) else sympify(arg)`.
pub(crate) fn printable(arg: &Obj) -> Expr {
    match arg {
        Obj::Str(t) => string(t),
        o => sympify_expr(o),
    }
}

/// `CodeBlock(*args)` for any objects: `Basic.__new__` takes them as they
/// are.
fn code_block_of(args: &[Obj]) -> Expr {
    code_block(args.iter().map(|o| basic(o, "a CodeBlock")).collect())
}

/// An object a node can hold without processing.
fn basic(o: &Obj, what: &str) -> Expr {
    match o {
        Obj::Expr(e) => e.clone(),
        o => not_ported(format!("{what} that holds a {}", eval::type_name(o))),
    }
}

/// `itr if isinstance(itr, CodeBlock) else CodeBlock(*itr)`.
fn body(itr: &Obj) -> Expr {
    match itr {
        Obj::Expr(e) if e.is_cls(C::CodeBlock) => e.clone(),
        o => code_block_of(&items(o)),
    }
}

/// `iterable(o)` of `sympy.utilities.iterables`: not for strings, dicts and
/// sets of assumptions.
pub(crate) fn iterable(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_) | Obj::List(_) | Obj::Set(_) => true,
        // (exclude=(str, dict, NotIterable))
        Obj::Expr(e) => match e.cls() {
            C::Tuple | C::CodegenList | C::PyList | C::CodeBlock | C::FiniteSet | C::Range => true,
            // (these define neither __iter__ nor __getitem__)
            _ if e.is_a(Tag::CodegenAST) && !e.is_cls(C::Pointer) => false,
            _ if e.is_a(Tag::Expr) && !e.is_cls(C::IndexedBase) => false,
            _ => not_ported(format!("iterable() of a {}", e.class_name())),
        },
        Obj::Entry(_) => not_ported("iterable() of this object"),
        _ => false,
    }
}

/// `cls._construct(attr, arg)`.
fn construct_field(f: &Field, arg: &Obj) -> Expr {
    if is_none(arg) {
        return default(f).unwrap_or_else(none);
    }
    if let Obj::Expr(e) = arg
        && e.is_cls(C::Dummy)
    {
        return e.clone(); // SymPy's replace uses Dummy instances
    }
    let class = |cls: C| new_token(cls, vec![arg.clone()], vec![]);
    match f.construct {
        "" => basic(arg, "a Token"),
        "sympify" => sympify_expr(arg),
        "_sympify" | "While._construct_condition" => sympify_strict(arg),
        "_mk_Tuple" => mk_tuple(arg),
        "sympy.core.numbers.Integer" => python_call("sympy.core.numbers.Integer", arg),
        "sympy.codegen.ast.String" => class(C::StringToken),
        "sympy.codegen.ast.QuotedString" => class(C::QuotedString),
        "sympy.codegen.ast.Stream" => class(C::StreamToken),
        "sympy.codegen.ast.Type" => class(C::TypeToken),
        "sympy.codegen.ast.Variable" => class(C::Variable),
        "sympy.codegen.cnodes.Label" => class(C::Label),
        "For._construct_body"
        | "While._construct_body"
        | "Scope._construct_body"
        | "Label._construct_body"
        | "FunctionDefinition._construct_body"
        | "Subroutine._construct_body" => body(arg),
        "Program._construct_body" | "Do._construct_body" | "Module._construct_definitions" => {
            code_block_of(&items(arg))
        }
        "For._construct_iterable" => {
            if !iterable(arg) {
                type_error("iterable must be an iterable");
            }
            match arg {
                Obj::List(l) => sympify_strict(&Obj::tuple(l.borrow().clone())),
                o => sympify_strict(o),
            }
        }
        "Element._construct_indices"
        | "Element._construct_strides"
        | "FunctionCall._construct_function_args" => tuple_of(&items(arg)),
        "FunctionPrototype._construct_parameters" => {
            let var = |o: &Obj| match o {
                Obj::Expr(e) if e.is_cls(C::Declaration) => e.arg(0).clone(),
                Obj::Expr(e) if is_variable(e) => e.clone(),
                o => deduced(C::Variable, o, None, None, true),
            };
            containers::tuple(items(arg).iter().map(var).collect())
        }
        "Subroutine._construct_parameters" => containers::tuple(
            items(arg)
                .iter()
                .map(|o| deduced(C::Variable, o, None, None, true))
                .collect(),
        ),
        "struct._construct_declarations" => containers::tuple(
            items(arg)
                .iter()
                .map(|o| new_token(C::Declaration, vec![o.clone()], vec![]))
                .collect(),
        ),
        "Module._construct_declarations" => {
            let args = items(arg).into_iter().map(|o| match o {
                Obj::Str(t) => Obj::Expr(Expr::make(C::Str, Data::Str(Arc::from(&*t)), vec![])),
                o => o,
            });
            code_block_of(&args.collect::<Vec<_>>())
        }
        "Do._construct_concurrent" => {
            if arg.truthy() {
                s::true_()
            } else {
                s::false_()
            }
        }
        "_name" => super::fnodes::name_of(arg),
        "use._construct_rename" => {
            containers::tuple(items(arg).iter().map(super::fnodes::use_rename).collect())
        }
        "use._construct_only" => {
            let only = |o: &Obj| match o {
                Obj::Expr(e) if e.is_cls(C::UseRename) => e.clone(),
                o => super::fnodes::name_of(o),
            };
            containers::tuple(items(arg).iter().map(only).collect())
        }
        f => not_ported(f.to_string()),
    }
}

/// `name(arg)` for a class or function of Python or SymPy.
fn python_call(name: &str, arg: &Obj) -> Expr {
    match dispatch::call(&dispatch::object(name, true), vec![arg.clone()], vec![]) {
        Obj::Expr(e) => e,
        o => not_ported(format!("{name}() that gives a {}", eval::type_name(&o))),
    }
}

/// `cls(*args, **kwargs)`: `Token.__new__`.
pub fn new_token(cls: C, args: Vec<Obj>, mut kwargs: Vec<(String, Obj)>) -> Expr {
    let class = &CLASSES[cls as usize];
    // Pass through existing instances when given as sole argument
    if let ([Obj::Expr(e)], true) = (args.as_slice(), kwargs.is_empty())
        && e.is_instance(class.path)
    {
        return e.clone();
    }
    let fields = info(cls).fields;
    if args.len() > fields.len() {
        value_error(format!(
            "Too many arguments ({}), expected at most {}",
            args.len(),
            fields.len()
        ));
    }
    let is_string_class = matches!(cls, C::StringToken | C::QuotedString | C::Comment);
    let mut text = None;
    let mut values = Vec::new();
    let mut put = |f: &Field, arg: &Obj| {
        if !is_string_class {
            values.push(construct_field(f, arg));
            return;
        }
        // String._construct_text
        text = Some(match arg {
            Obj::Str(t) => t.to_string(),
            o if is_none(o) => not_ported("a String without a text"),
            Obj::Expr(e) if e.is_cls(C::Dummy) => not_ported("a String that holds a Dummy"),
            _ => type_error("Argument text is not a string type."),
        });
    };
    for (f, arg) in fields.iter().zip(&args) {
        if kwargs.iter().any(|(k, _)| k == f.name) {
            type_error(format!("Got multiple values for attribute '{}'", f.name));
        }
        put(f, arg);
    }
    for f in &fields[args.len()..] {
        let arg = match kwargs.iter().position(|(k, _)| k == f.name) {
            Some(i) => kwargs.remove(i).1,
            None => Obj::Expr(default(f).unwrap_or_else(|| {
                type_error(format!(
                    "No value for '{}' given and attribute has no default",
                    f.name
                ))
            })),
        };
        put(f, &arg);
    }
    if !kwargs.is_empty() {
        value_error("Unknown keyword arguments");
    }
    match text {
        Some(t) => string_node(cls, &t),
        None => construct::raw(cls, values),
    }
}

/// [`new_token`] with expressions only.
pub fn token(cls: C, args: Vec<Expr>) -> Expr {
    new_token(cls, args.into_iter().map(Obj::Expr).collect(), vec![])
}

/// `e.func(*args)` for the classes of this package that are no functions.
pub(crate) fn rebuild(e: &Expr, args: Vec<Expr>) -> Expr {
    match e.cls() {
        // `String.func` is `lambda: self`
        _ if is_string(e) => {
            if !args.is_empty() {
                type_error("<lambda>() takes 0 positional arguments");
            }
            e.clone()
        }
        C::CodeBlock => code_block(args),
        cls if is_assignment_class(cls) => {
            let [lhs, rhs] = <[Expr; 2]>::try_from(args)
                .unwrap_or_else(|_| type_error("an assignment takes 2 arguments"));
            assignment(cls, &Obj::Expr(lhs), &Obj::Expr(rhs))
        }
        cls => token(cls, args),
    }
}

/// `e.kwargs(exclude)`.
pub(crate) fn kwargs(e: &Expr, exclude: &[&str]) -> Vec<(String, Obj)> {
    if is_string(e) {
        return vec![];
    }
    let fields = info(e.cls()).fields.iter().zip(e.args());
    fields
        .filter(|(f, _)| !exclude.contains(&f.name))
        .map(|(f, v)| (f.name.to_string(), Obj::Expr(v.clone())))
        .collect()
}

// ---------------------------------------------------------------------------
// assignments

/// Whether `cls` is `Assignment` or an `AugmentedAssignment`.
pub(crate) fn is_assignment_class(cls: C) -> bool {
    cls == C::Assignment || binop(cls).is_some()
}

/// `cls.binop` of an `AugmentedAssignment`.
pub fn binop(cls: C) -> Option<&'static str> {
    Some(match cls {
        C::AddAugmentedAssignment => "+",
        C::SubAugmentedAssignment => "-",
        C::MulAugmentedAssignment => "*",
        C::DivAugmentedAssignment => "/",
        C::ModAugmentedAssignment => "%",
        _ => return None,
    })
}

/// `e.op`.
pub fn op(e: &Expr) -> String {
    match binop(e.cls()) {
        Some(b) => format!("{b}="),
        None => ":=".to_string(),
    }
}

/// `cls(lhs, rhs)` for an assignment class.
pub fn assignment(cls: C, lhs: &Obj, rhs: &Obj) -> Expr {
    let (lhs, rhs) = (sympify_strict(lhs), sympify_strict(rhs));
    check_args(&lhs, &rhs);
    construct::raw(cls, vec![lhs, rhs])
}

/// `Assignment(lhs, rhs)`.
pub fn assign(lhs: &Expr, rhs: &Expr) -> Expr {
    assignment(
        C::Assignment,
        &Obj::Expr(lhs.clone()),
        &Obj::Expr(rhs.clone()),
    )
}

/// `AssignmentBase._check_args(lhs, rhs)`.
fn check_args(lhs: &Expr, rhs: &Expr) {
    let assignable = [
        "sympy.core.symbol.Symbol",
        "sympy.matrices.expressions.matexpr.MatrixSymbol",
        "sympy.matrices.expressions.matexpr.MatrixElement",
        "sympy.tensor.indexed.Indexed",
        "sympy.codegen.ast.Element",
        "sympy.codegen.ast.Variable",
        "sympy.tensor.array.expressions.array_expressions.ArrayElement",
    ];
    if !assignable.iter().any(|c| lhs.is_instance(c)) {
        type_error(format!(
            "Cannot assign to lhs of type <class '{}'>.",
            lhs.info().path
        ));
    }
    // Indexed types implement shape, but don't define it until later.
    let shape = |e: &Expr| {
        if e.is_a(Tag::MatrixExpr) {
            return Some(Some(crate::matrices::expressions::shape(e)));
        }
        let has = !e.is_instance("sympy.tensor.indexed.Indexed")
            && crate::parsing::calls::class_has_attribute(e, "shape");
        has.then_some(None)
    };
    match (shape(lhs), shape(rhs)) {
        (Some(_), None) => value_error("Cannot assign a scalar to a matrix."),
        (Some(Some(l)), Some(Some(r))) if l == r => {}
        (Some(Some(_)), Some(Some(_))) => value_error("Dimensions of lhs and rhs do not align."),
        (Some(_), Some(_)) => not_ported("AssignmentBase._check_args: the shape of an array"),
        (None, Some(_)) => value_error("Cannot assign a matrix to a scalar."),
        (None, None) => {}
    }
}

/// `aug_assign(lhs, op, rhs)`.
pub fn aug_assign(lhs: &Obj, op: &str, rhs: &Obj) -> Expr {
    let cls = match op {
        "+" => C::AddAugmentedAssignment,
        "-" => C::SubAugmentedAssignment,
        "*" => C::MulAugmentedAssignment,
        "/" => C::DivAugmentedAssignment,
        "%" => C::ModAugmentedAssignment,
        _ => value_error(format!("Unrecognized operator {op}")),
    };
    assignment(cls, lhs, rhs)
}

// ---------------------------------------------------------------------------
// CodeBlock

/// `CodeBlock(*args)`.
pub fn code_block(args: Vec<Expr>) -> Expr {
    construct::raw(C::CodeBlock, args)
}

/// `block.left_hand_sides` (0) or `block.right_hand_sides` (1).
fn sides(block: &Expr, i: usize) -> Vec<Expr> {
    let assignments = block.args().iter().filter(|a| a.is_cls(C::Assignment));
    assignments.map(|a| a.arg(i).clone()).collect()
}

/// `block.left_hand_sides`.
pub fn left_hand_sides(block: &Expr) -> Expr {
    containers::tuple(sides(block, 0))
}

/// `block.right_hand_sides`.
pub fn right_hand_sides(block: &Expr) -> Expr {
    containers::tuple(sides(block, 1))
}

/// `CodeBlock.free_symbols`.
pub(crate) fn code_block_free_symbols(block: &Expr) -> Vec<Expr> {
    let lhs = sides(block, 0);
    let mut out: Vec<Expr> = Vec::new();
    for x in block.args().iter().flat_map(Expr::free_symbols) {
        if !lhs.contains(&x) && !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

fn not_implemented(msg: &str) -> ! {
    raise(ErrorKind::NotImplementedError, msg)
}

/// `CodeBlock.topological_sort(assignments)`.
pub fn topological_sort(assignments: &[Expr]) -> Expr {
    if !assignments.iter().all(|a| a.is_cls(C::Assignment)) {
        not_implemented("CodeBlock.topological_sort only supports Assignments");
    }
    // (src, dst): dst uses the variable that src assigns
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for (dst, a) in assignments.iter().enumerate() {
        for x in a.arg(1).free_symbols() {
            for (src, b) in assignments.iter().enumerate() {
                if *b.arg(0) == x {
                    edges.push((src, dst));
                }
            }
        }
    }
    // sympy.utilities.iterables.topological_sort, with the order of the
    // assignments as the key
    let mut ready: Vec<usize> = (0..assignments.len())
        .filter(|n| edges.iter().all(|(_, v)| v != n))
        .rev()
        .collect();
    let mut order = Vec::new();
    while let Some(node) = ready.pop() {
        order.push(assignments[node].clone());
        for (u, v) in edges.clone() {
            if u != node {
                continue;
            }
            let at = edges.iter().position(|e| *e == (u, v)).expect("an edge");
            edges.remove(at);
            if edges.iter().all(|e| e.1 != v) {
                let i = ready.iter().position(|s| v > *s).unwrap_or(ready.len());
                ready.insert(i, v);
            }
        }
    }
    if !edges.is_empty() {
        value_error("cycle detected");
    }
    code_block(order)
}

/// `block.cse()`.
pub fn cse(block: &Expr) -> Expr {
    if !block.args().iter().all(|a| a.is_cls(C::Assignment)) {
        not_implemented("CodeBlock.cse only supports Assignments");
    }
    let lhs = sides(block, 0);
    if (0..lhs.len()).any(|i| lhs[..i].contains(&lhs[i])) {
        not_implemented("Duplicate assignments to the same variable are not yet supported");
    }
    // Ensure new symbols for subexpressions do not conflict with existing
    let existing: Vec<Expr> =
        crate::traversal::preorder_traversal(block, crate::traversal::Keys::None)
            .filter(Expr::is_Symbol)
            .collect();
    let symbols = crate::cse::numbered_symbols().filter(move |x| !existing.contains(x));
    let options = crate::cse::CseOptions {
        symbols: Some(Box::new(symbols)),
        ..Default::default()
    };
    let (replacements, reduced) = crate::cse::cse(&sides(block, 1), options);
    let new = replacements.iter().map(|(var, e)| assign(var, e));
    let new = new.chain(lhs.iter().zip(&reduced).map(|(var, e)| assign(var, e)));
    topological_sort(&new.collect::<Vec<_>>())
}

// ---------------------------------------------------------------------------
// types

/// `isinstance(e, Variable)`.
pub fn is_variable(e: &Expr) -> bool {
    matches!(e.cls(), C::Variable | C::Pointer)
}

/// `node.attr_params(looking_for)`.
pub fn attr_params(node: &Expr, looking_for: &str) -> Option<Expr> {
    let attrs = get(node, "attrs");
    let mut found = attrs
        .args()
        .iter()
        .filter(|a| get(a, "name").to_string() == looking_for);
    found.next().map(|a| get(a, "parameters").clone())
}

/// `Type.from_expr(expr)`.
pub fn from_expr(o: &Obj) -> Expr {
    // getattr(expr, 'is_...', False)
    let is = |fact| matches!(o, Obj::Expr(e) if e.is(fact) == Some(true));
    let instance = |f: fn(&Expr) -> bool| matches!(o, Obj::Expr(e) if f(e));
    use crate::facts::Fact;
    // (a class has the properties `is_integer` and so on, which are true)
    if matches!(o, Obj::Entry(e) if !e.target.starts_with("builtins.")) {
        not_ported("Type.from_expr of this object");
    }
    if matches!(o, Obj::Float(_)) || instance(Expr::is_Float) {
        return real();
    }
    // (a bool is an int)
    if matches!(o, Obj::Int(_) | Obj::Bool(_)) || instance(Expr::is_Integer) || is(Fact::Integer) {
        return integer();
    }
    if is(Fact::Real) {
        return real();
    }
    if matches!(o, Obj::Complex(..)) || is(Fact::Complex) {
        return complex_();
    }
    if instance(|e| e.flag(Flag::Relational)) {
        return bool_();
    }
    value_error("Could not deduce type from expr.")
}

fn two_pow(e: &Expr) -> Expr {
    ops::pow(&Expr::integer(Int::from(2_i64)), e)
}

fn one_less(e: &Expr) -> Expr {
    ops::sub(e, &s::one())
}

/// Whether `t` has the attributes of a `FloatType`.
fn is_float_type(t: &Expr) -> bool {
    matches!(t.cls(), C::FloatType | C::ComplexType)
}

/// `t.max_exponent`.
pub fn max_exponent(t: &Expr) -> Expr {
    two_pow(&one_less(get(t, "nexp")))
}

/// `t.min_exponent`.
pub fn min_exponent(t: &Expr) -> Expr {
    ops::sub(&Expr::integer(Int::from(3_i64)), &max_exponent(t))
}

/// `t.max`.
pub fn max(t: &Expr) -> Expr {
    let bits = |t| one_less(get(t, "nbits"));
    match t.cls() {
        C::SignedIntType => one_less(&two_pow(&bits(t))),
        C::UnsignedIntType => one_less(&two_pow(get(t, "nbits"))),
        _ => {
            let n = ops::neg(&ops::add(get(t, "nmant"), &s::one()));
            let m = ops::sub(&s::one(), &two_pow(&n));
            ops::mul(&m, &two_pow(&max_exponent(t)))
        }
    }
}

/// `t.tiny`.
pub fn tiny(t: &Expr) -> Expr {
    two_pow(&one_less(&min_exponent(t)))
}

/// `t.eps`.
pub fn eps(t: &Expr) -> Expr {
    two_pow(&ops::neg(get(t, "nmant")))
}

/// `n*log(2)/log(10)`.
fn digits(n: &Expr) -> Expr {
    let log = |i| functions::call(C::Log, vec![Expr::integer(Int::from(i))]);
    ops::div(&ops::mul(n, &log(2)), &log(10))
}

/// `t.dig`.
pub fn dig(t: &Expr) -> Expr {
    functions::call(C::Floor, vec![digits(get(t, "nmant"))])
}

/// `t.decimal_dig`.
pub fn decimal_dig(t: &Expr) -> Expr {
    let n = digits(&ops::add(get(t, "nmant"), &s::one()));
    functions::call(C::Ceiling, vec![ops::add(&n, &s::one())])
}

/// The attributes of the `Type` classes that are computed.
pub(crate) fn type_attribute(t: &Expr, name: &str) -> Option<Obj> {
    let sized = matches!(t.cls(), C::SignedIntType | C::UnsignedIntType);
    Some(Obj::Expr(match name {
        // (a Python int)
        "min" if t.is_cls(C::UnsignedIntType) => return Some(Obj::Int(Int::from(0))),
        "min" if sized => ops::neg(&two_pow(&one_less(get(t, "nbits")))),
        "max" if sized || is_float_type(t) => max(t),
        _ if !is_float_type(t) => return None,
        "max_exponent" => max_exponent(t),
        "min_exponent" => min_exponent(t),
        "tiny" => tiny(t),
        "eps" => eps(t),
        "dig" => dig(t),
        "decimal_dig" => decimal_dig(t),
        _ => return None,
    }))
}

/// `f(value)` for a one-argument function of SymPy.
fn apply(cls: C, value: &Obj) -> Obj {
    Obj::Expr(functions::call(cls, vec![sympify_expr(value)]))
}

/// `float(n)`, `Float(n)`, `Integer(n)`, `int(n)`.
fn convert(name: &str, value: &Obj) -> Obj {
    dispatch::call(&dispatch::object(name, true), vec![value.clone()], vec![])
}

/// `a <sign> b`.
fn operate(sign: &str, a: &Obj, b: &Obj) -> Obj {
    dispatch::binary(sign, a, b)
}

/// `t.cast_nocheck(value)`.
pub fn cast_nocheck(t: &Expr, value: &Obj) -> Obj {
    match t.cls() {
        C::IntBaseType | C::SizedIntType | C::SignedIntType | C::UnsignedIntType => convert(
            "sympy.core.numbers.Integer",
            &convert("builtins.int", value),
        ),
        C::FloatBaseType => convert("sympy.core.numbers.Float", value),
        C::FloatType => float_cast_nocheck(t, value),
        C::ComplexBaseType | C::ComplexType => {
            let part = |cls| {
                let x = apply(cls, value);
                match t.cls() {
                    C::ComplexType => float_cast_nocheck(t, &x),
                    _ => convert("sympy.core.numbers.Float", &x),
                }
            };
            let (re, im) = (part(C::Re), part(C::Im));
            operate("+", &re, &operate("*", &im, &Obj::Complex(0.0, 1.0)))
        }
        _ => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'cast_nocheck'",
                t.class_name()
            ),
        ),
    }
}

/// `FloatType.cast_nocheck(t, value)`.
fn float_cast_nocheck(t: &Expr, value: &Obj) -> Obj {
    if operate("==", value, &Obj::Expr(s::infinity())).truthy() {
        return Obj::Float(f64::INFINITY);
    }
    if operate("==", value, &Obj::Expr(s::negative_infinity())).truthy() {
        return Obj::Float(f64::NEG_INFINITY);
    }
    let dps = Obj::Expr(decimal_dig(t));
    let x = dispatch::method(
        &Obj::Expr(sympify_expr(value)),
        "evalf",
        vec![dps.clone()],
        vec![],
    );
    let Obj::Expr(x) = x else {
        unreachable!("evalf gives an expression")
    };
    Obj::Expr(crate::parsing::calls::new_float(
        &Obj::str(&x.to_string()),
        Some(dps),
        None,
    ))
}

/// `t._check(value)`.
fn check(t: &Expr, value: &Obj) {
    let less = |a: &Obj, b: &Obj| operate("<", a, b).truthy();
    let more = |a: &Obj, b: &Obj| operate(">", a, b).truthy();
    match t.cls() {
        C::SizedIntType => raise(
            ErrorKind::AttributeError,
            "'_SizedIntType' object has no attribute 'min'",
        ),
        C::SignedIntType | C::UnsignedIntType => {
            if less(value, &type_attribute(t, "min").expect("a sized type")) {
                value_error("Value is too small");
            }
            if more(value, &Obj::Expr(max(t))) {
                value_error("Value is too big");
            }
        }
        C::FloatType => float_check(t, value),
        C::ComplexType => {
            float_check(t, &apply(C::Re, value));
            float_check(t, &apply(C::Im, value));
        }
        _ => {}
    }
}

/// `FloatType._check(t, value)`.
fn float_check(t: &Expr, value: &Obj) {
    let m = max(t);
    // (the messages have the value as "%d")
    let value_error = |message: &str| -> ! {
        if matches!(value, Obj::Float(x) if x.is_infinite()) {
            raise(
                ErrorKind::OverflowError,
                "cannot convert float infinity to integer",
            );
        }
        value_error(message)
    };
    if operate("<", value, &Obj::Expr(ops::neg(&m))).truthy() {
        value_error("Value is too small");
    }
    if operate(">", value, &Obj::Expr(m)).truthy() {
        value_error("Value is too big");
    }
    if operate("<", &convert("builtins.abs", value), &Obj::Expr(tiny(t))).truthy() {
        value_error("Smallest (absolute) value for data type bigger than new value.");
    }
}

/// `t.cast_check(value, rtol, atol)`.
pub fn cast_check(t: &Expr, value: &Obj, rtol: Option<&Obj>, atol: &Obj) -> Obj {
    let val = Obj::Expr(sympify_expr(value));
    let rtol = match rtol {
        Some(r) => r.clone(),
        None if is_float_type(t) => {
            // 2.0*ten**(-exp10)
            let ten = ops::pow(
                &Expr::integer(Int::from(10_i64)),
                &ops::neg(&decimal_dig(t)),
            );
            operate("*", &Obj::Float(2.0), &Obj::Expr(ten))
        }
        None => Obj::Float(1e-15),
    };
    let new_val = cast_nocheck(t, value);
    check(t, &new_val);
    let delta = operate("-", &new_val, &val);
    let abs = |o: &Obj| convert("builtins.abs", o);
    let tol = operate("+", atol, &operate("*", &rtol, &abs(&val)));
    // rounding, e.g. int(3.5) != 3.5
    if operate(">", &abs(&delta), &tol).truthy() {
        value_error("Casting gives a significantly different value.");
    }
    new_val
}

// ---------------------------------------------------------------------------
// variables and functions

/// `cls.deduced(symbol, value, attrs, cast_check)`.
pub fn deduced(
    cls: C,
    symbol: &Obj,
    value: Option<&Obj>,
    attrs: Option<&Obj>,
    check: bool,
) -> Expr {
    if let Obj::Expr(e) = symbol
        && is_variable(e)
    {
        return e.clone();
    }
    let value = value.filter(|v| !matches!(v, Obj::None));
    let t = crate::error::catch_kind(ErrorKind::ValueError, || from_expr(symbol))
        .unwrap_or_else(|| from_expr(value.unwrap_or(&Obj::None)));
    let value = match value {
        Some(v) if check => cast_check(&t, v, None, &Obj::Int(Int::from(0))),
        Some(v) => v.clone(),
        None => Obj::None,
    };
    let attrs = attrs.cloned().unwrap_or_else(|| Obj::tuple(vec![]));
    let kwargs = vec![
        ("type".to_string(), Obj::Expr(t)),
        ("value".to_string(), value),
        ("attrs".to_string(), attrs),
    ];
    new_token(cls, vec![symbol.clone()], kwargs)
}

/// `Variable(symbol, type, value=value)`.
pub fn variable(symbol: &Expr, t: &Expr, value: Option<&Expr>) -> Expr {
    let mut args = vec![symbol.clone(), t.clone()];
    args.extend(value.cloned());
    token(C::Variable, args)
}

/// `variable.as_Declaration(**kwargs)`.
pub fn as_declaration(v: &Expr, new: Vec<(String, Obj)>) -> Expr {
    let mut kw = kwargs(v, &[]);
    for (k, x) in new {
        match kw.iter_mut().find(|(n, _)| *n == k) {
            Some(entry) => entry.1 = x,
            None => kw.push((k, x)),
        }
    }
    let v = new_token(v.cls(), vec![], kw);
    token(C::Declaration, vec![v])
}

/// `cls.from_FunctionDefinition(func_def)`.
pub fn from_function_definition(cls: C, def: &Obj) -> Expr {
    match def {
        Obj::Expr(e) if e.is_cls(C::FunctionDefinition) => {
            new_token(cls, vec![], kwargs(e, &["body"]))
        }
        _ => type_error("func_def is not an instance of FunctionDefinition"),
    }
}

/// `cls.from_FunctionPrototype(func_proto, body)`.
pub fn from_function_prototype(cls: C, proto: &Obj, body: Obj) -> Expr {
    match proto {
        Obj::Expr(e) if matches!(e.cls(), C::FunctionPrototype | C::FunctionDefinition) => {
            let mut kw = kwargs(e, &[]);
            if kw.iter().any(|(k, _)| k == "body") {
                type_error("got multiple values for keyword argument 'body'");
            }
            kw.push(("body".to_string(), body));
            new_token(cls, vec![], kw)
        }
        _ => type_error("func_proto is not an instance of FunctionPrototype"),
    }
}

/// `pointer[key]`.
pub fn pointer_item(p: &Expr, key: &Obj) -> Expr {
    let element = |key: Obj| new_token(C::Element, vec![Obj::Expr(p.arg(0).clone()), key], vec![]);
    crate::error::catch_kind(ErrorKind::TypeError, || element(key.clone()))
        .unwrap_or_else(|| element(Obj::tuple(vec![key.clone()])))
}

// ---------------------------------------------------------------------------
// ==

/// `a == b` where one of them is a `Token`, a `List` or a Fortran literal.
pub(crate) fn eq(a: &PyObj, b: &PyObj) -> Option<bool> {
    let is = |o: &Obj, f: fn(&Expr) -> bool| matches!(o, Obj::Expr(e) if f(e));
    if is(a, |e| e.is_a(Tag::Token)) || is(b, |e| e.is_a(Tag::Token)) {
        // (of two classes, one below the other, the lower one's __eq__ is
        // asked first: no instance of it, no match)
        return Some(match (a, b) {
            (Obj::Expr(x), Obj::Expr(y)) => x == y,
            (a, b) => is_none(a) && is_none(b),
        });
    }
    let list = |e: &Expr| matches!(e.cls(), C::CodegenList | C::PyList);
    if is(a, list) || is(b, list) {
        // List.__eq__: a list by its items, else `self.args == other`
        let (l, o) = if is(a, list) { (a, b) } else { (b, a) };
        let Obj::Expr(l) = l else { unreachable!() };
        let args = |e: &Expr| Obj::tuple(e.args().iter().cloned().map(Obj::Expr).collect());
        return Some(match o {
            Obj::List(v) => {
                let v = v.borrow().iter().map(sympify_expr).collect();
                // self == List(*other): self.args == List(...), and so
                // List(...) == self.args, a tuple
                containers::tuple(v) == containers::tuple(l.args().to_vec())
            }
            Obj::Tuple(_) => eval::py_eq(&args(l), o),
            // tuple == Tuple: Tuple.__eq__(other, tuple)
            Obj::Expr(e) if e.is_cls(C::Tuple) || list(e) => l.args() == e.args(),
            _ => false,
        });
    }
    let literal = |e: &Expr| super::fnodes::is_literal(e.cls());
    if is(a, literal) || is(b, literal) {
        let plain = |o: &Obj| match o {
            Obj::Expr(e) => Obj::Expr(super::fnodes::plain_float(e)),
            o => o.clone(),
        };
        return Some(match (plain(a), plain(b)) {
            (Obj::Expr(x), Obj::Expr(y)) => py_eq(&x, &y),
            (x, y) => eval::py_eq(&x, &y),
        });
    }
    None
}

/// The arguments of a call that takes none but `names`.
pub(crate) fn bound<const K: usize>(
    mut args: Args,
    names: [&str; K],
    required: usize,
) -> [Option<Obj>; K] {
    args.bind(names, required)
}

/// The objects of `sympy.codegen` have nothing in their state that is not in
/// their args, but for the text of a `String` and the value of a Fortran
/// literal.
pub(crate) fn with_state(cls: C, args: Vec<Expr>, state: &[(String, Obj)]) -> Expr {
    let get = |name: &str| state.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    if let (1, Some(Obj::Str(t))) = (state.len(), get("text")) {
        return string_node(cls, t);
    }
    if let (Some(Obj::Tuple(mpf)), Some(Obj::Int(prec))) = (get("_mpf_"), get("_prec"))
        && let [Obj::Int(sign), Obj::Int(man), Obj::Int(exp), Obj::Int(_)] = mpf.as_slice()
    {
        let small = |i: &Int| {
            i.as_i64()
                .unwrap_or_else(|| not_ported("a Float of this size"))
        };
        let man = if sign.is_zero() {
            man.clone()
        } else {
            -man.clone()
        };
        let prec = small(prec);
        let m = rsympy_mpf::from_man_exp(&man, small(exp), prec, rsympy_mpf::Rnd::Nearest);
        return Expr::make(cls, Data::Float(Box::new((m, prec))), vec![]);
    }
    crate::construct::raw(cls, args)
}
