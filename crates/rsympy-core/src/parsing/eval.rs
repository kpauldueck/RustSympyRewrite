//! Python's `eval` of the code `parse_expr` makes: an evaluator for
//! expression trees over the objects of [`super::pyobj`].
//!
//! It follows CPython's evaluation order (function, then arguments, then
//! the call; left operand before right), so the first exception raised is
//! the one Python raises. Whatever it does not model raises
//! `NotPortedYet`: syntax it cannot run is reported before anything is
//! evaluated ([`check`]), and so is every call, attribute or operator
//! whose result it does not know.

use rsympy_num::Int;
use rsympy_poly::Dom;

use crate::construct::raw;
use crate::containers;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AssumptionKey, Expr};
use crate::facts::Fact;
use crate::functions::{self, head};
use crate::generated::{CLASSES, ClassId as C, Tag};
use crate::logic::boolalg;
use crate::numbers::{self, s};
use crate::ops;
use crate::plotting::numeric;
use crate::relational::{self, CmpOp};
use crate::sympify::{SympifyOptions, sympify_str, sympify_str_with};

use super::areas;
use super::ast::{Const, Kind, N, V};
use super::calls;
use super::matobj;
use super::namespace::{self, Globals, Namespace, NsEntry, NsKind};
use super::objects;
use super::parser::parse_eval;
use super::polyobj;
use super::pydict::PyDict;
use super::pyobj::{Obj, PySet};
use super::pyrun::PyObj;
use super::pyrun::library::{StandardNumber, standard_number};
use super::routes;
use super::routes_classes;
use super::routes_gaps;
use super::routes_matrices;
use super::routes_polyrings;
use super::routes_trig;
use crate::matrices::operators;

/// `compile(..., 'eval')`'s code object: the checked `Expression` tree.
pub struct Compiled(N);

/// The compilation `eval(code)` starts with.
pub fn compile_eval_str(code: &str) -> Compiled {
    compile_expression(parse_eval(code))
}

/// `compile(expression, '<string>', 'eval')` for an `ast.Expression`.
pub fn compile_expression(e: N) -> Compiled {
    let body = e.borrow().get("body").clone();
    let V::Node(body) = body else {
        raise(
            ErrorKind::ValueError,
            "field 'body' is required for Expression",
        )
    };
    if super::ast::kind(&body) == Kind::Starred {
        raise(ErrorKind::SyntaxError, "can't use starred expression here");
    }
    check(&body);
    Compiled(body)
}

/// `eval(code, globals, locals)`.
pub fn eval_expr(code: &Compiled, ns: &mut Namespace) -> Obj {
    Evaluator { names: ns }.eval(&code.0)
}

/// Where the evaluated code runs: what its names mean, and the syntax that
/// only code inside a function has.
pub(super) trait Names: Sized {
    /// `LOAD_NAME`.
    fn name(&mut self, id: &str) -> Obj;

    /// The value of a node that the evaluator leaves to its place.
    fn other(ev: &mut Evaluator<'_, Self>, n: &N) -> Obj;

    /// `super()`, which looks at the function that calls it.
    fn call_super(&mut self) -> Option<Obj> {
        None
    }

    /// `globals()`.
    fn globals(&mut self) -> Option<Obj> {
        None
    }

    /// `eval(text)`, or `exec(text)`, with the names that the code sees.
    fn run_here(&mut self, _text: &str, _exec: bool) -> Option<Obj> {
        None
    }

    /// What the code sees of `v`, which the call of `f` gave.
    fn result(_f: &Obj, v: Obj) -> Obj {
        v
    }

    /// Gives the variable `id` another value, for a method that changes a
    /// set; false if this can't be done here.
    fn change(&mut self, _id: &str, _value: Obj) -> bool {
        false
    }

    /// How many variables hold this very object, as far as that is known.
    fn held(&self, _o: &Obj) -> usize {
        1
    }

    /// Gives all variables that hold `old` the object `new`; false if there
    /// are none.
    fn replace(&mut self, _old: &Obj, _new: &Obj) -> bool {
        false
    }

    /// `eval(source)`, which sees the names of the code that calls it.
    fn call_eval(&mut self, _source: &str) -> Option<Obj> {
        None
    }
}

impl Names for Namespace {
    /// Locals, globals, builtins.
    fn name(&mut self, id: &str) -> Obj {
        if let Some(v) = self.local_get(id) {
            return v;
        }
        if id == "__builtins__" && matches!(self.global, Globals::Custom(_)) {
            not_ported("the name __builtins__ in evaluated code");
        }
        if let Some(v) = self.global_get(id) {
            return v;
        }
        match namespace::builtin(id) {
            Some(e) => Obj::from_entry(e),
            None => raise(ErrorKind::NameError, format!("name '{id}' is not defined")),
        }
    }

    fn other(ev: &mut Evaluator<'_, Self>, n: &N) -> Obj {
        super::pyrun::in_eval(n, ev.names)
    }
}

/// The compiler's own errors: nothing runs until everything compiles.
fn check(n: &N) {
    if let Some((first, rest)) = super::ast::chain(n) {
        check(&first);
        rest.iter()
            .for_each(|n| check(n.borrow().node_at(2, "right")));
        return;
    }
    let node = n.borrow();
    match node.kind {
        Kind::Await | Kind::Yield | Kind::YieldFrom => raise(
            ErrorKind::SyntaxError,
            format!("'{}' outside function", node.kind.name()),
        ),
        // Its body is a function's, where other rules apply.
        Kind::Lambda => return,
        Kind::Call => {
            let keywords = node.children("keywords");
            let mut seen: Vec<String> = Vec::new();
            for k in &keywords {
                let k = k.borrow();
                let Some(arg) = k.get("arg").str() else {
                    continue;
                };
                if seen.iter().any(|s| s == arg) {
                    raise(
                        ErrorKind::SyntaxError,
                        format!("keyword argument repeated: {arg}"),
                    );
                }
                seen.push(arg.to_string());
            }
        }
        _ => {}
    }
    for f in &node.fields {
        match f {
            V::Node(c) => check(c),
            V::List(items) => {
                for c in items.iter().filter_map(V::node) {
                    check(c);
                }
            }
            _ => {}
        }
    }
}

pub(super) struct Evaluator<'a, T: Names> {
    pub(super) names: &'a mut T,
}

impl<T: Names> Evaluator<'_, T> {
    pub(super) fn eval(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        match node.kind {
            Kind::Constant => match node.at(0, "value") {
                V::Const(c) => constant(c),
                _ => unreachable!("Constant.value"),
            },
            Kind::Name => self.names.name(node.at(0, "id").str().expect("Name.id")),
            Kind::BinOp => {
                if let Some((first, rest)) = super::ast::chain(n) {
                    return rest.iter().fold(self.eval(&first), |a, n| {
                        let node = n.borrow();
                        let b = self.eval(node.node_at(2, "right"));
                        binop(super::ast::kind(node.node_at(1, "op")), &a, &b)
                    });
                }
                let op = super::ast::kind(node.node_at(1, "op"));
                let a = self.eval(node.node_at(0, "left"));
                let b = self.eval(node.node_at(2, "right"));
                binop(op, &a, &b)
            }
            Kind::UnaryOp => {
                let op = super::ast::kind(node.node_at(0, "op"));
                unary(op, &self.eval(node.node_at(1, "operand")))
            }
            Kind::BoolOp => self.bool_op(n),
            Kind::Compare => self.compare(n),
            Kind::IfExp => {
                let test = self.eval(node.node_at(0, "test")).truthy();
                self.eval(match test {
                    true => node.node_at(1, "body"),
                    false => node.node_at(2, "orelse"),
                })
            }
            Kind::Call => self.call(n),
            Kind::Attribute => {
                let obj = self.eval(node.node_at(0, "value"));
                let name = node.at(1, "attr").str().expect("Attribute.attr");
                attribute(&obj, name)
            }
            Kind::Subscript => {
                let obj = self.eval(node.node_at(0, "value"));
                let index = self.eval(node.node_at(1, "slice"));
                subscript(&obj, &index)
            }
            Kind::Slice => {
                let mut end = |name: &str| match node.get(name).node() {
                    Some(n) => self.eval(n),
                    None => Obj::None,
                };
                let (lower, upper) = (end("lower"), end("upper"));
                Obj::Slice(std::rc::Rc::new((lower, upper, end("step"))))
            }
            Kind::Tuple => Obj::tuple(self.eval_all(node.at(0, "elts"))),
            Kind::List => Obj::list(self.eval_all(node.at(0, "elts"))),
            Kind::Set => new_set(self.eval_all(node.at(0, "elts"))),
            Kind::Dict => {
                let mut pairs = Vec::new();
                for (k, v) in node.get("keys").list().iter().zip(node.children("values")) {
                    match k.node() {
                        Some(k) => pairs.push((self.eval(k), self.eval(&v))),
                        None => pairs.extend(mapping(&self.eval(&v))),
                    }
                }
                new_dict(pairs)
            }
            _ => {
                drop(node);
                T::other(self, n)
            }
        }
    }

    /// The items of a display or of a call's arguments.
    fn eval_all(&mut self, nodes: &V) -> Vec<Obj> {
        let mut out = Vec::with_capacity(nodes.list().len());
        self.eval_into(nodes, &mut out);
        out
    }

    fn eval_into(&mut self, nodes: &V, out: &mut Vec<Obj>) {
        for n in nodes.list().iter().filter_map(V::node) {
            if super::ast::kind(n) == Kind::Starred {
                let v = self.eval(&n.borrow().child("value"));
                out.extend(super::dispatch::iterate(&v));
            } else {
                out.push(self.eval(n));
            }
        }
    }

    fn bool_op(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        let is_and = super::ast::kind(node.node_at(0, "op")) == Kind::And;
        let values = node.at(1, "values").list();
        let mut values = values.iter().filter_map(V::node);
        let mut v = self.eval(values.next().expect("a BoolOp has values"));
        for next in values {
            if v.truthy() != is_and {
                return v;
            }
            v = self.eval(next);
        }
        v
    }

    fn compare(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        let nodes = |i, name| node.at(i, name).list().iter().filter_map(V::node);
        let last = nodes(1, "ops").count() - 1;
        let mut left = self.eval(node.node_at(0, "left"));
        for (i, (op, right)) in nodes(1, "ops").zip(nodes(2, "comparators")).enumerate() {
            let right = self.eval(right);
            let r = compare_op(super::ast::kind(op), &left, &right);
            if i == last || !r.truthy() {
                return r;
            }
            left = right;
        }
        unreachable!("a Compare has operators")
    }

    fn call(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        let func = node.node_at(0, "func");
        // `obj.name(...)`: an area may know the call and no attribute
        let of = {
            let func = func.borrow();
            (func.kind == Kind::Attribute).then(|| {
                let name = func
                    .at(1, "attr")
                    .str()
                    .expect("Attribute.attr")
                    .to_string();
                (self.eval(func.node_at(0, "value")), name)
            })
        };
        let func = match &of {
            None => Some(self.eval(func)),
            Some(_) => None,
        };
        self.call_of(&node, of, func, &mut |names| {
            Evaluator { names }.arguments(&node)
        })
    }

    /// The arguments of a call.
    fn arguments(&mut self, node: &super::ast::Node) -> Given {
        let args = self.eval_all(node.at(1, "args"));
        let mut kwargs: Vec<(String, Obj)> = Vec::new();
        for k in node.at(2, "keywords").list().iter().filter_map(V::node) {
            let k = k.borrow();
            let v = self.eval(k.node_at(1, "value"));
            add_keyword(&mut kwargs, k.at(0, "arg").str(), v);
        }
        (args, kwargs)
    }

    /// The call `node` of the value `func`, or of the method `of.1` of
    /// `of.0`, with what `given` evaluates.
    pub(super) fn call_of(
        &mut self,
        node: &super::ast::Node,
        of: Option<(Obj, String)>,
        func: Option<Obj>,
        given: &mut dyn FnMut(&mut T) -> Given,
    ) -> Obj {
        // (the methods of lists, dicts and strings, which no area changes)
        if let Some((obj, name)) = &of
            && node.at(2, "keywords").list().is_empty()
            && super::pyrun::methods::is_plain(obj, name)
        {
            let args = Args {
                name: name.clone(),
                pos: given(self.names).0,
                kw: vec![],
            };
            return match super::pyrun::methods::method(obj, name, args) {
                Ok(v) => v,
                Err(_) => unreachable!("one of its methods"),
            };
        }
        // (a method of a script's class)
        if let Some((obj, name)) = &of
            && node.at(2, "keywords").list().is_empty()
            && let Some(f) = super::pyrun::classes::own_method(obj, name)
        {
            let mut args = given(self.names).0;
            args.insert(0, obj.clone());
            return call(&f, args, vec![]);
        }
        // (`sympy.sin(x)` calls a function, no method)
        let in_module = matches!(&of, Some((Obj::Inst(i), _)) if i.is(super::objects::MODULE));
        let func = match &of {
            None => Ok(func.expect("a call of something")),
            // (called at once, it need not be known whether it is a method)
            Some((obj, name))
                if super::shortcuts::is_method(obj, name) || areas::may_be_method(obj, name) =>
            {
                Ok(Obj::Method(std::rc::Rc::new((obj.clone(), name.clone()))))
            }
            Some((obj, name))
                if let Some(f) = super::pyrun::classes::plain_attribute(obj, name) =>
            {
                Ok(f)
            }
            Some((obj, name)) => match crate::error::catch(|| getattr(obj, name)) {
                Err(e) if e.kind != ErrorKind::NotPortedYet => crate::error::reraise(e),
                f => f,
            },
        };
        let (args, kwargs) = given(self.names);
        if args.is_empty()
            && kwargs.is_empty()
            && matches!(&func, Ok(Obj::Entry(e)) if e.target == "builtins.super")
            && let Some(v) = self.names.call_super()
        {
            return v;
        }
        if args.is_empty()
            && kwargs.is_empty()
            && matches!(&func, Ok(Obj::Entry(e)) if e.target == "builtins.globals")
            && let Some(v) = self.names.globals()
        {
            return v;
        }
        if let (Ok(Obj::Entry(e)), [Obj::Str(text)], []) = (&func, &args[..], &kwargs[..])
            && matches!(e.target, "builtins.eval" | "builtins.exec")
            && let Some(v) = self.names.run_here(text, e.target == "builtins.exec")
        {
            return v;
        }
        let of = of.filter(|_| !in_module);
        // printer.reserved_words.add(...)
        if let Some((Obj::Set(items), name)) = &of
            && kwargs.is_empty()
            && matches!(name.as_str(), "add" | "update")
        {
            let place = node.child("func").borrow().child("value");
            let place = place.borrow();
            if place.kind == Kind::Attribute
                && place.get("attr").str() == Some("reserved_words")
                && place.child("value").borrow().kind == Kind::Name
                && let Obj::Printer(p) = self.eval(&place.child("value"))
            {
                let before = items.copy();
                let args = Args::new(args, vec![]);
                let answer =
                    super::dispatch::method(&Obj::Set(items.clone()), name, args.pos, args.kw);
                let words = items.iter().filter(|w| !before.has(w));
                let words = words.map(|w| match w {
                    Obj::Str(w) => w.to_string(),
                    _ => not_ported("a reserved word that is no string"),
                });
                p.reserved.borrow_mut().extend(words);
                return answer;
            }
        }
        let has_name = {
            let func = node.child("func");
            let func = func.borrow();
            func.kind == Kind::Attribute && super::ast::kind(&func.child("value")) == Kind::Name
        };
        // (`self.__class__(...)`)
        if let Some((obj, name)) = &of
            && name == "__class__"
            && matches!(obj, Obj::Elem(_) | Obj::Inst(_))
        {
            drop(func);
            return T::result(&Obj::None, call(&getattr_class(obj), args, kwargs));
        }
        // (the elements do not change here: the variable gets a new one)
        if let Some((obj, name)) = &of
            && let Some(changes) = Changes::of(obj, name)
        {
            drop(func);
            if !kwargs.is_empty() {
                not_ported(format!("keyword arguments of {name}()"));
            }
            if !has_name && holders(obj) == 1 {
                // (nobody sees the change)
                return changes.made(obj, name, args).1;
            }
            // (the variables and `of`: nothing else sees the change)
            if holders(obj) != self.names.held(obj) + 1 {
                not_ported(format!("{name}() of an object that is in another one"));
            }
            let (new, answer) = changes.made(obj, name, args);
            if !self.names.replace(obj, &new) {
                not_ported(format!("{name}() here"));
            }
            return answer;
        }
        if let [Obj::Str(source)] = args.as_slice()
            && kwargs.is_empty()
            && matches!(&func, Ok(Obj::Entry(e)) if e.target == "builtins.eval")
            && let Some(v) = self.names.call_eval(source)
        {
            return v;
        }
        let (args, kwargs) = match &of {
            None | Some((Obj::Printer(_), _)) => (args, kwargs),
            // (it is bound already)
            Some((obj, name)) if super::members::embedded(obj, name).is_some() => (args, kwargs),
            Some((obj, name)) => {
                let args = Args {
                    name: name.clone(),
                    pos: args,
                    kw: kwargs,
                };
                match areas::method(obj, name, args) {
                    Ok(v) => return v,
                    Err(args) => (args.pos, args.kw),
                }
            }
        };
        match (func, of) {
            (Ok(func), _) => T::result(&func, call(&func, args, kwargs)),
            // a method that is not known as an attribute
            (Err(_), Some((obj, name))) => super::dispatch::method(&obj, &name, args, kwargs),
            (Err(e), None) => crate::error::reraise(e),
        }
    }
}

/// The arguments of a call: by position, and by name.
pub(super) type Given = (Vec<Obj>, Vec<(String, Obj)>);

/// Adds the argument `name=v`, or those of `**v`.
pub(super) fn add_keyword(kwargs: &mut Vec<(String, Obj)>, name: Option<&str>, v: Obj) {
    let Some(name) = name else {
        for (k, v) in mapping(&v) {
            match k {
                Obj::Str(k) if kwargs.iter().all(|(n, _)| *n != *k) => {
                    kwargs.push((k.to_string(), v));
                }
                Obj::Str(_) => type_error("got multiple values for keyword argument"),
                _ => type_error("keywords must be strings"),
            }
        }
        return;
    };
    if kwargs.iter().any(|(n, _)| n == name) {
        type_error(format!("got multiple values for keyword argument '{name}'"));
    }
    kwargs.push((name.to_string(), v));
}

/// `obj.name`.
pub(super) fn attribute(obj: &Obj, name: &str) -> Obj {
    if let Obj::PyRange(a, b, c) = obj
        && let Some(v) = match name {
            "start" => Some(a),
            "stop" => Some(b),
            "step" => Some(c),
            _ => None,
        }
    {
        return Obj::Int(Int::from(*v));
    }
    let v = super::members::attribute(obj, name);
    if name != "__dict__" && super::members::is_held(&v) {
        not_ported(format!("the attribute {name} of a {}", type_name(obj)));
    }
    v
}

/// `type(o)`.
fn getattr_class(o: &Obj) -> Obj {
    super::members::attribute(o, "__class__")
}

/// How many places hold an element or an expression.
pub(super) fn holders(o: &Obj) -> usize {
    match o {
        Obj::Elem(e) => std::rc::Rc::strong_count(e),
        Obj::Expr(e) => e.holders(),
        _ => not_ported("a change of this object"),
    }
}

/// A method that changes the object it belongs to, where the object is one
/// that does not change here.
enum Changes {
    /// `PolyElement.imul_num` and the like.
    Element,
    /// The methods that `PolyElement` has as a `dict`.
    Items,
    /// `RegularPolygon.spin`.
    Polygon,
}

impl Changes {
    fn of(obj: &Obj, name: &str) -> Option<Changes> {
        match (obj, name) {
            (Obj::Elem(e), "imul_num" | "_iadd_monom" | "_iadd_poly_monom") if e.0.is_poly() => {
                let p = e.1.as_poly();
                // (the generators stay as they are)
                (!p.ring.gens().contains(p)).then_some(Changes::Element)
            }
            (Obj::Elem(e), name) if e.0.is_poly() && routes_polyrings::OF_DICT.contains(&name) => {
                let p = e.1.as_poly();
                (!p.ring.gens().contains(p)).then_some(Changes::Items)
            }
            (Obj::Expr(e), "spin") if e.is_cls(C::RegularPolygon) => Some(Changes::Polygon),
            _ => None,
        }
    }

    /// The changed object, and what the method returns.
    fn made(&self, obj: &Obj, name: &str, mut args: Vec<Obj>) -> (Obj, Obj) {
        let as_poly = |o: &Obj| match o {
            Obj::Elem(e) => e.1.as_poly().clone(),
            _ => unreachable!("an element"),
        };
        match (self, obj) {
            (Changes::Items, _) => {
                let on = |dict: &Obj| super::dispatch::method(dict, name, args, vec![]);
                routes_polyrings::as_dict(obj, on).expect("an element of a ring")
            }
            (Changes::Polygon, Obj::Expr(e)) => {
                let [angle] = Args::new(std::mem::take(&mut args), vec![]).bind(["angle"], 1);
                let angle = sympify(&angle.expect("required"));
                let Obj::Expr(angle) = angle else {
                    not_ported("an angle of this type");
                };
                (
                    Obj::Expr(crate::geometry::polygon::spun(e, &angle)),
                    Obj::None,
                )
            }
            _ => {
                let own = polyobj::poly_elem(as_poly(obj));
                let new = super::dispatch::method(&own, name, args, vec![]);
                match new {
                    Obj::None => (polyobj::poly_elem(as_poly(obj).ring.zero()), Obj::None),
                    new => (new.clone(), new),
                }
            }
        }
    }
}

/// The items of the operand of `**`.
fn mapping(o: &Obj) -> Vec<(Obj, Obj)> {
    match o {
        Obj::Dict(d) => d.borrow().to_vec(),
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::Int(_) | Obj::Str(_) | Obj::None => {
            type_error("argument after ** must be a mapping")
        }
        Obj::Expr(e) if !e.is_cls(C::Dict) => type_error("argument after ** must be a mapping"),
        Obj::Py(o) if let Some(Obj::Dict(d)) = o.builtin() => d.borrow().to_vec(),
        o => not_ported(format!("** of a {}", type_name(o))),
    }
}

/// Raises the `TypeError` of `hash(o)` for an unhashable object.
pub fn check_hashable(o: &Obj) {
    match o {
        Obj::List(_) | Obj::Dict(_) | Obj::Set(_) => {
            type_error(format!("unhashable type: '{}'", type_name(o)))
        }
        Obj::Tuple(t) => t.iter().for_each(check_hashable),
        Obj::Inst(_) if super::pyrun::unhashable(o) => {
            type_error(format!("unhashable type: '{}'", type_name(o)))
        }
        Obj::Entry(e) if !is_opaque(e) => not_ported(format!("hash() of {}", e.target)),
        _ => {}
    }
}

/// What a set looks up for `o`: a frozenset in the place of a set.
pub(super) fn as_key(o: &Obj) -> std::borrow::Cow<'_, Obj> {
    match o {
        Obj::Set(v) => std::borrow::Cow::Owned(Obj::FrozenSet(v.copy())),
        o => std::borrow::Cow::Borrowed(o),
    }
}

/// `{a, b, ...}`.
pub fn new_set(items: Vec<Obj>) -> Obj {
    items.iter().for_each(check_hashable);
    Obj::set(super::pydict::distinct(items))
}

/// `{key: value, ...}`: an equal key given again keeps the first key and
/// takes the new value.
pub(super) fn new_dict(items: Vec<(Obj, Obj)>) -> Obj {
    let mut dict = PyDict::default();
    for (k, v) in items {
        check_hashable(&k);
        dict.put(k, v);
    }
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(dict)))
}

pub(super) fn constant(c: &Const) -> Obj {
    match c {
        Const::None => Obj::None,
        Const::True => Obj::Bool(true),
        Const::False => Obj::Bool(false),
        Const::Ellipsis => Obj::Ellipsis,
        Const::Int(i) => Obj::Int(i.clone()),
        Const::Float(x) => Obj::Float(*x),
        Const::Complex(re, im) => Obj::Complex(*re, *im),
        Const::Str(s) => Obj::str(s),
        Const::Bytes(b) => Obj::Bytes(std::rc::Rc::from(&**b)),
    }
}

/// `type(obj).__name__`, for messages.
pub fn type_name(o: &Obj) -> String {
    match o {
        Obj::None => "NoneType".into(),
        Obj::Bool(_) => "bool".into(),
        Obj::Int(_) => "int".into(),
        Obj::Float(_) => "float".into(),
        Obj::Complex(..) => "complex".into(),
        Obj::Str(_) => "str".into(),
        Obj::Bytes(_) => "bytes".into(),
        Obj::PyRange(..) => "range".into(),
        Obj::Ellipsis => "ellipsis".into(),
        Obj::Tuple(_) => "tuple".into(),
        Obj::List(_) => "list".into(),
        Obj::Dict(_) => "dict".into(),
        Obj::Set(_) => "set".into(),
        Obj::FrozenSet(_) => "frozenset".into(),
        Obj::Slice(_) => "slice".into(),
        Obj::Array(a) => a.borrow().class().name().into(),
        Obj::Expr(e) => e.class_name().to_string(),
        Obj::Matrix(m) => m.borrow().cls.name().into(),
        Obj::Kind(_) => "Kind".into(),
        Obj::UndefFunction(_) => "UndefinedFunction".into(),
        Obj::Entry(e) => e.target.to_string(),
        Obj::Lambda(_) => "function".into(),
        Obj::Run(p) => p.type_name(),
        Obj::Method(_) => "method".into(),
        Obj::Py(o) => o.class().rsplit('.').next().expect("a name").into(),
        Obj::Iter(_) => "generator".into(),
        Obj::SubsSet(_) => "SubsSet".into(),
        Obj::Inst(i) => i.class_name(),
        Obj::MadeClass(_) => "type".into(),
        Obj::Printer(p) => p.name(),
        o => super::polyobj::type_name(o).into(),
    }
}

pub fn type_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::TypeError, msg)
}

// ---------------------------------------------------------------------------
// sympify

pub fn sympify_error(o: &Obj) -> ! {
    raise(ErrorKind::SympifyError, format!("SympifyError: {o:?}"))
}

/// `sympify(a, strict)` for the objects SymPy has converters for and the
/// ones every `strict` call rejects; `None` for the rest.
pub fn convert(o: &Obj) -> Option<Expr> {
    Some(match o {
        Obj::Expr(e) => e.clone(),
        Obj::Inst(_) | Obj::Py(_)
            if super::numpy::on()
                && let Some(e) = super::numpy::converted(o) =>
        {
            e
        }
        // sympify_matrix: arg.as_immutable()
        Obj::Matrix(m) if m.borrow().cls == crate::matrices::MatClass::Rep => raise(
            ErrorKind::AttributeError,
            "'MutableRepMatrix' object has no attribute 'as_immutable'",
        ),
        Obj::Matrix(m) => m.borrow().to_expr(),
        Obj::Bool(true) => s::true_(),
        Obj::Bool(false) => s::false_(),
        Obj::Int(i) => Expr::integer(i.clone()),
        Obj::Float(x) => numbers::float_from_f64(*x),
        Obj::Complex(re, im) => {
            // sympify_complex: real + S.ImaginaryUnit*imag
            let (re, im) = (numbers::float_from_f64(*re), numbers::float_from_f64(*im));
            ops::add(&re, &ops::mul(&s::imaginary_unit(), &im))
        }
        // Tuple(*tup), which sympifies its items (not strictly)
        Obj::Tuple(t) => raw(C::Tuple, t.iter().map(sympify_expr).collect()),
        // Dict(*d.items())
        // (a defaultdict: a dict too)
        Obj::Inst(_) if objects::facts::pairs_of(o).is_some() => {
            return convert(&routes_gaps::dict(objects::facts::pairs_of(o)?));
        }
        Obj::Dict(d) => {
            let items = d.borrow();
            let pair = |(k, v): &(Obj, Obj)| raw(C::Tuple, vec![sympify_expr(k), sympify_expr(v)]);
            crate::containers::dict(items.iter().map(pair).collect())
        }
        // self.as_immutable()
        Obj::Array(a) => a.borrow().to_expr(),
        // (a converter is looked up along the class's MRO)
        Obj::Inst(i) if i.is(super::objects::DEFAULTDICT) => return convert(&i.base()),
        // sympify_mpmath_matrix
        Obj::Inst(i) if i.is(super::objects::MPMATRIX) => {
            match call_global("ImmutableDenseMatrix", vec![o.clone()], vec![]) {
                Obj::Matrix(m) => m.borrow().to_expr(),
                Obj::Expr(e) => e,
                _ => unreachable!("ImmutableDenseMatrix makes a matrix"),
            }
        }
        // lambda x: FiniteSet(*x)
        Obj::Set(v) | Obj::FrozenSet(v) => match call_global("FiniteSet", v.to_vec(), vec![]) {
            Obj::Expr(e) => e,
            _ => unreachable!("FiniteSet makes a set"),
        },
        Obj::Inst(i)
            if super::protocol::handles(o).is_some() && i.class.lookup("_sympy_").is_some() =>
        {
            match objects::call_method(o, "_sympy_", no_arguments()) {
                Obj::Expr(e) => e,
                _ => not_ported("a _sympy_ method that gives no SymPy object"),
            }
        }
        Obj::Inst(_) if let Some(n) = numeric::python_number(o) => return convert(&n),
        Obj::Inst(_) if let Some(n) = standard_number(o) => match n {
            StandardNumber::Fraction(e) => e,
            StandardNumber::Decimal(..) => calls::new_float(o, None, None),
        },
        // converter[dict], found along the __mro__
        Obj::Inst(i)
            if i.is("collections.defaultdict")
                || i.is("sympy.combinatorics.permutations.Cycle") =>
        {
            return convert(&i.base());
        }
        // (a kind of string)
        Obj::Inst(i)
            if super::protocol::handles(o).is_some() && matches!(i.base(), Obj::Str(_)) =>
        {
            return None;
        }
        Obj::Inst(i) if super::protocol::handles(o).is_some() && !matches!(i.base(), Obj::None) => {
            not_ported(format!("sympify of a {}", i.class.name()))
        }
        Obj::Elem(_) => return polyobj::sympified(o),
        Obj::PyRange(a, b, c) => {
            crate::sets::range::new(&[Expr::integer(*a), Expr::integer(*b), Expr::integer(*c)])
        }
        o => return super::core::mpnum::convert(o),
    })
}

/// The end of `sympify` for what it has no converter for.
fn instance_as_expr<T>(o: &Obj, sympify: impl Fn(&Obj) -> T) -> T {
    match o {
        Obj::Inst(i) if i.is("collections.defaultdict") => sympify(&i.base()),
        Obj::Inst(i) if super::instance::is_basic(i) && !matches!(i.class(), Obj::Run(_)) => {
            not_ported(format!("a {} in an expression", type_name(o)))
        }
        o => match super::pyrun::classes::converted(o) {
            Some(v) => sympify(&v),
            None => sympify_error(o),
        },
    }
}

/// `_sympify(a)`.
pub fn sympify_strict(o: &Obj) -> Expr {
    convert(o).unwrap_or_else(|| instance_as_expr(o, sympify_strict))
}

/// `sympify(a)`: not always a SymPy object (`None`, classes and lists stay
/// Python objects).
pub fn sympify(o: &Obj) -> Obj {
    if super::numpy::on()
        && let Obj::Py(_) | Obj::Inst(_) = o
        && let Some(v) = super::numpy::sympified(o)
    {
        return v;
    }
    if let Some(e) = convert(o) {
        return Obj::Expr(e);
    }
    match o {
        Obj::None | Obj::UndefFunction(_) => o.clone(),
        Obj::Inst(i) if super::instance::is_basic(i) => o.clone(),
        Obj::Str(s) => sympify_str_with(s, SympifyOptions::default()),
        Obj::List(l) => calls::sympify_items(o, &l.borrow(), &sympify),
        // A Basic class is returned as it is; other classes and functions
        // cannot be sympified.
        Obj::Entry(e) if e.kind == NsKind::Type => match basic_class(e) {
            Some(_) => o.clone(),
            None => not_ported(format!("sympify of the class {}", e.target)),
        },
        Obj::Entry(e) if e.kind == NsKind::Other => not_ported(format!("sympify of {}", e.target)),
        // type(a)([sympify(x) for x in a])
        Obj::Inst(i)
            if i.class
                .lookup("__iter__")
                .or(i.class.lookup("__getitem__"))
                .is_some() =>
        {
            not_ported(format!("sympify of a {}", i.class.name()))
        }
        // [sympify(x) for x in a] asks for `a[0]`
        Obj::Domain(_) => {
            super::routes_domains::parse_symbols(&Obj::Int(Int::ZERO));
            unreachable!("0 is no symbol")
        }
        _ => instance_as_expr(o, sympify),
    }
}

/// The `TypeError` of `as_Basic(o)`.
fn not_basic(o: &Obj) -> ! {
    raise(
        ErrorKind::TypeError,
        format!("Argument must be a Basic object, not `{}`", type_name(o)),
    )
}

/// [`sympify`] where only a SymPy object is handled.
pub fn sympify_expr(o: &Obj) -> Expr {
    match sympify(o) {
        Obj::Expr(e) => e,
        other => super::pyrun::nodes::node(&other)
            .unwrap_or_else(|| not_ported(format!("a {} as a SymPy argument", type_name(&other)))),
    }
}

/// The class table's row for a class of the namespace.
pub fn basic_class(e: &NsEntry) -> Option<C> {
    if e.kind != NsKind::Type {
        return None;
    }
    let (module, name) = e.target.rsplit_once('.')?;
    if !module.starts_with("sympy.") {
        return None;
    }
    if let Some(c) = crate::testing::class_by_path(e.target) {
        return Some(c);
    }
    // another class of the same name (sympy.core.logic.And)
    if let Some(own) = super::namespace::default_global(name)
        && own.target != e.target
        && own.kind == NsKind::Type
    {
        return None;
    }
    // (a class that a module gives under another path than its own)
    crate::testing::class_by_name(name)
}

// ---------------------------------------------------------------------------
// operators

/// A Python number, `bool` read as an `int`.
#[derive(Clone)]
pub enum Num {
    I(Int),
    F(f64),
    C(f64, f64),
}

pub fn num(o: &Obj) -> Option<Num> {
    Some(match o {
        Obj::Bool(b) => Num::I(Int::from(i64::from(*b))),
        Obj::Int(i) => Num::I(i.clone()),
        Obj::Float(x) => Num::F(*x),
        Obj::Complex(re, im) => Num::C(*re, *im),
        _ => return None,
    })
}

pub(super) fn op_symbol(op: Kind) -> &'static str {
    match op {
        Kind::Add => "+",
        Kind::Sub => "-",
        Kind::Mult => "*",
        Kind::MatMult => "@",
        Kind::Div => "/",
        Kind::Mod => "%",
        Kind::Pow => "**",
        Kind::LShift => "<<",
        Kind::RShift => ">>",
        Kind::BitOr => "|",
        Kind::BitXor => "^",
        Kind::BitAnd => "&",
        Kind::FloorDiv => "//",
        _ => unreachable!("not a binary operator"),
    }
}

pub(super) fn unsupported(op: Kind, a: &Obj, b: &Obj) -> ! {
    let is_sequence = |o: &Obj| {
        matches!(
            o,
            Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Bytes(_)
        )
    };
    match (op, a, b) {
        (Kind::Add, Obj::Bytes(_), _) => {
            type_error(format!("can't concat {} to bytes", type_name(b)))
        }
        (Kind::Add, _, _) if is_sequence(a) => {
            let name = type_name(a);
            type_error(format!(
                "can only concatenate {name} (not \"{}\") to {name}",
                type_name(b)
            ))
        }
        (Kind::Mult, _, _) if is_sequence(a) || is_sequence(b) => {
            let other = if is_sequence(a) { b } else { a };
            type_error(format!(
                "can't multiply sequence by non-int of type '{}'",
                type_name(other)
            ))
        }
        _ => {}
    }
    type_error(format!(
        "unsupported operand type(s) for {}: '{}' and '{}'",
        op_symbol(op),
        type_name(a),
        type_name(b)
    ))
}

fn no_arguments() -> Args {
    Args {
        name: String::new(),
        pos: vec![],
        kw: vec![],
    }
}

/// `a op b`.
pub fn binop(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let (Obj::Int(x), Obj::Int(y)) = (a, b) {
        return int_binop(op, x, y, false, a, b);
    }
    if let Some(v) = super::numpy::quick_binop(op, a, b) {
        return v;
    }
    if let Some(v) = super::core::views::set_operation(op, a, b) {
        return v;
    }
    if let (Kind::Mod, Obj::Str(text)) = (op, a) {
        return calls::format_str(text, b);
    }
    // (nobody else has a say in these)
    let builtin = |o: &Obj| {
        matches!(
            o,
            Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_)
        )
    };
    if builtin(a) && builtin(b) {
        return builtin_binop(op, a, b);
    }
    if let (Obj::Expr(x), Obj::Expr(y)) = (a, b)
        && super::shortcuts::is_plain(a)
        && super::shortcuts::is_plain(b)
    {
        return Obj::Expr(expr_binop(op, x, y));
    }
    if let Some(v) = super::pyrun::nodes::binop(op, a, b) {
        return v;
    }
    if let Some(v) = super::pyrun::classes::binop(op, a, b) {
        return v;
    }
    if let Some(v) = areas::binop(op, a, b) {
        return v;
    }
    if matobj::is_matrix(a) || matobj::is_matrix(b) {
        return matobj::binop(op, a, b);
    }
    match (a, b) {
        (Obj::Expr(_), Obj::Inst(_)) if let Some(n) = numeric::python_number(b) => {
            return binop(op, a, &n);
        }
        (Obj::Inst(_), Obj::Expr(_)) if let Some(n) = numeric::python_number(a) => {
            return binop(op, &n, b);
        }
        _ => {}
    }
    if objects::involved(a) || objects::involved(b) {
        return objects::binop(op, a, b).unwrap_or_else(|| unsupported(op, a, b));
    }
    if polyobj::is_ours(a) || polyobj::is_ours(b) {
        return polyobj::binop(op, a, b);
    }
    if let (Obj::Expr(x), Obj::Expr(y)) = (a, b) {
        return Obj::Expr(expr_binop(op, x, y));
    }
    match (a, b) {
        (Obj::Expr(e), o) | (o, Obj::Expr(e)) => {
            return mixed_binop(op, a, b, e, o);
        }
        _ => {}
    }
    builtin_binop(op, a, b)
}

/// `a op b` for objects of Python that no part of SymPy knows.
fn builtin_binop(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let (Some(x), Some(y)) = (num(a), num(b)) {
        let bools = matches!((a, b), (Obj::Bool(_), Obj::Bool(_)));
        return num_binop(op, x, y, bools, a, b);
    }
    match (op, a, b) {
        (Kind::Add, Obj::Str(x), Obj::Str(y)) => {
            rsympy_num::limit::room(x.len() + y.len());
            return Obj::str(&format!("{x}{y}"));
        }
        (Kind::Add, Obj::Tuple(x), Obj::Tuple(y)) => {
            room_for(x.len() + y.len());
            return Obj::tuple(x.iter().chain(y.iter()).cloned().collect());
        }
        (Kind::Add, Obj::List(x), Obj::List(y)) => {
            let (x, y) = (x.borrow(), y.borrow());
            room_for(x.len() + y.len());
            return Obj::list(x.iter().chain(y.iter()).cloned().collect());
        }
        (Kind::Add, Obj::Bytes(x), Obj::Bytes(y)) => return Obj::Bytes([&**x, y].concat().into()),
        (Kind::Mod, Obj::Bytes(_), _) => not_ported("Python string formatting of bytes"),
        (Kind::Mult, _, _) => {
            if let Some(v) = repeat_sequence(a, b) {
                return v;
            }
        }
        // type.__or__ takes a class or None.
        (Kind::BitOr, x, y)
            if (x.is_type() || y.is_type())
                && [x, y].iter().all(|o| o.is_type() || matches!(o, Obj::None)) =>
        {
            not_ported("a union of classes")
        }
        _ => {}
    }
    if [a, b]
        .iter()
        .all(|o| matches!(o, Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_)))
    {
        if let (Obj::Set(x) | Obj::FrozenSet(x), Obj::Set(y) | Obj::FrozenSet(y)) = (a, b) {
            let only = |v: &PySet, w: &PySet| -> Vec<Obj> {
                v.iter().filter(|o| !w.has(o)).cloned().collect()
            };
            let both = |v: &PySet, w: &PySet| -> Vec<Obj> {
                v.iter().filter(|o| w.has(o)).cloned().collect()
            };
            let v = match op {
                Kind::Sub => only(x, y),
                Kind::BitAnd => both(x, y),
                Kind::BitOr => x.iter().cloned().chain(only(y, x)).collect(),
                Kind::BitXor => only(x, y).into_iter().chain(only(y, x)).collect(),
                _ => unsupported(op, a, b),
            };
            // (of the class of the first)
            return match a {
                Obj::Set(_) => Obj::set(v),
                _ => Obj::frozenset(v),
            };
        }
        if let (Kind::BitOr, Obj::Dict(x), Obj::Dict(y)) = (op, a, b) {
            let mut all = x.borrow().clone();
            for (k, v) in y.borrow().iter() {
                all.put(k.clone(), v.clone());
            }
            return Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(all)));
        }
        unsupported(op, a, b);
    }
    for o in [a, b] {
        match o {
            Obj::Entry(e) if !is_opaque(e) => not_ported(format!("operators on {}", e.target)),
            _ => {}
        }
    }
    unsupported(op, a, b)
}

/// `a op b` for two SymPy objects.
pub(crate) fn expr_binop(op: Kind, a: &Expr, b: &Expr) -> Expr {
    if routes_classes::has_operators(a) || routes_classes::has_operators(b) {
        return routes_classes::operator(op, a, b);
    }
    let f = match op {
        Kind::Add => ops::add,
        Kind::Sub => ops::sub,
        Kind::Mult => ops::mul,
        Kind::Div => ops::div,
        Kind::Mod => ops::rem,
        Kind::Pow => ops::pow,
        Kind::FloorDiv => ops::floordiv,
        Kind::BitAnd => ops::bitand,
        Kind::BitOr => ops::bitor,
        Kind::BitXor => ops::bitxor,
        Kind::LShift => ops::shl,
        Kind::RShift => ops::shr,
        Kind::MatMult => {
            if [a, b].iter().any(|e| operators::is_symbolic(e)) {
                return operators::binary("matmul", a, b);
            }
            if [a, b].iter().all(|e| is_plain(e)) {
                unsupported(op, &Obj::Expr(a.clone()), &Obj::Expr(b.clone()));
            }
            not_ported("the @ operator")
        }
        _ => unreachable!("not a binary operator"),
    };
    f(a, b)
}

/// An ordinary expression or Boolean: not a container, a set or another
/// object with operators and methods of its own.
pub fn is_plain(e: &Expr) -> bool {
    e.is_a(Tag::Expr) || e.is_a(Tag::Boolean)
}

/// Whether the Python object `o` takes part in the operators of `e`, a
/// container or set, as what sympify makes of it.
fn is_simple_operand(e: &Expr, o: &Obj) -> bool {
    num(o).is_some() && !matches!(o, Obj::Bool(_))
        || matches!(o, Obj::None | Obj::Str(_))
        || e.is_cls(C::Tuple) && matches!(o, Obj::Tuple(_))
}

/// `a op b` where one is the SymPy object `e` and the other the Python
/// object `o`.
fn mixed_binop(op: Kind, a: &Obj, b: &Obj, e: &Expr, o: &Obj) -> Obj {
    let left = matches!(a, Obj::Expr(_));
    if e.is_a(Tag::SeqBase) && !(op == Kind::Mod && !left) {
        return super::routes_sequences::mixed_operator(op == Kind::Sub && !left, e, o);
    }
    if e.is_a(Tag::Set) && !e.info().area {
        return match super::routes_sets::mixed_binop(op, e, o, matches!(a, Obj::Expr(_))) {
            Some(r) => Obj::Expr(r),
            None => unsupported(op, a, b),
        };
    }
    if !is_plain(e) && !is_simple_operand(e, o) {
        not_ported(format!("a Python operator on a {}", e.class_name()));
    }
    if routes_classes::has_operators(e) && num(o).is_some() {
        let o = sympify_strict(o);
        return Obj::Expr(if left {
            expr_binop(op, e, &o)
        } else {
            expr_binop(op, &o, e)
        });
    }
    if e.is_Integer() {
        // Integer.__rfloordiv__ is Integer(Integer(other).p // self.p).
        if op == Kind::FloorDiv && !left {
            return Obj::Expr(ops::floordiv(&new_integer(o), e));
        }
        // Integer's methods check isinstance(other, int), which a bool
        // passes; those it inherits sympify a bool to true or false.
        if let Obj::Bool(v) = o
            && !matches!(op, Kind::Div | Kind::FloorDiv | Kind::Pow | Kind::MatMult)
        {
            let v = Obj::Int(Int::from(i64::from(*v)));
            return if left {
                binop(op, a, &v)
            } else {
                binop(op, &v, b)
            };
        }
    }
    if num(o).is_some() {
        let o = sympify_strict(o);
        // With evaluate(False) Integer.__radd__ and __rmul__ end in
        // Rational.__add__ and __mul__: Add(self, other).
        if !left
            && e.is_Rational()
            && matches!(op, Kind::Add | Kind::Mult)
            && !crate::ctx::evaluate()
        {
            return Obj::Expr(expr_binop(op, e, &o));
        }
        return Obj::Expr(if left {
            expr_binop(op, e, &o)
        } else {
            match op {
                Kind::Add => ops::reflected::add(&o, e),
                Kind::Sub => ops::reflected::sub(&o, e),
                Kind::Mult => ops::reflected::mul(&o, e),
                Kind::Div => ops::reflected::div(&o, e),
                Kind::Mod => ops::reflected::rem(&o, e),
                Kind::FloorDiv => ops::reflected::floordiv(&o, e),
                _ => expr_binop(op, &o, e),
            }
        });
    }
    if e.is_cls(C::Tuple) && matches!(o, Obj::Tuple(_)) && op == Kind::Add {
        let o = sympify_strict(o);
        return Obj::Expr(if left {
            expr_binop(op, e, &o)
        } else {
            expr_binop(op, &o, e)
        });
    }
    if matches!(o, Obj::Dict(_) | Obj::Lambda(_)) {
        not_ported("operators on a SymPy object and a dict or function");
    }
    // NaN's own methods return it for whatever sympify(strict=True) takes
    // and for what has an _op_priority (the Expr classes).
    if e.is_cls(C::NaN) && left && matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div) {
        match o {
            Obj::Tuple(_) | Obj::Set(_) => {
                sympify_strict(o);
                return a.clone();
            }
            Obj::UndefFunction(_) => return a.clone(),
            Obj::Entry(en) if en.kind == NsKind::Type => not_ported("operators on nan and a class"),
            _ => {}
        }
    }
    if e.is_a(Tag::BooleanAtom)
        && !matches!(
            op,
            Kind::BitAnd | Kind::BitOr | Kind::BitXor | Kind::LShift | Kind::RShift | Kind::MatMult
        )
    {
        type_error("BooleanAtom not allowed in this context.");
    }
    if op == Kind::Mult
        && let Some(v) = repeat_sequence(a, b)
    {
        return v;
    }
    if op == Kind::Mod && matches!(a, Obj::Bytes(_)) {
        not_ported("Python string formatting");
    }
    if let Obj::Entry(en) = o
        && !is_opaque(en)
    {
        not_ported(format!("operators on {}", en.target));
    }
    unsupported(op, a, b)
}

/// Whether `e[i]` and `x in e` may work: a name from outside the parser's
/// tables (`sympy.parsing.sympy_parser.T`) can be more than a function.
fn maybe_container(e: &NsEntry) -> bool {
    !is_opaque(e) || e.kind == NsKind::Callable && !e.target.starts_with("object:")
}

/// A class, a function, or an object of a class that defines no operators:
/// all Python can do with it is compare its identity.
pub fn is_opaque(e: &NsEntry) -> bool {
    matches!(
        e.kind,
        NsKind::Type | NsKind::Callable | NsKind::AssumptionKeys
    ) || matches!(
        e.target,
        "object:SingletonRegistry" | "object:NotImplementedType"
    ) || is_enum_member(e.target)
}

/// Whether this is the path of a member of an `Enum` of SymPy.
fn is_enum_member(path: &str) -> bool {
    let class = path
        .rsplit_once('.')
        .and_then(|(c, _)| super::instance::class_row(c));
    class.is_some_and(|c| c.mro.contains(&"enum.Enum"))
}

/// `operator.index(o)` for the objects that have `__index__`.
pub fn index(o: &Obj) -> Option<Int> {
    match o {
        Obj::Int(i) => Some(i.clone()),
        Obj::Bool(b) => Some(Int::from(i64::from(*b))),
        Obj::Expr(e) => e.as_int().cloned(),
        o @ Obj::Inst(_) if let Some(n) = super::numpy::whole_number(o) => Some(n),
        o @ Obj::Inst(_) => match super::pyrun::index(o)? {
            Obj::Int(i) => Some(i),
            Obj::Bool(b) => Some(Int::from(i64::from(b))),
            o => type_error(format!(
                "__index__ returned non-int (type {})",
                type_name(&o)
            )),
        },
        _ => None,
    }
}

/// `sequence * n` and `n * sequence`.
fn repeat_sequence(a: &Obj, b: &Obj) -> Option<Obj> {
    let is_seq = |o: &Obj| {
        matches!(
            o,
            Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Bytes(_)
        )
    };
    let (seq, n) = if is_seq(a) { (a, b) } else { (b, a) };
    if !is_seq(seq) {
        return None;
    }
    let n = index(n)?;
    if n.as_i64().is_none() {
        raise(
            ErrorKind::OverflowError,
            "cannot fit 'int' into an index-sized integer",
        );
    }
    let n = if n.is_negative() {
        0
    } else {
        n.as_usize().unwrap_or(usize::MAX)
    };
    let many = |v: &[Obj]| -> Vec<Obj> {
        room_for(v.len().saturating_mul(n));
        let mut all = Vec::with_capacity(v.len() * n);
        if !v.is_empty() {
            all.extend(v.iter().cycle().take(v.len() * n).cloned());
        }
        all
    };
    Some(match seq {
        Obj::Str(s) => {
            rsympy_num::limit::room(s.len().saturating_mul(n));
            Obj::str(&s.repeat(if s.is_empty() { 0 } else { n }))
        }
        Obj::Tuple(t) => Obj::tuple(many(t)),
        Obj::List(l) => Obj::list(many(&l.borrow())),
        _ => not_ported("repeating bytes"),
    })
}

/// Python's `MemoryError` if a list of `n` items is too long.
pub(crate) fn room_for(n: usize) {
    rsympy_num::limit::before_items(n, size_of::<Obj>(), String::new);
}

fn zero_division(msg: &str) -> ! {
    raise(ErrorKind::ZeroDivisionError, msg)
}

/// `float(i)`.
pub(super) fn int_to_float(i: &Int) -> f64 {
    match i.to_f64() {
        Some(x) if x.is_finite() => x,
        _ => raise(
            ErrorKind::OverflowError,
            "int too large to convert to float",
        ),
    }
}

/// `a op b` for two Python numbers.
fn num_binop(op: Kind, x: Num, y: Num, bools: bool, a: &Obj, b: &Obj) -> Obj {
    use Num::{C as Cx, F, I};
    match (x, y) {
        (I(x), I(y)) => int_binop(op, &x, &y, bools, a, b),
        (I(x), F(y)) => float_binop(op, int_to_float(&x), y, a, b),
        (F(x), I(y)) => float_binop(op, x, int_to_float(&y), a, b),
        (F(x), F(y)) => float_binop(op, x, y, a, b),
        (x, y) => {
            let complex = |v: Num| match v {
                I(i) => (int_to_float(&i), 0.0),
                F(x) => (x, 0.0),
                Cx(re, im) => (re, im),
            };
            let ((ar, ai), (br, bi)) = (complex(x), complex(y));
            match op {
                Kind::Add => Obj::Complex(ar + br, ai + bi),
                Kind::Sub => Obj::Complex(ar - br, ai - bi),
                Kind::Mult => Obj::Complex(ar * br - ai * bi, ar * bi + ai * br),
                Kind::Div => calls::complex_div((ar, ai), (br, bi)),
                Kind::Pow => super::lambdify::complex_pow((ar, ai), (br, bi)),
                _ => unsupported(op, a, b),
            }
        }
    }
}

/// How an int compares with a float, by their exact values.
fn int_cmp_float(i: &Int, x: f64) -> Option<std::cmp::Ordering> {
    match Int::from_f64_trunc(x) {
        Some(whole) => Some(i.cmp(&whole).then_with(|| {
            // (the part that was cut off, exact as well)
            0.0f64.partial_cmp(&x.fract()).expect("finite")
        })),
        // an infinity, or NaN
        None => 0.0f64.partial_cmp(&x),
    }
}

fn int_binop(op: Kind, x: &Int, y: &Int, bools: bool, a: &Obj, b: &Obj) -> Obj {
    let small = |i: &Int| i.as_i64().filter(|v| v.unsigned_abs() <= 1 << 53);
    let bitwise = |f: fn(i64, i64) -> i64| match (x.as_i64(), y.as_i64()) {
        (Some(p), Some(q)) if bools => Obj::Bool(f(p, q) != 0),
        (Some(p), Some(q)) => Obj::Int(Int::from(f(p, q))),
        _ => {
            // (a | b and a ^ b from the bits that both have)
            let both = x & y;
            let all = &(x + y) - &both;
            Obj::Int(match op {
                Kind::BitAnd => both,
                Kind::BitOr => all,
                _ => &all - &both,
            })
        }
    };
    let shift = || {
        if y.is_negative() {
            raise(ErrorKind::ValueError, "negative shift count");
        }
        match y.as_u64() {
            Some(n) if n <= 1 << 26 => n,
            _ => not_ported("a very large shift"),
        }
    };
    Obj::Int(match op {
        Kind::Add => x + y,
        Kind::Sub => x - y,
        Kind::Mult => x * y,
        Kind::FloorDiv => x
            .floor_div(y)
            .unwrap_or_else(|_| zero_division("integer division or modulo by zero")),
        Kind::Mod => x
            .py_mod(y)
            .unwrap_or_else(|_| zero_division("integer modulo by zero")),
        Kind::Div => {
            if y.is_zero() {
                zero_division("division by zero");
            }
            return match (small(x), small(y)) {
                (Some(p), Some(q)) => Obj::Float(p as f64 / q as f64),
                _ => Obj::Float(divided(x, y)),
            };
        }
        Kind::Pow => {
            if y.is_negative() {
                return float_binop(op, int_to_float(x), int_to_float(y), a, b);
            }
            let result_bits = x
                .bit_length()
                .saturating_mul(y.as_u64().unwrap_or(u64::MAX));
            if x.bit_length() > 1 && result_bits > 1 << 28 {
                not_ported("a very large Python int power");
            }
            match y.as_u64() {
                Some(n) => x.pow(n),
                // 0, 1 or -1 to a huge power
                None if x.is_negative() && y.is_even() => Int::from(1),
                None => x.clone(),
            }
        }
        Kind::LShift => x << shift(),
        Kind::RShift => x >> shift(),
        Kind::BitAnd => return bitwise(|p, q| p & q),
        Kind::BitOr => return bitwise(|p, q| p | q),
        Kind::BitXor => return bitwise(|p, q| p ^ q),
        _ => unsupported(op, a, b),
    })
}

/// `x / y`, rounded once.
fn divided(x: &Int, y: &Int) -> f64 {
    // (a quotient of at least 64 bits, its last one set if a rest is left)
    let shift = 66 + y.bit_length() as i64 - x.bit_length() as i64;
    let (p, q) = (x.abs(), y.abs());
    let (p, q) = match shift {
        0.. => (p << shift.unsigned_abs(), q),
        _ => (p, q << shift.unsigned_abs()),
    };
    let (mut n, rest) = p.div_mod(&q).expect("not zero");
    if !rest.is_zero() && n.is_even() {
        n = &n + &Int::from(1);
    }
    let digits = n.to_f64().expect("of about 66 bits");
    let size = 66 - shift;
    if size > 1025 {
        raise(
            ErrorKind::OverflowError,
            "integer division result too large for a float",
        );
    }
    if size < -1020 && !n.is_zero() {
        not_ported("a quotient of ints that is nearly 0");
    }
    // (in two steps, as 2**-shift itself may be out of range)
    let half = (-shift / 2) as i32;
    let value = digits * 2f64.powi(half) * 2f64.powi(-shift as i32 - half);
    if value.is_infinite() {
        raise(
            ErrorKind::OverflowError,
            "integer division result too large for a float",
        );
    }
    if x.is_negative() == y.is_negative() {
        value
    } else {
        -value
    }
}

fn float_binop(op: Kind, x: f64, y: f64, a: &Obj, b: &Obj) -> Obj {
    // float_divmod
    let divmod = || {
        if y == 0.0 {
            zero_division("float modulo by zero");
        }
        let mut m = x % y;
        let mut div = (x - m) / y;
        if m != 0.0 {
            if (y < 0.0) != (m < 0.0) {
                m += y;
                div -= 1.0;
            }
        } else {
            m = 0f64.copysign(y);
        }
        let q = if div != 0.0 {
            let f = div.floor();
            if div - f > 0.5 { f + 1.0 } else { f }
        } else {
            0f64.copysign(x / y)
        };
        (q, m)
    };
    Obj::Float(match op {
        Kind::Add => x + y,
        Kind::Sub => x - y,
        Kind::Mult => x * y,
        Kind::Div => {
            if y == 0.0 {
                zero_division("float division by zero");
            }
            x / y
        }
        Kind::FloorDiv => divmod().0,
        Kind::Mod => divmod().1,
        Kind::Pow => {
            if x == 0.0 && y < 0.0 {
                zero_division("0.0 cannot be raised to a negative power");
            }
            if x < 0.0 && x.is_finite() && y.is_finite() && y != y.floor() {
                return float_pow_complex(x, y);
            }
            let r = x.powf(y);
            if r.is_infinite() && x.is_finite() && y.is_finite() {
                raise(
                    ErrorKind::OverflowError,
                    "(34, 'Numerical result out of range')",
                );
            }
            r
        }
        _ => unsupported(op, a, b),
    })
}

/// `op a`.
pub fn unary(op: Kind, a: &Obj) -> Obj {
    if op == Kind::Not {
        return Obj::Bool(!a.truthy());
    }
    if op == Kind::USub
        && let Some(v) = super::numpy::negative(a)
    {
        return v;
    }
    if !super::shortcuts::is_simple(a)
        && let Some(v) = areas::unary(op, a)
    {
        return v;
    }
    if let Obj::Matrix(m) = a {
        return match op {
            Kind::USub => matobj::wrap(m.borrow().neg()),
            _ => type_error("bad operand type for a unary operator: a matrix"),
        };
    }
    if objects::involved(a) {
        return objects::unary(op, a);
    }
    if polyobj::is_ours(a) {
        return polyobj::unary(op, a);
    }
    if let Obj::Expr(e) = a {
        if e.is_a(Tag::SeqBase) && op == Kind::USub {
            return Obj::Expr(ops::neg(e)); // (it has no other)
        }
        if !is_plain(e) && !e.is_a(Tag::SeqBase) {
            not_ported(format!("a unary operator on a {}", e.class_name()));
        }
        return Obj::Expr(match op {
            Kind::USub => ops::neg(e),
            Kind::Invert => ops::invert(e),
            // Expr.__pos__
            _ if e.is_a(Tag::Expr) => e.clone(),
            _ => type_error("bad operand type for unary +"),
        });
    }
    match (op, num(a)) {
        (Kind::USub, Some(Num::I(i))) => Obj::Int(-i),
        (Kind::USub, Some(Num::F(x))) => Obj::Float(-x),
        (Kind::USub, Some(Num::C(re, im))) => Obj::Complex(-re, -im),
        (Kind::UAdd, Some(Num::I(i))) => Obj::Int(i),
        (Kind::UAdd, Some(_)) => a.clone(),
        (Kind::Invert, Some(Num::I(i))) => Obj::Int(-i - Int::from(1)),
        _ => {
            if let Obj::Entry(e) = a
                && !is_opaque(e)
            {
                not_ported(format!("a unary operator on {}", e.target));
            }
            type_error(format!("bad operand type for unary: '{}'", type_name(a)))
        }
    }
}

// ---------------------------------------------------------------------------
// comparisons

pub fn compare_op(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let Some(v) = super::numpy::quick_binop(op, a, b) {
        return v;
    }
    if super::numpy::on()
        && let Some(v) = super::numpy::compare(op, a, b)
    {
        return v;
    }
    if matches!(op, Kind::Eq | Kind::NotEq)
        && matches!(a, Obj::Inst(_))
        && let name = if op == Kind::Eq { "__eq__" } else { "__ne__" }
        && let Some(v) = super::pyrun::classes::equality(name, a, b)
    {
        return v;
    }
    if let (Obj::Int(x), Obj::Int(y)) = (a, b) {
        match op {
            Kind::Eq => return Obj::Bool(x == y),
            Kind::NotEq => return Obj::Bool(x != y),
            Kind::Lt => return Obj::Bool(x < y),
            Kind::LtE => return Obj::Bool(x <= y),
            Kind::Gt => return Obj::Bool(x > y),
            Kind::GtE => return Obj::Bool(x >= y),
            _ => {}
        }
    }
    match op {
        Kind::Eq | Kind::NotEq | Kind::Lt | Kind::LtE | Kind::Gt | Kind::GtE
            if let (Obj::Expr(e), Some(n)) = (a, numeric::python_number(b)) =>
        {
            let r = compare_op(op, a, &n);
            // Infinity.__eq__ gives `other == float('inf')`, which is numpy's
            if matches!(r, Obj::Bool(_)) && matches!(e.cls(), C::Infinity | C::NegativeInfinity) {
                numeric::Value::from(r).numpy().into_obj()
            } else {
                r
            }
        }
        Kind::Eq | Kind::NotEq | Kind::Lt | Kind::LtE | Kind::Gt | Kind::GtE
            if let (Some(n), Obj::Expr(_)) = (numeric::python_number(a), b) =>
        {
            compare_op(op, &n, b)
        }
        Kind::Eq
            if (super::protocol::handles(a).or(super::protocol::handles(b))).is_some()
                && areas::eq(a, b).is_none()
                && !(matobj::is_matrix(a) || matobj::is_matrix(b)) =>
        {
            super::protocol::eq_value(a, b)
        }
        Kind::Eq => Obj::Bool(py_eq(a, b)),
        Kind::NotEq
            if super::protocol::handles(a)
                .or(super::protocol::handles(b))
                .is_some() =>
        {
            super::protocol::ne(a, b)
        }
        Kind::NotEq => Obj::Bool(!py_eq(a, b)),
        Kind::Is => Obj::Bool(is_same_object(a, b)),
        Kind::IsNot => Obj::Bool(!is_same_object(a, b)),
        Kind::In => Obj::Bool(contains(b, a)),
        Kind::NotIn => Obj::Bool(!contains(b, a)),
        Kind::Lt => order(CmpOp::Lt, a, b),
        Kind::LtE => order(CmpOp::Le, a, b),
        Kind::Gt => order(CmpOp::Gt, a, b),
        Kind::GtE => order(CmpOp::Ge, a, b),
        _ => unreachable!("not a comparison operator"),
    }
}

/// `e.args == o` for what is no SymPy object.
fn args_eq(e: &Expr, o: &Obj) -> Option<bool> {
    Some(match o {
        Obj::Tuple(t) => {
            let args: Vec<Obj> = e.args().iter().cloned().map(Obj::Expr).collect();
            seq_eq(&args, t)
        }
        Obj::None
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Str(_)
        | Obj::List(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::PyRange(..)
        | Obj::Ellipsis => false,
        _ => return None,
    })
}

/// `a == b`, as a `bool`.
pub fn py_eq(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Int(a), Obj::Int(b)) => return a == b,
        (Obj::Str(a), Obj::Str(b)) => return a == b,
        (Obj::Int(_), Obj::Str(_)) | (Obj::Str(_), Obj::Int(_)) => return false,
        _ => {}
    }
    if super::shortcuts::is_simple(a) && super::shortcuts::is_simple(b) {
        return simple_eq(a, b);
    }
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b)
        && let Some(v) = super::protocol::same_object(x, y)
    {
        return v;
    }
    if let Some(v) = areas::eq(a, b) {
        return v;
    }
    if matobj::is_matrix(a) || matobj::is_matrix(b) {
        let plain = |o: &Obj| match o {
            Obj::Inst(i) => super::protocol::matrix_of(i),
            _ => None,
        };
        if let Some(m) = plain(a) {
            return matobj::eq(&m, b);
        }
        if let Some(m) = plain(b) {
            return matobj::eq(a, &m);
        }
        return matobj::eq(a, b);
    }
    if let Some(v) = super::core::views::same_set(a, b) {
        return v;
    }
    if objects::involved(a) || objects::involved(b) {
        if super::numpy::on()
            && let Some(v) = super::numpy::compare(Kind::Eq, a, b)
        {
            return v.truthy();
        }
        return objects::eq(a, b);
    }
    if polyobj::is_ours(a) || polyobj::is_ours(b) {
        return polyobj::py_eq(a, b);
    }
    simple_eq(a, b)
}

/// [`py_eq`] of objects that no part of the packages has to look at.
fn simple_eq(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Kind(a), Obj::Kind(b)) => a == b,
        (Obj::Expr(x), Obj::Expr(y)) => {
            routes_classes::equals(x, y).unwrap_or_else(|| numbers::py_eq(x, y))
        }
        (Obj::Expr(e), o) | (o, Obj::Expr(e)) => match o {
            Obj::Bool(v) => boolalg::eq_py_bool(e, *v),
            _ if !matches!(o, Obj::Tuple(_))
                && let Some(v) = routes_gaps::eq_python(e, o) =>
            {
                v
            }
            // Tuple.__eq__: self.args == other
            _ if matches!(e.cls(), C::Tuple | C::TupleArg | C::ExprCondPair)
                && let Some(v) = args_eq(e, o) =>
            {
                v
            }
            Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => {
                if !is_plain(e) && !e.is_a(Tag::SeqBase) && !e.is_cls(C::Basic) {
                    not_ported(format!("{} == a Python number", e.class_name()));
                }
                numbers::py_eq(e, &sympify_strict(o))
            }
            // (`Basic.__eq__` converts only what others registered)
            Obj::PyRange(..) => false,
            // Equal to nothing that sympify makes no expression of.
            Obj::None | Obj::Str(_) | Obj::List(_) | Obj::Ellipsis | Obj::UndefFunction(_)
                if is_plain(e) || e.is_a(Tag::SeqBase) =>
            {
                false
            }
            Obj::Entry(en) if is_plain(e) && is_opaque(en) => false,
            Obj::Tuple(v) if is_plain(e) => {
                // (only strings can be such that sympify fails)
                if !v
                    .iter()
                    .all(|x| matches!(x, Obj::List(_) | Obj::Dict(_)) || num(x).is_some())
                {
                    sympify_strict(o);
                }
                false
            }
            // a Tuple, or what cannot be sympified: no Set
            Obj::Tuple(_) if e.is_a(Tag::Set) => false,
            // FiniteSet.__eq__: self._args_set == other
            Obj::Set(v) if e.is_cls(C::FiniteSet) => {
                let has = |x: &Expr| v.iter().any(|y| py_eq(&Obj::Expr(x.clone()), y));
                e.args().len() == v.len() && e.args().iter().all(has)
            }
            // no converter for a set to a Set, and no Set is a set
            Obj::Set(_) | Obj::FrozenSet(_) if !e.is_a(Tag::Set) => false,
            // no converter for the class of a class
            Obj::None => false,
            Obj::Entry(en) if en.kind == NsKind::Type => false,
            // Dict.__eq__: self == Dict(other)
            Obj::Dict(_) if e.is_cls(C::Dict) => *e == sympify_strict(o),
            _ => not_ported("comparing a SymPy object with another Python object"),
        },
        (Obj::Run(x), Obj::Run(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        // the same method of the same function
        (Obj::Method(x), Obj::Method(y))
            if x.1 == y.1
                && matches!((&x.0, &y.0), (Obj::Lambda(f), Obj::Lambda(g)) if std::rc::Rc::ptr_eq(f, g)) =>
        {
            true
        }
        // the functions of classes, `Matrix.det`
        (Obj::Method(x), Obj::Method(y))
            if x.1 == y.1
                && matches!((&x.0, &y.0), (Obj::Entry(f), Obj::Entry(g)) if f.target == g.target) =>
        {
            true
        }
        (Obj::Run(x), Obj::Run(y))
            if let (PyObj::Closure(f), PyObj::Closure(g)) = (&**x, &**y)
                && (&f.module, &f.name, f.index) == (&g.module, &g.name, g.index) =>
        {
            not_ported("object identity")
        }
        _ => match (num(a), num(b)) {
            (Some(x), Some(y)) => num_eq(&x, &y),
            _ => match (a, b) {
                (Obj::Entry(x), Obj::Entry(y)) if is_opaque(x) && is_opaque(y) => {
                    x.target == y.target
                }
                (Obj::Entry(x), _) | (_, Obj::Entry(x)) if !is_opaque(x) => {
                    not_ported(format!("comparing {} with ==", x.target))
                }
                (Obj::None, Obj::None) | (Obj::Ellipsis, Obj::Ellipsis) => true,
                (Obj::Str(x), Obj::Str(y)) => x == y,
                (Obj::Bytes(x), Obj::Bytes(y)) => x == y,
                (Obj::Tuple(x), Obj::Tuple(y)) => seq_eq(x, y),
                (Obj::List(x), Obj::List(y)) => seq_eq(&x.borrow(), &y.borrow()),
                (Obj::UndefFunction(x), Obj::UndefFunction(y)) => {
                    // UndefinedFunction.__eq__: class_key() and _kwargs
                    **x == **y
                }
                (Obj::Set(x) | Obj::FrozenSet(x), Obj::Set(y) | Obj::FrozenSet(y)) => {
                    let all = || x.iter().all(|a| y.has(a));
                    x.len() == y.len() && all()
                }
                (Obj::Dict(x), Obj::Dict(y)) => {
                    let (x, y) = (x.borrow(), y.borrow());
                    x.len() == y.len()
                        && x.iter()
                            .all(|(k, v)| y.get_key(k).is_some_and(|w| py_eq(v, w)))
                }
                (Obj::Dict(_), o) | (o, Obj::Dict(_))
                    if num(o).is_some()
                        || matches!(
                            o,
                            Obj::None
                                | Obj::Str(_)
                                | Obj::Bytes(_)
                                | Obj::Tuple(_)
                                | Obj::List(_)
                                | Obj::Set(_)
                                | Obj::FrozenSet(_)
                        ) =>
                {
                    false
                }
                (
                    Obj::None | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Set(_),
                    Obj::Dict(_),
                )
                | (
                    Obj::Dict(_),
                    Obj::None | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Set(_),
                ) => false,
                // (the sort keys of one function, which may have been read twice)
                (Obj::Method(x), Obj::Method(y))
                    if x.1 == "__str__"
                        && y.1 == "__str__"
                        && matches!((&x.0, &y.0), (Obj::Lambda(f), Obj::Lambda(g))
                            if f.source.is_some() && f.source == g.source) =>
                {
                    true
                }
                // (what a class holds, read from the same class twice)
                (Obj::Method(x), Obj::Method(y))
                    if x.1 == y.1 && x.0.is_type() && py_eq(&x.0, &y.0) =>
                {
                    true
                }
                // (their `__eq__` knows nothing of the others)
                (
                    Obj::Dict(_) | Obj::PyRange(..),
                    Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Str(_) | Obj::None,
                )
                | (
                    Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Str(_) | Obj::None,
                    Obj::Dict(_) | Obj::PyRange(..),
                ) => false,
                (x @ Obj::PyRange(first, _, by), y @ Obj::PyRange(other, _, step)) => {
                    let n = py_range_len(x);
                    n == py_range_len(y) && (n == 0 || first == other && (n == 1 || by == step))
                }
                (
                    Obj::PyRange(..),
                    Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::FrozenSet(_) | Obj::Dict(_),
                )
                | (
                    Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::FrozenSet(_) | Obj::Dict(_),
                    Obj::PyRange(..),
                ) => false,
                // (functions, and data of other types)
                (
                    Obj::Dict(_) | Obj::Slice(_) | Obj::Lambda(_) | Obj::Method(_),
                    Obj::Int(_)
                    | Obj::Bool(_)
                    | Obj::Float(_)
                    | Obj::Str(_)
                    | Obj::None
                    | Obj::List(_)
                    | Obj::Tuple(_)
                    | Obj::Set(_)
                    | Obj::FrozenSet(_),
                )
                | (
                    Obj::Int(_)
                    | Obj::Bool(_)
                    | Obj::Float(_)
                    | Obj::Str(_)
                    | Obj::None
                    | Obj::List(_)
                    | Obj::Tuple(_)
                    | Obj::Set(_)
                    | Obj::FrozenSet(_),
                    Obj::Dict(_) | Obj::Slice(_) | Obj::Lambda(_) | Obj::Method(_),
                ) => false,
                (
                    Obj::Dict(_)
                    | Obj::PyRange(..)
                    | Obj::Slice(_)
                    | Obj::Lambda(_)
                    | Obj::Method(_)
                    | Obj::Printer(_),
                    _,
                )
                | (
                    _,
                    Obj::Dict(_)
                    | Obj::PyRange(..)
                    | Obj::Slice(_)
                    | Obj::Lambda(_)
                    | Obj::Method(_)
                    | Obj::Printer(_),
                ) => not_ported("comparing these Python objects"),
                // objects of different types
                _ => false,
            },
        },
    }
}

/// `==` of two lists or tuples: their items may be identical or equal.
fn seq_eq(x: &[Obj], y: &[Obj]) -> bool {
    x.len() == y.len() && x.iter().zip(y).all(|(a, b)| py_eq(a, b))
}

fn num_eq(x: &Num, y: &Num) -> bool {
    match (x, y) {
        (Num::I(a), Num::I(b)) => a == b,
        (Num::F(a), Num::F(b)) => a == b,
        (Num::I(i), Num::F(f)) | (Num::F(f), Num::I(i)) => {
            f.is_finite() && f.fract() == 0.0 && Int::from_f64_trunc(*f).as_ref() == Some(i)
        }
        (Num::C(re, im), Num::C(re2, im2)) => re == re2 && im == im2,
        (Num::C(re, im), other) | (other, Num::C(re, im)) => {
            *im == 0.0 && num_eq(&Num::F(*re), other)
        }
    }
}

/// `a is b`, where that can be told.
pub(crate) fn is_same_object(a: &Obj, b: &Obj) -> bool {
    if super::members::is_held(a) || super::members::is_held(b) {
        // (its own comparison only knows whether it is the same attribute)
        let (held, other) = if super::members::is_held(a) {
            (a, b)
        } else {
            (b, a)
        };
        return py_eq(held, other);
    }
    match (a, b) {
        (Obj::Inst(x), Obj::Inst(y)) => objects::same_object(x, y),
        (Obj::MadeClass(x), Obj::MadeClass(y)) => std::rc::Rc::ptr_eq(x, y),
        (Obj::None, Obj::None) | (Obj::Ellipsis, Obj::Ellipsis) => true,
        (Obj::Bool(x), Obj::Bool(y)) => x == y,
        (Obj::Expr(x), Obj::Expr(y)) => {
            // Equal singletons, and equal results of cached constructors,
            // are the same object.
            let cached = |e: &Expr| e.args().is_empty() && !e.is_Float();
            if x.is_cls(C::Basic) && cached(x) {
                return x.ptr_eq(y);
            }
            // (`Application.__new__` is cached too)
            if x == y && !x.ptr_eq(y) && !cached(x) && !x.is_a(Tag::Application) {
                not_ported("whether two equal SymPy objects are the same object");
            }
            x == y
        }
        // (there is one object of a Kind for each value)
        (Obj::Kind(_), _) | (_, Obj::Kind(_)) => py_eq(a, b),
        (Obj::Entry(x), Obj::Entry(y)) => x.target == y.target,
        (Obj::List(x), Obj::List(y)) => std::rc::Rc::ptr_eq(x, y),
        (Obj::Dict(x), Obj::Dict(y)) => std::rc::Rc::ptr_eq(x, y),
        (Obj::Lambda(x), Obj::Lambda(y)) => std::rc::Rc::ptr_eq(x, y),
        (Obj::Iter(x), Obj::Iter(y)) => std::rc::Rc::ptr_eq(x, y),
        (Obj::Py(x), Obj::Py(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::Elem(x), Obj::Elem(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::Dmp(x), Obj::Dmp(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::UndefFunction(x), Obj::UndefFunction(y)) if x == y => {
            std::sync::Arc::ptr_eq(x, y)
                || not_ported("whether two equal functions are the same object")
        }
        (Obj::Int(x), Obj::Int(y)) if x != y => false,
        (Obj::Str(x), Obj::Str(y)) if x != y => false,
        (Obj::Tuple(x), Obj::Tuple(y)) if x.len() != y.len() => false,
        // (there is one empty tuple)
        (Obj::Tuple(x), Obj::Tuple(_)) if x.is_empty() => true,
        (Obj::Float(x), Obj::Float(y)) if x != y && !x.is_nan() => false,
        // (SymPy has one name for each infinity, `ninf`)
        (Obj::Float(x), Obj::Float(_)) if x.is_infinite() => true,
        (Obj::Elem(x), Obj::Elem(y)) if x.0 != y.0 || x.1 != y.1 => false,
        (Obj::Elem(x), Obj::Elem(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::Tuple(x), Obj::Tuple(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::Py(x), Obj::Py(y)) if std::rc::Rc::ptr_eq(x, y) => true,
        (Obj::Py(_), o) | (o, Obj::Py(_)) if !matches!(o, Obj::Py(_)) => false,
        (Obj::Py(_), Obj::Py(_)) if super::numpy::is_array(a) => false,
        (Obj::Py(x), _) if !x.eq(b) => false,
        (Obj::Py(x), Obj::Py(_)) => x
            .same(b)
            .unwrap_or_else(|| not_ported("whether two equal Python objects are the same object")),
        (Obj::Domain(x), Obj::Domain(y)) if x != y => false,
        // (there is one of each)
        (Obj::Domain(Dom::Ext(x)), Obj::Domain(Dom::Ext(y))) => std::sync::Arc::ptr_eq(x, y),
        (Obj::Domain(Dom::ZZ | Dom::QQ | Dom::ZZI | Dom::QQI), Obj::Domain(_)) => true,
        (Obj::Int(x), Obj::Int(_)) if *x >= Int::from(-5) && *x <= Int::from(256) => true,
        _ if [a, b].into_iter().any(super::members::is_held) => {
            not_ported("whether the attribute of a class is this object")
        }
        // (also a class of Rust and the same class run from its source)
        _ if super::pyrun::same_class(a, b) => true,
        (Obj::Run(x), Obj::Run(y)) if x.class().is_some() && y.class().is_some() => false,
        _ if std::mem::discriminant(a) != std::mem::discriminant(b) => false,
        _ => not_ported("whether two equal Python objects are the same object"),
    }
}

/// Whether `range(a, b, c)` has this number.
fn in_range((a, b, c): (i64, i64, i64), i: &Int) -> bool {
    let (from, to) = if c > 0 { (a, b) } else { (b, a) };
    i.as_i64().is_some_and(|i| {
        let inside = if c > 0 {
            from <= i && i < to
        } else {
            from < i && i <= to
        };
        inside && (i128::from(i) - i128::from(a)) % i128::from(c) == 0
    })
}

/// `item in container`.
pub(crate) fn contains(container: &Obj, item: &Obj) -> bool {
    let builtin = matches!(
        container,
        Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_) | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_)
    );
    if !(builtin && super::shortcuts::is_simple(item))
        && let Some(v) = areas::contains(container, item)
    {
        return v;
    }
    if let Obj::Py(o) = container
        && let Some(v) = o.contains(item)
    {
        return v;
    }
    if objects::involved(container) {
        return objects::contains(container, item);
    }
    if polyobj::is_ours(container) {
        return polyobj::contains(container, item);
    }
    match container {
        Obj::Dict(d) => {
            check_hashable(item);
            d.borrow().position(item).is_some()
        }
        Obj::Tuple(t) => t.iter().any(|x| py_eq(x, item)),
        Obj::List(l) => l.borrow().iter().any(|x| py_eq(x, item)),
        Obj::Set(v) | Obj::FrozenSet(v) => {
            let item = as_key(item);
            check_hashable(&item);
            v.has(&item)
        }
        Obj::Str(s) => match item {
            Obj::Str(i) => s.contains(&**i),
            _ => type_error("'in <string>' requires string as left operand"),
        },
        Obj::Iter(it) => std::iter::from_fn(|| it.next()).any(|x| py_eq(&x, item)),
        Obj::Expr(e) if e.is_cls(C::MatrixSet) => routes_matrices::contained(e, item),
        Obj::Expr(e) if e.is_a(Tag::SeqBase) => super::dispatch::iterate(container)
            .iter()
            .any(|x| py_eq(x, item)),
        Obj::Expr(e) if crate::accumbounds::is_bounds(e) => {
            crate::accumbounds::contains(e, &sympify_strict(item))
        }
        Obj::Expr(e) if e.is_Order() => crate::order::is_in(&sympify_expr(item), e),
        Obj::Expr(e) if e.is_a(Tag::Set) => crate::sets::is_in(&sympify_strict(item), e),
        Obj::Expr(e)
            if !is_plain(e)
                || matches!(e.cls(), C::AccumulationBounds | C::Indexed | C::IndexedBase) =>
        {
            routes_gaps::contains(e, item)
                .unwrap_or_else(|| not_ported(format!("membership in a {}", e.class_name())))
        }
        Obj::Entry(e) if basic_class(e).is_some() => {
            type_error("argument of type 'type' is not iterable")
        }
        Obj::Entry(e) if e.target == "sympy.polys.rootoftools._reals_cache" => match item {
            Obj::Expr(p) if let Some(p) = crate::polys::poly::Poly::of(p) => {
                crate::polys::rootoftools::has_reals(p)
            }
            o => {
                check_hashable(o);
                false
            }
        },
        Obj::Entry(e) if e.kind == NsKind::Type || maybe_container(e) => {
            not_ported(format!("membership in {}", e.target))
        }
        Obj::Bytes(b) => match item {
            Obj::Bytes(t) => t.is_empty() || b.windows(t.len()).any(|w| w == &**t),
            Obj::Int(i) => match i.as_i64().and_then(|i| u8::try_from(i).ok()) {
                Some(i) => b.contains(&i),
                None => raise(ErrorKind::ValueError, "byte must be in range(0, 256)"),
            },
            _ => not_ported("membership in a bytes"),
        },
        // (a number of numpy's: Python compares it with each item)
        Obj::PyRange(..)
            if let Obj::Inst(i) = item
                && super::numpy::is_number(i.path()) =>
        {
            super::dispatch::iterate(container)
                .iter()
                .any(|x| py_eq(x, item))
        }
        &Obj::PyRange(a, b, c) => match item {
            Obj::Expr(e) if e.is_cls(C::Integer) || e.is_Integer() => in_range((a, b, c), &e.p()),
            Obj::Int(i) => in_range((a, b, c), i),
            Obj::Bool(i) => in_range((a, b, c), &Int::from(i64::from(*i))),
            // (Python compares it with each number)
            item => super::pyobj::py_range(a, b, c).any(|i| py_eq(&Obj::Int(Int::from(i)), item)),
        },
        _ => type_error(format!(
            "argument of type '{}' is not iterable",
            type_name(container)
        )),
    }
}

/// What `e.__ge__(other)` or another ordering method returns, given its
/// answer as a SymPy object: `frac.__ge__` and `frac.__gt__` end in
/// `return not(res)`, which is Python's `False`.
fn python_false(e: &Expr, op: CmpOp, answer: Expr) -> Obj {
    if e.is_cls(C::Frac) && matches!(op, CmpOp::Ge | CmpOp::Gt) && answer.is_cls(C::BooleanFalse) {
        return Obj::Bool(false);
    }
    Obj::Expr(answer)
}

/// `a < b` and the other orderings.
/// The answer `r` of `e op other`: `frac.__gt__` and `__ge__` answer False
/// with a Python bool.
fn symbolic_order(e: &Expr, op: CmpOp, r: Expr) -> Obj {
    if e.is_cls(C::Frac) && matches!(op, CmpOp::Gt | CmpOp::Ge) && r.is_cls(C::BooleanFalse) {
        return Obj::Bool(false);
    }
    Obj::Expr(r)
}

pub(crate) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Obj {
    let known = match (a, b) {
        (Obj::Int(a), Obj::Int(b)) => a.partial_cmp(b),
        (Obj::Float(a), Obj::Float(b)) => a.partial_cmp(b),
        (Obj::Str(a), Obj::Str(b)) => a.partial_cmp(b),
        (Obj::Tuple(a), Obj::Tuple(b)) => return order_seq(op, a, b),
        _ => None,
    };
    if let Some(o) = known {
        return Obj::Bool(match op {
            CmpOp::Lt => o.is_lt(),
            CmpOp::Le => o.is_le(),
            CmpOp::Gt => o.is_gt(),
            CmpOp::Ge => o.is_ge(),
        });
    }
    if let Some(v) = super::core::order(op, a, b) {
        return v;
    }
    if let Some(o) = super::routes_agca::order(a, b) {
        return Obj::Bool(match op {
            CmpOp::Lt => o.is_lt(),
            CmpOp::Le => o.is_le(),
            CmpOp::Gt => o.is_gt(),
            CmpOp::Ge => o.is_ge(),
        });
    }
    if let Some(v) = super::pyrun::classes::order(op, a, b) {
        return v;
    }
    if objects::involved(a) || objects::involved(b) {
        return objects::order(op, a, b);
    }
    let fail = || -> ! {
        type_error(format!(
            "'{}' not supported between instances of '{}' and '{}'",
            op.symbol(),
            type_name(a),
            type_name(b)
        ))
    };
    let own = |o: &Obj| match o {
        Obj::Expr(e) => Some(e.clone()),
        Obj::Int(_) => Some(sympify_strict(o)),
        _ => None,
    };
    if (a.as_expr().is_some() || b.as_expr().is_some())
        && let (Some(x), Some(y)) = (own(a), own(b))
        && let Some(v) = routes_classes::order(op, &x, &y)
    {
        return v;
    }
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if x.is_a(Tag::Set) && y.is_a(Tag::Set) => {
            // FiniteSet.__lt__ and the others; no other set orders
            let (x, y, op) = if x.is_cls(C::FiniteSet) {
                (x, y, op)
            } else if y.is_cls(C::FiniteSet) {
                (y, x, op.reflected())
            } else {
                fail()
            };
            let r = match op {
                CmpOp::Lt => crate::sets::is_proper_subset(x, y),
                CmpOp::Le => crate::sets::is_subset(x, y),
                CmpOp::Gt => crate::sets::is_proper_superset(x, y),
                CmpOp::Ge => crate::sets::is_superset(x, y),
            };
            return r.map_or(Obj::None, Obj::Bool);
        }
        (Obj::Expr(x), Obj::Expr(y)) => {
            return symbolic_order(x, op, relational::richcmp(x, y, op));
        }
        (Obj::Expr(e), o) | (o, Obj::Expr(e)) => {
            // The SymPy object's method, reflected when it is on the right:
            // Python's own types answer NotImplemented.
            let op = if matches!(a, Obj::Expr(_)) {
                op
            } else {
                op.reflected()
            };
            if num(o).is_some() && is_plain(e) {
                return match relational::rich_method(e, &sympify_strict(o), op) {
                    Some(r) => symbolic_order(e, op, r),
                    None => fail(),
                };
            }
            if num(o).is_some() && e.is_cls(C::AccumulationBounds) {
                return symbolic_order(e, op, relational::richcmp(e, &sympify_strict(o), op));
            }
            // (the operators of a Set take sets alone; an ordinal compares
            // with an int, but not with a float)
            if (e.is_a(Tag::Set) || e.is_cls(C::SetExpr))
                && (num(o).is_some() || matches!(o, Obj::None | Obj::Str(_)))
            {
                fail()
            }
            if matches!(
                e.cls(),
                C::Ordinal | C::OmegaPower | C::OrdinalZero | C::OrdinalOmega
            ) && matches!(o, Obj::Float(_) | Obj::None | Obj::Str(_))
                && !matches!(o, Obj::Float(x) if *x == 0.0)
            {
                fail();
            }
            if !is_plain(e)
                || matches!(o, Obj::Dict(_) | Obj::Set(_))
                || matches!(o, Obj::Entry(en) if !is_opaque(en))
            {
                not_ported("ordering a SymPy object and a Python object");
            }
            fail()
        }
        _ => {}
    }
    if polyobj::is_ours(a) || polyobj::is_ours(b) {
        let o = polyobj::order(a, b).unwrap_or_else(|| fail());
        return Obj::Bool(match op {
            CmpOp::Lt => o.is_lt(),
            CmpOp::Le => o.is_le(),
            CmpOp::Gt => o.is_gt(),
            CmpOp::Ge => o.is_ge(),
        });
    }
    let decide = |o: Option<std::cmp::Ordering>| {
        Obj::Bool(match (op, o) {
            (_, None) => false,
            (CmpOp::Lt, Some(o)) => o.is_lt(),
            (CmpOp::Le, Some(o)) => o.is_le(),
            (CmpOp::Gt, Some(o)) => o.is_gt(),
            (CmpOp::Ge, Some(o)) => o.is_ge(),
        })
    };
    match (num(a), num(b)) {
        (Some(Num::I(x)), Some(Num::I(y))) => return decide(Some(x.cmp(&y))),
        (Some(Num::F(x)), Some(Num::F(y))) => return decide(x.partial_cmp(&y)),
        (Some(Num::C(..)), _) | (_, Some(Num::C(..))) => fail(),
        // (an int with a float: Python compares the exact values)
        (Some(Num::I(x)), Some(Num::F(y))) => return decide(int_cmp_float(&x, y)),
        (Some(Num::F(x)), Some(Num::I(y))) => {
            return decide(int_cmp_float(&y, x).map(std::cmp::Ordering::reverse));
        }
        _ => {}
    }
    match (a, b) {
        (Obj::Str(x), Obj::Str(y)) => decide(Some(x.cmp(y))),
        (Obj::Tuple(x), Obj::Tuple(y)) => order_seq(op, x, y),
        (Obj::List(x), Obj::List(y)) => order_seq(op, &x.borrow(), &y.borrow()),
        (Obj::Entry(e), _) | (_, Obj::Entry(e)) if !is_opaque(e) => {
            not_ported("ordering these Python objects")
        }
        // (dicts have no order)
        (Obj::Dict(_), o) | (o, Obj::Dict(_))
            if num(o).is_some()
                || matches!(
                    o,
                    Obj::None | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_)
                ) =>
        {
            fail()
        }
        (Obj::Set(x) | Obj::FrozenSet(x), Obj::Set(y) | Obj::FrozenSet(y)) => {
            let within = |x: &PySet, y: &PySet| x.iter().all(|p| y.has(p));
            Obj::Bool(match op {
                CmpOp::Lt => x.len() < y.len() && within(x, y),
                CmpOp::Le => within(x, y),
                CmpOp::Gt => x.len() > y.len() && within(y, x),
                CmpOp::Ge => within(y, x),
            })
        }
        (Obj::Bytes(x), Obj::Bytes(y)) => decide(Some(x.cmp(y))),
        // (nothing but another set or other bytes compares with them)
        (Obj::Bytes(_) | Obj::Set(_) | Obj::FrozenSet(_), o)
        | (o, Obj::Bytes(_) | Obj::Set(_) | Obj::FrozenSet(_))
            if num(o).is_some()
                || matches!(
                    o,
                    Obj::None
                        | Obj::Str(_)
                        | Obj::Bytes(_)
                        | Obj::Tuple(_)
                        | Obj::List(_)
                        | Obj::Dict(_)
                        | Obj::Set(_)
                        | Obj::FrozenSet(_)
                ) =>
        {
            fail()
        }
        (Obj::Bytes(_) | Obj::Dict(_) | Obj::Set(_), _)
        | (_, Obj::Bytes(_) | Obj::Dict(_) | Obj::Set(_)) => {
            not_ported("ordering these Python objects")
        }
        _ => fail(),
    }
}

/// `x < y` and the other orderings of two lists or tuples: the first items
/// that differ decide, or else the lengths.
fn order_seq(op: CmpOp, x: &[Obj], y: &[Obj]) -> Obj {
    match x.iter().zip(y).find(|(a, b)| !py_eq(a, b)) {
        Some((a, b)) => order(op, a, b),
        None => {
            let len = |v: &[Obj]| Obj::Int(Int::from(v.len() as i64));
            order(op, &len(x), &len(y))
        }
    }
}

// ---------------------------------------------------------------------------
// attributes and subscripts

pub fn getattr(obj: &Obj, name: &str) -> Obj {
    // `FF(n).tp`, a class of SymPy's for each modulus
    if name == "__name__"
        && let Some(n) = super::routes_domain_methods::ff_class_name(obj)
    {
        return Obj::str(&n);
    }
    if let Some(v) = super::members::private(obj, name) {
        return v;
    }
    if let Some(method) = super::members::embedded(obj, name) {
        if method.1 {
            return call(&method.0, vec![obj.clone()], vec![]);
        }
        let bound = super::pyrun::PyObj::Bound(method.0, obj.clone());
        return Obj::Run(std::rc::Rc::new(bound));
    }
    if name == "__class__" && matches!(obj, Obj::Kind(_)) {
        return call(
            &super::dispatch::object("builtins.type", true),
            vec![obj.clone()],
            vec![],
        );
    }
    if let Obj::Method(m) = obj
        && let Some(property) = m.1.strip_suffix(PROPERTY)
    {
        if name != "fget" {
            not_ported(format!("the attribute {name} of a property"));
        }
        let fget = (m.0.clone(), format!("{property}{FGET}"));
        return Obj::Method(std::rc::Rc::new(fget));
    }
    // (`protocol::call_method` does it)
    if name == "__setattr__" && matches!(obj, Obj::Inst(_)) {
        return Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())));
    }
    // (Standard_Cartan.__init__ hides its method `series`)
    if let Obj::Inst(i) = obj
        && name == "series"
        && let Some(v) = i.find(name)
    {
        return v;
    }
    if let Obj::Entry(e) = obj
        && matches!(name, "__mro__" | "__bases__" | "__base__")
        && let Some(v) = super::members::line_of(e.target, name)
    {
        return v;
    }
    if let Some(v) = areas::attribute(obj, name) {
        return v;
    }
    if let Some(k) = routes_matrices::kind_attribute(obj, name) {
        return k;
    }
    let class = match obj {
        Obj::Expr(e) => Some(e.cls()),
        Obj::Entry(e) if name.starts_with("is_") => basic_class(e),
        Obj::UndefFunction(_) => Some(C::AppliedUndef),
        _ => None,
    };
    if let Some(v) = class.and_then(|c| calls::class_flag(c, name)) {
        return Obj::Bool(v);
    }
    if matobj::is_matrix(obj) {
        return matobj::given_attribute(obj, name).unwrap_or_else(|| matobj::attribute(obj, name));
    }
    if let Some(v) = objects::getattr(obj, name) {
        return v;
    }
    if polyobj::is_ours(obj) {
        return super::routes_polys::getattr(obj, name);
    }
    match obj {
        Obj::Iter(_) if matches!(name, "__iter__" | "__next__") => {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if name == "_op_priority" && matobj::matrix_class(e.target).is_some() => {
            Obj::Float(matobj::op_priority(
                matobj::matrix_class(e.target).expect("a matrix class"),
            ))
        }
        Obj::Entry(e)
            if matobj::matrix_class(e.target).is_some() && matobj::is_class_method(name)
                || matobj::is_base_method(e.target, name) =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if e.target == "object:SingletonRegistry" => singleton(name),
        Obj::Entry(e)
            if e.target == "sympy.functions.combinatorial.numbers.carmichael"
                && name.contains("carmichael") =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if routes_matrices::class_attribute(e.target, name).is_some() => {
            routes_matrices::class_attribute(e.target, name).expect("just found")
        }
        Obj::Entry(e)
            if e.target == "sympy.sets.sets.Interval" && calls::interval_method(name).is_some() =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e)
            if name == "_sort_variable_count" && e.target == "sympy.core.function.Derivative" =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e)
            if name == "make_args"
                && matches!(e.target, "sympy.core.add.Add" | "sympy.core.mul.Mul") =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if super::routes_hooks::class_attribute(e, name).is_some() => {
            super::routes_hooks::class_attribute(e, name).expect("just tested")
        }
        Obj::Entry(e) if e.target.ends_with(".global_parameters") => {
            super::routes_hooks::global_parameter(name)
                .unwrap_or_else(|| not_ported(format!("global_parameters.{name}")))
        }
        Obj::Entry(e) if name == "inverse" && routes_trig::has_inverse(e) => {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if e.target == "object:AssumptionKeys" => {
            if let Some(v) = super::pyrun::predicates::q_attribute(name) {
                return v;
            }
            match crate::assumptions::q_attribute(name) {
                Some(p) => Obj::Expr(p),
                None if name == "__class__" => {
                    super::dispatch::object("sympy.assumptions.ask.AssumptionKeys", true)
                }
                None if name.starts_with("__") => not_ported(format!("Q.{name}")),
                None if super::pyrun::predicates::is_stale(name) => {
                    not_ported("a predicate that register_handler made")
                }
                None => raise(
                    ErrorKind::AttributeError,
                    format!("'AssumptionKeys' object has no attribute '{name}'"),
                ),
            }
        }
        Obj::Expr(e) => match super::routes_util::attribute(e, name) {
            Some(v) => v,
            None => calls::expr_attribute(e, name),
        },
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) | Obj::Str(_)
            if name == "__class__" =>
        {
            let class = super::dispatch::object("builtins.type", true);
            call(&class, vec![obj.clone()], vec![])
        }
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..) => {
            calls::number_attribute(obj, name)
        }
        Obj::None if !name.starts_with("__") => raise(
            ErrorKind::AttributeError,
            format!("'NoneType' object has no attribute '{name}'"),
        ),
        Obj::Entry(e) if super::printers::class_attribute(e.target, name).is_some() => {
            super::printers::class_attribute(e.target, name).expect("just found")
        }
        Obj::Printer(p) => super::printers::attribute(p, name),
        Obj::UndefFunction(f) if name == "_imp_" && f.imp.is_some() => {
            f.imp.expect("just seen").get()
        }
        Obj::UndefFunction(_) if name == "_imp_" => raise(
            ErrorKind::AttributeError,
            "type object has no attribute '_imp_'",
        ),
        // (a property of the metaclass)
        Obj::UndefFunction(_) if name == "free_symbols" => new_set(vec![]),
        // (what is no method is not called either: the call says so)
        Obj::Entry(e)
            if basic_class(e).is_some_and(|c| {
                crate::generated::CLASSES[c as usize].area && calls::class_has(c, name)
            }) =>
        {
            Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())))
        }
        Obj::Entry(e) if e.kind == NsKind::Type && name == "__module__" => {
            Obj::str(match e.target.contains('.') {
                true => super::modules::of_class(e.target),
                false => "builtins",
            })
        }
        // (`parse_latex_lark` only calls it)
        Obj::Entry(e)
            if e.target == "sympy.parsing.latex.lark.latex_parser._lark_latex_parser"
                && name == "doparse" =>
        {
            super::dispatch::object(
                "sympy.parsing.latex.lark.latex_parser.parse_latex_lark",
                false,
            )
        }
        Obj::Slice(s) if name == "start" => s.0.clone(),
        Obj::Slice(s) if name == "stop" => s.1.clone(),
        Obj::Slice(s) if name == "step" => s.2.clone(),
        _ => routes_gaps::class_attribute(obj, name)
            // (`Matrix.LUsolve`)
            .or_else(|| match obj {
                Obj::Entry(e)
                    if e.kind == NsKind::Type
                        && (!name.starts_with("__")
                            || (e.target, name) == ("builtins.object", "__setattr__"))
                        && super::members::is_function(e.target, name) =>
                {
                    Some(Obj::Method(std::rc::Rc::new((
                        obj.clone(),
                        name.to_string(),
                    ))))
                }
                // (`Matrix.T`, for its `fget`)
                Obj::Entry(e)
                    if e.kind == NsKind::Type && super::members::is_property(e.target, name) =>
                {
                    Some(Obj::Method(std::rc::Rc::new((
                        obj.clone(),
                        format!("{name}{PROPERTY}"),
                    ))))
                }
                _ => None,
            })
            .unwrap_or_else(|| {
                if let Obj::Entry(e) = obj
                    && e.kind == NsKind::Type
                    && super::members::hasattr(obj, name) == Some(false)
                {
                    let class = e.target.rsplit('.').next().expect("a name");
                    raise(
                        ErrorKind::AttributeError,
                        format!("type object '{class}' has no attribute '{name}'"),
                    );
                }
                not_ported(format!("the attribute {name} of a {}", type_name(obj)))
            }),
    }
}

/// What follows the name of a property in the "method" that is the property
/// itself, and in its `fget`.
pub(super) const PROPERTY: &str = ".property";
const FGET: &str = ".fget";

/// `class.name(*args)`: a static method, or that of its first argument.
fn call_unbound(class: &Obj, name: &str, mut args: Args) -> Obj {
    let Obj::Entry(e) = class else {
        not_ported(format!("the method {name} of a {}", type_name(class)));
    };
    let path = format!("{}.{name}", e.target);
    if [
        "sympy.sets.sets.Set._infimum_key",
        "sympy.core.logic.Logic.fromstring",
        "sympy.sets.ordinals.Ordinal.convert",
    ]
    .contains(&path.as_str())
    {
        return call(&super::dispatch::object(&path, false), args.pos, args.kw);
    }
    if name == "set_global_settings" && super::printers::is_class(class) {
        return super::printers::set_global_settings(args);
    }
    if path == "builtins.object.__setattr__"
        && let [o, Obj::Str(name), v] = args.pos.as_slice()
        && super::pyrun::set_plain_attribute(o, name, v)
    {
        return Obj::None;
    }
    if matches!(&*path, "builtins.int.from_bytes" | "builtins.float.fromhex")
        && let Some(v) = super::pyrun::made_from(name, &args)
    {
        return v;
    }
    if path == "builtins.str.maketrans" {
        return super::pyrun::make_translation(&args.pos);
    }
    let ours = |o: &Obj| {
        let class = vec![o.clone(), class.clone()];
        call(
            &super::dispatch::object("builtins.isinstance", false),
            class,
            vec![],
        )
        .truthy()
    };
    if name == "new" && path.starts_with("sympy.polys.domains.gaussiandomains.Gaussian") {
        return call(class, args.pos, args.kw);
    }
    if let Some((f, of_class)) = super::members::without_self(e.target, name) {
        if of_class {
            args.pos.insert(0, class.clone());
        }
        return call(&f, args.pos, args.kw);
    }
    if let ("Complement.reduce" | "SymmetricDifference.reduce", [Obj::Expr(a), Obj::Expr(b)]) = (
        path.strip_prefix("sympy.sets.sets.").unwrap_or_default(),
        args.pos.as_slice(),
    ) {
        return Obj::Expr(match path.contains("Complement") {
            true => crate::sets::complement(a, b),
            false => crate::sets::symmetric_difference(a, b),
        });
    }
    if name == "_from_args"
        && let Some(cls) = match e.target {
            "sympy.core.add.Add" => Some(C::Add),
            "sympy.core.mul.Mul" => Some(C::Mul),
            _ => None,
        }
        && let [Obj::List(_) | Obj::Tuple(_)] = args.pos.as_slice()
        && args.kw.is_empty()
    {
        let v = super::dispatch::iterate(&args.pos[0]);
        if let Some(v) = v.iter().map(|o| o.as_expr().cloned()).collect() {
            return Obj::Expr(crate::construct::assoc_from_args(cls, v, None));
        }
    }
    if !args.pos.first().is_some_and(ours) {
        return match super::members::part(e.target, name) {
            Some(f) => call(&f, args.pos, args.kw),
            None => not_ported(format!("{path} of these arguments")),
        };
    }
    if let Some(f) = super::members::overridden(e.target, name, &args.pos[0]) {
        return call(&f, args.pos, args.kw);
    }
    let me = args.pos.remove(0);
    super::dispatch::method(&me, name, args.pos, args.kw)
}

/// `obj.name(*args, **kwargs)` where `obj` is no SymPy object.
pub(super) fn call_class_method(
    obj: &Obj,
    name: &str,
    pos: Vec<Obj>,
    kw: Vec<(String, Obj)>,
) -> Obj {
    let args = Args {
        name: name.to_string(),
        pos,
        kw,
    };
    match routes_gaps::class_method(obj, name, args) {
        Ok(v) => v,
        Err(args) => call(&getattr(obj, name), args.pos, args.kw),
    }
}

/// `S.<name>`.
pub(super) fn singleton(name: &str) -> Obj {
    if let Some(made) = super::pyrun::singleton(name) {
        return made;
    }
    if name == "_classes_to_install" {
        // (the two whose names nothing asks for: `S.true` is no name of a class)
        let class = |name: &str| {
            let path = format!("sympy.logic.boolalg.{name}");
            (Obj::str(name), super::dispatch::object(&path, true))
        };
        return Obj::dict(["BooleanTrue", "BooleanFalse"].map(class).to_vec());
    }
    Obj::Expr(match name {
        "Zero" => s::zero(),
        "One" => s::one(),
        "NegativeOne" => s::negative_one(),
        "Half" => s::half(),
        "Infinity" => s::infinity(),
        "NegativeInfinity" => s::negative_infinity(),
        "NaN" => s::nan(),
        "ComplexInfinity" => s::complex_infinity(),
        "ImaginaryUnit" => s::imaginary_unit(),
        "Exp1" => s::exp1(),
        "Pi" => s::pi(),
        "EulerGamma" => s::euler_gamma(),
        "Catalan" => s::catalan(),
        "GoldenRatio" => s::golden_ratio(),
        "TribonacciConstant" => s::tribonacci_constant(),
        "true" | "BooleanTrue" => s::true_(),
        "false" | "BooleanFalse" => s::false_(),
        "EmptySet" => s::empty_set(),
        "EmptySequence" => crate::series::sequences::empty_sequence(),
        "IdentityFunction" => functions::misc::identity_function(),
        "UniversalSet" | "Naturals" | "Naturals0" | "Integers" | "Rationals" | "Reals"
        | "Complexes" => crate::sets::singleton(
            crate::testing::class_by_name(name).expect("the class of a set singleton"),
        )
        .expect("a set singleton"),
        _ => calls::missing_singleton(name),
    })
}

/// `range(*slice.indices(len))`.
/// Where a slice with step 1 begins.
pub(super) fn slice_start(s: &(Obj, Obj, Obj), len: usize) -> usize {
    match index(&s.0) {
        None => 0,
        Some(i) => {
            let n = Int::from(len as i64);
            let i = if i.is_negative() { &i + &n } else { i };
            i.as_i64()
                .unwrap_or(if i.is_negative() { 0 } else { i64::MAX })
                .clamp(0, len as i64) as usize
        }
    }
}

pub(super) fn slice_places(s: &(Obj, Obj, Obj), len: usize) -> impl Iterator<Item = usize> + use<> {
    let (start, stop, step) = slice_indices(s, len);
    std::iter::successors(Some(start), move |i| i.checked_add(step))
        .take_while(move |i| if step > 0 { *i < stop } else { *i > stop })
        .map(|i| usize::try_from(i).expect("in range"))
}

/// `s.indices(len)`.
fn slice_indices(s: &(Obj, Obj, Obj), len: usize) -> (i64, i64, i64) {
    let len = i64::try_from(len).expect("a length");
    let part = |o: &Obj| {
        (!matches!(o, Obj::None)).then(|| {
            let Some(i) = index(o) else {
                type_error("slice indices must be integers or None or have an __index__ method")
            };
            let end = if i.is_negative() { -i64::MAX } else { i64::MAX };
            i.as_i64().unwrap_or(end)
        })
    };
    let step = part(&s.2).unwrap_or(1);
    if step == 0 {
        raise(ErrorKind::ValueError, "slice step cannot be zero");
    }
    let (low, high) = if step > 0 { (0, len) } else { (-1, len - 1) };
    let bound = |o: &Obj, default: i64| {
        part(o).map_or(default, |i| {
            if i < 0 {
                (i + len).max(low)
            } else {
                i.min(high)
            }
        })
    };
    let (start, stop) = if step > 0 {
        (bound(&s.0, low), bound(&s.1, high))
    } else {
        (bound(&s.0, high), bound(&s.1, low))
    };
    (start, stop, step)
}

/// `len(o)` of a range.
pub(super) fn py_range_len(o: &Obj) -> usize {
    let Obj::PyRange(a, b, c) = o else {
        unreachable!("it is a range");
    };
    let (from, to) = if *c > 0 { (*a, *b) } else { (*b, *a) };
    let (span, step) = (
        (i128::from(to) - i128::from(from)).max(0),
        i128::from(*c).abs(),
    );
    match i64::try_from((span + step - 1) / step) {
        Ok(n) => n as usize,
        Err(_) => raise(
            ErrorKind::OverflowError,
            "Python int too large to convert to C ssize_t",
        ),
    }
}

pub fn subscript(obj: &Obj, idx: &Obj) -> Obj {
    // (no area has a part in the items of a list or a tuple)
    if let Obj::Int(i) = idx
        && let Some(i) = i.as_i64()
    {
        let item = |v: &[Obj]| {
            let i = if i < 0 { i + v.len() as i64 } else { i };
            usize::try_from(i).ok().and_then(|i| v.get(i).cloned())
        };
        let found = match obj {
            Obj::List(v) => item(&v.borrow()),
            Obj::Tuple(v) => item(v),
            Obj::Str(s) => Obj::ascii_len(s).and_then(|n| {
                let i = usize::try_from(if i < 0 { i + n as i64 } else { i });
                i.ok().filter(|i| *i < n).map(|i| Obj::str(&s[i..=i]))
            }),
            _ => None,
        };
        if let Some(v) = found.or_else(|| super::numpy::quick_item(obj, i)) {
            return v;
        }
    }
    if let Obj::Slice(s) = idx {
        let some = |v: &[Obj]| slice_places(s, v.len()).map(|i| v[i].clone()).collect();
        match obj {
            Obj::Tuple(t) => return Obj::tuple(some(t)),
            Obj::List(l) => return Obj::list(some(&l.borrow())),
            Obj::Str(t) => {
                if let Some(n) = Obj::ascii_len(t) {
                    let (t, places) = (t.as_bytes(), slice_places(s, n));
                    return Obj::str(&places.map(|i| t[i] as char).collect::<String>());
                }
                let t: Vec<char> = t.chars().collect();
                return Obj::str(&slice_places(s, t.len()).map(|i| t[i]).collect::<String>());
            }
            _ => {}
        }
    }
    if let Some(v) = areas::subscript(obj, idx) {
        return v;
    }
    if matobj::is_matrix(obj) {
        return matobj::subscript(obj, idx);
    }
    if let Obj::Expr(e) = obj
        && operators::is_symbolic(e)
    {
        return routes_matrices::subscript(e, idx);
    }
    if objects::involved(obj) {
        return objects::subscript(obj, idx);
    }
    if polyobj::is_ours(obj) {
        return super::routes_polys::subscript(obj, idx);
    }
    let pick = |len: usize| -> usize {
        let Some(i) = index(idx) else {
            type_error("indices must be integers or slices")
        };
        let i = i.as_i64().map(|i| if i < 0 { i + len as i64 } else { i });
        match i {
            Some(i) if (0..len as i64).contains(&i) => i as usize,
            _ => raise(
                ErrorKind::IndexError,
                match obj {
                    Obj::List(_) => "list index out of range",
                    Obj::Tuple(_) => "tuple index out of range",
                    Obj::Str(_) => "string index out of range",
                    _ => "index out of range",
                },
            ),
        }
    };
    if let Obj::Slice(s) = idx {
        match obj {
            Obj::Bytes(b) => return Obj::Bytes(slice_places(s, b.len()).map(|i| b[i]).collect()),
            Obj::PyRange(a, _, step) => {
                let (first, end, by) = slice_indices(s, py_range_len(obj));
                let number = |i: i128| {
                    i64::try_from(i).unwrap_or_else(|_| not_ported("range() of large numbers"))
                };
                let [a, step] = [*a, *step].map(i128::from);
                let at = |i: i64| number(a + i128::from(i) * step);
                return Obj::PyRange(at(first), at(end), number(step * i128::from(by)));
            }
            _ => {}
        }
    }
    if let Obj::Entry(e) = obj
        && e.target == "sympy.parsing.sympy_parser.T"
    {
        return super::pyfunc::pick(idx);
    }
    match obj {
        Obj::Tuple(t) => t[pick(t.len())].clone(),
        Obj::List(l) => {
            let l = l.borrow();
            l[pick(l.len())].clone()
        }
        Obj::Str(s) => {
            let c = s.chars().nth(pick(s.chars().count())).expect("in range");
            Obj::str(&c.to_string())
        }
        Obj::Expr(e) if super::routes_array::has_subscript(e) => {
            super::routes_array::subscript(e, idx)
        }
        Obj::Expr(e) if e.is_a(Tag::SeqBase) || e.is_a(Tag::SeriesBase) => {
            super::routes_sequences::subscript(e, idx)
        }
        Obj::Expr(e) if e.is_a(Tag::Set) => super::routes_sets::subscript(e, idx),
        Obj::Expr(e) if e.is_cls(C::DeferredVector) => {
            let Some(i) = index(idx) else {
                not_ported("a DeferredVector's component by other than an int");
            };
            if i.is_negative() {
                raise(ErrorKind::IndexError, "DeferredVector index out of range");
            }
            let name = e.name().expect("a Symbol has a name");
            Obj::Expr(crate::symbol::symbol(&format!("{name}[{i}]")))
        }
        Obj::Expr(e) if !is_plain(e) => routes_gaps::subscript(e, idx)
            .unwrap_or_else(|| not_ported(format!("indexing a {}", e.class_name()))),
        Obj::Dict(d) => {
            check_hashable(idx);
            match d.borrow().get_key(idx) {
                Some(v) => v.clone(),
                None => raise(ErrorKind::KeyError, format!("{idx:?}")),
            }
        }
        Obj::PyRange(a, _, step) => {
            let i = pick(py_range_len(obj)) as i64;
            Obj::Int(Int::from(a + i * step))
        }
        Obj::Bytes(b) => Obj::Int(Int::from(i64::from(b[pick(b.len())]))),
        Obj::Entry(e) if basic_class(e).is_some() => type_error("type 'type' is not subscriptable"),
        Obj::Entry(e) if e.target == super::printers::PRECEDENCE => {
            subscript(&super::printers::precedence_table(), idx)
        }
        Obj::Entry(e) if e.target == crate::printing::smtlib::CALLABLE => match idx {
            // (its `__args__` are the types of the arguments and of the result)
            Obj::Tuple(t) if let [Obj::List(of), result] = t.as_slice() => {
                let mut all = of.borrow().clone();
                all.push(result.clone());
                Obj::Inst(super::instance::Instance::new(
                    e.target,
                    Obj::tuple(all),
                    vec![],
                ))
            }
            _ => not_ported("a Callable of other than a list and a type"),
        },
        Obj::Entry(e) if e.kind == NsKind::Type || maybe_container(e) => {
            not_ported(format!("indexing {}", e.target))
        }
        _ => type_error(format!("'{}' object is not subscriptable", type_name(obj))),
    }
}

// ---------------------------------------------------------------------------
// calls

/// The arguments of a call.
#[derive(Clone)]
pub struct Args {
    /// What is called, for messages.
    pub name: String,
    pub pos: Vec<Obj>,
    pub kw: Vec<(String, Obj)>,
}

impl Args {
    /// Arguments for a constructor called from here.
    pub(crate) fn new(pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Args {
        Args {
            name: String::new(),
            pos,
            kw,
        }
    }

    /// Takes the keyword argument `key` out.
    pub fn take(&mut self, key: &str) -> Option<Obj> {
        let i = self.kw.iter().position(|(k, _)| k == key)?;
        Some(self.kw.remove(i).1)
    }

    /// The `TypeError` for the keyword arguments left over.
    pub fn no_more_keywords(&self) {
        if let Some((k, _)) = self.kw.first() {
            type_error(format!(
                "{}() got an unexpected keyword argument '{k}'",
                self.name
            ));
        }
    }

    /// Binds positional-or-keyword parameters: `required` of `names` must
    /// be given. Raises Python's `TypeError`s.
    pub fn bind<const K: usize>(&mut self, names: [&str; K], required: usize) -> [Option<Obj>; K] {
        if self.pos.len() > K {
            type_error(format!(
                "{}() takes at most {K} arguments ({} given)",
                self.name,
                self.pos.len()
            ));
        }
        let mut pos = std::mem::take(&mut self.pos).into_iter();
        let bound = names.map(|n| {
            let by_name = self.take(n);
            match (pos.next(), by_name) {
                (Some(_), Some(_)) => type_error(format!(
                    "{}() got multiple values for argument '{n}'",
                    self.name
                )),
                (p, k) => p.or(k),
            }
        });
        self.no_more_keywords();
        if bound[..required].iter().any(Option::is_none) {
            type_error(format!(
                "{}() missing a required positional argument",
                self.name
            ));
        }
        bound
    }

    pub fn sympify_strict(&self) -> Vec<Expr> {
        self.pos.iter().map(sympify_strict).collect()
    }

    /// `list(map(sympify, args))` for a class whose nodes hold them.
    pub fn sympify(&self) -> Vec<Expr> {
        self.pos.iter().map(sympify_expr).collect()
    }
}

/// Functions whose argument at this place (or of this name) is a symbol
/// that SymPy does not sympify: a str there gives another answer than a
/// Symbol, so it stays not ported.
const SYMBOL_NOT_STR: &[(&str, usize, &str)] = &[
    ("sympy.series.series.series", 1, "x"),
    ("sympy.integrals.meijerint._exponents", 1, "x"),
    ("sympy.integrals.laplace._simplifyconds", 1, "s"),
    ("sympy.series.formal.rational_independent", 1, "x"),
    ("sympy.series.formal.simpleDE", 1, "x"),
    ("sympy.series.fourier.finite_check", 1, "x"),
    (
        "sympy.solvers.solveset._is_function_class_equation",
        2,
        "symbol",
    ),
    ("sympy.solvers.solveset._is_lambert", 1, "symbol"),
    ("sympy.solvers.solveset._is_exponential", 1, "symbol"),
    ("sympy.solvers.solveset._is_logarithmic", 1, "symbol"),
    ("sympy.solvers.decompogen.decompogen", 1, "symbol"),
    ("sympy.solvers.bivariate._linab", 1, "symbol"),
    ("sympy.solvers.bivariate._filtered_gens", 1, "symbol"),
    ("sympy.solvers.inequalities._solve_inequality", 1, "s"),
    ("sympy.solvers.solveset._solve_logarithm", 2, "symbol"),
    ("sympy.concrete.delta._extract_delta", 1, "index"),
    ("sympy.integrals.meijerint._find_splitting_points", 1, "x"),
];

pub fn call(func: &Obj, pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    let Obj::Entry(e) = func else {
        return call_native(func, pos, kw);
    };
    if let Some(name) = super::numpy::function_at(e) {
        let args = Args {
            name: type_name(func),
            pos,
            kw,
        };
        return super::numpy::functions::call(name, args).unwrap_or_else(|_| not_ported(e.target));
    }
    if let Some((_, at, name)) = SYMBOL_NOT_STR.iter().find(|(t, ..)| *t == e.target)
        && (matches!(pos.get(*at), Some(Obj::Str(_)))
            || kw
                .iter()
                .any(|(k, v)| k == name && matches!(v, Obj::Str(_))))
    {
        crate::error::not_ported(format!("{} with a str for its symbol", e.target));
    }
    if matches!(
        e.target,
        "sympy.solvers.solveset.linsolve"
            | "sympy.solvers.solveset.linear_coeffs"
            | "sympy.simplify.radsimp.rcollect"
            | "sympy.solvers.solvers.denoms"
    ) && pos.iter().skip(1).any(|o| matches!(o, Obj::Str(_)))
    {
        crate::error::not_ported(format!("{} with a str for a symbol", e.target));
    }
    // (an iterator would be read twice)
    let once = |o: &Obj| matches!(o, Obj::Iter(_));
    if !super::pyrun::library::may_have_rest(e.target) || pos.iter().any(once) {
        return call_native(func, pos, kw);
    }
    let again = (pos.clone(), kw.clone());
    let error = match crate::error::catch(|| call_native(func, pos, kw)) {
        Ok(v) => return v,
        Err(error) => error,
    };
    // (what depends on the order of a set stays without an answer)
    if error.kind == ErrorKind::NotPortedYet
        && !["order of", "set order", "on hashes"]
            .iter()
            .any(|w| error.message.contains(w))
        && let Some(f) = super::pyrun::library::rest(e.target)
    {
        return call(&f, again.0, again.1);
    }
    crate::error::reraise(error)
}

fn call_native(func: &Obj, pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    // (with numpy there, its own functions work on its numbers)
    let numerical = |pos: &[Obj]| !super::numpy::on() && numeric::is_numerical(func, pos);
    if let Obj::Lambda(f) = func
        && !numerical(&pos)
    {
        return super::pyrun::call(f, pos, kw);
    }
    let mut pos = pos;
    if let Obj::Entry(e) = func
        && kw.is_empty()
    {
        pos = match call_with_numbers(e, pos) {
            Ok(v) => return v,
            Err(pos) => pos,
        };
    }
    let args = Args {
        name: type_name(func),
        pos,
        kw,
    };
    match func {
        Obj::Entry(e) => super::signatures::check_call(e, &args),
        Obj::Method(m) => super::signatures::check_method(&m.0, &m.1, &args),
        _ => {}
    }
    let args = match areas::call_object(func, args) {
        Ok(v) => return v,
        Err(args) => args,
    };
    if let Obj::Method(m) = func
        && let Obj::Entry(class) = &m.0
    {
        if m.1.ends_with(PROPERTY) {
            type_error("'property' object is not callable");
        }
        if let Some(property) = m.1.strip_suffix(FGET) {
            let mut args = args;
            let [me] = args.bind(["self"], 1);
            return super::members::get_property(class.target, property, &me.expect("required"));
        }
    }
    let args = match func {
        Obj::Method(m) if let Obj::Printer(p) = &m.0 => {
            return super::printers::method(p, &m.1, args);
        }
        Obj::Method(m) => match areas::method(&m.0, &m.1, args) {
            Ok(v) => return v,
            Err(args) => args,
        },
        _ => args,
    };
    match func {
        f if polyobj::is_ours(f) => super::routes_polys::call_object(f, args),
        Obj::Method(m) if polyobj::is_ours(&m.0) || super::routes_polys::is_class(&m.0) => {
            super::routes_polys::call_method(&m.0, &m.1, args)
        }
        f if numerical(&args.pos) && args.kw.is_empty() => numeric::call(f, &args.pos),
        Obj::Entry(e) if e.kind == NsKind::Type || e.kind == NsKind::Callable => {
            let args = if e.kind == NsKind::Type {
                super::protocol::call_class(e.target, args)
            } else {
                objects::call_function(e.target, args)
            };
            let v = match args {
                Ok(v) => v,
                Err(args) => call_entry(e, args),
            };
            as_generator(e.target, v)
        }
        Obj::Entry(e) if e.kind == NsKind::Other => not_ported(format!("calling {}", e.target)),
        Obj::UndefFunction(f) => {
            let mut args = args;
            let evaluate = args.take("evaluate");
            // AppliedUndef.__new__: args = tuple(map(sympify, args))
            let sympified: Vec<Obj> = args.pos.iter().map(sympify).collect();
            if sympified.iter().any(|a| matches!(a, Obj::UndefFunction(_))) {
                type_error("Invalid argument: expecting an expression, not UndefinedFunction");
            }
            args.pos = sympified;
            if !args.kw.is_empty() {
                raise(ErrorKind::ValueError, "Unknown options");
            }
            // cls._should_evalf(None): 'NoneType' object has no attribute ...
            if evaluate.is_none()
                && crate::ctx::evaluate()
                && args
                    .pos
                    .iter()
                    .any(|a| matches!(a, Obj::None | Obj::List(_)))
            {
                raise(
                    ErrorKind::AttributeError,
                    "object has no attribute 'is_Float'",
                );
            }
            let exprs = args.sympify();
            Obj::Expr(functions::call_undefined_with(
                f,
                exprs,
                evaluate.map(|v| cached_truthy(&v)),
            ))
        }
        Obj::Method(m) if matches!(m.0, Obj::Entry(_)) && m.1 == "inverse" => {
            super::routes_trig::class_inverse(&m.0, args)
        }
        Obj::Method(m) if m.1 == "make_args" && matches!(m.0, Obj::Entry(_)) => {
            routes_gaps::class_method(&m.0, &m.1, args)
                .unwrap_or_else(|_| not_ported(format!("{}.make_args", type_name(&m.0))))
        }
        Obj::Method(m)
            if matobj::is_matrix(&m.0)
                || matches!(&m.0, Obj::Entry(e) if matobj::matrix_class(e.target).is_some()
                    || matobj::is_base_method(e.target, &m.1)) =>
        {
            matobj::method(&m.0, &m.1, args.pos, args.kw)
        }
        Obj::Method(m) if matches!(&m.0, Obj::Entry(e) if routes_gaps::evaluates(e, &m.1)) => {
            let Obj::Entry(e) = &m.0 else { unreachable!() };
            routes_gaps::evaluate(e, &m.1, args)
        }
        _ if objects::involved(func) => objects::call(func, args),
        Obj::Method(m) if objects::involved(&m.0) || objects::has_static(&m.0, &m.1) => {
            objects::call_method(&m.0, &m.1, args)
        }
        Obj::Method(m) if m.0.as_expr().is_none() => {
            let args = match areas::method(&m.0, &m.1, args) {
                Ok(v) => return v,
                Err(args) => args,
            };
            // cls(a, b, left_open, right_open)
            let mut args = args;
            let Some((left, right)) = calls::interval_method(&m.1) else {
                return match routes_gaps::class_method(&m.0, &m.1, args) {
                    Ok(v) => v,
                    Err(args) => call_unbound(&m.0, &m.1, args),
                };
            };
            let [a, b] = args.bind(["a", "b"], 2).map(|o| o.expect("required"));
            call(&m.0, vec![a, b, Obj::Bool(left), Obj::Bool(right)], vec![])
        }
        // (the areas were asked above)
        Obj::Method(m) => calls::core_method(&m.0, &m.1, args),
        Obj::Expr(l) if l.is_cls(C::Lambda) => call_lambda(l, args),
        Obj::Expr(e) if e.is_a(Tag::Predicate) => {
            super::routes_assumptions::call_predicate(e, &args)
        }
        Obj::Expr(e) if e.is_cls(C::IdentityFunction) => {
            args.no_more_keywords();
            // (xreplace gives the very object)
            if let [o] = args.pos.as_slice() {
                return o.clone();
            }
            Obj::Expr(functions::lambda::call(e, &args.sympify()))
        }
        Obj::Expr(e) if func.callable() => not_ported(format!("calling a {}", e.class_name())),
        Obj::Lambda(f) => super::pyrun::call(f, args.pos, args.kw),
        _ => type_error(format!("'{}' object is not callable", args.name)),
    }
}

/// `Lambda.__call__(self, *args)`: `xreplace` puts the arguments in as they
/// are, and every class but the ones that keep Python objects sympifies
/// them when it is rebuilt.
fn call_lambda(l: &Expr, args: Args) -> Obj {
    args.no_more_keywords();
    let plain =
        |o: &Obj| matches!(o, Obj::Expr(_)) || num(o).is_some() && !matches!(o, Obj::Bool(_));
    if !args.pos.iter().all(plain) {
        return Obj::Expr(functions::lambda::call(l, &args.sympify()));
    }
    let exprs: Vec<Expr> = args.pos.iter().map(sympify_strict).collect();
    let r = functions::lambda::call(l, &exprs);
    // Lambda(x, x)(1) is the int
    let body = functions::lambda::expr(l);
    if body.is_symbol()
        && let Some(i) = functions::lambda::signature(l)
            .args()
            .iter()
            .rposition(|p| *p == body)
    {
        return args.pos[i].clone();
    }
    Obj::Expr(r)
}

/// `<name>(*args, **kwargs)` for a class or function of SymPy's namespace.
pub fn call_global(name: &str, args: Vec<Obj>, kwargs: Vec<(String, Obj)>) -> Obj {
    let found = namespace::default_global(name).or_else(|| namespace::builtin(name));
    let f = found.map(Obj::from_entry).unwrap_or_else(|| {
        raise(
            ErrorKind::NameError,
            format!("name '{name}' is not defined"),
        )
    });
    call(&f, args, kwargs)
}

/// The `Application` subclass this is, if it is one.
pub fn application_class(o: &Obj) -> Option<C> {
    let Obj::Entry(e) = o else { return None };
    basic_class(e).filter(|c| CLASSES[*c as usize].tags >> Tag::Application as u8 & 1 == 1)
}

/// A function of Python itself, or of `sympy.external.ntheory`, of plain
/// numbers, and `len` of a plain container: no area has objects of its own
/// there, so none is asked. Loops spend most of their time in these.
fn call_with_numbers(e: &NsEntry, pos: Vec<Obj>) -> Result<Obj, Vec<Obj>> {
    let pos = match super::shortcuts::call(e, pos) {
        Ok(v) => return Ok(v),
        Err(pos) => pos,
    };
    let number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_));
    if !pos.iter().all(number) {
        return match (e.target, pos.as_slice()) {
            ("builtins.len", [Obj::List(v)]) => Ok(Obj::Int(v.borrow().len().into())),
            ("builtins.len", [Obj::Tuple(v)]) => Ok(Obj::Int(v.len().into())),
            // (what `sympify` writes for a name of a text, and `Integer` below
            // for a number)
            ("sympy.core.symbol.Symbol", [Obj::Str(name)]) => {
                Ok(Obj::Expr(crate::symbol::symbol_keys(name, &[])))
            }
            ("builtins.hasattr", [o, Obj::Str(name)]) if super::shortcuts::is_plain(o) => {
                super::members::hasattr(o, name).map(Obj::Bool).ok_or(pos)
            }
            ("builtins.getattr", [o, Obj::Str(name)]) if super::shortcuts::is_plain(o) => {
                Ok(super::members::attribute(o, name))
            }
            ("builtins.sum", [Obj::List(_) | Obj::Tuple(_), ..])
                if pos.iter().all(super::shortcuts::is_simple) =>
            {
                let args = Args {
                    name: "sum".to_string(),
                    pos,
                    kw: vec![],
                };
                routes::call_function(e.target, args).map_err(|args| args.pos)
            }
            // (only the area of categories has classes of its own)
            ("builtins.isinstance", [o, class])
                if match class {
                    Obj::Entry(c) => {
                        c.kind == NsKind::Type && !c.target.starts_with("sympy.categories.")
                    }
                    Obj::Tuple(_) => true,
                    _ => false,
                } && match o {
                    Obj::Expr(e) => !e.info().area && e.python().is_none(),
                    Obj::Int(_) | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) => true,
                    Obj::None | Obj::Dict(_) | Obj::Set(_) | Obj::Bool(_) => true,
                    _ => false,
                } =>
            {
                Ok(Obj::Bool(routes::isinstance(o, class)))
            }
            _ => Err(pos),
        };
    }
    if pos.is_empty() {
        return Err(pos);
    }
    let args = |pos| Args {
        name: e.name.to_string(),
        pos,
        kw: vec![],
    };
    if let Some(name) = e.target.strip_prefix("sympy.external.ntheory.") {
        return routes::external_ntheory(name, args(pos)).map_err(|args| args.pos);
    }
    match (e.target, pos.as_slice()) {
        ("sympy.core.numbers.Integer", [Obj::Int(i)]) => Ok(Obj::Expr(Expr::integer(i.clone()))),
        // (no area knows better, and one argument is what they take)
        (
            "sympy.ntheory.primetest.isprime"
            | "sympy.ntheory.generate.nextprime"
            | "sympy.ntheory.generate.prevprime"
            | "sympy.ntheory.factor_.factorint"
            | "sympy.ntheory.factor_.divisors",
            [Obj::Int(_)],
        ) => routes::call_function(e.target, args(pos)).map_err(|args| args.pos),
        ("builtins.pow", [b @ Obj::Int(_), x @ Obj::Int(_), m @ Obj::Int(_)]) => {
            Ok(pow_mod(b, x, m))
        }
        ("builtins.abs", [Obj::Int(i)]) => Ok(Obj::Int(i.abs())),
        ("builtins.str" | "builtins.repr", [Obj::Int(i)]) => {
            Ok(Obj::str(&crate::printing::py_int_str(i)))
        }
        ("builtins.range" | "builtins.int", _) => {
            (super::pyrun::AREA.call)(e.target, args(pos)).map_err(|args| args.pos)
        }
        ("builtins.max" | "builtins.min", [Obj::Int(first), rest @ ..]) if !rest.is_empty() => {
            let max = e.target.ends_with("max");
            let mut best = first;
            for o in rest {
                let Obj::Int(i) = o else {
                    return Err(pos);
                };
                if if max { i > best } else { i < best } {
                    best = i;
                }
            }
            Ok(Obj::Int(best.clone()))
        }
        _ => Err(pos),
    }
}

/// Calls a class or function of the namespace.
fn call_entry(e: &'static NsEntry, args: Args) -> Obj {
    if e.target == "object:_PrintFunction" {
        // `latex`, `sstr`, ...: objects that print, not functions
        let f = super::dispatch::object(&format!("sympy.{}", e.name), false);
        return super::dispatch::call(&f, args.pos, args.kw);
    }
    let mut args = match areas::call(e.target, args) {
        Ok(v) => return v,
        Err(args) => args,
    };
    Obj::Expr(match e.target {
        // as_Boolean(list)
        "sympy.logic.boolalg.ITE"
            if args.pos.len() == 3
                && (args.pos.iter()).any(|a| matches!(a, Obj::List(_) | Obj::Tuple(_))) =>
        {
            type_error("expecting bool or Boolean, not a list")
        }
        "sympy.core.symbol.Symbol" => new_symbol(args),
        "sympy.core.numbers.Integer" => {
            let [i] = args.bind(["i"], 1);
            new_integer(&i.expect("required"))
        }
        "sympy.core.numbers.Float" => {
            let [num, dps, precision] = args.bind(["num", "dps", "precision"], 1);
            calls::new_float(&num.expect("required"), dps, precision)
        }
        "sympy.core.numbers.Rational" => {
            let [p, q, gcd] = args.bind(["p", "q", "gcd"], 1);
            if let Some(gcd) = gcd.filter(|o| !matches!(o, Obj::None)) {
                crate::ctx::warn_deprecated();
                let int = |o: Option<Obj>| match o {
                    Some(Obj::Int(i)) => i,
                    _ => not_ported("Rational(p, q, gcd) of other objects than ints"),
                };
                return Obj::Expr(crate::numbers::rational_new(
                    int(p),
                    int(q),
                    int(Some(gcd)).into(),
                ));
            }
            new_rational(&p.expect("required"), q.as_ref())
        }
        "sympy.core.numbers.Number" => {
            args.no_more_keywords();
            new_number(&args)
        }
        "sympy.core.function.Function" => return new_function(args),
        "sympy.core.function.Lambda" => {
            let [sig, body] = args.bind(["signature", "expr"], 2);
            new_lambda(&sig.expect("required"), &body.expect("required"))
        }
        "sympy.core.containers.Tuple"
            if matches!(args.kw.as_slice(), [(k, v)] if k == "sympify" && !v.truthy())
                && args.pos.iter().all(|a| matches!(a, Obj::Expr(_))) =>
        {
            crate::containers::tuple(args.sympify())
        }
        "sympy.core.add.Add" | "sympy.core.mul.Mul" => {
            let evaluate = args.take("evaluate");
            if args.take("_sympify").is_some() {
                not_ported("the _sympify keyword");
            }
            args.no_more_keywords();
            let a = args.sympify_strict();
            let evaluate = cached_evaluate(evaluate);
            if e.target.ends_with("Add") {
                crate::add::add_with(a, evaluate)
            } else {
                crate::mul::mul_with(a, evaluate)
            }
        }
        "sympy.core.power.Pow" => {
            let [b, x, evaluate] = args.bind(["b", "e", "evaluate"], 2);
            let b = sympify_strict(&b.expect("required"));
            let x = sympify_strict(&x.expect("required"));
            new_pow(&b, &x, evaluate)
        }
        "sympy.functions.elementary.miscellaneous.sqrt"
        | "sympy.functions.elementary.miscellaneous.cbrt" => {
            let [arg, evaluate] = args.bind(["arg", "evaluate"], 1);
            let arg = sympify_strict(&arg.expect("required"));
            let x = if e.target.ends_with("sqrt") {
                s::half()
            } else {
                Expr::rational(1, 3)
            };
            new_pow(&arg, &x, evaluate)
        }
        "object:SingletonRegistry" | "sympy.core.sympify.sympify" => {
            return calls::call_sympify(args);
        }
        "sympy.ntheory.factor_.factorint" => return calls::call_factorint(args),
        "builtins.abs" => {
            let a = positional_only::<1>(args);
            return match &a[0] {
                o if polyobj::is_ours(o) => polyobj::abs(o),
                o if super::core::mpnum::is_ours(o) => {
                    super::core::mpnum::unary(None, o).unwrap_or_else(|| not_ported("this abs()"))
                }
                Obj::Matrix(m) => matobj::wrap(m.borrow().abs()),
                Obj::Expr(e) if is_plain(e) => Obj::Expr(ops::abs(e)),
                Obj::Expr(e) if e.is_cls(C::AccumulationBounds) => {
                    Obj::Expr(crate::accumbounds::abs(e))
                }
                // _Py_c_abs
                Obj::Complex(re, im) => {
                    let r = re.hypot(*im);
                    if r.is_infinite() && re.is_finite() && im.is_finite() {
                        raise(ErrorKind::OverflowError, "absolute value too large");
                    }
                    Obj::Float(r)
                }
                Obj::Expr(_) | Obj::Entry(_) => not_ported("this abs()"),
                o => match num(o) {
                    Some(Num::I(i)) => Obj::Int(i.abs()),
                    Some(Num::F(x)) => Obj::Float(x.abs()),
                    _ => type_error("bad operand type for abs()"),
                },
            };
        }
        "builtins.divmod" if args.pos.iter().any(polyobj::is_ours) => {
            let a = positional_only::<2>(args);
            return polyobj::divmod(&a[0], &a[1]);
        }
        "builtins.pow" => {
            let [base, exp, modulus] = args.bind(["base", "exp", "mod"], 2);
            let (base, exp) = (base.expect("required"), exp.expect("required"));
            return match modulus {
                None | Some(Obj::None) => binop(Kind::Pow, &base, &exp),
                Some(m) => pow_mod(&base, &exp, &m),
            };
        }
        _ => {
            if let Some(v) = given_back(e.target, &args) {
                return v;
            }
            let args = match super::routes_polys::call_function(e.target, args) {
                Ok(v) => return v,
                Err(args) => args,
            };
            let args = match routes::call_function(e.target, args) {
                Ok(v) => return v,
                Err(args) => args,
            };
            let args = match super::pyrun::exception(&Obj::Entry(e), args) {
                Ok(v) => return v,
                Err(args) => args,
            };
            match basic_class(e) {
                // _Inequality.__new__ returns NotImplemented for what sympify
                // rejects.
                Some(C::StrictLessThan | C::LessThan | C::StrictGreaterThan | C::GreaterThan)
                    if args.pos.len() == 2 && args.pos.iter().any(|a| convert(a).is_none()) =>
                {
                    return Obj::from_entry(
                        namespace::builtin("NotImplemented").expect("a builtin"),
                    );
                }
                Some(cls) => new_node(cls, args),
                // (the functions behind functools' lru_cache)
                None if e.target == "object:_lru_cache_wrapper" => {
                    let target = match e.name {
                        "igcd" => "sympy.core.intfunc.igcd",
                        "bspline_basis" => "sympy.functions.special.bsplines.bspline_basis",
                        n => not_ported(format!("calling {n}")),
                    };
                    match routes::call_function(target, args) {
                        Ok(v) => return v,
                        Err(_) => not_ported(format!("calling {target}")),
                    }
                }
                None => not_ported(format!("calling {}", e.target)),
            }
        }
    })
}

/// The functions of SymPy that are generators, of those that are ported as
/// functions that make a list.
static GENERATORS: [&str; 40] = [
    "sympy.combinatorics.generators.alternating",
    "sympy.combinatorics.generators.cyclic",
    "sympy.combinatorics.generators.dihedral",
    "sympy.combinatorics.generators.symmetric",
    "sympy.combinatorics.graycode.graycode_subsets",
    "sympy.core.sorting.ordered",
    "sympy.core.traversal.iterargs",
    "sympy.core.traversal.iterfreeargs",
    "sympy.logic.boolalg.truth_table",
    "sympy.ntheory.continued_fraction.continued_fraction_convergents",
    "sympy.ntheory.generate.primerange",
    "sympy.ntheory.multinomial.multinomial_coefficients_iterator",
    "sympy.ntheory.residue_ntheory.sqrt_mod_iter",
    "sympy.polys.monomials.itermonomials",
    "sympy.series.approximants.approximants",
    "sympy.solvers.diophantine.diophantine.partition",
    "sympy.solvers.diophantine.diophantine.power_representation",
    "sympy.solvers.diophantine.diophantine.sum_of_powers",
    "sympy.solvers.diophantine.diophantine.sum_of_squares",
    "sympy.unify.core.allcombinations",
    "sympy.utilities.iterables.binary_partitions",
    "sympy.utilities.iterables.generate_bell",
    "sympy.utilities.iterables.generate_derangements",
    "sympy.utilities.iterables.generate_involutions",
    "sympy.utilities.iterables.generate_oriented_forest",
    "sympy.utilities.iterables.kbins",
    "sympy.utilities.iterables.multiset_combinations",
    "sympy.utilities.iterables.multiset_derangements",
    "sympy.utilities.iterables.multiset_partitions",
    "sympy.utilities.iterables.multiset_permutations",
    "sympy.utilities.iterables.necklaces",
    "sympy.utilities.iterables.ordered_partitions",
    "sympy.utilities.iterables.partitions",
    "sympy.utilities.iterables.permute_signs",
    "sympy.utilities.iterables.postfixes",
    "sympy.utilities.iterables.prefixes",
    "sympy.utilities.iterables.rotations",
    "sympy.utilities.iterables.roundrobin",
    "sympy.utilities.iterables.sequence_partitions",
    "sympy.utilities.iterables.uniq",
];

/// What a function that leaves alone what is no SymPy object gives for a list,
/// `None`, a class or a function, once `sympify` has seen it.
fn given_back(target: &str, args: &Args) -> Option<Obj> {
    let first = args.pos.first()?;
    let class = match first {
        Obj::List(_) | Obj::None => false,
        Obj::UndefFunction(_) => true,
        Obj::Entry(e) if e.kind == NsKind::Type => basic_class(e).is_some(),
        _ => return None,
    };
    match target {
        "sympy.polys.rationaltools.together" => {
            fn together(o: Obj) -> Obj {
                match &o {
                    Obj::List(v) => Obj::list(v.borrow().iter().cloned().map(together).collect()),
                    Obj::Expr(e) => {
                        Obj::Expr(crate::polys::rationaltools::together(e, false, true))
                    }
                    _ => o,
                }
            }
            let plain = args.pos.len() == 1 && args.kw.is_empty();
            plain.then(|| together(sympify(first)))
        }
        "sympy.simplify.powsimp.powsimp"
        | "sympy.simplify.trigsimp.trigsimp"
        | "sympy.simplify.simplify.signsimp"
        | "sympy.logic.boolalg.to_cnf"
        | "sympy.logic.boolalg.to_dnf"
        | "sympy.polys.polytools.terms_gcd"
        | "sympy.polys.polyfuncs.horner" => Some(sympify(first)),
        "sympy.core.exprtools.factor_terms" if !matches!(first, Obj::List(_)) => {
            Some(sympify(first))
        }
        "sympy.polys.polytools.cancel"
        | "sympy.simplify.powsimp.powdenest"
        | "sympy.logic.boolalg.simplify_logic"
        | "sympy.simplify.simplify.separatevars"
        | "sympy.series.formal.fps"
        | "sympy.series.fourier.fourier_series"
        | "sympy.series.limits.limit"
            if class =>
        {
            Some(sympify(first))
        }
        _ => None,
    }
}

/// What the function gave, as the generator that it is in SymPy.
fn as_generator(target: &str, v: Obj) -> Obj {
    match &v {
        Obj::List(items) if GENERATORS.contains(&target) => {
            let items = items.borrow().clone();
            Obj::Iter(std::rc::Rc::new(super::PyIter::new(items.into_iter())))
        }
        _ => v,
    }
}

/// `Pow(b, e, evaluate)`.
pub(super) fn new_pow(b: &Expr, e: &Expr, evaluate: Option<Obj>) -> Expr {
    // (it rejects a Relational before it looks at evaluate)
    let evaluate = b.is_a(Tag::Relational) || e.is_a(Tag::Relational) || cached_evaluate(evaluate);
    crate::power::pow_with(b, e, evaluate)
}

/// `Lambda(signature, expr)`.
fn new_lambda(sig: &Obj, body: &Obj) -> Expr {
    let sig = match sig {
        // (deprecated) signature = tuple(signature)
        Obj::List(l) => {
            crate::ctx::warn_deprecated();
            sympify_expr(&Obj::tuple(l.borrow().clone()))
        }
        sig => sympify_expr(sig),
    };
    match crate::error::catch(|| sympify_expr(body)) {
        Ok(e) => {
            let f = functions::lambda::lambda(&sig, &e);
            // (the test for the identity compares the unsympified body)
            if matches!(body, Obj::Str(_)) && f.is_cls(C::IdentityFunction) {
                let sig = if sig.is_cls(C::Tuple) {
                    sig
                } else {
                    raw(C::Tuple, vec![sig])
                };
                return raw(C::Lambda, vec![sig, e]);
            }
            f
        }
        Err(err) => {
            // The signature is checked first.
            functions::lambda::lambda(&sig, &s::zero());
            crate::error::reraise(err)
        }
    }
}

/// A Python function of exactly `K` positional-only arguments.
fn positional_only<const K: usize>(args: Args) -> Vec<Obj> {
    if args.pos.len() != K || !args.kw.is_empty() {
        type_error(format!("{}() takes exactly {K} argument(s)", args.name));
    }
    args.pos
}

/// `bool(evaluate)` in a function decorated with `@cacheit`. The wrapper
/// looks at the text of any `TypeError` for "unhashable type", and the
/// one `bool()` of a Relational raises has a lazy message with no
/// `startswith`, so an `AttributeError` comes out.
fn cached_truthy(v: &Obj) -> bool {
    if let Obj::Expr(e) = v
        && e.is_a(Tag::Relational)
    {
        raise(
            ErrorKind::AttributeError,
            "'LazyExceptionMessage' object has no attribute 'startswith'",
        );
    }
    v.truthy()
}

/// [`optional_evaluate`] in a function decorated with `@cacheit`.
fn cached_evaluate(v: Option<Obj>) -> bool {
    match v {
        None | Some(Obj::None) => crate::ctx::evaluate(),
        Some(v) => cached_truthy(&v),
    }
}

/// An `evaluate=None` parameter: `None` means the global setting.
fn optional_evaluate(v: Option<Obj>) -> bool {
    match v {
        None | Some(Obj::None) => crate::ctx::evaluate(),
        Some(v) => v.truthy(),
    }
}

/// `cls(*args, **options)` for the classes built through a table: the
/// Relationals, the Boolean functions and the `Function`s.
pub(super) fn new_node(cls: C, args: Args) -> Expr {
    if matches!(cls, C::IndexedBase | C::Indexed | C::Idx) {
        return super::routes_array::construct(cls, args);
    }
    let mut args = match routes_gaps::construct(cls, args) {
        Ok(e) => return e,
        Err(args) => args,
    };
    let evaluate = args.take("evaluate");
    // Heaviside.__new__(cls, arg, H0=S.Half, **options)
    if cls == C::Heaviside
        && args.pos.len() == 1
        && let Some(h0) = args.take("H0")
    {
        args.pos.push(h0);
    }
    if matches!(
        cls,
        C::Equality
            | C::Unequality
            | C::StrictLessThan
            | C::LessThan
            | C::StrictGreaterThan
            | C::GreaterThan
    ) {
        if args.pos.len() != 2 {
            type_error(format!("{} takes 2 positional arguments", args.name));
        }
        if !args.kw.is_empty() {
            not_ported(format!("{} with other options", args.name));
        }
        let a = args.sympify_strict();
        return relational::new_rel_args(cls, &a, evaluate.map(|v| v.truthy()));
    }
    let mut unknown = !args.kw.is_empty();
    match cls {
        C::UnevaluatedExpr => {
            let [e] = args.bind(["arg"], 1);
            return raw(cls, vec![sympify_strict(&e.expect("required"))]);
        }
        // (LatticeOp ignores its options)
        C::And | C::Or => return boolalg::new_boolfunc(cls, args.sympify_strict(), None),
        C::Not => {
            // Application.__new__ does not count the arguments; Not.eval
            // takes one.
            let a = args.sympify();
            if unknown {
                raise(ErrorKind::ValueError, "Unknown options");
            }
            let evaluate = evaluate.map(|v| cached_truthy(&v));
            if a.len() == 1 {
                return boolalg::new_boolfunc(cls, a, evaluate);
            }
            if evaluate.unwrap_or_else(crate::ctx::evaluate) {
                type_error("Not.eval() takes one argument");
            }
            return raw(cls, a);
        }
        C::Tuple if args.kw.iter().all(|(k, _)| k != "sympify") => return raw(cls, args.sympify()),
        // Dict({k: v, ...}) and Dict((k1, v1), ...)
        C::Dict if evaluate.is_none() && !unknown => {
            let pair = |o: &Obj| match o {
                Obj::Tuple(t) => containers::tuple(t.iter().map(sympify_expr).collect()),
                Obj::Expr(e) if e.is_cls(C::Tuple) => e.clone(),
                o => not_ported(format!("Dict of a {}", type_name(o))),
            };
            return match args.pos.as_slice() {
                [d @ Obj::Dict(_)] => sympify_strict(d),
                [Obj::Expr(d)] if d.is_cls(C::Dict) => d.clone(),
                v => containers::dict(v.iter().map(pair).collect()),
            };
        }
        C::Piecewise
            if let Some(Obj::Tuple(pair)) = args.pos.first()
                && let [o @ (Obj::List(_) | Obj::Str(_)), _] = &pair[..] =>
        {
            not_basic(o)
        }
        // (as_Basic, which reads no text)
        C::Piecewise
            if let Some(o) = args.pos.iter().find_map(|p| match p {
                Obj::Tuple(pair) if pair.len() == 2 => {
                    pair.iter().find(|o| matches!(o, Obj::Str(_)))
                }
                _ => None,
            }) =>
        {
            not_basic(o)
        }
        C::ITE
            if args.pos.len() == 3
                && let Some(o) = args.pos.iter().find(|o| matches!(o, Obj::List(_))) =>
        {
            raise(
                ErrorKind::TypeError,
                format!("expecting bool or Boolean, not `{o:?}`."),
            )
        }
        C::ExprCondPair if evaluate.is_none() && !unknown => {
            if let Some(o) = args
                .pos
                .iter()
                .find(|o| !matches!(o, Obj::Expr(_) | Obj::Int(_) | Obj::Bool(_)))
            {
                if matches!(args.pos.first(), Some(Obj::List(_) | Obj::Str(_))) {
                    not_basic(&args.pos[0]);
                }
                not_ported(format!("ExprCondPair of a {}", type_name(o)));
            }
            return functions::piecewise::expr_cond_pair_args(&args.sympify());
        }
        C::Limit if evaluate.is_none() => return new_limit(args),
        C::Subs if evaluate.is_none() && !unknown => return new_subs(args),
        C::Interval if evaluate.is_none() => {
            let ends = args.bind(["start", "end", "left_open", "right_open"], 2);
            let [start, end, left, right] = ends.map(|o| o.unwrap_or(Obj::Bool(false)));
            let strict = |o: &Obj| sympify_strict(o);
            return crate::sets::interval(
                &strict(&start),
                &strict(&end),
                &strict(&left),
                &strict(&right),
            );
        }
        C::FiniteSet | C::Union | C::Intersection if !unknown => {
            let evaluate = evaluate.map_or_else(crate::ctx::evaluate, |v| v.truthy());
            if evaluate && args.pos.iter().any(|o| matches!(o, Obj::List(_))) {
                match cls {
                    C::FiniteSet => {
                        // (sorting them comes first, and refuses a nan)
                        let sorted = args.pos.iter().filter(|o| !matches!(o, Obj::List(_)));
                        crate::sets::finite_set_with(sorted.map(sympify_expr).collect(), true);
                        raise(
                            ErrorKind::AttributeError,
                            "'list' object has no attribute 'is_Symbol'",
                        )
                    }
                    C::Union => raise(
                        ErrorKind::AttributeError,
                        "'list' object has no attribute 'func'",
                    ),
                    _ => raise(ErrorKind::TypeError, "unhashable type: 'list'"),
                }
            }
            return match cls {
                C::FiniteSet => crate::sets::finite_set_with(args.sympify(), evaluate),
                C::Union => crate::sets::union_with(args.sympify(), evaluate),
                _ => crate::sets::intersection_with(args.sympify(), evaluate),
            };
        }
        C::Complement | C::SymmetricDifference if !unknown && args.pos.len() == 2 => {
            let evaluate = evaluate.is_none_or(|v| v.truthy());
            let a = args.sympify();
            if !a.iter().all(|x| x.is_a(Tag::Set)) {
                not_ported(format!("{} of what is not a set", args.name));
            }
            return if cls == C::Complement {
                crate::sets::complement_with(&a[0], &a[1], evaluate)
            } else {
                crate::sets::symmetric_difference_with(&a[0], &a[1], evaluate)
            };
        }
        C::Integral
        | C::NonElementaryIntegral
        | C::Sum
        | C::Product
        | C::AddWithLimits
        | C::ExprWithLimits
        | C::ExprWithIntLimits
            if !unknown && evaluate.is_none() && !args.pos.is_empty() =>
        {
            let limits: Vec<_> = args.pos[1..].iter().map(limit_arg).collect();
            return crate::concrete::new(cls, &sympify_expr(&args.pos[0]), &limits);
        }
        C::Derivative | C::Integral | C::NonElementaryIntegral | C::Sum | C::Product | C::Order
            if !unknown =>
        {
            // (a None or a list among the args is NotPortedYet)
            let a = args.sympify();
            let Some((first, rest)) = a.split_first() else {
                type_error(format!("{} needs an expression", args.name));
            };
            let evaluate = evaluate.is_some_and(|v| v.truthy());
            return match cls {
                C::Derivative => {
                    let options = crate::derivative::Options {
                        evaluate,
                        ..crate::derivative::UNEVALUATED
                    };
                    crate::derivative::derivative_with(first, rest, options)
                }
                _ if evaluate => not_ported(format!("{} with evaluate", args.name)),
                C::Order => crate::order::order(first, rest),
                _ => crate::concrete::with_limits(cls, first, rest),
            };
        }
        _ => {}
    }
    let row = &crate::generated_function::FUNCTION_INFO[cls as usize];
    if !row.derives(cls) || crate::generated::ClassId::Not == cls {
        not_ported(format!("calling the class {}", args.name));
    }
    // Heaviside.__new__(cls, arg, H0=S.Half, **options)
    if cls == C::Heaviside
        && args.pos.len() == 1
        && let Some(at_zero) = args.take("H0")
    {
        args.pos.push(at_zero);
        unknown = !args.kw.is_empty();
    }
    // Function._new_ counts the arguments before sympifying them.
    if !head(cls).valid_nargs(args.pos.len()) {
        let nargs = head(cls).class_nargs().unwrap_or_default();
        let least = nargs.iter().min().copied().unwrap_or(0);
        type_error(format!(
            "{} takes {} {least} argument{} ({} given)",
            args.name.rsplit('.').next().unwrap_or_default(),
            if nargs.len() == 1 {
                "exactly"
            } else {
                "at least"
            },
            if least == 1 { "" } else { "s" },
            args.pos.len()
        ));
    }
    // (`Limit(e, z, z0, '-')`, `IndexedBase('A')`: the constructors of classes
    // that are not functions give strings a meaning of their own)
    if CLASSES[cls as usize].tags >> Tag::Application as u8 & 1 == 0
        && args.pos.iter().any(|a| matches!(a, Obj::Str(_)))
    {
        not_ported(format!("{} of a string", args.name));
    }
    let a = args.sympify();
    if unknown {
        match functions::hook_owner(head(cls), crate::generated_function::Hook::New) {
            "Function" | "DefinedFunction" | "Application" => {
                raise(ErrorKind::ValueError, "Unknown options")
            }
            _ => not_ported(format!("{} with other options", args.name)),
        }
    }
    functions::call_with(cls, a, evaluate.map(|v| cached_truthy(&v)))
}

/// One of the `*symbols` of `Integral(function, *symbols)`: a Python tuple
/// or list may hold `None`.
pub(super) fn limit_arg(o: &Obj) -> crate::concrete::Limit {
    use crate::concrete::Limit;
    let items: Vec<Obj> = match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) if t.iter().any(|i| matches!(i, Obj::None)) => t.to_vec(),
        o => return Limit::Expr(sympify_expr(o)),
    };
    Limit::Seq(
        items
            .iter()
            .map(|i| (!matches!(i, Obj::None)).then(|| sympify_expr(i)))
            .collect(),
    )
}

/// `Subs(expr, variables, point)`: a sequence of variables, or one.
fn new_subs(mut args: Args) -> Expr {
    let [e, variables, point] = args
        .bind(["expr", "variables", "point"], 3)
        .map(|a| a.expect("required"));
    let sequence = |o: &Obj| match o {
        Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
        Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
        Obj::Expr(t) if t.is_cls(C::Tuple) => t.args().to_vec(),
        Obj::Expr(_) | Obj::Int(_) | Obj::Float(_) => vec![sympify_expr(o)],
        o => not_ported(format!("Subs with a {}", type_name(o))),
    };
    let (variables, point) = (sequence(&variables), sequence(&point));
    crate::subs_node::subs_seq(&sympify_expr(&e), variables, point)
}

/// The `dir` argument of a limit as `Limit.__new__` sees it: a str is the
/// Symbol of that name, and what is neither a str nor a Symbol becomes an
/// Integer, to be refused there (with a TypeError, unless `z0` is an
/// infinity, which has just one direction).
pub(super) fn direction(dir: Option<Obj>) -> Expr {
    match dir {
        None => crate::symbol::symbol("+"),
        Some(Obj::Str(dir)) => crate::symbol::symbol(&dir),
        Some(Obj::Expr(dir)) => dir,
        Some(_) => s::zero(),
    }
}

/// `Limit(e, z, z0, dir="+")`.
fn new_limit(mut args: Args) -> Expr {
    let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 3);
    let [e, z, z0] = [e, z, z0].map(|a| sympify_expr(&a.expect("required")));
    crate::limit::new(&e, &z, &z0, &direction(dir))
}

/// `Symbol(name, **assumptions)`.
fn new_symbol(mut args: Args) -> Expr {
    let by_name = args.take("name");
    let name = match (args.pos.len(), by_name) {
        (1, None) => args.pos.remove(0),
        (0, Some(n)) => n,
        _ => type_error("Symbol.__new__() takes one positional argument"),
    };
    if !matches!(name, Obj::Str(_)) {
        // (the assumptions that are there are looked at first)
        assumptions(&args.kw);
        let class = super::dispatch::call(
            &super::dispatch::object("builtins.type", true),
            vec![name],
            vec![],
        );
        type_error(format!(
            "name should be a string, not {}",
            super::pyrun::text(&class, "str")
        ));
    }
    let assumptions = assumptions(&args.kw);
    match name {
        Obj::Str(n) => crate::symbol::symbol_keys(&n, &assumptions),
        _ => unreachable!("a string"),
    }
}

/// `Symbol._sanitize(assumptions)`.
pub fn assumptions(kw: &[(String, Obj)]) -> Vec<(AssumptionKey, bool)> {
    let mut out = vec![];
    for (k, v) in kw {
        // fuzzy_bool: None for what is not equal to True or False
        let fuzzy = [true, false].iter().any(|b| py_eq(v, &Obj::Bool(*b)));
        match v {
            _ if k == "commutative" && !fuzzy => raise(
                ErrorKind::ValueError,
                "commutativity must be True or False.",
            ),
            Obj::None => {}
            v => out.push((AssumptionKey::new(k), v.truthy())),
        }
    }
    out
}

/// The assumptions of a `Function` that can only be facts so far.
pub(super) fn function_assumptions(kw: &[(String, Obj)]) -> Vec<(Fact, bool)> {
    // (nargs=None is not the same as no nargs)
    if let Some((k, _)) = kw.iter().find(|(k, _)| Fact::from_name(k).is_none()) {
        not_ported(format!("a Function with the keyword {k}"));
    }
    let fact = |(k, v)| match k {
        AssumptionKey::Fact(f) => Some((f, v)),
        AssumptionKey::Other(_) => None,
    };
    assumptions(kw).into_iter().filter_map(fact).collect()
}

/// `_filter_assumptions(kwargs)`: the assumptions, and what else becomes an
/// attribute of the class.
fn function_keywords(kw: &[(String, Obj)]) -> Vec<(AssumptionKey, bool)> {
    let (facts, others): (Vec<_>, Vec<_>) =
        (kw.iter().cloned()).partition(|(k, _)| Fact::from_name(k).is_some());
    let mut out = assumptions(&facts);
    for (k, v) in others {
        match v {
            Obj::Bool(b) => out.push((AssumptionKey::new(&k), b)),
            _ => not_ported(format!("a Function with the keyword {k}")),
        }
    }
    out
}

/// `Function(name, **assumptions)`.
/// The keyword `nargs` of a Function or WildFunction.
pub(super) fn nargs_of(n: &Obj) -> functions::application::NargsArg {
    use functions::application::NargsArg;
    let small = |o: &Obj| match index(o).and_then(|i| i.as_i64()) {
        // (a bool becomes true or false in the FiniteSet of nargs)
        _ if matches!(o, Obj::Bool(_)) => not_ported("Function with a bool in nargs"),
        Some(i) => i,
        None => not_ported("Function with these nargs"),
    };
    match n {
        Obj::None => NargsArg::None,
        Obj::Tuple(t) => NargsArg::Tuple(t.iter().map(small).collect()),
        Obj::List(t) => NargsArg::Tuple(t.borrow().iter().map(small).collect()),
        n => NargsArg::Int(small(n)),
    }
}

fn new_function(args: Args) -> Obj {
    let name = match &args.pos[..] {
        [name] => name,
        [] if args.kw.iter().any(|(k, _)| k == "name") => not_ported("Function(name=...)"),
        [] => type_error("UndefinedFunction.__new__() missing a required argument: 'name'"),
        [_, _, _, _, ..] => type_error("UndefinedFunction.__new__() takes from 2 to 4 arguments"),
        [name, ..] => {
            if !matches!(name, Obj::Str(_)) && !name.is_symbol_instance() {
                type_error("expecting string or Symbol for name");
            }
            calls::function_with_bases(&args.pos[1], args.pos.get(2))
        }
    };
    if !matches!(name, Obj::Str(_)) && !name.is_symbol_instance() {
        type_error("expecting string or Symbol for name");
    }
    use functions::application::{undefined_function_from_symbol, undefined_function_with};
    let (nargs, mut kw): (Vec<_>, Vec<_>) =
        args.kw.iter().cloned().partition(|(k, _)| k == "nargs");
    let own_args = (kw
        .iter()
        .position(|(k, v)| k == "args" && matches!(v, Obj::Tuple(_))))
    .map(|i| super::dispatch::iterate(&kw.remove(i).1));
    let mut methods = vec![];
    kw.retain(|(k, v)| match functions::imp::ClassFunction::new(v) {
        Some(f) => {
            // (the engine asks the class for no others)
            if !matches!(k.as_str(), "eval" | "fdiff" | "_imp_") {
                not_ported(format!("a Function with its own {k}"));
            }
            methods.push((std::sync::Arc::from(k.as_str()), f));
            false
        }
        None => true,
    });
    let imp = (kw.iter().position(|(k, _)| k == "_imp_")).map(|i| match kw.remove(i).1 {
        Obj::Run(p) => match &*p {
            PyObj::Static(f) => f.clone(),
            _ => not_ported("a Function with this _imp_"),
        },
        _ => not_ported("a Function with this _imp_"),
    });
    let nargs = nargs.first().map(|(_, n)| nargs_of(n));
    let f = match name {
        Obj::Str(n) => undefined_function_with(n, &function_keywords(&kw), nargs),
        Obj::Expr(e) if e.symbol_data().is_some() => {
            undefined_function_from_symbol(e, &function_assumptions(&kw), nargs)
        }
        _ => type_error("expecting string or Symbol for name"),
    };
    let f = match own_args {
        Some(v) => functions::application::with_args(&f, v.iter().map(sympify_expr).collect()),
        None => f,
    };
    let f = match methods.is_empty() {
        true => f,
        false => functions::application::with_methods(&f, methods),
    };
    Obj::UndefFunction(match imp {
        Some(imp) => functions::application::with_imp(&f, functions::imp::Imp::new(imp)),
        None => f,
    })
}

/// `Integer(i)`: `int(i)`.
pub fn new_integer(i: &Obj) -> Expr {
    let invalid = || -> ! {
        type_error(format!(
            "Argument of Integer should be of numeric type, got {}.",
            super::pyrun::text(i, "str")
        ))
    };
    match i {
        Obj::Int(i) => Expr::integer(i.clone()),
        Obj::Bool(b) => Expr::integer(i64::from(*b)),
        Obj::Float(x) => match Int::from_f64_trunc(*x) {
            Some(i) => Expr::integer(i),
            None if x.is_nan() => {
                raise(ErrorKind::ValueError, "cannot convert float NaN to integer")
            }
            None => raise(
                ErrorKind::OverflowError,
                "cannot convert float infinity to integer",
            ),
        },
        Obj::Str(s) => {
            let s = s.replace(' ', "");
            let digits = s.trim_matches(|c: char| c.is_ascii_whitespace());
            Expr::integer(calls::int_of_str(digits))
        }
        Obj::Expr(e) if e.is_Integer() => e.clone(),
        Obj::Expr(e) => match numbers::number_int(e) {
            Some(i) => Expr::integer(i),
            // Expr.__int__: "Cannot convert symbols to int"
            None if !e.is_a(Tag::Expr) && is_plain(e) => invalid(),
            None if is_plain(e) && !e.free_symbols().is_empty() => invalid(),
            None if is_plain(e) => Expr::integer(crate::rounding::expr_int(e)),
            None => not_ported("Integer of a SymPy expression"),
        },
        Obj::None
        | Obj::Complex(..)
        | Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::Ellipsis
        | Obj::UndefFunction(_) => invalid(),
        Obj::Entry(e) if is_opaque(e) => invalid(),
        o if let Some(x) = super::numpy::item_of(o) => new_integer(&x),
        o => match standard_number(o) {
            Some(StandardNumber::Fraction(e) | StandardNumber::Decimal(Some(e), _)) => {
                Expr::integer(numbers::number_int(&e).expect("a Rational"))
            }
            _ => not_ported(format!("Integer of a {}", type_name(o))),
        },
    }
}

/// `Rational(p)`, a Rational; raises `TypeError` for anything else.
fn to_rational(p: &Obj) -> Expr {
    let invalid = || -> ! { type_error(format!("invalid input: {p:?}")) };
    match p {
        Obj::Int(i) => Expr::integer(i.clone()),
        Obj::Bool(b) => Expr::integer(i64::from(*b)),
        Obj::Expr(e) if e.is_Rational() => e.clone(),
        Obj::Expr(e) if e.is_Float() => numbers::float_to_rational(e),
        Obj::Float(x) if x.is_finite() => numbers::float_to_rational(&numbers::float_from_f64(*x)),
        Obj::Float(_) => not_ported("Rational of an infinite float"),
        Obj::Str(s) => {
            if s.matches('/').count() > 1 {
                invalid();
            }
            let s = s.replace(' ', "");
            match s.rsplit_once('/') {
                Some((p, q)) => {
                    let (Some(fp), Some(fq)) = (fraction(p), fraction(q)) else {
                        raise(ErrorKind::ValueError, "Invalid literal for Fraction");
                    };
                    if !fq.truthy() {
                        zero_division("Fraction(1, 0)");
                    }
                    ops::div(&fp, &fq)
                }
                None => fraction(&s).unwrap_or_else(|| invalid()),
            }
        }
        // sympify(p), then: not a Rational
        Obj::Expr(_)
        | Obj::None
        | Obj::Complex(..)
        | Obj::Tuple(_)
        | Obj::List(_)
        | Obj::UndefFunction(_) => invalid(),
        Obj::Entry(e) if is_opaque(e) => invalid(),
        o => match standard_number(o) {
            Some(StandardNumber::Fraction(e)) => e,
            // (sympify makes a Float of it, which is no Rational)
            Some(StandardNumber::Decimal(..)) => invalid(),
            _ => not_ported(format!("Rational of a {}", type_name(o))),
        },
    }
}

/// `Rational(p, q=None)`.
fn new_rational(p: &Obj, q: Option<&Obj>) -> Expr {
    match q {
        None | Some(Obj::None) => to_rational(p),
        Some(q) => {
            let p = to_rational(p);
            let q = to_rational(q);
            Expr::rational(p.p() * q.q(), p.q() * q.p())
        }
    }
}

/// `fractions.Fraction(s)` for a string without `/`; `None` for its
/// `ValueError`.
fn fraction(s: &str) -> Option<Expr> {
    if !s.is_ascii() {
        not_ported("a fraction string that is not ASCII");
    }
    let s = s.trim_matches(|c: char| c.is_ascii_whitespace());
    let (neg, body) = match s.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (mantissa, exp) = match body.find(['e', 'E']) {
        Some(i) => (&body[..i], Some(&body[i + 1..])),
        None => (body, None),
    };
    // digits with single underscores between them
    let digits = |t: &str| -> Option<String> {
        let ok = t
            .split('_')
            .all(|g| !g.is_empty() && g.bytes().all(|b| b.is_ascii_digit()));
        (t.is_empty() || ok).then(|| t.replace('_', ""))
    };
    let (ip, fp) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let (ip, fp) = (digits(ip)?, digits(fp)?);
    if ip.is_empty() && fp.is_empty() {
        return None;
    }
    let exp: i64 = match exp {
        None => 0,
        Some(e) => {
            let unsigned = e.strip_prefix(['+', '-']).unwrap_or(e);
            let v = digits(unsigned).filter(|v| !v.is_empty())?;
            let v: i64 = match v.parse() {
                Ok(v) if v <= 100_000 => v,
                _ => not_ported("a fraction string with a huge exponent"),
            };
            if e.starts_with('-') { -v } else { v }
        }
    };
    if ip.len() + fp.len() > 4300 {
        not_ported("a fraction string over Python's digit limit");
    }
    let numerator: Int = format!("{ip}{fp}").parse().expect("digits");
    let numerator = if neg { -numerator } else { numerator };
    let exp = exp - fp.len() as i64;
    let scale = Int::from(10).pow(exp.unsigned_abs());
    Some(if exp >= 0 {
        Expr::integer(numerator * scale)
    } else {
        Expr::rational(numerator, scale)
    })
}

/// `Number(*obj)`.
fn new_number(args: &Args) -> Expr {
    let pair;
    let obj = match &args.pos[..] {
        [one] => one,
        many => {
            pair = Obj::tuple(many.to_vec());
            &pair
        }
    };
    match obj {
        Obj::Expr(e) if e.is_Number() => e.clone(),
        Obj::Int(_) | Obj::Bool(_) => new_integer(obj),
        Obj::Tuple(t) if t.len() == 2 => new_rational(&t[0], Some(&t[1])),
        Obj::Float(x) => numbers::float_from_f64(*x),
        Obj::Str(text) => match text.to_lowercase().as_str() {
            "nan" => s::nan(),
            "inf" | "+inf" => s::infinity(),
            "-inf" => s::negative_infinity(),
            _ => {
                let v = sympify_str(text, crate::ctx::evaluate());
                if !v.is_Number() {
                    raise(
                        ErrorKind::ValueError,
                        format!("String {text:?} does not denote a Number"),
                    );
                }
                v
            }
        },
        o => type_error(format!(
            "expected str|int|long|float|Decimal|Number object but got {}",
            type_name(o)
        )),
    }
}

/// `pow(base, exp, mod)`.
fn pow_mod(base: &Obj, exp: &Obj, m: &Obj) -> Obj {
    if !matches!(base, Obj::Expr(_)) && [exp, m].iter().any(|o| matches!(o, Obj::Expr(_))) {
        // (there is no __rpow__ with a modulus)
        type_error("unsupported operand type(s) for ** or pow()");
    }
    let (Some(b), Some(e), Some(md)) = (index(base), index(exp), index(m)) else {
        if !matches!(base, Obj::Expr(b) if b.is_a(Tag::Expr)) {
            not_ported("pow(base, exp, mod) of these objects");
        }
        // Expr.__pow__: as_int raises ValueError
        let unsupported = || -> ! { type_error("unsupported operand type(s) for ** or pow()") };
        if [exp, m].iter().any(|o| matches!(o, Obj::Str(_))) {
            unsupported();
        }
        if [exp, m]
            .iter()
            .any(|o| convert(o).is_none_or(|e| !e.is_a(Tag::Expr)))
        {
            not_ported("pow(base, exp, mod) of these objects");
        }
        return binop(Kind::Mod, &binop(Kind::Pow, base, exp), m);
    };
    // Expr.__pow__ (or __rpow__) gives a SymPy Integer.
    let sympy = matches!(base, Obj::Expr(_));
    if md.is_zero() {
        raise(ErrorKind::ValueError, "pow() 3rd argument cannot be 0");
    }
    let power = |b: &Int, e: &Int| b.pow_mod(e, &md).expect("the modulus is not 0");
    let r = if e.is_negative() {
        // mod_inverse(pow(self, -exp, mod), mod)
        match rsympy_ntheory::invert(&power(&b, &-e), &md) {
            Ok(v) => v,
            Err(_) => not_ported("pow() of a number with no inverse"),
        }
    } else {
        power(&b, &e)
    };
    if sympy {
        Obj::Expr(Expr::integer(r))
    } else {
        Obj::Int(r)
    }
}

/// `_Py_c_pow` for a negative `x` and a fractional `y`: what `float_pow`
/// hands to complex.
fn float_pow_complex(x: f64, y: f64) -> Obj {
    let len = x.abs().powf(y);
    let phase = 0f64.atan2(x) * y;
    let (re, im) = (len * phase.cos(), len * phase.sin());
    if re.is_infinite() || im.is_infinite() {
        raise(ErrorKind::OverflowError, "complex exponentiation");
    }
    Obj::Complex(re, im)
}
