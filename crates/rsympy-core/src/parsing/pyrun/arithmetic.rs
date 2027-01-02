//! Functions of Python code that are arithmetic only, as `lambdify` makes
//! them, compiled to a list of steps on doubles.
//!
//! ```text
//! def _lambdifygenerated(x, y):
//!     x0 = x + y
//!     return [sin(x0)**2, exp(-x0)]
//! ```
//!
//! [`Arithmetic::of`] reads such a body once. [`call`] then works for floats
//! of Python's and numpy's and for arrays of `float64` of one shape: for each
//! combination of them it is worked out once which type each step gives
//! ([`Program`]). Whatever is unusual (other arguments, a step on floats of
//! Python's that gives no finite number, which may be an error there) gives
//! `None`: the interpreter runs the function then. So each step here has to do
//! exactly what the interpreter does for the same numbers.
//!
//! Arrays go through in blocks that stay in the processor's cache, without an
//! array for each step.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::HashMap;
use rsympy_numpy::{self as np, FLOAT64, OnFloats};

use crate::parsing::ast::{self, Const, Kind, N, V};
use crate::parsing::namespace;
use crate::parsing::numpy::{self, Nd};
use crate::parsing::pyobj::Obj;

/// The number of the node that has a value.
type At = usize;

/// What a value is worked out from.
enum Node {
    /// The argument of this number (those of a list one by one).
    Input(usize),
    Int(i64),
    Float(f64),
    Op(Op, At, At),
    /// One of Python's `math`, which gives a float of Python's.
    Math(fn(f64) -> f64, At),
    Math2(fn(f64, f64) -> f64, At, At),
    /// One of numpy's. The flag: integers are floats to it.
    Numpy(fn(f64) -> f64, At, bool),
    Numpy2(fn(f64, f64) -> f64, At, At),
    Abs(At),
    Neg(At),
    /// `max(a, b)` of Python's.
    Max(At, At),
    Min(At, At),
    Compare(Kind, At, At),
    /// `select([c, ...], [v, ...], default=d)`.
    Select(Vec<(At, At)>, At),
    /// `v if c else w`.
    If(At, At, At),
}

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

/// What a function returns.
enum Shape {
    One(At),
    List(Vec<Shape>),
    Tuple(Vec<Shape>),
    /// `array([[a, b], [c, d]])`
    Array(Vec<usize>, Vec<At>),
}

/// A parameter: one input, or a list of this many.
enum Parameter {
    One,
    Many(usize),
}

pub(crate) struct Arithmetic {
    parameters: Vec<Parameter>,
    nodes: Vec<Node>,
    result: Shape,
    programs: RefCell<Vec<Known>>,
}

/// The types of arguments that were there before, and the steps for them if
/// there are any.
type Known = (Vec<Type>, Option<Rc<Program>>);

/// The type of a value.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Type {
    /// An `int` in the code.
    Int,
    /// An `int` that is an argument.
    Given,
    /// A `float` of Python's.
    Float,
    /// A `numpy.float64`.
    Numpy,
    /// An array of no dimension, which `select` makes of single numbers. What
    /// numpy works out from it is a `float64` again.
    Flat,
    /// An array of `float64`.
    Array,
    /// A truth value, 1 or 0.
    Truth,
    /// Truth values of an array.
    Truths,
}

/// An argument.
enum Input {
    Int(i64),
    Float(f64),
    Numpy(f64),
    Array(Nd),
}

/// Reads the code of a function.
struct Reader<'a> {
    nodes: Vec<Node>,
    names: HashMap<Rc<str>, At>,
    known: &'a dyn Fn(&str) -> Option<Obj>,
    depth: usize,
}

/// The largest whole number below which every one is a double.
const EXACT: i64 = 1 << 53;

impl Arithmetic {
    /// The steps of the function with these parameters and this body, if
    /// there is nothing else in it. `known`: the value of a global name.
    pub(super) fn of(
        parameters: &[String],
        body: &[N],
        known: &dyn Fn(&str) -> Option<Obj>,
    ) -> Option<Arithmetic> {
        let mut reader = Reader {
            nodes: vec![],
            names: HashMap::default(),
            known,
            depth: 0,
        };
        let (last, first) = body.split_last()?;
        // (`[x, y] = _Dummy_23` comes first)
        let mut lists: Vec<(Rc<str>, Vec<Rc<str>>)> = vec![];
        let mut rest = first;
        while let [n, more @ ..] = rest {
            let n = n.borrow();
            let Some(list) = unpacked(&n) else { break };
            lists.push(list);
            rest = more;
        }
        let mut shapes = vec![];
        let mut inputs = 0;
        for p in parameters {
            let mut input = |reader: &mut Reader, name: &Rc<str>| {
                let at = reader.add(Node::Input(inputs));
                inputs += 1;
                reader.names.insert(name.clone(), at);
            };
            match lists.iter().position(|(from, _)| **from == **p) {
                Some(i) => {
                    let (_, names) = lists.remove(i);
                    names.iter().for_each(|n| input(&mut reader, n));
                    shapes.push(Parameter::Many(names.len()));
                }
                None => {
                    input(&mut reader, &Rc::from(&**p));
                    shapes.push(Parameter::One);
                }
            }
        }
        if !lists.is_empty() {
            return None;
        }
        for n in rest {
            let n = n.borrow();
            if n.kind != Kind::Assign {
                return None;
            }
            let [V::Node(to)] = n.get("targets").list() else {
                return None;
            };
            let to = name_of(to)?;
            let value = reader.value(n.get("value").node()?)?;
            reader.names.insert(to, value);
        }
        let last = last.borrow();
        if last.kind != Kind::Return {
            return None;
        }
        let result = reader.result(last.get("value").node()?)?;
        Some(Arithmetic {
            parameters: shapes,
            nodes: reader.nodes,
            result,
            programs: RefCell::default(),
        })
    }
}

fn name_of(n: &N) -> Option<Rc<str>> {
    let n = n.borrow();
    (n.kind == Kind::Name).then(|| Rc::from(n.get("id").str().expect("Name.id")))
}

/// `[a, b] = c`
fn unpacked(n: &ast::Node) -> Option<(Rc<str>, Vec<Rc<str>>)> {
    if n.kind != Kind::Assign {
        return None;
    }
    let [V::Node(to)] = n.get("targets").list() else {
        return None;
    };
    let to = to.borrow();
    if !matches!(to.kind, Kind::List | Kind::Tuple) {
        return None;
    }
    let names = to.get("elts").list().iter().map(|e| name_of(e.node()?));
    Some((
        name_of(n.get("value").node()?)?,
        names.collect::<Option<_>>()?,
    ))
}

impl Reader<'_> {
    fn add(&mut self, n: Node) -> At {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    fn int(&self, at: At) -> Option<i64> {
        match self.nodes[at] {
            Node::Int(n) => Some(n),
            _ => None,
        }
    }

    /// The value of an expression.
    fn value(&mut self, n: &N) -> Option<At> {
        if self.depth > 100 {
            return None;
        }
        self.depth += 1;
        let at = self.read(n);
        self.depth -= 1;
        at
    }

    fn read(&mut self, n: &N) -> Option<At> {
        let kind = ast::kind(n);
        if kind == Kind::BinOp {
            return self.chain(n);
        }
        let n = n.borrow();
        let child = |name: &str| n.get(name).node().cloned();
        match kind {
            Kind::Constant => match n.get("value") {
                V::Const(Const::Int(i)) => {
                    let i = i.as_i64().filter(|i| i.abs() <= EXACT)?;
                    Some(self.add(Node::Int(i)))
                }
                V::Const(Const::Float(x)) => Some(self.add(Node::Float(*x))),
                _ => None,
            },
            Kind::Name => {
                let name = n.get("id").str()?;
                if let Some(at) = self.names.get(name) {
                    return Some(*at);
                }
                match (self.known)(name)? {
                    Obj::Float(x) => Some(self.add(Node::Float(x))),
                    _ => None,
                }
            }
            Kind::UnaryOp => {
                let x = self.value(&child("operand")?)?;
                match ast::kind(n.get("op").node()?) {
                    Kind::USub => Some(match self.nodes[x] {
                        Node::Int(i) => self.add(Node::Int(-i)),
                        _ => self.add(Node::Neg(x)),
                    }),
                    _ => None,
                }
            }
            Kind::IfExp => {
                let c = self.compare(&child("test")?)?;
                let yes = self.value(&child("body")?)?;
                let no = self.value(&child("orelse")?)?;
                Some(self.add(Node::If(c, yes, no)))
            }
            Kind::Call => self.call(&n),
            _ => None,
        }
    }

    /// `a + b + c + ...`, as deep to the left as the sum is long.
    fn chain(&mut self, n: &N) -> Option<At> {
        let mut rest = vec![];
        let mut first = n.clone();
        while ast::kind(&first) == Kind::BinOp {
            let (left, op, right) = {
                let n = first.borrow();
                let node = |name: &str| n.get(name).node().cloned();
                (
                    node("left")?,
                    ast::kind(n.get("op").node()?),
                    node("right")?,
                )
            };
            let op = match op {
                Kind::Add => Op::Add,
                Kind::Sub => Op::Sub,
                Kind::Mult => Op::Mul,
                Kind::Div => Op::Div,
                Kind::Pow => Op::Pow,
                _ => return None,
            };
            rest.push((op, right));
            first = left;
        }
        let mut a = self.value(&first)?;
        for (op, right) in rest.into_iter().rev() {
            let b = self.value(&right)?;
            a = match (self.int(a), self.int(b)) {
                (Some(x), Some(y)) => self.whole(op, x, y)?,
                _ => self.add(Node::Op(op, a, b)),
            };
        }
        Some(a)
    }

    /// `x op y` of integers in the code.
    fn whole(&mut self, op: Op, x: i64, y: i64) -> Option<At> {
        let n = match op {
            Op::Add => x.checked_add(y)?,
            Op::Sub => x.checked_sub(y)?,
            Op::Mul => x.checked_mul(y)?,
            Op::Div if y != 0 => return Some(self.add(Node::Float(x as f64 / y as f64))),
            Op::Pow if y >= 0 => x.checked_pow(u32::try_from(y).ok()?)?,
            _ => return None,
        };
        (n.abs() <= EXACT).then(|| self.add(Node::Int(n)))
    }

    /// `a < b`
    fn compare(&mut self, n: &N) -> Option<At> {
        let n = n.borrow();
        if n.kind != Kind::Compare {
            return None;
        }
        let ([V::Node(op)], [V::Node(right)]) = (n.get("ops").list(), n.get("comparators").list())
        else {
            return None;
        };
        let op = ast::kind(op);
        let a = self.value(n.get("left").node()?)?;
        let b = self.value(right)?;
        let known = matches!(
            op,
            Kind::Lt | Kind::LtE | Kind::Gt | Kind::GtE | Kind::Eq | Kind::NotEq
        );
        known.then(|| self.add(Node::Compare(op, a, b)))
    }

    /// The function of this name.
    fn function(&self, n: &N) -> Option<&'static str> {
        let name = name_of(n)?;
        if self.names.contains_key(&name) {
            return None;
        }
        match (self.known)(&name) {
            Some(Obj::Entry(e)) => Some(e.target),
            Some(_) => None,
            None => namespace::builtin(&name).map(|e| e.target),
        }
    }

    fn call(&mut self, n: &ast::Node) -> Option<At> {
        let target = self.function(n.get("func").node()?)?;
        let args: Vec<N> = (n.get("args").list().iter())
            .map(|a| a.node().cloned())
            .collect::<Option<_>>()?;
        let keywords = n.get("keywords").list();
        if target == "numpy.select" {
            return self.select(&args, keywords);
        }
        if !keywords.is_empty() {
            return None;
        }
        if target.ends_with("functools.reduce") {
            let [f, all] = &args[..] else { return None };
            let target = self.function(f)?;
            let all = self.list(all)?;
            let (first, rest) = all.split_first()?;
            return rest
                .iter()
                .try_fold(*first, |a, b| self.apply(target, &[a, *b]));
        }
        let args: Vec<At> = (args.iter())
            .map(|a| self.value(a))
            .collect::<Option<_>>()?;
        self.apply(target, &args)
    }

    /// The values of a list.
    fn list(&mut self, n: &N) -> Option<Vec<At>> {
        let n = n.borrow();
        if n.kind != Kind::List {
            return None;
        }
        let items = n.get("elts").list().iter();
        items.map(|e| self.value(e.node()?)).collect()
    }

    fn select(&mut self, args: &[N], keywords: &[V]) -> Option<At> {
        let ([conditions, values], [V::Node(default)]) = (args, keywords) else {
            return None;
        };
        let default = default.borrow();
        if default.get("arg").str() != Some("default") {
            return None;
        }
        let conditions = conditions.borrow();
        if conditions.kind != Kind::List {
            return None;
        }
        let mut all = vec![];
        for c in conditions.get("elts").list() {
            let c = c.node()?;
            let node = c.borrow();
            let truth =
                node.kind == Kind::Constant && matches!(node.get("value"), V::Const(Const::True));
            let at = if truth {
                let zero = self.add(Node::Float(0.0));
                self.add(Node::Compare(Kind::Eq, zero, zero))
            } else {
                drop(node);
                self.value(c)?
            };
            if !matches!(self.nodes[at], Node::Compare(..)) {
                return None;
            }
            all.push(at);
        }
        let values = self.list(values)?;
        let default = self.value(default.get("value").node()?)?;
        if all.len() != values.len() {
            return None;
        }
        let pairs = all.into_iter().zip(values).collect();
        Some(self.add(Node::Select(pairs, default)))
    }

    fn apply(&mut self, target: &str, args: &[At]) -> Option<At> {
        let whole = args.iter().all(|a| self.int(*a).is_some());
        if let Some(name) = target.strip_prefix("numpy.") {
            let compared = match name {
                "less" => Some(Kind::Lt),
                "less_equal" => Some(Kind::LtE),
                "greater" => Some(Kind::Gt),
                "greater_equal" => Some(Kind::GtE),
                "equal" => Some(Kind::Eq),
                "not_equal" => Some(Kind::NotEq),
                _ => None,
            };
            if let Some(op) = compared {
                let [a, b] = args else { return None };
                return Some(self.add(Node::Compare(op, *a, *b)));
            }
            return match (np::on_floats(name)?, args) {
                (OnFloats::One(f), [x]) => {
                    Some(self.add(Node::Numpy(f, *x, np::makes_floats(name))))
                }
                (OnFloats::Two(f), [x, y]) if !whole => Some(self.add(Node::Numpy2(f, *x, *y))),
                _ => None,
            };
        }
        if let Some(name) = target.strip_prefix("math.") {
            return match (name, args) {
                ("log", [x, b]) => {
                    let (x, b) = (
                        self.add(Node::Math(f64::ln, *x)),
                        self.add(Node::Math(f64::ln, *b)),
                    );
                    Some(self.add(Node::Op(Op::Div, x, b)))
                }
                ("atan2", [x, y]) => Some(self.add(Node::Math2(f64::atan2, *x, *y))),
                ("copysign", [x, y]) => Some(self.add(Node::Math2(f64::copysign, *x, *y))),
                (
                    "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "sinh" | "cosh" | "tanh"
                    | "asinh" | "acosh" | "atanh" | "exp" | "expm1" | "log" | "log2" | "log10"
                    | "log1p" | "sqrt" | "fabs",
                    [x],
                ) => match np::on_floats(name)? {
                    OnFloats::One(f) => Some(self.add(Node::Math(f, *x))),
                    OnFloats::Two(_) => None,
                },
                _ => None,
            };
        }
        match (target, args) {
            ("builtins.abs", [x]) if !whole => Some(self.add(Node::Abs(*x))),
            ("builtins.max", [x, y]) => Some(self.add(Node::Max(*x, *y))),
            ("builtins.min", [x, y]) => Some(self.add(Node::Min(*x, *y))),
            _ => None,
        }
    }

    /// What the function returns.
    fn result(&mut self, n: &N) -> Option<Shape> {
        let node = n.borrow();
        let mut all = || -> Option<Vec<Shape>> {
            let items = node.get("elts").list().iter();
            items.map(|e| self.result(e.node()?)).collect()
        };
        match node.kind {
            Kind::List => return Some(Shape::List(all()?)),
            Kind::Tuple => return Some(Shape::Tuple(all()?)),
            Kind::Call
                if node.get("keywords").list().is_empty()
                    && let [V::Node(a)] = node.get("args").list()
                    && self.function(node.get("func").node()?) == Some("numpy.array") =>
            {
                let (mut shape, mut items) = (vec![], vec![]);
                self.nested(a, 0, &mut shape, &mut items)?;
                return Some(Shape::Array(shape, items));
            }
            _ => {}
        }
        drop(node);
        Some(Shape::One(self.value(n)?))
    }

    /// The items of `[[a, b], [c, d]]` in order.
    fn nested(
        &mut self,
        n: &N,
        depth: usize,
        shape: &mut Vec<usize>,
        items: &mut Vec<At>,
    ) -> Option<()> {
        let node = n.borrow();
        if node.kind != Kind::List {
            drop(node);
            items.push(self.value(n)?);
            return (depth > 0 && depth == shape.len()).then_some(());
        }
        let list = node.get("elts").list();
        if depth == shape.len() && items.is_empty() && !list.is_empty() {
            shape.push(list.len());
        }
        if shape.get(depth) != Some(&list.len()) {
            return None;
        }
        (list.iter()).try_for_each(|e| self.nested(e.node()?, depth + 1, shape, items))
    }
}

/// Where a step finds a number: among the single ones, in a block that a step
/// has filled, or in the items of an input.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Place {
    Single(usize),
    Block(usize),
    Input(usize),
}

#[derive(Clone, Copy)]
enum Code {
    Add,
    Sub,
    Mul,
    Div,
    /// Of Python's floats.
    Pow,
    /// Of numpy's.
    Power,
    Neg,
    One(fn(f64) -> f64),
    Two(fn(f64, f64) -> f64),
    /// 1 or 0
    Compare(Kind),
    /// `b` if `c` is not 0, else `a`.
    Choose,
}

struct Step {
    code: Code,
    a: Place,
    b: Place,
    c: Place,
    to: usize,
    /// It is a float of Python's, where what is not finite may be an error.
    checked: bool,
}

/// The steps for arguments of certain types.
struct Program {
    /// The single numbers: constants, inputs and results.
    singles: RefCell<Vec<f64>>,
    /// Where each input that is one number goes.
    inputs: Vec<Option<usize>>,
    /// Steps on single numbers, which come first.
    first: Vec<Step>,
    /// Steps on blocks.
    steps: Vec<Step>,
    blocks: usize,
    places: Vec<Place>,
    types: Vec<Type>,
    /// The nodes whose arrays are results.
    results: Vec<At>,
}

const BLOCK: usize = 256;

impl Arithmetic {
    /// The steps for inputs of these types; `None` if they mean something else.
    fn program(&self, given: &[Type]) -> Option<Program> {
        use Type::*;
        let one = Place::Single(usize::MAX);
        let mut types: Vec<Type> = Vec::with_capacity(self.nodes.len());
        let mut places: Vec<Place> = Vec::with_capacity(self.nodes.len());
        let mut singles = vec![];
        let mut inputs = vec![];
        let (mut first, mut steps) = (vec![], vec![]);
        // (each step on blocks has a block of its own here)
        let mut blocks = 0;
        let single = |x: f64, singles: &mut Vec<f64>| {
            singles.push(x);
            singles.len() - 1
        };
        // the type of what a step makes of numbers of these types
        let number = |t: Type| matches!(t, Int | Given | Float | Numpy | Flat | Array);
        let both = |a: Type, b: Type| -> Option<Type> {
            if !number(a) || !number(b) {
                return None;
            }
            Some(match (a, b) {
                (Array, _) | (_, Array) => Array,
                (Numpy | Flat, _) | (_, Numpy | Flat) => Numpy,
                (Float, _) | (_, Float) => Float,
                // (integers of Python's, of any size)
                _ => return None,
            })
        };
        for n in &self.nodes {
            let t = |at: &At| types[*at];
            let (code, [a, b, c], to) = match n {
                Node::Input(i) => {
                    types.push(given[*i]);
                    places.push(if given[*i] == Array {
                        inputs.push(None);
                        Place::Input(*i)
                    } else {
                        let at = single(0.0, &mut singles);
                        inputs.push(Some(at));
                        Place::Single(at)
                    });
                    continue;
                }
                Node::Int(i) => {
                    types.push(Int);
                    places.push(Place::Single(single(*i as f64, &mut singles)));
                    continue;
                }
                Node::Float(x) => {
                    types.push(Float);
                    places.push(Place::Single(single(*x, &mut singles)));
                    continue;
                }
                Node::Op(op, a, b) => {
                    let t = both(t(a), t(b))?;
                    let code = match op {
                        Op::Add => Code::Add,
                        Op::Sub => Code::Sub,
                        Op::Mul => Code::Mul,
                        Op::Div => Code::Div,
                        Op::Pow if t == Float => Code::Pow,
                        Op::Pow => Code::Power,
                    };
                    (code, [places[*a], places[*b], one], t)
                }
                Node::Math(f, a) => {
                    if !number(t(a)) || t(a) == Array {
                        return None;
                    }
                    (Code::One(*f), [places[*a], one, one], Float)
                }
                Node::Math2(f, a, b) => {
                    let array = |t| !number(t) || t == Array;
                    if array(t(a)) || array(t(b)) {
                        return None;
                    }
                    (Code::Two(*f), [places[*a], places[*b], one], Float)
                }
                Node::Numpy(f, a, floats) => {
                    let to = match t(a) {
                        Array => Array,
                        Float | Numpy | Flat => Numpy,
                        Int if *floats => Numpy,
                        _ => return None,
                    };
                    (Code::One(*f), [places[*a], one, one], to)
                }
                Node::Numpy2(f, a, b) => {
                    let to = match both(t(a), t(b))? {
                        Array => Array,
                        _ => Numpy,
                    };
                    (Code::Two(*f), [places[*a], places[*b], one], to)
                }
                Node::Abs(a) | Node::Neg(a) => {
                    let to = match t(a) {
                        Flat => Numpy,
                        t @ (Float | Numpy | Array) => t,
                        _ => return None,
                    };
                    let code = match n {
                        Node::Neg(_) => Code::Neg,
                        _ => Code::One(f64::abs),
                    };
                    (code, [places[*a], one, one], to)
                }
                // (one of them as it is)
                Node::Max(a, b) | Node::Min(a, b) => {
                    if t(a) != t(b) || !matches!(t(a), Float | Numpy) {
                        return None;
                    }
                    let f: fn(f64, f64) -> f64 = match n {
                        Node::Max(..) => |x, y| if y > x { y } else { x },
                        _ => |x, y| if y < x { y } else { x },
                    };
                    (Code::Two(f), [places[*a], places[*b], one], t(a))
                }
                Node::Compare(op, a, b) => {
                    let to = match both(t(a), t(b))? {
                        Array => Truths,
                        _ => Truth,
                    };
                    (Code::Compare(*op), [places[*a], places[*b], one], to)
                }
                Node::If(c, yes, no) => {
                    if t(c) != Truth || t(yes) != t(no) || !matches!(t(yes), Float | Numpy) {
                        return None;
                    }
                    let abc = [places[*no], places[*yes], places[*c]];
                    (Code::Choose, abc, t(yes))
                }
                Node::Select(pairs, default) => {
                    let all = || pairs.iter().map(|(_, v)| t(v)).chain([t(default)]);
                    if !all().all(number)
                        || !all().any(|t| matches!(t, Float | Numpy | Flat | Array))
                        || pairs.iter().any(|(c, _)| !matches!(t(c), Truth | Truths))
                    {
                        return None;
                    }
                    let array =
                        all().any(|t| t == Array) || pairs.iter().any(|(c, _)| t(c) == Truths);
                    // (the first one that is true: from the last one backwards)
                    let mut last = places[*default];
                    for (c, v) in pairs.iter().rev() {
                        let to = if array {
                            blocks += 1;
                            blocks - 1
                        } else {
                            single(0.0, &mut singles)
                        };
                        let step = Step {
                            code: Code::Choose,
                            a: last,
                            b: places[*v],
                            c: places[*c],
                            to,
                            checked: false,
                        };
                        if array {
                            steps.push(step);
                            last = Place::Block(to);
                        } else {
                            first.push(step);
                            last = Place::Single(to);
                        }
                    }
                    types.push(if array { Array } else { Flat });
                    places.push(last);
                    continue;
                }
            };
            let array = matches!(to, Array | Truths);
            let step = Step {
                code,
                a,
                b,
                c,
                to: if array {
                    blocks += 1;
                    blocks - 1
                } else {
                    single(0.0, &mut singles)
                },
                checked: to == Float,
            };
            types.push(to);
            if array {
                places.push(Place::Block(step.to));
                steps.push(step);
            } else {
                places.push(Place::Single(step.to));
                first.push(step);
            }
        }
        let mut results = vec![];
        fits(&self.result, &types, &places, &mut results)?;
        let keep: Vec<Place> = results.iter().map(|at| places[*at]).collect();
        let blocks = share_blocks(&mut steps, blocks, &keep, &mut places);
        Some(Program {
            singles: RefCell::new(singles),
            inputs,
            first,
            steps,
            blocks,
            places,
            types,
            results,
        })
    }
}

/// Whether these types can be returned so; collects the nodes whose arrays
/// are.
fn fits(shape: &Shape, types: &[Type], places: &[Place], results: &mut Vec<At>) -> Option<()> {
    match shape {
        Shape::One(at) => match types[*at] {
            Type::Truth | Type::Truths => None,
            // (the very array that was given)
            Type::Array if matches!(places[*at], Place::Input(_)) => None,
            // (one array at two places)
            Type::Array if results.contains(at) => None,
            Type::Array => {
                results.push(*at);
                Some(())
            }
            _ => Some(()),
        },
        Shape::List(v) | Shape::Tuple(v) => {
            (v.iter()).try_for_each(|s| fits(s, types, places, results))
        }
        Shape::Array(_, items) => {
            let t = |at: &At| types[*at];
            if items
                .iter()
                .any(|at| matches!(t(at), Type::Truth | Type::Truths))
            {
                return None;
            }
            if items.iter().any(|at| t(at) == Type::Array) {
                results.extend(items);
                return items.iter().all(|at| t(at) == Type::Array).then_some(());
            }
            (items.iter())
                .any(|at| matches!(t(at), Type::Float | Type::Numpy | Type::Flat))
                .then_some(())
        }
    }
}

/// Lets steps use a block again that no later one reads; gives their number.
fn share_blocks(steps: &mut [Step], blocks: usize, keep: &[Place], places: &mut [Place]) -> usize {
    let mut last = vec![0; blocks];
    for (i, s) in steps.iter().enumerate() {
        for p in [s.a, s.b, s.c] {
            if let Place::Block(b) = p {
                last[b] = i;
            }
        }
    }
    for p in keep {
        if let Place::Block(b) = p {
            last[*b] = usize::MAX;
        }
    }
    let mut now = vec![usize::MAX; blocks];
    let (mut free, mut number) = (vec![], 0);
    for (i, s) in steps.iter_mut().enumerate() {
        // (not one that the step itself reads)
        let to = free.pop().unwrap_or_else(|| {
            number += 1;
            number - 1
        });
        now[s.to] = to;
        let mut ends = vec![];
        for p in [&mut s.a, &mut s.b, &mut s.c] {
            if let Place::Block(b) = p {
                if last[*b] == i && !ends.contains(b) {
                    ends.push(*b);
                }
                *b = now[*b];
            }
        }
        free.extend(ends.into_iter().map(|b| now[b]));
        s.to = to;
    }
    for p in places {
        if let Place::Block(b) = p {
            *b = now[*b];
        }
    }
    number
}

fn compared(op: Kind, x: f64, y: f64) -> f64 {
    f64::from(match op {
        Kind::Lt => x < y,
        Kind::LtE => x <= y,
        Kind::Gt => x > y,
        Kind::GtE => x >= y,
        Kind::Eq => x == y,
        _ => x != y,
    })
}

/// numpy's power, as `rsympy_numpy` has it.
fn power(x: f64, y: f64) -> f64 {
    if y == 2.0 { x * x } else { x.powf(y) }
}

impl Program {
    /// The steps on single numbers. False: the interpreter has to do it.
    fn run_first(&self, inputs: &[Input]) -> bool {
        let mut v = self.singles.borrow_mut();
        for (to, x) in self.inputs.iter().zip(inputs) {
            if let Some(to) = to {
                v[*to] = match x {
                    Input::Int(n) => *n as f64,
                    Input::Float(x) | Input::Numpy(x) => *x,
                    Input::Array(_) => unreachable!("no single number"),
                };
            }
        }
        for s in &self.first {
            let at = |p: Place| match p {
                Place::Single(i) => v[i],
                _ => unreachable!("only single numbers"),
            };
            let r = match s.code {
                Code::Add => at(s.a) + at(s.b),
                Code::Sub => at(s.a) - at(s.b),
                Code::Mul => at(s.a) * at(s.b),
                Code::Div => at(s.a) / at(s.b),
                Code::Pow => at(s.a).powf(at(s.b)),
                Code::Power => power(at(s.a), at(s.b)),
                Code::Neg => -at(s.a),
                Code::One(f) => f(at(s.a)),
                Code::Two(f) => f(at(s.a), at(s.b)),
                Code::Compare(op) => compared(op, at(s.a), at(s.b)),
                Code::Choose => at(if at(s.c) != 0.0 { s.b } else { s.a }),
            };
            if s.checked && !r.is_finite() {
                return false;
            }
            v[s.to] = r;
        }
        true
    }

    /// The items of the arrays that are results, one after the other.
    fn run_blocks(&self, inputs: &[Input], size: usize) -> Vec<Vec<f64>> {
        let singles = self.singles.borrow();
        let items: Vec<Option<_>> = (inputs.iter())
            .map(|x| match x {
                Input::Array(a) => Some(a.items()),
                _ => None,
            })
            .collect();
        let items: Vec<&[f64]> = (items.iter())
            .map(|x| x.as_ref().map_or(&[][..], |x| x.floats()))
            .collect();
        let mut out: Vec<Vec<f64>> = (self.results.iter())
            .map(|_| Vec::with_capacity(size))
            .collect();
        let mut blocks = vec![vec![0.0; BLOCK.min(size)]; self.blocks];
        let mut start = 0;
        while start < size {
            rsympy_num::limit::tick();
            let n = BLOCK.min(size - start);
            for s in &self.steps {
                let mut to = std::mem::take(&mut blocks[s.to]);
                self.step(s, &mut to[..n], &|p| match p {
                    Place::Single(i) => Values::One(singles.get(i).copied().unwrap_or(0.0)),
                    Place::Block(b) => Values::Many(&blocks[b][..n]),
                    Place::Input(i) => Values::Many(&items[i][start..start + n]),
                });
                blocks[s.to] = to;
            }
            for (out, at) in out.iter_mut().zip(&self.results) {
                match self.places[*at] {
                    Place::Single(i) => out.extend(std::iter::repeat_n(singles[i], n)),
                    Place::Block(b) => out.extend(&blocks[b][..n]),
                    Place::Input(i) => out.extend(&items[i][start..start + n]),
                }
            }
            start += n;
        }
        out
    }

    fn step<'a>(&self, s: &Step, to: &mut [f64], at: &dyn Fn(Place) -> Values<'a>) {
        fn one(to: &mut [f64], a: Values, f: impl Fn(f64) -> f64) {
            match a {
                Values::One(x) => to.fill(f(x)),
                Values::Many(a) => to.iter_mut().zip(a).for_each(|(to, x)| *to = f(*x)),
            }
        }
        fn two(to: &mut [f64], a: Values, b: Values, f: impl Fn(f64, f64) -> f64) {
            match (a, b) {
                (Values::One(x), Values::One(y)) => to.fill(f(x, y)),
                (Values::One(x), Values::Many(b)) => {
                    to.iter_mut().zip(b).for_each(|(to, y)| *to = f(x, *y));
                }
                (Values::Many(a), Values::One(y)) => {
                    to.iter_mut().zip(a).for_each(|(to, x)| *to = f(*x, y));
                }
                (Values::Many(a), Values::Many(b)) => {
                    let ab = a.iter().zip(b);
                    to.iter_mut()
                        .zip(ab)
                        .for_each(|(to, (x, y))| *to = f(*x, *y));
                }
            }
        }
        let (a, b) = (at(s.a), at(s.b));
        match s.code {
            Code::Add => two(to, a, b, |x, y| x + y),
            Code::Sub => two(to, a, b, |x, y| x - y),
            Code::Mul => two(to, a, b, |x, y| x * y),
            Code::Div => two(to, a, b, |x, y| x / y),
            Code::Pow => two(to, a, b, f64::powf),
            Code::Power => match b {
                Values::One(2.0) => one(to, a, |x| x * x),
                b => two(to, a, b, power),
            },
            Code::Neg => one(to, a, |x| -x),
            Code::One(f) => one(to, a, f),
            Code::Two(f) => two(to, a, b, f),
            Code::Compare(op) => two(to, a, b, |x, y| compared(op, x, y)),
            Code::Choose => {
                let c = at(s.c);
                let item = |v: &Values, i: usize| match v {
                    Values::One(x) => *x,
                    Values::Many(v) => v[i],
                };
                for (i, to) in to.iter_mut().enumerate() {
                    *to = item(if item(&c, i) != 0.0 { &b } else { &a }, i);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Values<'a> {
    One(f64),
    Many(&'a [f64]),
}

/// The value of the function for these arguments, if it can be had so.
pub(super) fn call(f: &Arithmetic, args: &[Obj]) -> Option<Obj> {
    if args.len() != f.parameters.len() {
        return None;
    }
    let mut inputs: Vec<Input> = vec![];
    for (p, o) in f.parameters.iter().zip(args) {
        match p {
            Parameter::One => inputs.push(input(o)?),
            Parameter::Many(n) => {
                let before = inputs.len();
                match o {
                    Obj::List(v) => {
                        for o in v.borrow().iter() {
                            inputs.push(input(o)?);
                        }
                    }
                    Obj::Tuple(v) => {
                        for o in v.iter() {
                            inputs.push(input(o)?);
                        }
                    }
                    o => inputs.extend(numpy::floats_of(o)?.into_iter().map(Input::Numpy)),
                }
                if inputs.len() != before + n {
                    return None;
                }
            }
        }
    }
    let mut shape: Option<&[usize]> = None;
    for x in &inputs {
        if let Input::Array(a) = x
            && **shape.get_or_insert(a.shape()) != *a.shape()
        {
            return None;
        }
    }
    let same = |types: &[Type]| {
        let all = types.iter().zip(&inputs);
        types.len() == inputs.len() && all.into_iter().all(|(t, x)| *t == x.type_of())
    };
    let known = {
        let programs = f.programs.borrow();
        let known = programs.iter().find(|(types, _)| same(types));
        known.map(|(_, p)| p.clone())
    };
    let program = known.unwrap_or_else(|| {
        let types: Vec<Type> = inputs.iter().map(Input::type_of).collect();
        let program = f.program(&types).map(Rc::new);
        let mut programs = f.programs.borrow_mut();
        if programs.len() >= 8 {
            programs.remove(0);
        }
        programs.push((types, program.clone()));
        program
    })?;
    rsympy_num::limit::tick();
    if !program.run_first(&inputs) {
        return None;
    }
    let size = shape.map_or(0, |s| s.iter().product());
    let mut arrays = vec![];
    if !program.results.is_empty() {
        np::total(&[size, program.results.len()], FLOAT64);
        arrays = program.run_blocks(&inputs, size);
    }
    let mut made = Made {
        nodes: &f.nodes,
        inputs: &inputs,
        program: &program,
        shape: shape.unwrap_or(&[]),
        arrays: arrays.into_iter(),
    };
    Some(made.object(&f.result))
}

fn input(o: &Obj) -> Option<Input> {
    Some(match o {
        Obj::Float(x) => Input::Float(*x),
        Obj::Int(n) => Input::Int(n.as_i64().filter(|n| n.abs() <= EXACT)?),
        o => match numpy::float64(o) {
            Some(x) => Input::Numpy(x),
            None => Input::Array(numpy::array_of_floats(o)?),
        },
    })
}

impl Input {
    fn type_of(&self) -> Type {
        match self {
            Input::Int(_) => Type::Given,
            Input::Float(_) => Type::Float,
            Input::Numpy(_) => Type::Numpy,
            Input::Array(_) => Type::Array,
        }
    }
}

/// Makes the objects that are returned.
struct Made<'a> {
    nodes: &'a [Node],
    inputs: &'a [Input],
    program: &'a Program,
    shape: &'a [usize],
    /// In the order of [`Program::results`].
    arrays: std::vec::IntoIter<Vec<f64>>,
}

impl Made<'_> {
    fn single(&self, at: At) -> f64 {
        match self.program.places[at] {
            Place::Single(i) => self.program.singles.borrow()[i],
            _ => unreachable!("a single number"),
        }
    }

    fn object(&mut self, shape: &Shape) -> Obj {
        match shape {
            Shape::One(at) => match self.program.types[*at] {
                Type::Array => {
                    let items = self.arrays.next().expect("one for each");
                    numpy::object(Nd::floats(self.shape.to_vec(), items))
                }
                Type::Numpy => numpy::new_float64(self.single(*at)),
                Type::Flat => numpy::object(Nd::floats(vec![], vec![self.single(*at)])),
                Type::Float => Obj::Float(self.single(*at)),
                _ => match self.nodes[*at] {
                    Node::Int(n) => Obj::Int(n.into()),
                    Node::Input(i) if let Input::Int(n) = self.inputs[i] => Obj::Int(n.into()),
                    _ => unreachable!("an integer"),
                },
            },
            Shape::List(v) => Obj::list(v.iter().map(|s| self.object(s)).collect()),
            Shape::Tuple(v) => Obj::tuple(v.iter().map(|s| self.object(s)).collect()),
            Shape::Array(outer, items) => {
                if (items.first()).is_some_and(|at| self.program.types[*at] == Type::Array) {
                    let all: Vec<Vec<f64>> = self.arrays.by_ref().take(items.len()).collect();
                    let shape = [outer, self.shape].concat();
                    return numpy::object(Nd::floats(shape, all.concat()));
                }
                let all = items.iter().map(|at| self.single(*at)).collect();
                numpy::object(Nd::floats(outer.clone(), all))
            }
        }
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::parsing::{eval, pyrun};

    /// The steps give what the interpreter gives.
    pub(crate) fn steps_as_the_interpreter() {
        numpy::install(true);
        let bodies = [
            ("x, y", "    return [x**2, (1/3)*y*sin(x), pi*x, 5, x]"),
            (
                "x, y",
                "    x0 = x + y\n    return [sin(x0)**2 + cos(x0)**3, exp(-x0)]",
            ),
            (
                "_d, y",
                "    [x, z] = _d\n    return array([[x, y*z], [1, 0]])",
            ),
            ("x, y", "    return array([[x + y, x*y], [x/y, x - 2]])"),
            (
                "x, y",
                "    return select([less(x, 1),less(y, 3),True], [x,x**2,0], default=nan)",
            ),
            (
                "x, y",
                "    return x**(1/3) + sqrt(x) + abs(x) + arctan2(x, 2) + floor(y) + x**(-2.0)",
            ),
            (
                "x, y",
                "    return sqrt(2)*x/y + sign(y)*maximum(x, 1) - 2**3*x",
            ),
            (
                "x, y",
                "    return (x + y, msin(x)*mexp(y)/mlog(x, 2), max(x, y))",
            ),
            (
                "x, y",
                "    return ((x) if (x < 1) else (x**2) if (y > 3) else (y))",
            ),
        ];
        let names = [
            ("sin", "numpy.sin"),
            ("cos", "numpy.cos"),
            ("exp", "numpy.exp"),
            ("sqrt", "numpy.sqrt"),
            ("floor", "numpy.floor"),
            ("sign", "numpy.sign"),
            ("maximum", "numpy.maximum"),
            ("arctan2", "numpy.arctan2"),
            ("less", "numpy.less"),
            ("select", "numpy.select"),
            ("array", "numpy.array"),
            ("msin", "math.sin"),
            ("mexp", "math.exp"),
            ("mlog", "math.log"),
        ];
        let long = |f: fn(f64) -> f64| {
            let all = (0..600).map(|i| f(f64::from(i))).collect();
            numpy::object(Nd::floats(vec![600], all))
        };
        let numbers = [
            Obj::Float(0.75),
            Obj::Float(-2.5),
            Obj::Float(0.0),
            Obj::Int(3.into()),
            numpy::new_float64(1.25),
            numpy::new_float64(-0.5),
            numpy::new_float64(1e300),
            long(|i| i / 7.0),
            long(|i| 4.0 - i),
            numpy::object(Nd::floats(vec![2], vec![0.5, 2.0])),
            Obj::tuple(vec![Obj::Float(0.5), Obj::Float(1.5)]),
            Obj::None,
        ];
        let mut used = 0;
        for (parameters, body) in bodies {
            let source = format!("def f({parameters}):\n{body}\n");
            let known = || {
                let entry = |(k, v): &(&str, &str)| {
                    (k.to_string(), crate::parsing::dispatch::object(v, false))
                };
                let mut all: Vec<_> = names.iter().map(entry).collect();
                all.push(("pi".to_string(), Obj::Float(std::f64::consts::PI)));
                all.push(("nan".to_string(), Obj::Float(f64::NAN)));
                all
            };
            let [quick, plain] = [(); 2].map(|()| pyrun::function(&source, known()));
            quick.of_numbers();
            for x in &numbers {
                for y in &numbers {
                    let args = vec![x.clone(), y.clone()];
                    used += usize::from(quick.by_arithmetic(&args).is_some());
                    let [a, b] = [&quick, &plain].map(|f| {
                        let v = crate::error::catch(|| {
                            eval::call(&Obj::Lambda(f.clone()), args.clone(), vec![])
                        });
                        match v {
                            Ok(v) => match &v {
                                Obj::Py(p) => format!("{} {}", eval::type_name(&v), p.text()),
                                v => pyrun::text(v, "repr"),
                            },
                            Err(e) => format!("{:?} {}", e.kind, e.message),
                        }
                    });
                    assert_eq!(a, b, "{source}");
                }
            }
        }
        numpy::install(false);
        assert!(used > 300, "only {used}");
    }
}
