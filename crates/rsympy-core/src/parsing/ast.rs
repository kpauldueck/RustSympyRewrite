//! Python 3.13's `ast` nodes, as the `ast` module shows them to Python
//! code (`Parser/Python.asdl`), and `ast.dump`.
//!
//! A node is a Python object: [`N`] is a shared, mutable reference, since
//! `EvaluateFalseTransformer` edits nodes in place and can put the same
//! node in two places of the tree. Each node keeps its fields in the
//! ASDL order ([`Kind::fields`]), which is the order `ast.dump` prints
//! and `NodeTransformer.generic_visit` visits them in. Positions
//! (`lineno`, ...) are not kept: `ast.dump` leaves them out by default.

use std::cell::RefCell;
use std::fmt::Write;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;

use super::pyrepr::{complex_repr, float_repr, str_repr};

/// What a field holds (`Python.asdl`'s type and its `?`/`*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// A required node (`expr`, `arguments`, `operator`, ...).
    Node,
    /// An optional node (`expr?`): its class attribute is `None`.
    OptNode,
    /// A list of nodes (`expr*`); a `Dict`'s keys may hold `None`.
    Nodes,
    /// A required `identifier` or `string`.
    Ident,
    /// An optional `identifier?` or `string?`.
    OptIdent,
    /// `identifier*`.
    Idents,
    /// A required `int`.
    Int,
    /// An optional `int?`.
    OptInt,
    /// A `constant`.
    Const,
}

macro_rules! kinds {
    ($($kind:ident $name:literal [$($field:literal $fk:ident),*]),* $(,)?) => {
        /// A node class of the `ast` module.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Kind { $($kind),* }

        impl Kind {
            /// `type(node).__name__`.
            pub fn name(self) -> &'static str {
                match self { $(Kind::$kind => $name),* }
            }

            /// `type(node)._fields`, with what each field holds.
            pub fn fields(self) -> &'static [(&'static str, FieldKind)] {
                match self { $(Kind::$kind => &[$(($field, FieldKind::$fk)),*]),* }
            }
        }
    };
}

kinds! {
    // mod
    Module "Module" ["body" Nodes, "type_ignores" Nodes],
    Interactive "Interactive" ["body" Nodes],
    Expression "Expression" ["body" Node],
    FunctionType "FunctionType" ["argtypes" Nodes, "returns" Node],
    // stmt
    FunctionDef "FunctionDef" ["name" Ident, "args" Node, "body" Nodes, "decorator_list" Nodes,
        "returns" OptNode, "type_comment" OptIdent, "type_params" Nodes],
    AsyncFunctionDef "AsyncFunctionDef" ["name" Ident, "args" Node, "body" Nodes,
        "decorator_list" Nodes, "returns" OptNode, "type_comment" OptIdent, "type_params" Nodes],
    ClassDef "ClassDef" ["name" Ident, "bases" Nodes, "keywords" Nodes, "body" Nodes,
        "decorator_list" Nodes, "type_params" Nodes],
    Return "Return" ["value" OptNode],
    Delete "Delete" ["targets" Nodes],
    Assign "Assign" ["targets" Nodes, "value" Node, "type_comment" OptIdent],
    TypeAlias "TypeAlias" ["name" Node, "type_params" Nodes, "value" Node],
    AugAssign "AugAssign" ["target" Node, "op" Node, "value" Node],
    AnnAssign "AnnAssign" ["target" Node, "annotation" Node, "value" OptNode, "simple" Int],
    For "For" ["target" Node, "iter" Node, "body" Nodes, "orelse" Nodes, "type_comment" OptIdent],
    AsyncFor "AsyncFor" ["target" Node, "iter" Node, "body" Nodes, "orelse" Nodes,
        "type_comment" OptIdent],
    While "While" ["test" Node, "body" Nodes, "orelse" Nodes],
    If "If" ["test" Node, "body" Nodes, "orelse" Nodes],
    With "With" ["items" Nodes, "body" Nodes, "type_comment" OptIdent],
    AsyncWith "AsyncWith" ["items" Nodes, "body" Nodes, "type_comment" OptIdent],
    Match "Match" ["subject" Node, "cases" Nodes],
    Raise "Raise" ["exc" OptNode, "cause" OptNode],
    Try "Try" ["body" Nodes, "handlers" Nodes, "orelse" Nodes, "finalbody" Nodes],
    TryStar "TryStar" ["body" Nodes, "handlers" Nodes, "orelse" Nodes, "finalbody" Nodes],
    Assert "Assert" ["test" Node, "msg" OptNode],
    Import "Import" ["names" Nodes],
    ImportFrom "ImportFrom" ["module" OptIdent, "names" Nodes, "level" OptInt],
    Global "Global" ["names" Idents],
    Nonlocal "Nonlocal" ["names" Idents],
    ExprStmt "Expr" ["value" Node],
    Pass "Pass" [],
    Break "Break" [],
    Continue "Continue" [],
    // expr
    BoolOp "BoolOp" ["op" Node, "values" Nodes],
    NamedExpr "NamedExpr" ["target" Node, "value" Node],
    BinOp "BinOp" ["left" Node, "op" Node, "right" Node],
    UnaryOp "UnaryOp" ["op" Node, "operand" Node],
    Lambda "Lambda" ["args" Node, "body" Node],
    IfExp "IfExp" ["test" Node, "body" Node, "orelse" Node],
    Dict "Dict" ["keys" Nodes, "values" Nodes],
    Set "Set" ["elts" Nodes],
    ListComp "ListComp" ["elt" Node, "generators" Nodes],
    SetComp "SetComp" ["elt" Node, "generators" Nodes],
    DictComp "DictComp" ["key" Node, "value" Node, "generators" Nodes],
    GeneratorExp "GeneratorExp" ["elt" Node, "generators" Nodes],
    Await "Await" ["value" Node],
    Yield "Yield" ["value" OptNode],
    YieldFrom "YieldFrom" ["value" Node],
    Compare "Compare" ["left" Node, "ops" Nodes, "comparators" Nodes],
    Call "Call" ["func" Node, "args" Nodes, "keywords" Nodes],
    FormattedValue "FormattedValue" ["value" Node, "conversion" Int, "format_spec" OptNode],
    JoinedStr "JoinedStr" ["values" Nodes],
    Constant "Constant" ["value" Const, "kind" OptIdent],
    Attribute "Attribute" ["value" Node, "attr" Ident, "ctx" Node],
    Subscript "Subscript" ["value" Node, "slice" Node, "ctx" Node],
    Starred "Starred" ["value" Node, "ctx" Node],
    Name "Name" ["id" Ident, "ctx" Node],
    List "List" ["elts" Nodes, "ctx" Node],
    Tuple "Tuple" ["elts" Nodes, "ctx" Node],
    Slice "Slice" ["lower" OptNode, "upper" OptNode, "step" OptNode],
    // expr_context
    Load "Load" [],
    Store "Store" [],
    Del "Del" [],
    // boolop
    And "And" [],
    Or "Or" [],
    // operator
    Add "Add" [],
    Sub "Sub" [],
    Mult "Mult" [],
    MatMult "MatMult" [],
    Div "Div" [],
    Mod "Mod" [],
    Pow "Pow" [],
    LShift "LShift" [],
    RShift "RShift" [],
    BitOr "BitOr" [],
    BitXor "BitXor" [],
    BitAnd "BitAnd" [],
    FloorDiv "FloorDiv" [],
    // unaryop
    Invert "Invert" [],
    Not "Not" [],
    UAdd "UAdd" [],
    USub "USub" [],
    // cmpop
    Eq "Eq" [],
    NotEq "NotEq" [],
    Lt "Lt" [],
    LtE "LtE" [],
    Gt "Gt" [],
    GtE "GtE" [],
    Is "Is" [],
    IsNot "IsNot" [],
    In "In" [],
    NotIn "NotIn" [],
    // the rest
    Comprehension "comprehension" ["target" Node, "iter" Node, "ifs" Nodes, "is_async" Int],
    ExceptHandler "ExceptHandler" ["type" OptNode, "name" OptIdent, "body" Nodes],
    Arguments "arguments" ["posonlyargs" Nodes, "args" Nodes, "vararg" OptNode,
        "kwonlyargs" Nodes, "kw_defaults" Nodes, "kwarg" OptNode, "defaults" Nodes],
    Arg "arg" ["arg" Ident, "annotation" OptNode, "type_comment" OptIdent],
    Keyword "keyword" ["arg" OptIdent, "value" Node],
    Alias "alias" ["name" Ident, "asname" OptIdent],
    Withitem "withitem" ["context_expr" Node, "optional_vars" OptNode],
    MatchCase "match_case" ["pattern" Node, "guard" OptNode, "body" Nodes],
    MatchValue "MatchValue" ["value" Node],
    MatchSingleton "MatchSingleton" ["value" Const],
    MatchSequence "MatchSequence" ["patterns" Nodes],
    MatchMapping "MatchMapping" ["keys" Nodes, "patterns" Nodes, "rest" OptIdent],
    MatchClass "MatchClass" ["cls" Node, "patterns" Nodes, "kwd_attrs" Idents,
        "kwd_patterns" Nodes],
    MatchStar "MatchStar" ["name" OptIdent],
    MatchAs "MatchAs" ["pattern" OptNode, "name" OptIdent],
    MatchOr "MatchOr" ["patterns" Nodes],
    TypeIgnore "TypeIgnore" ["lineno" Int, "tag" Ident],
    TypeVar "TypeVar" ["name" Ident, "bound" OptNode, "default_value" OptNode],
    ParamSpec "ParamSpec" ["name" Ident, "default_value" OptNode],
    TypeVarTuple "TypeVarTuple" ["name" Ident, "default_value" OptNode],
}

impl Kind {
    /// The index of field `name` in [`Kind::fields`].
    pub fn field_index(self, name: &str) -> usize {
        self.fields()
            .iter()
            .position(|(f, _)| *f == name)
            .unwrap_or_else(|| panic!("{} has no field {name}", self.name()))
    }

    /// An `expr` node class (`isinstance(node, ast.expr)`).
    pub fn is_expr(self) -> bool {
        use Kind::*;
        matches!(
            self,
            BoolOp
                | NamedExpr
                | BinOp
                | UnaryOp
                | Lambda
                | IfExp
                | Dict
                | Set
                | ListComp
                | SetComp
                | DictComp
                | GeneratorExp
                | Await
                | Yield
                | YieldFrom
                | Compare
                | Call
                | FormattedValue
                | JoinedStr
                | Constant
                | Attribute
                | Subscript
                | Starred
                | Name
                | List
                | Tuple
                | Slice
        )
    }
}

/// A `constant` value (`Constant.value`, `MatchSingleton.value`).
#[derive(Clone, Debug, PartialEq)]
pub enum Const {
    None,
    True,
    False,
    Ellipsis,
    Int(Int),
    Float(f64),
    Complex(f64, f64),
    Str(Arc<str>),
    Bytes(Arc<[u8]>),
}

impl Const {
    /// `repr(value)`.
    pub fn repr(&self) -> String {
        match self {
            Const::None => "None".into(),
            Const::True => "True".into(),
            Const::False => "False".into(),
            Const::Ellipsis => "Ellipsis".into(),
            Const::Int(i) => {
                let s = i.to_string();
                // int_to_decimal_string: sys.get_int_max_str_digits()
                if s.trim_start_matches('-').len() > 4300 {
                    crate::error::raise(
                        crate::error::ErrorKind::ValueError,
                        "Exceeds the limit (4300 digits) for integer string conversion",
                    );
                }
                s
            }
            Const::Float(x) => float_repr(*x),
            Const::Complex(re, im) => complex_repr(*re, *im),
            Const::Str(s) => str_repr(s),
            Const::Bytes(b) => bytes_repr(b),
        }
    }
}

/// `repr(b)` for `bytes`.
pub fn bytes_repr(b: &[u8]) -> String {
    let quote = if b.contains(&b'\'') && !b.contains(&b'"') {
        b'"'
    } else {
        b'\''
    };
    let mut out = String::from("b");
    out.push(quote as char);
    for &c in b {
        if c == quote || c == b'\\' {
            out.push('\\');
            out.push(c as char);
        } else if c == b'\t' {
            out.push_str("\\t");
        } else if c == b'\n' {
            out.push_str("\\n");
        } else if c == b'\r' {
            out.push_str("\\r");
        } else if !(b' '..0x7f).contains(&c) {
            let _ = write!(out, "\\x{c:02x}");
        } else {
            out.push(c as char);
        }
    }
    out.push(quote as char);
    out
}

/// A node: an `ast.AST` instance.
#[derive(Debug)]
pub struct Node {
    pub kind: Kind,
    /// The fields, in [`Kind::fields`] order.
    pub fields: Vec<V>,
    /// What the interpreter made of it, to run it again.
    pub(super) made: super::pyrun::code::Slot,
}

/// A node as a Python object reference.
pub type N = Rc<RefCell<Node>>;

/// A field value.
#[derive(Clone, Debug)]
pub enum V {
    /// `None` (an absent optional field, or a `Dict` key of `**d`).
    None,
    Node(N),
    List(Vec<V>),
    /// An identifier or string.
    Str(Rc<str>),
    Int(i64),
    Const(Const),
}

impl V {
    pub fn node(&self) -> Option<&N> {
        match self {
            V::Node(n) => Some(n),
            _ => None,
        }
    }

    pub fn list(&self) -> &[V] {
        match self {
            V::List(l) => l,
            _ => panic!("not a list field"),
        }
    }

    pub fn str(&self) -> Option<&str> {
        match self {
            V::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn opt(n: Option<N>) -> V {
        n.map_or(V::None, V::Node)
    }

    pub fn nodes(ns: Vec<N>) -> V {
        V::List(ns.into_iter().map(V::Node).collect())
    }

    pub fn ident(s: &str) -> V {
        V::Str(Rc::from(s))
    }
}

/// `Kind(*fields)`.
pub fn node(kind: Kind, fields: Vec<V>) -> N {
    debug_assert_eq!(kind.fields().len(), fields.len(), "{}", kind.name());
    Rc::new(RefCell::new(Node {
        kind,
        fields,
        made: Default::default(),
    }))
}

/// A node with no fields (an operator or context).
pub fn leaf(kind: Kind) -> N {
    node(kind, vec![])
}

impl Node {
    /// `getattr(node, name)`.
    pub fn get(&self, name: &str) -> &V {
        &self.fields[self.kind.field_index(name)]
    }

    /// [`Self::get`] of the field that is known to be the `i`th.
    pub fn at(&self, i: usize, name: &str) -> &V {
        debug_assert_eq!(self.kind.fields()[i].0, name);
        &self.fields[i]
    }

    /// The node of a field that is known to be the `i`th.
    pub fn node_at(&self, i: usize, name: &str) -> &N {
        (self.at(i, name).node()).unwrap_or_else(|| panic!("{}.{name}", self.kind.name()))
    }

    pub fn get_mut(&mut self, name: &str) -> &mut V {
        let i = self.kind.field_index(name);
        &mut self.fields[i]
    }

    /// A required node field.
    pub fn child(&self, name: &str) -> N {
        self.get(name)
            .node()
            .cloned()
            .unwrap_or_else(|| panic!("{}.{name} is not a node", self.kind.name()))
    }

    /// A list-of-nodes field (skipping `None` entries).
    pub fn children(&self, name: &str) -> Vec<N> {
        self.get(name)
            .list()
            .iter()
            .filter_map(|v| v.node().cloned())
            .collect()
    }
}

/// The parts of `a + b - c * ..`, whose tree is as high as it is long: the
/// first operand, and the nodes (`..  + b`, then `.. - c`) from the innermost
/// one outwards. `None` for a short one, whose operands can be visited by
/// recursion.
pub fn chain(n: &N) -> Option<(N, Vec<N>)> {
    let left = |n: &N| {
        let node = n.borrow();
        (node.kind == Kind::BinOp).then(|| node.node_at(0, "left").clone())
    };
    let mut first = left(n)?;
    let mut nodes = vec![left(&first).map(|_| n.clone())?];
    while let Some(next) = left(&first) {
        nodes.push(std::mem::replace(&mut first, next));
    }
    if nodes.len() < LONG {
        return None;
    }
    nodes.reverse();
    Some((first, nodes))
}

/// How many operations [`chain`] takes for many.
const LONG: usize = 16;

impl Drop for Node {
    /// Frees the nodes of a chain one after the other, not each inside of the
    /// one before.
    fn drop(&mut self) {
        if self.kind != Kind::BinOp {
            return;
        }
        let mut next = std::mem::replace(&mut self.fields[0], V::None);
        while let V::Node(n) = next {
            let Some(node) = Rc::into_inner(n) else {
                return;
            };
            let mut node = node.into_inner();
            if node.kind != Kind::BinOp {
                return;
            }
            next = std::mem::replace(&mut node.fields[0], V::None);
        }
    }
}

/// `node.kind` of a node reference.
pub fn kind(n: &N) -> Kind {
    n.borrow().kind
}

/// `Name(id, ctx)`.
pub fn name(id: &str, ctx: Kind) -> N {
    node(Kind::Name, vec![V::ident(id), V::Node(leaf(ctx))])
}

/// `Constant(value)`.
pub fn constant(c: Const) -> N {
    node(Kind::Constant, vec![V::Const(c), V::None])
}

/// A node as the parser hands it over from its own thread: owned, so it
/// can be sent; [`from_owned`] makes the shared nodes Python code sees.
#[derive(Debug)]
pub struct ONode {
    pub kind: Kind,
    pub fields: Vec<OV>,
}

/// A field value of an [`ONode`].
#[derive(Debug)]
pub enum OV {
    None,
    Node(Box<ONode>),
    List(Vec<OV>),
    Str(Arc<str>),
    Int(i64),
    Const(Const),
}

/// `ast2obj_mod`: the Python objects of a parsed tree (each C node
/// becomes its own object).
pub fn from_owned(o: ONode) -> N {
    // (from the first operand of a chain outwards)
    let mut chain = vec![];
    let mut first = o;
    while first.kind == Kind::BinOp {
        match std::mem::replace(&mut first.fields[0], OV::None) {
            OV::Node(left) => chain.push(std::mem::replace(&mut first, *left)),
            _ => unreachable!("BinOp.left"),
        }
    }
    let shared = |mut o: ONode| {
        let fields = std::mem::take(&mut o.fields).into_iter();
        node(o.kind, fields.map(from_owned_value).collect())
    };
    let mut done = shared(first);
    for o in chain.into_iter().rev() {
        let next = shared(o);
        next.borrow_mut().fields[0] = V::Node(done);
        done = next;
    }
    done
}

impl Drop for ONode {
    /// As that of [`Node`].
    fn drop(&mut self) {
        if self.kind != Kind::BinOp || self.fields.is_empty() {
            return;
        }
        let mut next = std::mem::replace(&mut self.fields[0], OV::None);
        while let OV::Node(mut n) = next {
            if n.kind != Kind::BinOp || n.fields.is_empty() {
                return;
            }
            next = std::mem::replace(&mut n.fields[0], OV::None);
        }
    }
}

fn from_owned_value(v: OV) -> V {
    match v {
        OV::None => V::None,
        OV::Node(n) => V::Node(from_owned(*n)),
        OV::List(l) => V::List(l.into_iter().map(from_owned_value).collect()),
        OV::Str(s) => V::Str(Rc::from(&*s)),
        OV::Int(i) => V::Int(i),
        OV::Const(c) => V::Const(c),
    }
}

/// `ast.dump(node)` with the default arguments.
pub fn dump(n: &N) -> String {
    let mut out = String::new();
    dump_node(n, &mut out, 0);
    out
}

/// How deep `dump` (or a visitor) may recurse: Python's own recursion
/// limit stops `ast.dump` and `NodeTransformer.visit` at a depth this
/// port does not model, so deeper trees are not ported.
pub const MAX_DEPTH: usize = 150;

fn dump_node(n: &N, out: &mut String, depth: usize) {
    if depth > MAX_DEPTH {
        crate::error::not_ported("ast.dump of a tree nested deeper than Python's recursion limit");
    }
    let node = n.borrow();
    out.push_str(node.kind.name());
    out.push('(');
    let mut first = true;
    for ((fname, fk), value) in node.kind.fields().iter().zip(&node.fields) {
        // An optional field (class attribute None) that is None, and an
        // empty list, are left out.
        let optional = matches!(
            fk,
            FieldKind::OptNode | FieldKind::OptIdent | FieldKind::OptInt
        );
        if matches!(value, V::None) && optional {
            continue;
        }
        let is_list = matches!(fk, FieldKind::Nodes | FieldKind::Idents);
        if is_list && value.list().is_empty() {
            continue;
        }
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str(fname);
        out.push('=');
        dump_value(value, out, depth);
    }
    out.push(')');
}

fn dump_value(v: &V, out: &mut String, depth: usize) {
    match v {
        V::None => out.push_str("None"),
        V::Node(n) => dump_node(n, out, depth + 1),
        V::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                dump_value(item, out, depth);
            }
            out.push(']');
        }
        V::Str(s) => out.push_str(&str_repr(s)),
        V::Int(i) => {
            let _ = write!(out, "{i}");
        }
        V::Const(c) => out.push_str(&c.repr()),
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn dumps_like_python() {
        let call = node(
            Kind::Call,
            vec![
                V::Node(name("f", Kind::Load)),
                V::nodes(vec![constant(Const::Int(Int::from(1)))]),
                V::List(vec![]),
            ],
        );
        assert_eq!(
            dump(&call),
            "Call(func=Name(id='f', ctx=Load()), args=[Constant(value=1)])"
        );
        assert_eq!(
            bytes_repr(b"\x00a'\"\\\x7f\x80\t"),
            "b'\\x00a\\'\"\\\\\\x7f\\x80\\t'"
        );
    }
}
