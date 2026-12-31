//! Classes that Python code derives from classes whose objects are values
//! here: `tuple`, `list`, `dict`, `float`, `str`, `Tuple`, `Permutation`, `ImmutableDenseMatrix`.
//!
//! The object is an [`Instance`]; what it inherits is asked of the plain
//! value it stands for. SymPy makes a new `Permutation` or matrix with the
//! class of the one it asked, so such an answer gets the class back.

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::functions::piecewise;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::parsing::{dispatch, eval, matobj, members};
use crate::relational::CmpOp;
use crate::{Expr, ops, s};

use super::PyObj;
use super::classes::{self, PyClass};
use super::derived::{self, HYPER_REP};
use super::methods;

const TUPLE: &str = "builtins.tuple";
const LIST: &str = "builtins.list";
const DICT: &str = "builtins.dict";
const FLOAT: &str = "builtins.float";
const STR: &str = "builtins.str";
const SYMPY_TUPLE: &str = "sympy.core.containers.Tuple";
const PERMUTATION: &str = "sympy.combinatorics.permutations.Permutation";
const MATRIX: &str = "sympy.matrices.immutable.ImmutableDenseMatrix";

/// The classes that objects here can derive from.
const TARGETS: [&str; 8] = [
    TUPLE,
    LIST,
    DICT,
    FLOAT,
    STR,
    SYMPY_TUPLE,
    PERMUTATION,
    MATRIX,
];

/// The classes that have nothing but what `object` has.
pub(super) const EMPTY: [&str; 2] = [
    "sympy.utilities.iterables.NotIterable",
    "sympy.core.sympify.CantSympify",
];

/// Whether `tuple`, `list`, `dict` or `float` has the attribute `name`, other than what
/// `object` has.
pub(super) fn plain_has(target: &str, name: &str) -> Option<bool> {
    let shared = ["__eq__", "__ge__", "__gt__", "__le__", "__lt__", "__ne__"];
    let own: &[&str] = match target {
        TUPLE => &[
            "__add__",
            "__contains__",
            "__getitem__",
            "__getnewargs__",
            "__iter__",
            "__len__",
            "__mul__",
            "__rmul__",
            "count",
            "index",
        ],
        FLOAT => &[
            "__abs__",
            "__add__",
            "__bool__",
            "__ceil__",
            "__divmod__",
            "__float__",
            "__floor__",
            "__floordiv__",
            "__int__",
            "__mod__",
            "__mul__",
            "__neg__",
            "__pos__",
            "__pow__",
            "__radd__",
            "__rdivmod__",
            "__rfloordiv__",
            "__rmod__",
            "__rmul__",
            "__round__",
            "__rpow__",
            "__rsub__",
            "__rtruediv__",
            "__sub__",
            "__truediv__",
            "__trunc__",
            "as_integer_ratio",
            "conjugate",
            "from_number",
            "fromhex",
            "hex",
            "imag",
            "is_integer",
            "real",
        ],
        LIST | DICT | STR => {
            let not_here = [
                "__class_getitem__",
                "__getattribute__",
                "__new__",
                "__sizeof__",
            ];
            return Some(members::is_function(target, name) && !not_here.contains(&name));
        }
        _ => return None,
    };
    Some(own.contains(&name) || shared.contains(&name))
}

/// The class here that `c` derives from first.
fn target(c: &Rc<PyClass>) -> Option<&'static str> {
    derived::base(c).filter(|t| TARGETS.contains(t))
}

/// The value that an object of such a class stands for.
pub fn value(o: &Obj) -> Option<Obj> {
    let target = target(&classes::class_of(o)?)?;
    let Obj::Inst(i) = o else {
        return None;
    };
    let call = |args: Vec<Obj>| eval::call(&dispatch::object(target, true), args, vec![]);
    Some(match target {
        TUPLE | LIST | DICT | FLOAT | STR => i.base(),
        PERMUTATION => call(vec![i.get("_array_form")]),
        MATRIX => {
            let args = i.args();
            let [rows, cols, flat] = args.as_slice() else {
                not_ported("a matrix with other args")
            };
            let flat = Obj::list(dispatch::iterate(flat));
            call(vec![rows.clone(), cols.clone(), flat])
        }
        _ => call(i.args()),
    })
}

fn plain(o: &Obj) -> Obj {
    value(o).unwrap_or_else(|| o.clone())
}

/// The object of the class `class` that stands for `v`.
fn wrap(class: &Obj, target: &str, v: &Obj) -> Obj {
    let int = |n: usize| Obj::Int(Int::from(n as i64));
    let (base, state) = match (target, v) {
        (SYMPY_TUPLE, v) => (Obj::tuple(dispatch::iterate(v)), vec![]),
        (PERMUTATION, Obj::Expr(p)) => {
            let af = p.permutation().expect("a Permutation");
            let form = Obj::list(af.iter().map(|i| int(*i)).collect());
            let state = vec![("_array_form", form), ("_size", int(af.len()))];
            (Obj::tuple(vec![]), state)
        }
        (MATRIX, v) => {
            let m = matobj::matrix(v).expect("a matrix");
            let size = |n: usize| Obj::Expr(Expr::integer(n as i64));
            let flat = Obj::Expr(crate::containers::tuple(m.flat()));
            let state = vec![
                ("_rows", int(m.rows())),
                ("_cols", int(m.cols())),
                ("_rep", eval::getattr(v, "_rep")),
            ];
            (
                Obj::tuple(vec![size(m.rows()), size(m.cols()), flat]),
                state,
            )
        }
        _ => (v.clone(), vec![]),
    };
    Obj::Inst(Instance::of(class.clone(), base, state))
}

/// `v`, which SymPy's method `name` made with the class of the object it
/// asked, as an object of that class.
fn same_class(class: &Obj, target: &str, name: &str, v: Obj) -> Obj {
    let again = match (target, &v) {
        // (these two name the class Permutation)
        (PERMUTATION, Obj::Expr(p)) => {
            p.is_cls(C::Permutation) && !matches!(name, "from_sequence" | "resize")
        }
        (MATRIX, v) => matobj::matrix(v).is_some(),
        _ => false,
    };
    if !again {
        return v;
    }
    let out = wrap(class, target, &v);
    if target == PERMUTATION
        && matches!(name, "__add__" | "__sub__")
        && let Obj::Inst(i) = &out
    {
        i.set("_rank", dispatch::method(&v, "rank", vec![], vec![]));
    }
    out
}

/// `Base.__new__(cls, *args)`.
pub(super) fn new(target: &str, class: &Obj, args: &mut eval::Args) -> Option<Obj> {
    if EMPTY.contains(&target) {
        return Some(Obj::Inst(Instance::of(class.clone(), Obj::None, vec![])));
    }
    if !TARGETS.contains(&target) {
        return None;
    }
    let pos = match target {
        // (filled by `__init__`)
        LIST | DICT => {
            args.pos.clear();
            args.kw.clear();
            vec![]
        }
        _ => args.pos.iter().map(plain).collect(),
    };
    let v = eval::call(
        &dispatch::object(target, true),
        pos,
        std::mem::take(&mut args.kw),
    );
    args.pos.clear();
    Some(wrap(class, target, &v))
}

pub(super) fn operator(name: &str) -> Option<Kind> {
    Some(match name {
        "add" => Kind::Add,
        "sub" => Kind::Sub,
        "mul" => Kind::Mult,
        "matmul" => Kind::MatMult,
        "truediv" => Kind::Div,
        "floordiv" => Kind::FloorDiv,
        "mod" => Kind::Mod,
        "pow" => Kind::Pow,
        "xor" => Kind::BitXor,
        _ => return None,
    })
}

/// The methods of `list` and `dict` that change `me`, the value of `o`, and
/// keep the arguments as they are.
fn change(o: &Obj, me: &Obj, name: &str, args: &[Obj], kw: &[(String, Obj)]) -> Option<Obj> {
    let items = |class: &str| {
        let class = dispatch::object(class, true);
        eval::call(&class, args.iter().map(plain).collect(), kw.to_vec())
    };
    match (name, me, args) {
        ("__init__", Obj::Dict(d), _)
        | ("update", Obj::Dict(d), _)
        | ("__ior__", Obj::Dict(d), [_]) => {
            let Obj::Dict(new) = items(DICT) else {
                unreachable!("dict() gives a dict")
            };
            for (k, v) in new.take() {
                methods::put(d, &k, v);
            }
        }
        ("__init__", Obj::List(l), _) => {
            let Obj::List(new) = items(LIST) else {
                unreachable!("list() gives a list")
            };
            let new = new.take();
            *l.borrow_mut() = new;
        }
        ("__setitem__", _, [k, v]) => methods::set_item(me, k, v.clone()),
        ("__delitem__", _, [k]) => methods::delete_item(me, k),
        ("__getitem__", Obj::Dict(d), [k]) => {
            let found = d.borrow().iter().find(|(l, _)| eval::py_eq(l, k)).cloned();
            return match found {
                Some((_, v)) => Some(v),
                None => {
                    let c = classes::class_of(o)?;
                    classes::own_attribute(&c, "__missing__")?;
                    Some(dispatch::method(o, "__missing__", vec![k.clone()], vec![]))
                }
            };
        }
        (_, Obj::List(_), _) if !name.starts_with("__") => {
            return Some(dispatch::method(me, name, args.to_vec(), kw.to_vec()));
        }
        (_, Obj::Dict(_), _) if !name.starts_with("__") => {
            return Some(dispatch::method(me, name, args.to_vec(), kw.to_vec()));
        }
        _ => return None,
    }
    Some(if name == "__ior__" {
        o.clone()
    } else {
        Obj::None
    })
}

/// `Base.name(o, *args)` for an object of such a class.
pub(super) fn method(o: &Obj, name: &str, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Option<Obj> {
    let c = classes::class_of(o)?;
    if derived::base(&c) == Some(HYPER_REP) && name == "rewrite" {
        return rewrite(o, &args);
    }
    let target = target(&c)?;
    let me = value(o)?;
    let class = classes::object(&c);
    if matches!(target, LIST | DICT)
        && let Some(v) = change(o, &me, name, &args, &kw)
    {
        return Some(v);
    }
    let of = args.first().cloned();
    let pos: Vec<Obj> = args.iter().map(plain).collect();
    let builtin = |f: &str| {
        let f = dispatch::object(&format!("builtins.{f}"), true);
        eval::call(&f, vec![me.clone()], vec![])
    };
    let special = name.strip_prefix("__").and_then(|n| n.strip_suffix("__"));
    let v = match (special, pos.as_slice()) {
        (Some("eq"), [other]) => {
            // (Basic compares the classes)
            let foreign = of.as_ref().and_then(classes::class_of);
            let same = foreign.is_some_and(|d| Rc::ptr_eq(&c, &d));
            let by_class = matches!(target, SYMPY_TUPLE | PERMUTATION);
            Obj::Bool((same || !by_class) && eval::py_eq(&me, other))
        }
        (Some(op @ ("lt" | "le" | "gt" | "ge")), [other]) => {
            let op = match op {
                "lt" => CmpOp::Lt,
                "le" => CmpOp::Le,
                "gt" => CmpOp::Gt,
                _ => CmpOp::Ge,
            };
            eval::order(op, &me, other)
        }
        (Some("iter"), []) => Obj::Iter(Rc::new(PyIter::new(dispatch::iterate(&me).into_iter()))),
        (Some("getitem"), [i]) => eval::subscript(&me, i),
        (Some("contains"), [x]) => Obj::Bool(eval::contains(&me, x)),
        (Some("neg"), []) => eval::unary(Kind::USub, &me),
        (Some("pos"), []) => eval::unary(Kind::UAdd, &me),
        (Some("invert"), []) => eval::unary(Kind::Invert, &me),
        (Some("float"), []) => builtin("float"),
        (Some("int"), []) => builtin("int"),
        (Some("len"), []) => builtin("len"),
        (Some("str"), []) => builtin("str"),
        (Some("repr"), []) => builtin("repr"),
        (Some("call"), _) => eval::call(&me, pos, kw),
        (Some(op), [other]) => {
            let reflected = op.strip_prefix('r').and_then(operator);
            match (operator(op), reflected) {
                (Some(op), _) => eval::binop(op, &me, other),
                (None, Some(op)) => eval::binop(op, other, &me),
                _ => return None,
            }
        }
        (Some(_), _) => return None,
        (None, _) if name == "_hashable_content" && target == PERMUTATION => {
            Obj::tuple(dispatch::iterate(&eval::getattr(&me, "array_form")))
        }
        (None, _) => dispatch::method(&me, name, pos, kw),
    };
    Some(same_class(&class, target, name, v))
}

/// `o.name`, which the class of SymPy or Python has.
pub(super) fn attribute(o: &Obj, base: &Obj, name: &str) -> Option<Obj> {
    let c = classes::class_of(o)?;
    if derived::base(&c) == Some(HYPER_REP) && name == "rewrite" {
        return Some(bound(o, base, name));
    }
    let target = target(&c)?;
    // (the slot that shows once it is worked out)
    let v = eval::getattr(&value(o)?, name);
    if matches!(v, Obj::Method(_)) {
        return Some(bound(o, base, name));
    }
    Some(same_class(&classes::object(&c), target, name, v))
}

/// `Base.name` with `o` for its first argument.
pub(super) fn bound(o: &Obj, base: &Obj, name: &str) -> Obj {
    let method = Obj::Method(Rc::new((base.clone(), name.to_string())));
    Obj::Run(Rc::new(PyObj::Bound(method, o.clone())))
}

/// `cls.name(*args)` for a class method of the base.
pub(super) fn class_method(c: &Rc<PyClass>, name: &str, args: &eval::Args) -> Option<Obj> {
    let target = target(c)?;
    if target != PERMUTATION {
        return None;
    }
    // (a static method: the class is that of the last factor)
    let of = match name {
        "rmul" => args.pos.last().and_then(classes::class_of),
        _ => Some(c.clone()),
    };
    let pos = args.pos.iter().map(plain).collect();
    let v = dispatch::method(&dispatch::object(target, true), name, pos, args.kw.clone());
    Some(match of {
        Some(c) => same_class(&classes::object(&c), target, name, v),
        None => v,
    })
}

/// Whether an operator of `a` leaves it to `b`, an object of Python code's
/// class: one derived from the class of `a` that has the reflected operator
/// itself, or a matrix with a higher `_op_priority`.
pub(super) fn goes_first(a: &Obj, b: &Obj, reflected: &str) -> bool {
    let Some(c) = classes::class_of(b) else {
        return false;
    };
    let Some(target) = target(&c) else {
        return false;
    };
    match target {
        MATRIX => match classes::own_attribute(&c, "_op_priority") {
            Some(Obj::Float(p)) => matobj::matrix(a).is_some() && p > 10.01,
            _ => false,
        },
        SYMPY_TUPLE => {
            matches!(a, Obj::Expr(e) if e.is_cls(C::Tuple))
                && classes::own_attribute(&c, reflected).is_some()
        }
        PERMUTATION => {
            matches!(a, Obj::Expr(e) if e.is_cls(C::Permutation))
                && classes::own_attribute(&c, reflected).is_some()
        }
        _ => false,
    }
}

/// Raises what `sympify` does for an object that derives from `CantSympify`.
pub(super) fn check_sympify(c: &Rc<PyClass>) {
    let refuses = |b: &Obj| matches!(b, Obj::Entry(e) if e.target == EMPTY[1]);
    if classes::mro(c).iter().any(refuses) {
        raise(
            ErrorKind::SympifyError,
            format!("cannot sympify a {}", c.name),
        );
    }
}

/// `HyperRep.rewrite('nonrep')` and `'nonrepsmall'`, with the parts that the
/// class of Python code gives.
fn rewrite(o: &Obj, args: &[Obj]) -> Option<Obj> {
    let small = match args {
        [Obj::Str(s)] if &**s == "nonrep" => false,
        [Obj::Str(s)] if &**s == "nonrepsmall" => true,
        _ => return None,
    };
    let Obj::Inst(i) = o else {
        return None;
    };
    let mut args = i.args();
    let last = eval::sympify_expr(&args.pop()?);
    let (x, mut n) = last.extract_branch_factor_with(true);
    args.push(Obj::Expr(x.clone()));
    let minus = !n.is_Integer();
    let part = |name: &str, args: &[Obj]| {
        let name = format!("{name}{}", if minus { "_minus" } else { "" });
        eval::sympify_expr(&dispatch::method(o, &name, args.to_vec(), vec![]))
    };
    let low = part("_expr_small", &args);
    if small {
        return Some(Obj::Expr(low));
    }
    if minus {
        n = ops::sub(&n, &Expr::rational(1, 2));
    }
    args.push(Obj::Expr(n));
    let big = part("_expr_big", &args);
    if big == low {
        return Some(Obj::Expr(low));
    }
    let outside = crate::relational::gt(&crate::ops::abs(&x), &s::one());
    let pairs = vec![(big, outside), (low, s::true_())];
    Some(Obj::Expr(piecewise::piecewise(pairs)))
}
