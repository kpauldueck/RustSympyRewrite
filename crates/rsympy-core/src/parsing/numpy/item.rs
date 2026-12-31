//! The items of an array of `object`s, and numpy's numbers as objects.

use rsympy_num::Int;
use rsympy_numpy::{self as np, DType, Error, Object, Scalar};

use crate::parsing::ast::Kind;
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, eval, pyrun};

/// A Python object in an array.
#[derive(Clone, Debug)]
pub(crate) struct Item(pub Obj);

impl Object for Item {
    fn from_scalar(x: Scalar) -> Item {
        Item(python(x))
    }

    fn to_scalar(&self, to: DType) -> np::Result<Scalar> {
        if let Some((_, x)) = number(&self.0) {
            return to.cast(x, true);
        }
        let class = match to {
            DType::Bool => return Ok(Scalar::Bool(self.0.truthy())),
            DType::Int(_) | DType::UInt(_) => "builtins.int",
            DType::Float(_) => "builtins.float",
            DType::Complex(_) => "builtins.complex",
            DType::Object => return Err(Error::type_error("no number")),
        };
        let v = dispatch::call(&dispatch::object(class, true), vec![self.0.clone()], vec![]);
        match number(&v) {
            Some((_, x)) => to.cast(x, true),
            None => Err(Error::type_error("no number")),
        }
    }

    fn binary(op: &str, a: &Item, b: &Item) -> np::Result<Item> {
        let (a, b) = (&a.0, &b.0);
        let kind = match op {
            "add" => Kind::Add,
            "subtract" => Kind::Sub,
            "multiply" => Kind::Mult,
            "divide" => Kind::Div,
            "floor_divide" => Kind::FloorDiv,
            "remainder" => Kind::Mod,
            "power" => Kind::Pow,
            "matmul" => Kind::MatMult,
            "bitwise_and" => Kind::BitAnd,
            "bitwise_or" => Kind::BitOr,
            "bitwise_xor" => Kind::BitXor,
            "left_shift" => Kind::LShift,
            "right_shift" => Kind::RShift,
            "equal" => return Ok(Item(eval::compare_op(Kind::Eq, a, b))),
            "not_equal" => return Ok(Item(eval::compare_op(Kind::NotEq, a, b))),
            "less" => return Ok(Item(eval::compare_op(Kind::Lt, a, b))),
            "less_equal" => return Ok(Item(eval::compare_op(Kind::LtE, a, b))),
            "greater" => return Ok(Item(eval::compare_op(Kind::Gt, a, b))),
            "greater_equal" => return Ok(Item(eval::compare_op(Kind::GtE, a, b))),
            // npy_ObjectMax: a if a >= b else b
            "maximum" | "fmax" => {
                let first = eval::compare_op(Kind::GtE, a, b).truthy();
                return Ok(Item(if first { a } else { b }.clone()));
            }
            "minimum" | "fmin" => {
                let first = eval::compare_op(Kind::LtE, a, b).truthy();
                return Ok(Item(if first { a } else { b }.clone()));
            }
            "logical_and" => return Ok(Item(if a.truthy() { b } else { a }.clone())),
            "logical_or" => return Ok(Item(if a.truthy() { a } else { b }.clone())),
            _ => {
                return Err(Error::type_error(format!(
                    "loop of ufunc does not support argument 0 of type {} which has no callable {op} method",
                    eval::type_name(a)
                )));
            }
        };
        Ok(Item(eval::binop(kind, a, b)))
    }

    fn unary(op: &str, a: &Item) -> np::Result<Item> {
        let o = &a.0;
        Ok(Item(match op {
            "negative" => eval::unary(Kind::USub, o),
            "positive" => eval::unary(Kind::UAdd, o),
            "invert" => eval::unary(Kind::Invert, o),
            "absolute" => dispatch::call(
                &dispatch::object("builtins.abs", false),
                vec![o.clone()],
                vec![],
            ),
            "square" => eval::binop(Kind::Mult, o, o),
            "reciprocal" => eval::binop(Kind::Div, &Obj::Int(Int::from(1)), o),
            "logical_not" => Obj::Bool(!o.truthy()),
            // (what sign() of numpy's compares with)
            "sign" => {
                let zero = Obj::Int(Int::ZERO);
                let sign = |n: i64| Obj::Int(Int::from(n));
                if eval::compare_op(Kind::Lt, o, &zero).truthy() {
                    sign(-1)
                } else if eval::compare_op(Kind::Gt, o, &zero).truthy() {
                    sign(1)
                } else if eval::compare_op(Kind::Eq, o, &zero).truthy() {
                    sign(0)
                } else {
                    return Err(Error::type_error("unorderable types for comparison"));
                }
            }
            "isnan" | "isfinite" | "isinf" | "signbit" => {
                return Err(Error::type_error(format!(
                    "ufunc '{op}' not supported for the input types, and the inputs could not be safely coerced to any supported types according to the casting rule ''safe''"
                )));
            }
            name => {
                if !super::has(o, name) {
                    return Err(Error::type_error(format!(
                        "loop of ufunc does not support argument 0 of type {} which has no callable {name} method",
                        eval::type_name(o)
                    )));
                }
                dispatch::method(o, name, vec![], vec![])
            }
        }))
    }

    fn truthy(&self) -> bool {
        self.0.truthy()
    }

    fn repr(&self) -> String {
        let text = pyrun::text(&self.0, "repr");
        match self.0 {
            // (so that no one takes it for a part of the array)
            Obj::List(_) => format!("list({text})"),
            _ => text,
        }
    }

    fn str(&self) -> String {
        pyrun::text(&self.0, "str")
    }
}

/// The number of Python's own.
pub(super) fn python(x: Scalar) -> Obj {
    match x {
        Scalar::Bool(b) => Obj::Bool(b),
        Scalar::Int(n) => Obj::Int(Int::from(n)),
        Scalar::Float(x) => Obj::Float(x),
        Scalar::Complex((x, y)) => Obj::Complex(x, y),
    }
}

/// `numpy.float64(x)`, `numpy.int8(n)`, ...: an object of the type.
pub(crate) fn scalar(t: DType, x: Scalar) -> Obj {
    if t == DType::Object {
        return python(x);
    }
    Obj::Inst(Inst::plain(path_of(t), vec![python(x)]))
}

/// `numpy.float64`.
pub(super) fn path_of(t: DType) -> &'static str {
    crate::py::intern(&format!("numpy.{}", t.name()))
}

/// The type whose class is at this path.
pub(crate) fn dtype_of_path(path: &str) -> Option<DType> {
    let name = path.strip_prefix("numpy.")?;
    DType::from_name(name).filter(|t| t.name() == name && *t != DType::Object)
}

/// The type and the value of one of numpy's numbers.
pub(crate) fn numpy_number(o: &Obj) -> Option<(DType, Scalar)> {
    let Obj::Inst(i) = o else { return None };
    let t = dtype_of_path(i.path())?;
    let x = python_number(i.args().first()?)?;
    Some((t, x))
}

/// What the printers write a number of numpy as, if they know its type: a
/// `float64` is a Python `float`.
pub(crate) fn printed_as_python(o: &Obj) -> Option<crate::printing::Obj> {
    match numpy_number(o)? {
        (_, Scalar::Bool(b)) => Some(crate::printing::Obj::Bool(b)),
        (DType::Float(64), Scalar::Float(x)) => Some(crate::printing::Obj::Float(x)),
        _ => None,
    }
}

/// The number that is an item of `numpy.asarray(o)`, as Python's own.
pub(crate) fn item_of(o: &Obj) -> Option<Obj> {
    numpy_number(o).map(|(_, x)| python(x))
}

fn python_number(o: &Obj) -> Option<Scalar> {
    Some(match o {
        Obj::Bool(b) => Scalar::Bool(*b),
        Obj::Int(n) => Scalar::Int(n.to_string().parse().ok()?),
        Obj::Float(x) => Scalar::Float(*x),
        Obj::Complex(x, y) => Scalar::Complex((*x, *y)),
        _ => return None,
    })
}

/// A number of numpy's or Python's; an int of Python's that numpy has no type
/// for is none.
pub(super) fn number(o: &Obj) -> Option<(DType, Scalar)> {
    if let Some(v) = numpy_number(o) {
        return Some(v);
    }
    let x = python_number(o)?;
    if let Scalar::Int(n) = x
        && (n > i128::from(u64::MAX) || n < i128::from(i64::MIN))
    {
        return None;
    }
    Some((x.dtype(), x))
}

pub(super) fn objects(v: Vec<Obj>) -> Vec<Item> {
    v.into_iter().map(Item).collect()
}
