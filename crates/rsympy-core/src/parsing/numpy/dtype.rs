//! `numpy.dtype`, and the classes of numpy's numbers.

use std::any::Any;
use std::rc::Rc;

use rsympy_numpy::DType;

use super::item;
use crate::error::not_ported;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;

struct Type(DType);

pub(super) fn object(t: DType) -> Obj {
    Obj::Py(Rc::new(Type(t)))
}

/// The type that an argument `dtype` names; `None` for the default one.
pub(super) fn of(o: &Obj) -> Option<DType> {
    match read(o) {
        Ok(t) => t,
        Err(()) => not_ported(format!("the dtype {o:?}")),
    }
}

fn read(o: &Obj) -> Result<Option<DType>, ()> {
    let named = |t: Option<DType>| t.map(Some).ok_or(());
    match o {
        Obj::None => Ok(None),
        Obj::Str(s) => named(DType::from_name(s)),
        Obj::Py(p) => named(p.as_any().downcast_ref::<Type>().map(|t| t.0)),
        Obj::Entry(e) => named(match e.target {
            "builtins.bool" => Some(DType::Bool),
            "builtins.int" => Some(rsympy_numpy::INT64),
            "builtins.float" => Some(rsympy_numpy::FLOAT64),
            "builtins.complex" => Some(rsympy_numpy::COMPLEX128),
            "builtins.object" => Some(DType::Object),
            path => item::dtype_of_path(path),
        }),
        _ => Err(()),
    }
}

impl PyObject for Type {
    fn class(&self) -> &'static str {
        "numpy.dtype"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        self.0.name().to_string()
    }

    fn repr(&self) -> Option<String> {
        Some(match self.0 {
            DType::Object => "dtype('O')".to_string(),
            t => format!("dtype('{}')", t.name()),
        })
    }

    fn eq(&self, other: &Obj) -> bool {
        read(other) == Ok(Some(self.0))
    }

    fn truthy(&self) -> bool {
        // (it has `__len__`: how many fields)
        false
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        match name {
            // `dtype.type(x)`
            "type" => dispatch::call(
                &dispatch::object(item::path_of(self.0), true),
                args.pos,
                args.kw,
            ),
            _ => not_ported(format!("the method {name} of a numpy.dtype")),
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match name {
            "name" => Obj::str(self.0.name()),
            "kind" => Obj::str(&self.0.kind().to_string()),
            "char" => Obj::str(match self.0 {
                DType::Bool => "?",
                DType::Int(8) => "b",
                DType::Int(16) => "h",
                DType::Int(32) => "i",
                DType::Int(_) => "l",
                DType::UInt(8) => "B",
                DType::UInt(16) => "H",
                DType::UInt(32) => "I",
                DType::UInt(_) => "L",
                DType::Float(16) => "e",
                DType::Float(32) => "f",
                DType::Float(_) => "d",
                DType::Complex(64) => "F",
                DType::Complex(_) => "D",
                DType::Object => "O",
            }),
            "itemsize" => Obj::Int(self.0.itemsize().into()),
            "type" => dispatch::object(item::path_of(self.0), true),
            "__class__" => dispatch::object("numpy.dtype", true),
            _ => return None,
        })
    }
}

/// The classes of numpy, each with those it derives from.
const CLASSES: [(&str, &str); 12] = [
    ("number", "generic"),
    ("integer", "number"),
    ("signedinteger", "integer"),
    ("unsignedinteger", "integer"),
    ("inexact", "number"),
    ("floating", "inexact"),
    ("complexfloating", "inexact"),
    ("matrix", "ndarray"),
    ("generic", ""),
    ("ndarray", ""),
    ("dtype", ""),
    ("vectorize", ""),
];

pub(super) fn is_class(name: &str) -> bool {
    CLASSES.iter().any(|(n, _)| *n == name)
        || DType::from_name(name).is_some_and(|t| t.name() == name)
}

/// Whether the class `path` is or derives from `base`.
pub(super) fn derives(path: &str, base: &str) -> bool {
    if path == base || base == "builtins.object" {
        return true;
    }
    if let Some(t) = item::dtype_of_path(path) {
        // (two of them are Python's own numbers too)
        let python = match t {
            DType::Float(64) => "builtins.float",
            DType::Complex(128) => "builtins.complex",
            _ => "",
        };
        let abstract_class = match t {
            DType::Int(_) => "signedinteger",
            DType::UInt(_) => "unsignedinteger",
            DType::Float(_) => "floating",
            DType::Complex(_) => "complexfloating",
            _ => "generic",
        };
        let registered = match t {
            DType::Int(_) | DType::UInt(_) => 4,
            DType::Float(_) => 2,
            DType::Complex(_) => 1,
            _ => 0,
        };
        let abcs = [
            "numbers.Complex",
            "numbers.Real",
            "numbers.Rational",
            "numbers.Integral",
        ];
        return base == python
            || registered > 0 && base == "numbers.Number"
            || abcs[..registered].contains(&base)
            || derives(&format!("numpy.{abstract_class}"), base);
    }
    let Some(name) = path.strip_prefix("numpy.") else {
        return false;
    };
    match CLASSES.iter().find(|(n, _)| *n == name) {
        Some((_, "")) | None => false,
        Some((_, next)) => derives(&format!("numpy.{next}"), base),
    }
}

/// `numpy.float64(x)`, `numpy.int8(x)`.
pub(super) fn call(t: DType, mut args: Args) -> Obj {
    let [x] = args.bind(["x"], 0);
    let x = x.unwrap_or(Obj::Int(0.into()));
    let x = match &x {
        Obj::Str(_) => {
            let class = dispatch::object(
                if t.is_integer() {
                    "builtins.int"
                } else {
                    "builtins.float"
                },
                true,
            );
            dispatch::call(&class, vec![x], vec![])
        }
        _ => x,
    };
    super::array::to_obj(super::array::asarray(&x, Some(t)))
}
