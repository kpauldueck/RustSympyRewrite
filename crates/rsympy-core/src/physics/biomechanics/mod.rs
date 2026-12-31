//! `sympy.physics.biomechanics`: muscles and tendons.

pub(crate) mod activation;
pub(crate) mod curve;
pub(crate) mod mixin;
pub(crate) mod musculotendon;

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{FunctionClass, HintValue, Hints, head_of};
use crate::generated::{CLASSES, ClassId};
use crate::parsing::areas::Area;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq, sympify_expr, sympify_strict, type_error};
use crate::parsing::instance::{Inst, same_class};
use crate::parsing::protocol::{ObjectArea, not_implemented};
use crate::parsing::pyobj::Obj;
use crate::printing::latex::LatexPrinter;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    head: curve::head,
    method,
    eq: musculotendon::eq,
    latex,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.biomechanics.",
    method: object_method,
    property: object_property,
    set_property: object_set_property,
    class_method: |owner, name, cls, args| {
        if owner.starts_with(musculotendon::MODULE) {
            return musculotendon::class_method(owner, name, cls, args);
        }
        activation::class_method(owner, name, cls, args)
    },
    class_value: musculotendon::class_value,
    ..ObjectArea::NONE
};

/// `cls`, the class object.
fn class_object(cls: ClassId) -> Obj {
    dispatch::object(CLASSES[cls as usize].path, true)
}

/// The curves' methods, on the class (`with_defaults`) and on instances.
fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let class = match obj {
        Obj::Expr(e) if curve::is_curve(e.cls()) => e.cls(),
        Obj::Entry(e) => match eval::basic_class(e) {
            Some(c) if curve::is_curve(c) => c,
            _ => return Err(args),
        },
        _ => return Err(args),
    };
    if name == "with_defaults" {
        let [x] = args.bind([curve::parameter(class)], 1);
        let x = sympify_expr(&x.expect("required"));
        return Ok(Obj::Expr(curve::with_defaults(class, &x)));
    }
    if name == "eval" && args.kw.is_empty() {
        // (it has no body)
        let n = curve::number_of_constants(class) + 1;
        if args.pos.len() != n {
            type_error(format!("eval() takes {n} arguments"));
        }
        return Ok(Obj::None);
    }
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    let argindex = |args: &mut Args| {
        let [i] = args.bind(["argindex"], 0);
        i.map_or(Some(1), |i| eval::index(&i).and_then(|i| i.as_i64()))
    };
    Ok(match name {
        "doit" => Obj::Expr(call_doit(e, args)),
        "fdiff" => {
            // (0 stands for every index there is no argument for)
            let i = argindex(&mut args).and_then(|i| usize::try_from(i).ok());
            Obj::Expr(head_of(e).fdiff(e, i.unwrap_or(0)))
        }
        "inverse" => {
            argindex(&mut args);
            match head_of(e).inverse(e, 1) {
                FunctionClass::Defined(c) => class_object(c),
                _ => unreachable!("a curve's inverse is a curve"),
            }
        }
        "_eval_evalf" => {
            let [prec] = args.bind(["prec"], 1);
            let prec = eval::index(&prec.expect("required")).and_then(|i| i.as_i64());
            let Some(prec) = prec else {
                type_error("the precision must be an integer")
            };
            head_of(e).eval_evalf(e, prec).map_or(Obj::None, Obj::Expr)
        }
        _ => return Err(args),
    })
}

/// `e.doit(deep=True, evaluate=True, **hints)`.
fn call_doit(e: &Expr, mut args: Args) -> Expr {
    if args.pos.len() > 2 {
        type_error("doit() takes from 1 to 3 positional arguments");
    }
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let mut flag = |name: &str| {
        let v = match (pos.next(), args.take(name)) {
            (Some(_), Some(_)) => {
                type_error(format!("doit() got multiple values for argument '{name}'"))
            }
            (p, k) => p.or(k),
        };
        v.is_none_or(|v| v.truthy())
    };
    let (deep, evaluate) = (flag("deep"), flag("evaluate"));
    let mut hints = Hints::default();
    for (k, v) in &args.kw {
        let v = match v {
            Obj::None => HintValue::None,
            Obj::Bool(b) => HintValue::Bool(*b),
            Obj::Int(i) => HintValue::Int(i.clone()),
            v => HintValue::Expr(sympify_strict(v)),
        };
        hints.set(k, v);
    }
    curve::doit(e, deep, evaluate, &hints)
}

/// `e._latex(printer)`; the method takes no `exp`.
fn latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if !curve::is_curve(e.cls()) {
        return None;
    }
    if exp.is_some() {
        raise(
            ErrorKind::TypeError,
            "_latex() got an unexpected keyword argument 'exp'",
        );
    }
    Some(curve::latex(e.cls(), &p.print(e.arg(0))))
}

pub(crate) const COLLECTION: &str =
    "sympy.physics.biomechanics.curve.CharacteristicCurveCollection";

/// `CharacteristicCurveCollection`, a frozen dataclass.
fn collection_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let fields = |o: &Inst| curve::FIELDS.map(|f| o.attr(f));
    Some(match name {
        "__init__" => {
            let given = args.bind(curve::FIELDS, curve::FIELDS.len());
            for (f, v) in curve::FIELDS.iter().zip(given) {
                obj.set(f, v.expect("required"));
            }
            Obj::None
        }
        "__repr__" => {
            let one = |(f, v): (&str, &Obj)| {
                let repr = dispatch::object("builtins.repr", false);
                match dispatch::call(&repr, vec![v.clone()], vec![]) {
                    Obj::Str(v) => format!("{f}={v}"),
                    _ => unreachable!("repr() gives a string"),
                }
            };
            let fields = fields(obj);
            let fields: Vec<String> = curve::FIELDS.into_iter().zip(&fields).map(one).collect();
            Obj::str(&format!(
                "CharacteristicCurveCollection({})",
                fields.join(", ")
            ))
        }
        "__iter__" => Obj::tuple(fields(obj).to_vec()),
        "__eq__" => match &args.pos[..] {
            [Obj::Inst(o)] if same_class(o, obj) => {
                Obj::Bool(fields(obj).iter().zip(&fields(o)).all(|(a, b)| py_eq(a, b)))
            }
            _ => not_implemented(),
        },
        _ => return None,
    })
}

fn object_method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if owner == COLLECTION {
        return collection_method(name, obj, args);
    }
    if owner == musculotendon::BASE {
        return musculotendon::method(owner, name, obj, args);
    }
    activation::method(owner, name, obj, args)
}

fn object_property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    if owner == mixin::CLASS {
        return mixin::property(name, obj);
    }
    if owner == musculotendon::BASE {
        return musculotendon::property(owner, name, obj);
    }
    activation::property(owner, name, obj)
}

fn object_set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    if owner == mixin::CLASS {
        return mixin::set_property(name, obj, value);
    }
    if owner == musculotendon::BASE {
        // (none has a setter)
        raise(
            ErrorKind::AttributeError,
            format!(
                "property '{name}' of '{}' object has no setter",
                obj.class.name()
            ),
        );
    }
    activation::set_property(owner, name, obj, value)
}
