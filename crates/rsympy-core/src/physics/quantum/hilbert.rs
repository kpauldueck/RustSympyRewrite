//! `sympy.physics.quantum.hilbert`: Hilbert spaces and their sums,
//! products and powers.

use super::{Module, Printer, call, construct, expr, is, not_implemented, objs};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr, type_error};

pub(super) static MODULE: Module = Module {
    name: "hilbert",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

/// `HilbertSpace()`.
pub(crate) fn space() -> Expr {
    raw(C::HilbertSpace, vec![])
}

fn is_space(e: &Expr) -> bool {
    is(e, "hilbert.HilbertSpace")
}

/// `space ** exp` (`TensorPowerHilbertSpace`).
pub(crate) fn power(space: &Expr, exp: &Expr) -> Expr {
    construct(C::TensorPowerHilbertSpace, &[space.clone(), exp.clone()])
}

/// `e.dimension`.
pub(crate) fn dimension(e: &Expr) -> Expr {
    expr(call(e, "dimension", vec![], &vec![]))
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let two = |cls, x: &Obj, y: &Obj| {
        super::construct_with(cls, &super::plain_args(vec![x.clone(), y.clone()]))
    };
    let this = Obj::Expr(e.clone());
    let v = match (class, name) {
        ("HilbertSpace", "dimension") => not_implemented("This Hilbert space has no dimension."),
        ("HilbertSpace", "__add__") => {
            return Some(two(C::DirectSumHilbertSpace, &this, &a.pos[0]));
        }
        ("HilbertSpace", "__radd__") => {
            return Some(two(C::DirectSumHilbertSpace, &a.pos[0], &this));
        }
        ("HilbertSpace", "__mul__") => {
            return Some(two(C::TensorProductHilbertSpace, &this, &a.pos[0]));
        }
        ("HilbertSpace", "__rmul__") => {
            return Some(two(C::TensorProductHilbertSpace, &a.pos[0], &this));
        }
        ("HilbertSpace", "__pow__") => {
            return Some(two(C::TensorPowerHilbertSpace, &this, &a.pos[0]));
        }
        ("HilbertSpace", "__contains__") => {
            let space = crate::parsing::eval::getattr(&a.pos[0], "hilbert_space");
            let same = space.as_expr().is_some_and(|h| h.cls() == e.cls());
            return Some(Obj::Bool(same));
        }
        ("L2" | "FockSpace", "dimension") => s::infinity(),
        ("ComplexSpace", "dimension")
        | ("L2", "interval")
        | ("TensorPowerHilbertSpace", "base") => e.arg(0).clone(),
        ("TensorPowerHilbertSpace", "exp") => e.arg(1).clone(),
        ("TensorPowerHilbertSpace", "dimension") => {
            let d = dimension(e.arg(0));
            if d.is_cls(C::Infinity) {
                d
            } else {
                ops::pow(&d, e.arg(1))
            }
        }
        ("TensorProductHilbertSpace" | "DirectSumHilbertSpace", "spaces") => {
            return Some(Obj::tuple(objs(e.args())));
        }
        ("TensorProductHilbertSpace" | "DirectSumHilbertSpace", "dimension") => {
            let d: Vec<Expr> = e.args().iter().map(dimension).collect();
            if d.iter().any(|d| d.is_cls(C::Infinity)) {
                s::infinity()
            } else {
                let op = if class == "DirectSumHilbertSpace" {
                    ops::add
                } else {
                    ops::mul
                };
                d.into_iter().reduce(|x, y| op(&x, &y))?
            }
        }
        _ => return None,
    };
    Some(Obj::Expr(v))
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    match (class, name) {
        (_, "__new__") => {}
        ("ComplexSpace", "eval") => {
            check_dimension(&sympify_expr(&a.pos[0]));
            return Some(Obj::None);
        }
        ("TensorPowerHilbertSpace", "eval") => {
            let v = super::items(&a.pos[0]);
            if v.len() < 2 {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            let exp = sympify_expr(&v[1]);
            return Some(match tensor_power_eval(&v[0], &exp) {
                Some(space) => space,
                None => Obj::tuple(vec![v[0].clone(), Obj::Expr(exp)]),
            });
        }
        ("TensorProductHilbertSpace", "eval") => {
            let v = spaces(&super::items(&a.pos[0]), "multiplied by");
            return Some(product_eval(v).map_or(Obj::None, Obj::Expr));
        }
        ("DirectSumHilbertSpace", "eval") => {
            let v = spaces(&super::items(&a.pos[0]), "summed with");
            return Some(match spread(C::DirectSumHilbertSpace, &v) {
                (new, true) => Obj::Expr(raw(C::DirectSumHilbertSpace, new)),
                _ => Obj::None,
            });
        }
        _ => return None,
    }
    a.no_more_keywords();
    let count = |n: usize| {
        if a.pos.len() != n {
            type_error(format!(
                "{class}.__new__() takes {} positional arguments but {} were given",
                n + 1,
                a.pos.len() + 1
            ));
        }
    };
    Some(Obj::Expr(match class {
        "HilbertSpace" | "FockSpace" => {
            count(0);
            raw(cls, vec![])
        }
        "ComplexSpace" => {
            count(1);
            let d = sympify_expr(&a.pos[0]);
            check_dimension(&d);
            raw(cls, vec![d])
        }
        "L2" => {
            count(1);
            match &a.pos[0] {
                Obj::Expr(i) if i.is_cls(C::Interval) => raw(cls, vec![i.clone()]),
                o => type_error(format!("L2 interval must be an Interval instance: {o:?}")),
            }
        }
        "TensorProductHilbertSpace" => product(spaces(&a.pos, "multiplied by")),
        "DirectSumHilbertSpace" => {
            let v = spaces(&a.pos, "summed with");
            raw(cls, spread(C::DirectSumHilbertSpace, &v).0)
        }
        "TensorPowerHilbertSpace" => {
            if a.pos.len() < 2 {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            return Some(tensor_power(&a.pos[0], &sympify_expr(&a.pos[1])));
        }
        _ => return None,
    }))
}

/// `ComplexSpace.eval(dimension)`: only its checks.
fn check_dimension(d: &Expr) {
    let atoms = crate::basic::atoms(d, &[]);
    let bad = |d: &Expr, what: &str| {
        type_error(format!(
            "The dimension of a ComplexSpace can only{what}: {d}"
        ))
    };
    if atoms.len() == 1 {
        let positive = || ops::gt(d, &s::zero()).is_cls(C::BooleanTrue);
        if !(d.is_Integer() && positive() || d.is_cls(C::Infinity) || d.is_Symbol()) {
            bad(d, "be a positive integer, oo, or a Symbol");
        }
    } else if let Some(x) = atoms
        .iter()
        .find(|x| !(x.is_Integer() || x.is_cls(C::Infinity) || x.is_Symbol()))
    {
        bad(x, " contain integers, oo, or a Symbol");
    }
}

fn spaces(pos: &[Obj], what: &str) -> Vec<Expr> {
    pos.iter()
        .map(|o| match o {
            Obj::Expr(e) if is_space(e) => e.clone(),
            o => type_error(format!(
                "Hilbert spaces can only be {what} other Hilbert spaces: {o:?}"
            )),
        })
        .collect()
}

/// The args with those of class `cls` replaced by their own args, and
/// whether there were any.
fn spread(cls: C, v: &[Expr]) -> (Vec<Expr>, bool) {
    let mut out = vec![];
    for x in v {
        if x.is_cls(cls) {
            out.extend(x.args().iter().cloned());
        } else {
            out.push(x.clone());
        }
    }
    (out, v.iter().any(|x| x.is_cls(cls)))
}

/// `TensorProductHilbertSpace(*args)`.
fn product(v: Vec<Expr>) -> Expr {
    // (`Basic.__new__(cls, *args)`: the args as given)
    product_eval(v.clone()).unwrap_or_else(|| raw(C::TensorProductHilbertSpace, v))
}

/// `TensorProductHilbertSpace.eval(args)`.
fn product_eval(v: Vec<Expr>) -> Option<Expr> {
    let (new_args, recall) = spread(C::TensorProductHilbertSpace, &v);
    // Process all the args, combining equal neighbours into powers
    let one = s::one();
    let is_power = |e: &Expr| e.is_cls(C::TensorPowerHilbertSpace);
    let mut comb: Vec<Expr> = vec![];
    let mut prev: Option<Expr> = None;
    for new in new_args {
        prev = Some(match prev {
            None => new,
            Some(p) => {
                if is_power(&new) && is_power(&p) && new.arg(0) == p.arg(0) {
                    power(new.arg(0), &ops::add(new.arg(1), p.arg(1)))
                } else if is_power(&new) && *new.arg(0) == p {
                    power(&p, &ops::add(new.arg(1), &one))
                } else if is_power(&p) && new == *p.arg(0) {
                    power(&new, &ops::add(p.arg(1), &one))
                } else if new == p {
                    power(&new, &Expr::integer(2))
                } else {
                    comb.push(p);
                    new
                }
            }
        });
    }
    let Some(last) = prev else {
        // (`comb_args == [None]`)
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'base'",
        )
    };
    comb.push(last);
    if recall {
        Some(product(comb))
    } else if comb.len() == 1 {
        let e = &comb[0];
        if !is_power(e) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'base'", e.class_name()),
            );
        }
        Some(power(e.arg(0), e.arg(1)))
    } else {
        None
    }
}

/// `TensorPowerHilbertSpace(base, exp)`.
fn tensor_power(base: &Obj, exp: &Expr) -> Obj {
    if let Some(space) = tensor_power_eval(base, exp) {
        return space;
    }
    match base {
        Obj::Expr(b) => Obj::Expr(raw(
            C::TensorPowerHilbertSpace,
            vec![b.clone(), exp.clone()],
        )),
        _ => not_ported("TensorPowerHilbertSpace of this base"),
    }
}

/// `TensorPowerHilbertSpace.eval((base, exp))`: `None` for a power that
/// stays one.
fn tensor_power_eval(base: &Obj, exp: &Expr) -> Option<Obj> {
    if exp.is_cls(C::One) {
        return Some(base.clone());
    }
    if exp.is_cls(C::Zero) {
        return Some(Obj::Expr(s::one()));
    }
    let atoms = crate::basic::atoms(exp, &[]);
    let bad = |what: &str, e: &Expr| -> ! { raise(ErrorKind::ValueError, format!("{what}: {e}")) };
    if atoms.len() == 1 {
        let natural = exp.is_Integer() && ops::ge(exp, &s::zero()).is_cls(C::BooleanTrue);
        if !(natural || exp.is_Symbol()) {
            bad(
                "Hilbert spaces can only be raised to positive integers or Symbols",
                exp,
            );
        }
    } else if let Some(x) = atoms.iter().find(|x| !(x.is_Integer() || x.is_Symbol())) {
        bad("Tensor powers can only contain integers or Symbols", x);
    }
    None
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    let all = || e.args().iter().map(|x| p.print(x));
    let join = |sep: &str| all().collect::<Vec<_>>().join(sep);
    let sum = |x: &Expr| x.is_cls(C::DirectSumHilbertSpace);
    // TensorProductHilbertSpace._spaces_printer
    let spaces = |sep: &str| {
        let v = e.args().iter().map(|x| {
            let s = p.print(x);
            if sum(x) { format!("({s})") } else { s }
        });
        v.collect::<Vec<_>>().join(sep)
    };
    let latex = |sep: &str| {
        let v = e.args().iter().map(|x| {
            let s = p.print(x);
            if sum(x) || x.is_cls(C::TensorProductHilbertSpace) {
                format!(r"\left({s}\right)")
            } else {
                s
            }
        });
        v.collect::<Vec<_>>().join(sep)
    };
    Some(match (class, name) {
        ("HilbertSpace", "_sympystr") => "H".into(),
        ("HilbertSpace", "_latex") => r"\mathcal{H}".into(),
        ("ComplexSpace", "_sympyrepr") => format!("{}({})", e.class_name(), p.print(e.arg(0))),
        ("ComplexSpace", "_sympystr") => format!("C({})", p.print(e.arg(0))),
        ("ComplexSpace", "_latex") => format!(r"\mathcal{{C}}^{{{}}}", p.print(e.arg(0))),
        ("L2", "_sympyrepr" | "_sympystr") => format!("L2({})", p.print(e.arg(0))),
        ("L2", "_latex") => format!(r"{{\mathcal{{L}}^2}}\left( {} \right)", p.print(e.arg(0))),
        ("FockSpace", "_sympyrepr") => "FockSpace()".into(),
        ("FockSpace", "_sympystr") => "F".into(),
        ("FockSpace", "_latex") => r"\mathcal{F}".into(),
        ("TensorProductHilbertSpace", "_sympyrepr") => {
            format!("TensorProductHilbertSpace({})", spaces(","))
        }
        ("TensorProductHilbertSpace", "_sympystr") => spaces("*"),
        ("TensorProductHilbertSpace", "_latex") => latex(r"\otimes "),
        ("DirectSumHilbertSpace", "_sympyrepr") => {
            format!("DirectSumHilbertSpace({})", join(","))
        }
        ("DirectSumHilbertSpace", "_sympystr") => join("+"),
        ("DirectSumHilbertSpace", "_latex") => latex(r"\oplus "),
        ("TensorPowerHilbertSpace", "_sympyrepr") => {
            format!("TensorPowerHilbertSpace({})", join(","))
        }
        ("TensorPowerHilbertSpace", "_sympystr") => join("**"),
        ("TensorPowerHilbertSpace", "_latex") => format!(
            r"{{{}}}^{{\otimes {}}}",
            p.print(e.arg(0)),
            p.print(e.arg(1))
        ),
        _ => return None,
    })
}
