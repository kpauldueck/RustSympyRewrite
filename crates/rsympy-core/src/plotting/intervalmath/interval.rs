//! `sympy.plotting.intervalmath.interval_arithmetic`.

use std::rc::Rc;

use rsympy_num::Int;

use super::lib_interval::{exp, log};
use super::membership::{self, both};
use crate::error::{ErrorKind, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{isinstance, not_implemented};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, f, max, min, v};

pub(super) const PATH: &str = "sympy.plotting.intervalmath.interval_arithmetic.interval";

/// `float(x)`.
fn float(x: &Obj) -> Obj {
    match x {
        Obj::Float(_) => x.clone(),
        Obj::Int(_) | Obj::Bool(_) => (v(x) * 1.0).0,
        Obj::None => type_error("float() argument must be a string or a real number"),
        Obj::Inst(i) if i.is(PATH) => {
            type_error("float() argument must be a string or a real number, not 'interval'")
        }
        _ => dispatch::call(
            &dispatch::object("builtins.float", true),
            vec![x.clone()],
            vec![],
        ),
    }
}

/// What `interval.__init__` sets, in its order.
fn fill(obj: &Rc<Inst>, args: &[Obj], is_valid: Obj) {
    obj.set("is_valid", is_valid);
    let (start, end) = match args {
        [x @ Obj::Inst(i)] if is_interval(x) => (i.attr("start"), i.attr("end")),
        [x] => (float(x), float(x)),
        [a, b] if v(a).cmp("<", b) => (float(a), float(b)),
        [a, b] => (float(b), float(a)),
        _ => raise(
            ErrorKind::ValueError,
            "interval takes a maximum of two float values as arguments",
        ),
    };
    obj.set("start", start);
    obj.set("end", end);
}

/// `interval(start, end, is_valid=is_valid)`.
pub(super) fn new(start: &V, end: &V, is_valid: Obj) -> Obj {
    let obj = Inst::bare(PATH);
    fill(&obj, &[start.0.clone(), end.0.clone()], is_valid);
    Obj::Inst(obj)
}

/// [`new`] of floats.
pub(super) fn of(start: f64, end: f64, is_valid: Obj) -> Obj {
    new(&v(start), &v(end), is_valid)
}

/// `interval(start, end)`.
pub(super) fn valid(start: &V, end: &V) -> Obj {
    new(start, end, Obj::Bool(true))
}

/// `interval(-inf, inf, is_valid=is_valid)`.
pub(super) fn everything(is_valid: Obj) -> Obj {
    of(f64::NEG_INFINITY, f64::INFINITY, is_valid)
}

pub(super) fn is_interval(x: &Obj) -> bool {
    isinstance(x, PATH)
}

/// `isinstance(x, (int, float))`.
pub(super) fn is_number(x: &Obj) -> bool {
    matches!(x, Obj::Bool(_) | Obj::Int(_) | Obj::Float(_))
}

/// `x is False`.
pub(super) fn is_false(x: &V) -> bool {
    matches!(x.0, Obj::Bool(false))
}

/// What a comparison of an interval may be about.
enum Other {
    Number(V),
    Interval(V),
    Neither,
}

fn sort(other: &Obj) -> Other {
    if is_number(other) {
        Other::Number(v(other))
    } else if is_interval(other) {
        Other::Interval(v(other))
    } else {
        Other::Neither
    }
}

pub(super) fn property(name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let (start, end) = (v(obj.attr("start")), v(obj.attr("end")));
    Some(match name {
        "mid" => ((start + end) / 2.0).0,
        "width" => (end - start).0,
        _ => return None,
    })
}

/// `"%f" % x`.
fn percent_f(x: &V) -> String {
    match x.0 {
        Obj::Float(x) if x.is_nan() => "nan".to_string(),
        Obj::Float(x) => format!("{x:.6}"),
        _ => unreachable!("the bounds are floats"),
    }
}

pub(super) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        // (any keyword is taken: **kwargs)
        let is_valid = args.take("is_valid").unwrap_or(Obj::Bool(true));
        fill(obj, &args.pos, is_valid);
        return Some(Obj::None);
    }
    let this = v(Obj::Inst(obj.clone()));
    let (start, end) = (this.attr("start"), this.attr("end"));
    match name {
        "__repr__" | "__str__" => {
            args.bind([], 0);
            let (a, b) = (percent_f(&start), percent_f(&end));
            return Some(Obj::str(&if name == "__repr__" {
                format!("interval({a}, {b})")
            } else {
                format!("[{a}, {b}]")
            }));
        }
        "__neg__" => {
            args.bind([], 0);
            return Some(new(&-end, &-start, true_or_own(&this)));
        }
        "__lt__" | "__gt__" | "__eq__" | "__ne__" | "__le__" | "__ge__" | "__add__"
        | "__radd__" | "__sub__" | "__rsub__" | "__mul__" | "__rmul__" | "__contains__"
        | "__truediv__" | "__rtruediv__" | "__pow__" | "__rpow__" => {}
        _ => return None, // (__hash__ among them)
    }
    let [other] = args.bind(["other"], 1).map(|x| x.expect("required"));
    let kind = sort(&other);
    Some(match name {
        "__lt__" | "__gt__" | "__eq__" | "__ne__" | "__le__" | "__ge__" => {
            compare(name, &this, &kind)
        }
        "__add__" | "__radd__" => match kind {
            Other::Number(x) => new(&(start + &x), &(end + &x), true_or_own(&this)),
            Other::Interval(x) => new(
                &(start + x.attr("start")),
                &(end + x.attr("end")),
                validity(&this, &x),
            ),
            Other::Neither => not_implemented(),
        },
        "__sub__" => match kind {
            Other::Number(x) => new(&(start - &x), &(end - &x), this.attr("is_valid").0),
            Other::Interval(x) => sub(&this, &x),
            Other::Neither => not_implemented(),
        },
        "__rsub__" => match kind {
            Other::Number(x) => new(&(&x - end), &(&x - start), this.attr("is_valid").0),
            Other::Interval(x) => sub(&x, &this),
            Other::Neither => not_implemented(),
        },
        "__mul__" | "__rmul__" => mul(&this, &kind),
        "__contains__" => Obj::Bool(match kind {
            Other::Number(x) => start.cmp("<=", &x) && end.cmp(">=", &x),
            _ => {
                let other = v(other);
                start.cmp("<=", other.attr("start")) && other.attr("end").cmp("<=", end)
            }
        }),
        "__truediv__" => truediv(&this, &kind),
        "__rtruediv__" => match kind {
            Other::Number(x) => {
                let x = v(valid(&x, &x));
                truediv(&x, &Other::Interval(this))
            }
            Other::Interval(x) => truediv(&x, &Other::Interval(this)),
            Other::Neither => not_implemented(),
        },
        "__pow__" => pow(&this, &kind),
        _ => match kind {
            Other::Number(x) => rpow(&this, &x),
            Other::Interval(x) => pow(&x, &Other::Interval(this)),
            Other::Neither => not_implemented(),
        },
    })
}

/// `fuzzy_and([a.is_valid, b.is_valid])`.
fn validity(a: &V, b: &V) -> Obj {
    both(&a.attr("is_valid"), &b.attr("is_valid"))
}

/// `True` if the interval is valid, or its own `is_valid`.
fn true_or_own(x: &V) -> Obj {
    let own = x.attr("is_valid");
    if own.truthy() { Obj::Bool(true) } else { own.0 }
}

fn sub(a: &V, b: &V) -> Obj {
    new(
        &(a.attr("start") - b.attr("end")),
        &(a.attr("end") - b.attr("start")),
        validity(a, b),
    )
}

/// The six comparisons: whether they hold everywhere, nowhere, or (`None`)
/// in a part.
fn compare(name: &str, this: &V, other: &Other) -> Obj {
    let (start, end) = (this.attr("start"), this.attr("end"));
    let own = this.attr("is_valid").0;
    let first = |x: Option<bool>, valid: Obj| membership::new(membership::fuzzy(x), valid);
    // if yes: True, elif no: False, else: None
    let pick = |yes: bool, no: &dyn Fn() -> bool| match yes {
        true => Some(true),
        false if no() => Some(false),
        false => None,
    };
    match other {
        Other::Number(x) => {
            let answer = match name {
                "__lt__" => pick(end.cmp("<", x), &|| start.cmp(">", x)),
                "__gt__" => pick(start.cmp(">", x), &|| end.cmp("<", x)),
                "__le__" => pick(end.cmp("<=", x), &|| start.cmp(">", x)),
                "__ge__" => pick(start.cmp(">=", x), &|| end.cmp("<", x)),
                _ => {
                    let same = start.cmp("==", x) && end.cmp("==", x);
                    let inside = || start.cmp("<=", x) && end.cmp(">=", x);
                    let equal = pick(same, &|| !inside());
                    if name == "__eq__" {
                        equal
                    } else {
                        equal.map(|b| !b)
                    }
                }
            };
            first(answer, own)
        }
        Other::Interval(x) => {
            let (low, high) = (x.attr("start"), x.attr("end"));
            let apart = || end.cmp("<", &low) || start.cmp(">", &high);
            let answer = match name {
                "__lt__" => pick(end.cmp("<", &low), &|| start.cmp(">", &high)),
                "__gt__" => return compare("__lt__", x, &Other::Interval(this.clone())),
                "__le__" => pick(end.cmp("<=", &low), &|| start.cmp(">", &high)),
                "__ge__" => return compare("__le__", x, &Other::Interval(this.clone())),
                _ => {
                    let same = start.cmp("==", &low) && end.cmp("==", &high);
                    let equal = pick(same, &apart);
                    if name == "__eq__" {
                        equal
                    } else {
                        equal.map(|b| !b)
                    }
                }
            };
            first(answer, validity(this, x))
        }
        // (the method ends without a return)
        Other::Neither if name == "__ge__" => Obj::None,
        Other::Neither => not_implemented(),
    }
}

/// `is_valid` of a product or quotient that is not valid: `False` if one of
/// them is, else `None` if one of them is.
fn spoiled(a: &V, b: &V) -> Option<Obj> {
    let (a, b) = (a.attr("is_valid"), b.attr("is_valid"));
    if is_false(&a) || is_false(&b) {
        Some(Obj::Bool(false))
    } else if a.is_none() || b.is_none() {
        Some(Obj::None)
    } else {
        None
    }
}

fn mul(this: &V, other: &Other) -> Obj {
    let (start, end) = (this.attr("start"), this.attr("end"));
    match other {
        Other::Interval(x) => {
            if let Some(is_valid) = spoiled(this, x) {
                return everything(is_valid);
            }
            let (low, high) = (x.attr("start"), x.attr("end"));
            let inters = [&start * &low, &end * &low, &start * &high, &end * &high];
            valid(&min(&inters), &max(&inters))
        }
        Other::Number(x) => new(&(start * x), &(end * x), this.attr("is_valid").0),
        Other::Neither => not_implemented(),
    }
}

fn truediv(this: &V, other: &Other) -> Obj {
    let is_valid = this.attr("is_valid");
    if !is_valid.truthy() {
        return everything(is_valid.0);
    }
    let (start, end) = (this.attr("start"), this.attr("end"));
    match other {
        Other::Number(x) if x.cmp("==", 0) => everything(Obj::Bool(false)),
        Other::Number(x) => valid(&(start / x), &(end / x)),
        Other::Interval(x) => {
            if let Some(is_valid) = spoiled(this, x) {
                return everything(is_valid);
            }
            let (low, high) = (x.attr("start"), x.attr("end"));
            if low.cmp("<=", 0) && high.cmp(">=", 0) {
                return everything(Obj::None);
            }
            let (a, b, c, d) = if high.cmp("<", 0) {
                let (this, other) = (-this, -x);
                (
                    this.attr("start"),
                    this.attr("end"),
                    other.attr("start"),
                    other.attr("end"),
                )
            } else {
                (start, end, low, high)
            };
            let inters = [&a / &c, &b / &c, &a / &d, &b / &d];
            valid(&max(&inters), &min(&inters))
        }
        Other::Neither => not_implemented(),
    }
}

/// `int_valued(x)` of a Python number.
fn int_valued(x: &V) -> bool {
    match x.0 {
        // (float.is_integer)
        Obj::Float(x) => x.is_finite() && x == x.floor(),
        _ => true,
    }
}

/// `interval.__pow__`
fn pow(this: &V, other: &Other) -> Obj {
    if !this.attr("is_valid").truthy() {
        return this.0.clone();
    }
    match other {
        Other::Interval(x) => exp(&(x * v(log(&this.0))).0),
        Other::Number(x) if x.cmp("<", 0) => {
            let positive = v(pow(this, &Other::Number(x.abs())));
            (1 / positive).0
        }
        Other::Number(x) if int_valued(x) => pow_int(this, x),
        Other::Number(x) => pow_float(this, x),
        Other::Neither => not_implemented(),
    }
}

/// `interval.__rpow__` of a number.
fn rpow(this: &V, other: &V) -> Obj {
    let (start, end) = (this.attr("start"), this.attr("end"));
    if !this.attr("is_valid").truthy() {
        this.0.clone()
    } else if other.cmp("<", 0) {
        if this.attr("width").cmp(">", 0) {
            return everything(Obj::Bool(false));
        }
        let (_, denom) = numer_denom(&start);
        if is_even(&denom) {
            return everything(Obj::Bool(false));
        }
        let start = -other.abs().pow(start);
        valid(&start, &start)
    } else {
        valid(&other.pow(start), &other.pow(end))
    }
}

/// `nsimplify(x).as_numer_denom()`.
fn numer_denom(x: &V) -> (V, V) {
    let parts = f("nsimplify", vec![x.0.clone()]).m("as_numer_denom", vec![]);
    (parts.at(0), parts.at(1))
}

/// `x % 2 == 0`.
fn is_even(x: &V) -> bool {
    x.op("%", 2) == 0
}

/// `_pow_float(inter, power)`.
fn pow_float(inter: &V, power: &V) -> Obj {
    let (start, end) = (inter.attr("start"), inter.attr("end"));
    let (num, denom) = numer_denom(power);
    if is_even(&num) {
        // (these are never negative)
        valid(&start.abs().pow(power), &end.abs().pow(power))
    } else if is_even(&denom) {
        if end.cmp("<", 0) {
            everything(Obj::Bool(false))
        } else if start.cmp("<", 0) {
            new(&v(0), &end.pow(power), Obj::None)
        } else {
            valid(&start.pow(power), &end.pow(power))
        }
    } else {
        // an odd root
        let root = |x: V| {
            if x.cmp("<", 0) {
                -x.abs().pow(power)
            } else {
                x.pow(power)
            }
        };
        new(&root(start), &root(end), inter.attr("is_valid").0)
    }
}

/// `_pow_int(inter, power)`.
fn pow_int(inter: &V, power: &V) -> Obj {
    let (start, end) = (inter.attr("start"), inter.attr("end"));
    let power = match &power.0 {
        Obj::Float(x) => v(Obj::Int(Int::from_f64_trunc(*x).expect("a finite float"))),
        _ => power * 1, // (a bool)
    };
    let is_odd = power.op("%", 2).truthy();
    let (a, b) = (start.pow(&power), end.pow(&power));
    if !is_odd && start.cmp("<", 0) && end.cmp(">", 0) {
        valid(&v(0), &max(&[a, b]))
    } else {
        valid(&a, &b)
    }
}
