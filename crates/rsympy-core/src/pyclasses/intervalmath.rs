//! `sympy.plotting.intervalmath`: interval arithmetic on Python's floats.
//! (`lib_interval` calls NumPy, which SymPy does not need, so the powers that
//! use its `exp` and `log` are not ported.)

use std::rc::Rc;

use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or, fuzzy_xor};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{self, ObjectArea, isinstance};
use crate::parsing::pyobj::Obj;
use crate::physics::py::{self, V};

const INTERVAL: &str = "sympy.plotting.intervalmath.interval_arithmetic.interval";
const MEMBERSHIP: &str = "sympy.plotting.intervalmath.interval_membership.intervalMembership";

pub(crate) const OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.intervalmath.",
    method: |owner, name, obj, args| match owner {
        INTERVAL => interval_method(name, obj, args),
        _ => membership_method(name, obj, args),
    },
    property: |_, name, obj| {
        let i = Interval::of(obj);
        Some(match name {
            "mid" => ((i.start + i.end) / V(Obj::Float(2.0))).0,
            "width" => i.width().0,
            _ => return None,
        })
    },
    ..ObjectArea::NONE
};

type Fuzzy = Option<bool>;

fn fuzzy(o: &Obj) -> Fuzzy {
    match o {
        Obj::None => None,
        Obj::Bool(b) => Some(*b),
        _ => not_ported("an intervalMembership of what is not True, False or None"),
    }
}

fn of_fuzzy(v: Fuzzy) -> Obj {
    v.map_or(Obj::None, Obj::Bool)
}

fn compare(sign: &str, a: &V, b: &V) -> bool {
    dispatch::binary(sign, &a.0, &b.0).truthy()
}

fn power(a: &V, b: &Obj) -> V {
    V(dispatch::binary("**", &a.0, b))
}

fn abs(a: &V) -> V {
    V(py::call_global("abs", vec![a.0.clone()]))
}

fn float(a: &Obj) -> V {
    V(py::new("builtins.float", [a]))
}

fn inf() -> V {
    V(Obj::Float(f64::INFINITY))
}

/// `isinstance(o, (int, float))`.
fn is_number(o: &Obj) -> bool {
    matches!(o, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_))
}

// ---------------------------------------------------------------------------
// intervalMembership

fn membership(a: Fuzzy, b: Fuzzy) -> Obj {
    py::new(MEMBERSHIP, [&of_fuzzy(a), &of_fuzzy(b)])
}

fn wrapped(obj: &Rc<Inst>) -> [Fuzzy; 2] {
    match &obj.get("_wrapped") {
        Obj::Tuple(t) if t.len() == 2 => [fuzzy(&t[0]), fuzzy(&t[1])],
        _ => unreachable!("a pair"),
    }
}

fn membership_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let mut one = |name: &str| {
        let [o] = args.bind([name], 1);
        o.expect("required")
    };
    let pair = || obj.get("_wrapped");
    Some(match name {
        "__init__" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let pair = [a, b].map(|v| v.expect("required"));
            obj.set("_wrapped", Obj::Tuple(pair.to_vec().into()));
            Obj::None
        }
        "__getitem__" => {
            let i = one("i");
            match crate::error::catch(|| crate::parsing::eval::subscript(&pair(), &i)) {
                Ok(v) => v,
                Err(e) if e.kind.is_subclass_of(ErrorKind::IndexError) => raise(
                    ErrorKind::IndexError,
                    format!("{} must be a valid indexing for the 2-tuple.", py::str(&i)),
                ),
                Err(e) => crate::error::reraise(e),
            }
        }
        "__len__" => int(2),
        "__iter__" => pair(),
        "__str__" | "__repr__" => {
            let items = dispatch::iterate(&pair());
            Obj::str(&format!(
                "intervalMembership({}, {})",
                py::str(&items[0]),
                py::str(&items[1])
            ))
        }
        "__invert__" => {
            let [a, b] = wrapped(obj);
            membership(fuzzy_not(a), b)
        }
        "__and__" | "__or__" | "__xor__" => {
            let other = one("other");
            let Obj::Inst(o) = &other else {
                unsupported(&other)
            };
            if !isinstance(&other, MEMBERSHIP) {
                unsupported(&other);
            }
            let ([a1, b1], [a2, b2]) = (wrapped(obj), wrapped(o));
            let a = match name {
                "__and__" => fuzzy_and([a1, a2]),
                "__or__" => fuzzy_or([a1, a2]),
                _ => fuzzy_xor([a1, a2]),
            };
            membership(a, fuzzy_and([b1, b2]))
        }
        // (the tuple's comparison asks the other side when it is no tuple)
        "__eq__" => dispatch::binary("==", &pair(), &one("other")),
        "__ne__" => dispatch::binary("!=", &pair(), &one("other")),
        _ => return None,
    })
}

fn unsupported(other: &Obj) -> ! {
    raise(
        ErrorKind::ValueError,
        format!("The comparison is not supported for {}.", py::str(other)),
    )
}

// ---------------------------------------------------------------------------
// interval

#[derive(Clone)]
struct Interval {
    start: V,
    end: V,
    is_valid: Obj,
}

/// `min(items)`, or `max(items)`.
fn extreme(sign: &str, items: &[V]) -> V {
    let mut best = &items[0];
    for x in &items[1..] {
        if compare(sign, x, best) {
            best = x;
        }
    }
    best.clone()
}

impl Interval {
    fn of(obj: &Rc<Inst>) -> Interval {
        Interval {
            start: V(obj.get("start")),
            end: V(obj.get("end")),
            is_valid: obj.get("is_valid"),
        }
    }

    fn read(o: &Obj) -> Option<Interval> {
        match o {
            Obj::Inst(i) if isinstance(o, INTERVAL) => Some(Interval::of(i)),
            _ => None,
        }
    }

    /// `interval(a, b)`.
    fn new(a: V, b: V) -> Interval {
        Interval::with(a, b, Obj::Bool(true))
    }

    /// `interval(a, b, is_valid=is_valid)`.
    fn with(a: V, b: V, is_valid: Obj) -> Interval {
        let (a, b) = if compare("<", &a, &b) { (a, b) } else { (b, a) };
        Interval {
            start: float(&a.0),
            end: float(&b.0),
            is_valid,
        }
    }

    /// The whole real line.
    fn line(is_valid: Obj) -> Interval {
        Interval::with(inf().neg(), inf(), is_valid)
    }

    fn obj(self) -> Obj {
        let attributes = vec![
            ("is_valid", self.is_valid),
            ("start", self.start.0),
            ("end", self.end.0),
        ];
        Obj::Inst(Inst::new(INTERVAL, Obj::None, attributes))
    }

    fn width(&self) -> V {
        &self.end - &self.start
    }

    fn valid_with(&self, o: &Interval) -> Fuzzy {
        fuzzy_and([fuzzy(&self.is_valid), fuzzy(&o.is_valid)])
    }

    fn neg(&self) -> Interval {
        let valid = if self.is_valid.truthy() {
            Obj::Bool(true)
        } else {
            self.is_valid.clone()
        };
        Interval::with(self.end.neg(), self.start.neg(), valid)
    }

    fn contains(&self, x: &V) -> bool {
        compare("<=", &self.start, x) && compare(">=", &self.end, x)
    }

    /// The first value of `self < o`.
    fn less(&self, o: &Interval) -> Fuzzy {
        if compare("<", &self.end, &o.start) {
            Some(true)
        } else if compare(">", &self.start, &o.end) {
            Some(false)
        } else {
            None
        }
    }

    /// The first value of `self <= o`.
    fn less_equal(&self, o: &Interval) -> Fuzzy {
        if compare("<=", &self.end, &o.start) {
            Some(true)
        } else if compare(">", &self.start, &o.end) {
            Some(false)
        } else {
            None
        }
    }

    fn products(&self, sign: &str, o: &Interval) -> Vec<V> {
        let f = |a: &V, b: &V| V(dispatch::binary(sign, &a.0, &b.0));
        vec![
            f(&self.start, &o.start),
            f(&self.end, &o.start),
            f(&self.start, &o.end),
            f(&self.end, &o.end),
        ]
    }

    /// `None` where neither is wrong but one is not known to be right.
    fn invalid(&self, o: &Interval) -> Option<Interval> {
        let is_false = |v: &Obj| matches!(v, Obj::Bool(false));
        if is_false(&self.is_valid) || is_false(&o.is_valid) {
            Some(Interval::line(Obj::Bool(false)))
        } else if matches!(self.is_valid, Obj::None) || matches!(o.is_valid, Obj::None) {
            Some(Interval::line(Obj::None))
        } else {
            None
        }
    }

    fn mul(&self, o: &Interval) -> Interval {
        self.invalid(o).unwrap_or_else(|| {
            let inters = self.products("*", o);
            Interval::new(extreme("<", &inters), extreme(">", &inters))
        })
    }

    fn div(&self, o: &Interval) -> Interval {
        if !self.is_valid.truthy() {
            return Interval::line(self.is_valid.clone());
        }
        if let Some(line) = self.invalid(o) {
            return line;
        }
        // the denominator contains both signs
        if o.contains(&V::int(0)) {
            return Interval::line(Obj::None);
        }
        let (this, o) = if compare("<", &o.end, &V::int(0)) {
            (self.neg(), o.neg())
        } else {
            (self.clone(), o.clone())
        };
        let inters = this.products("/", &o);
        Interval::new(extreme(">", &inters), extreme("<", &inters))
    }

    fn pow(&self, n: &Obj) -> Interval {
        if !self.is_valid.truthy() {
            return self.clone();
        }
        let n = V(n.clone());
        if compare("<", &n, &V::int(0)) {
            let one = Interval::new(V::int(1), V::int(1));
            one.div(&self.pow(&abs(&n).0))
        } else if int_valued(&n.0) {
            self.pow_int(&n)
        } else {
            self.pow_float(&n)
        }
    }

    /// `_pow_int(self, power)`.
    fn pow_int(&self, n: &V) -> Interval {
        let n = py::new("builtins.int", [&n.0]);
        let (a, b) = (power(&self.start, &n), power(&self.end, &n));
        let zero = V::int(0);
        if !dispatch::binary("&", &n, &int(1)).truthy()
            && compare("<", &self.start, &zero)
            && compare(">", &self.end, &zero)
        {
            return Interval::new(zero, extreme(">", &[a, b]));
        }
        Interval::new(a, b)
    }

    /// `_pow_float(self, power)`.
    fn pow_float(&self, n: &V) -> Interval {
        let (num_even, denom_even) = parities(&n.0);
        let zero = V::int(0);
        let negative = |x: &V| compare("<", x, &zero);
        if num_even {
            let (a, b) = (power(&abs(&self.start), &n.0), power(&abs(&self.end), &n.0));
            return if negative(&a) {
                Interval::new(zero, extreme(">", &[a, b]))
            } else {
                Interval::new(a, b)
            };
        }
        if denom_even {
            return if negative(&self.end) {
                Interval::line(Obj::Bool(false))
            } else if negative(&self.start) {
                Interval::with(zero, power(&self.end, &n.0), Obj::None)
            } else {
                Interval::new(power(&self.start, &n.0), power(&self.end, &n.0))
            };
        }
        let signed = |x: &V| {
            if negative(x) {
                power(&abs(x), &n.0).neg()
            } else {
                power(x, &n.0)
            }
        };
        Interval::with(
            signed(&self.start),
            signed(&self.end),
            self.is_valid.clone(),
        )
    }
}

/// `int_valued(o)` of a Python number.
fn int_valued(o: &Obj) -> bool {
    match o {
        Obj::Float(f) => f.is_finite() && f.fract() == 0.0,
        _ => true,
    }
}

/// Whether the numerator and the denominator of `nsimplify(x)` are even.
fn parities(x: &Obj) -> (bool, bool) {
    let q = py::call_global("nsimplify", vec![x.clone()]);
    let parts = dispatch::iterate(&py::method(&q, "as_numer_denom", []));
    let even = |o: &Obj| {
        let rest = dispatch::binary("%", o, &int(2));
        dispatch::binary("==", &rest, &int(0)).truthy()
    };
    (even(&parts[0]), even(&parts[1]))
}

fn init(obj: &Rc<Inst>, args: &mut Args) {
    let mut is_valid = Obj::Bool(true);
    for (name, v) in std::mem::take(&mut args.kw) {
        if name == "is_valid" {
            is_valid = v;
        }
    }
    obj.set("is_valid", is_valid);
    let (start, end) = match std::mem::take(&mut args.pos).as_slice() {
        [a] => match Interval::read(a) {
            Some(i) => (i.start, i.end),
            None => (float(a), float(a)),
        },
        [a, b] => {
            if dispatch::binary("<", a, b).truthy() {
                (float(a), float(b))
            } else {
                (float(b), float(a))
            }
        }
        _ => raise(
            ErrorKind::ValueError,
            "interval takes a maximum of two float values as arguments",
        ),
    };
    obj.set("start", start.0);
    obj.set("end", end.0);
}

fn interval_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        init(obj, args);
        return Some(Obj::None);
    }
    let this = Interval::of(obj);
    match name {
        "__repr__" | "__str__" => {
            let form = |x: &V| match x.0 {
                Obj::Float(f) if f.is_nan() => "nan".to_string(),
                Obj::Float(f) => format!("{f:.6}"),
                _ => not_ported("an interval of other numbers than floats"),
            };
            let (a, b) = (form(&this.start), form(&this.end));
            return Some(Obj::str(&if name == "__repr__" {
                format!("interval({a}, {b})")
            } else {
                format!("[{a}, {b}]")
            }));
        }
        "__neg__" => return Some(this.neg().obj()),
        "__lt__" | "__gt__" | "__eq__" | "__ne__" | "__le__" | "__ge__" | "__add__"
        | "__radd__" | "__sub__" | "__rsub__" | "__mul__" | "__rmul__" | "__truediv__"
        | "__rtruediv__" | "__pow__" | "__rpow__" | "__contains__" => {}
        _ => return None,
    }
    let [other] = args.bind(["other"], 1);
    let other = other.expect("required");
    Some(match Interval::read(&other) {
        Some(o) => with_interval(name, &this, &o),
        None if is_number(&other) => with_number(name, &this, &V(other)),
        None => match name {
            // (__ge__ of anything else ends without an answer)
            "__ge__" => Obj::None,
            "__contains__" => {
                let edge = |n: &str| V(dispatch::attribute(&other, n));
                Obj::Bool(
                    compare("<=", &this.start, &edge("start"))
                        && compare("<=", &edge("end"), &this.end),
                )
            }
            _ => protocol::not_implemented(),
        },
    })
}

fn with_interval(name: &str, this: &Interval, o: &Interval) -> Obj {
    let valid = || this.valid_with(o);
    let equal = || compare("==", &this.start, &o.start) && compare("==", &this.end, &o.end);
    let unequal = || this.less(o).map(|_| true);
    match name {
        "__lt__" => membership(this.less(o), valid()),
        "__gt__" => membership(o.less(this), valid()),
        "__le__" => membership(this.less_equal(o), valid()),
        "__ge__" => membership(o.less_equal(this), valid()),
        "__eq__" if equal() => membership(Some(true), valid()),
        "__eq__" => membership(fuzzy_not(unequal()), valid()),
        "__ne__" if equal() => membership(Some(false), valid()),
        "__ne__" => membership(unequal(), valid()),
        "__add__" | "__radd__" => Interval::with(
            &this.start + &o.start,
            &this.end + &o.end,
            of_fuzzy(valid()),
        )
        .obj(),
        "__sub__" | "__rsub__" => {
            let (a, b) = if name == "__sub__" {
                (this, o)
            } else {
                (o, this)
            };
            Interval::with(&a.start - &b.end, &a.end - &b.start, of_fuzzy(valid())).obj()
        }
        "__mul__" | "__rmul__" => this.mul(o).obj(),
        "__truediv__" => this.div(o).obj(),
        "__rtruediv__" => o.div(this).obj(),
        "__contains__" => {
            Obj::Bool(compare("<=", &this.start, &o.start) && compare("<=", &o.end, &this.end))
        }
        "__pow__" if !this.is_valid.truthy() => this.clone().obj(),
        "__rpow__" if !o.is_valid.truthy() => o.clone().obj(),
        _ => not_ported("exp and log of an interval (NumPy's)"),
    }
}

fn with_number(name: &str, this: &Interval, x: &V) -> Obj {
    let (start, end) = (&this.start, &this.end);
    // the first value where `yes` or else `no` holds
    let either = |yes: bool, no: bool| {
        let v = if yes {
            Some(true)
        } else if no {
            Some(false)
        } else {
            None
        };
        membership(v, fuzzy(&this.is_valid))
    };
    let equal = || compare("==", start, x) && compare("==", end, x);
    let with = |a: V, b: V| Interval::with(a, b, this.is_valid.clone()).obj();
    match name {
        "__lt__" => either(compare("<", end, x), compare(">", start, x)),
        "__gt__" => either(compare(">", start, x), compare("<", end, x)),
        "__le__" => either(compare("<=", end, x), compare(">", start, x)),
        "__ge__" => either(compare(">=", start, x), compare("<", end, x)),
        "__eq__" => either(equal(), !this.contains(x)),
        "__ne__" if equal() => either(false, true),
        "__ne__" => either(!this.contains(x), false),
        "__add__" | "__radd__" => with(start + x, end + x),
        "__sub__" => with(start - x, end - x),
        "__rsub__" => with(x - end, x - start),
        "__mul__" | "__rmul__" => with(start * x, end * x),
        "__truediv__" => if !this.is_valid.truthy() {
            Interval::line(this.is_valid.clone())
        } else if compare("==", x, &V::int(0)) {
            Interval::line(Obj::Bool(false))
        } else {
            Interval::new(start / x, end / x)
        }
        .obj(),
        "__rtruediv__" => Interval::new(x.clone(), x.clone()).div(this).obj(),
        "__contains__" => Obj::Bool(this.contains(x)),
        "__pow__" => this.pow(&x.0).obj(),
        _ => rpow(this, x).obj(),
    }
}

/// `x**self`.
fn rpow(this: &Interval, x: &V) -> Interval {
    if !this.is_valid.truthy() {
        return this.clone();
    }
    if !compare("<", x, &V::int(0)) {
        return Interval::new(power(x, &this.start.0), power(x, &this.end.0));
    }
    if compare(">", &this.width(), &V::int(0)) || parities(&this.start.0).1 {
        return Interval::line(Obj::Bool(false));
    }
    let start = power(&abs(x), &this.start.0).neg();
    Interval::new(start.clone(), start)
}
