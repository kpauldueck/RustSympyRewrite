//! `sympy.physics.vector.dyadic`: [`DYADIC`], a list of `(measure number,
//! unit vector, unit vector)`.

use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, class, f, v};

use crate::printing::obj_from_py;
use crate::printing::pretty::PrettyPrinter;

use super::functions::{express, time_derivative};
use super::text;
use super::vector;

pub(crate) const DYADIC: &str = "sympy.physics.vector.dyadic.Dyadic";

/// An item of `Dyadic.args`.
pub(crate) type Part = (V, V, V);

/// `isinstance(o, Dyadic)`.
pub(crate) fn is_dyadic(o: &Obj) -> bool {
    isinstance(o, DYADIC)
}

fn check_dyadic(o: &Obj) {
    if !is_dyadic(o) {
        type_error("A Dyadic must be supplied");
    }
}

/// `dyadic.args`.
pub(crate) fn parts(o: &Obj) -> Vec<Part> {
    let args = V(o.attr("args")).items();
    args.iter().map(|p| (p.at(0), p.at(1), p.at(2))).collect()
}

/// `Dyadic(parts)`.
pub(crate) fn dyadic(parts: Vec<Part>) -> V {
    let o = Inst::bare(DYADIC);
    init(&o, parts);
    V(Obj::Inst(o))
}

/// `Dyadic(0)`.
pub(crate) fn zero() -> V {
    dyadic(vec![])
}

/// `Dyadic.__init__`: adds the parts whose unit vectors print the same.
fn init(o: &Rc<Inst>, parts: Vec<Part>) {
    let mut out: Vec<(Part, [String; 2])> = vec![];
    for part in parts {
        let names = [part.1.str(), part.2.str()];
        match out.iter_mut().find(|(_, n)| *n == names) {
            Some((old, _)) => *old = (&old.0 + &part.0, part.1, part.2),
            None => out.push((part, names)),
        }
    }
    let args = out
        .into_iter()
        .map(|(part, _)| part)
        .filter(|(a, b, c)| !(*a == 0 || *b == 0 || *c == 0))
        .map(|(a, b, c)| Obj::tuple(vec![a.0, b.0, c.0]));
    o.set("args", Obj::list(args.collect()));
}

/// `sum(dyadics, Dyadic(0))`.
fn sum(dyadics: impl IntoIterator<Item = V>) -> V {
    dyadics.into_iter().fold(zero(), |ol, d| add(&ol.0, &d.0))
}

/// Each part's number changed and all added up again.
fn map_sum(o: &Obj, change: impl Fn(&V) -> V) -> V {
    let one = |(a, b, c): Part| dyadic(vec![(change(&a), b, c)]);
    sum(parts(o).into_iter().map(one))
}

fn add(a: &Obj, b: &Obj) -> V {
    check_dyadic(b);
    let mut all = parts(a);
    all.extend(parts(b));
    dyadic(all)
}

/// Each part's number changed.
fn map(o: &Obj, change: impl Fn(&V) -> V) -> V {
    let one = |(a, b, c): Part| (change(&a), b, c);
    dyadic(parts(o).into_iter().map(one).collect())
}

fn mul(a: &Obj, scalar: &Obj) -> V {
    let scalar = V(sympify(scalar));
    map(a, |x| &scalar * x)
}

/// `a.dot(b)`.
fn dot(a: &Obj, b: &Obj) -> V {
    if is_dyadic(b) {
        let others = parts(b);
        let mut ol = zero();
        for d in parts(a) {
            for d2 in &others {
                let number = &d.0 * &d2.0 * vector::dot(&d.2.0, &d2.1.0);
                ol = ol + number * vector::outer(&d.1.0, &d2.2.0);
            }
        }
        return ol;
    }
    vector::check_vector(b);
    parts(a).iter().fold(vector::zero(), |ol, d| {
        ol + &d.0 * &d.1 * vector::dot(&d.2.0, b)
    })
}

/// `a.cross(b)`.
fn cross(a: &Obj, b: &Obj) -> V {
    vector::check_vector(b);
    parts(a).iter().fold(zero(), |ol, d| {
        ol + &d.0 * vector::outer(&d.1.0, &vector::cross(&d.2.0, b).0)
    })
}

/// `a == b`.
fn eq(a: &Obj, b: &Obj) -> bool {
    if v(b) == 0 {
        return parts(a).is_empty();
    }
    check_dyadic(b);
    // (sets of tuples: the hash of a Vector is that of its args, so two that
    // are equal only when expressed in one frame differ)
    let (a, b) = (parts(a), parts(b));
    let same_vector = |a: &V, b: &V| {
        let (a, b) = (vector::parts(&a.0), vector::parts(&b.0));
        a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| x.0 == y.0 && x.1 == y.1)
    };
    let same =
        |x: &Part, y: &Part| x.0 == y.0 && same_vector(&x.1, &y.1) && same_vector(&x.2, &y.2);
    let within = |a: &[Part], b: &[Part]| a.iter().all(|x| b.iter().any(|y| same(x, y)));
    within(&a, &b) && within(&b, &a)
}

/// `self.to_matrix(frame, second_frame)`.
fn to_matrix(o: &Obj, frame: &Obj, second: &Obj) -> V {
    let columns = v(second).items();
    let mut numbers = vec![];
    for i in v(frame).items() {
        let row = vector::dot(&i.0, o);
        numbers.extend(columns.iter().map(|j| vector::dot(&row.0, &j.0)));
    }
    f("ImmutableMatrix", args![numbers]).m("reshape", args![3, 3])
}

/// `dyadic.applyfunc(f)`.
pub(crate) fn applyfunc(o: &Obj, f: &dyn Fn(&V) -> V) -> V {
    let one = |(a, b, c): &Part| f(a) * vector::outer(&b.0, &c.0);
    parts(o).iter().fold(zero(), |out, p| out + one(p))
}

/// [`applyfunc`] for a function of an expression.
pub(crate) fn map_exprs(o: &Obj, f: &dyn Fn(&Expr) -> Expr) -> V {
    applyfunc(o, &|x| v(f(&x.expr())))
}

pub(crate) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let o = &Obj::Inst(obj.clone());
    match name {
        "doit" | "subs" => {
            let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            if name == "doit" && !pos.is_empty() {
                type_error("doit() takes 1 positional argument");
            }
            let of = |m: &V| V(dispatch::method(&m.0, name, pos.clone(), kw.clone()));
            return Some(map_sum(o, of).0);
        }
        _ => {}
    }
    let mut one = |name: &str| {
        let [x] = args.bind([name], 1);
        x.expect("required")
    };
    let out = match name {
        "__init__" => {
            let inlist = v(one("inlist"));
            let items = if inlist == 0 { vec![] } else { inlist.items() };
            init(
                obj,
                items.iter().map(|p| (p.at(0), p.at(1), p.at(2))).collect(),
            );
            if let Obj::List(l) = &inlist.0 {
                // (Python takes the items out of the caller's list)
                l.borrow_mut().clear();
            }
            v(Obj::None)
        }
        "__add__" | "__radd__" => add(o, &one("other")),
        "__sub__" => add(o, &(v(one("other")) * -1).0),
        "__rsub__" => add(&mul(o, &int(-1)).0, &one("other")),
        "__mul__" | "__rmul__" => mul(o, &one("other")),
        "__truediv__" => mul(o, &(1 / v(one("other"))).0),
        "__neg__" => mul(o, &int(-1)),
        "__eq__" => v(eq(o, &one("other"))),
        "__ne__" => v(!eq(o, &one("other"))),
        "dot" | "__and__" => dot(o, &one("other")),
        "cross" | "__xor__" => cross(o, &one("other")),
        "express" => {
            let [frame1, frame2] = args.bind(["frame1", "frame2"], 1);
            express(o, &frame1.expect("required"), frame2.as_ref(), false)
        }
        "to_matrix" => {
            let [frame, second] = args.bind(["reference_frame", "second_reference_frame"], 1);
            let frame = frame.expect("required");
            let second = second.filter(|x| !matches!(x, Obj::None));
            to_matrix(o, &frame, second.as_ref().unwrap_or(&frame))
        }
        "dt" => time_derivative(o, &one("frame"), &int(1)),
        "simplify" => map_sum(o, |a| a.m("simplify", vec![])),
        "applyfunc" => {
            let func = one("f");
            vector::check_callable(&func);
            applyfunc(o, &|a| V(dispatch::call(&func, args![a], vec![])))
        }
        "_eval_evalf" => {
            if parts(o).is_empty() {
                return Some(o.clone());
            }
            let dps = super::dps(&one("prec"));
            map(o, |a| a.mk("evalf", vec![], vec![("n", int(dps))]))
        }
        "xreplace" => {
            let rule = one("rule");
            map(o, |a| a.m("xreplace", args![rule]))
        }
        "_sympystr" => {
            let printer = V(one("printer"));
            v(sympystr(o, &|x| printer.m("_print", args![x]).str()))
        }
        "_latex" => {
            let printer = V(one("printer"));
            v(latex(o, &|x| printer.m("_print", args![x]).str()))
        }
        _ => return None,
    };
    Some(out.0)
}

/// The functions of the module.
pub(crate) fn function(name: &str, args: &mut Args) -> Option<Obj> {
    if name != "_check_dyadic" {
        return None;
    }
    let [other] = args.bind(["other"], 1);
    let other = other.expect("required");
    check_dyadic(&other);
    Some(other)
}

pub(crate) fn property(name: &str) -> Option<Obj> {
    (name == "func").then(|| class(DYADIC).0)
}

/// `self._sympystr(printer)`, `print` being the printer's `_print`.
pub(crate) fn sympystr(o: &Obj, print: &dyn Fn(&Obj) -> String) -> String {
    let ar = parts(o);
    if ar.is_empty() {
        return print(&int(0));
    }
    let mut out = String::new();
    for (a, b, c) in &ar {
        let pair = format!("({}|{})", print(&b.0), print(&c.0));
        text::term(&mut out, a, &pair, "*", print);
    }
    text::without_plus(out)
}

/// `self._latex(printer)`.
pub(crate) fn latex(o: &Obj, print: &dyn Fn(&Obj) -> String) -> String {
    let ar = parts(o);
    if ar.is_empty() {
        return "0".to_string();
    }
    let mut out = String::new();
    for (a, b, c) in &ar {
        let pair = format!(r"{}\otimes {}", print(&b.0), print(&c.0));
        text::term(&mut out, a, &pair, "", print);
    }
    text::without_plus(out)
}

/// `self._pretty(printer).render()`.
pub(crate) fn render(o: &Obj, printer: &PrettyPrinter) -> String {
    let ar = parts(o);
    if ar.is_empty() {
        return "0".to_string();
    }
    let bar = if printer.unicode() { "\u{2297}" } else { "|" };
    let doprint = |x: &V| printer.doprint(&obj_from_py(&x.0));
    let mut out = String::new();
    for (a, b, c) in &ar {
        let pair = format!("{}{bar}{}", doprint(b), doprint(c));
        text::term(&mut out, a, &pair, " ", &|x| match x {
            // (`term` adds the parentheses, as tall as one line)
            Obj::Expr(e) if e.is_Add() => {
                let sum = printer.print(e);
                match sum.height() {
                    1 => sum.text(),
                    _ => not_ported("Dyadic._pretty: a sum of several lines"),
                }
            }
            x => doprint(&v(x)),
        });
    }
    text::without_plus(out)
}
