//! `sympy.physics.vector.vector`: [`VECTOR`], a list of `(measure numbers,
//! frame)`.
//!
//! `Vector.simp` is always `False` here: nothing in SymPy sets it.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::matrices::operators::{Operand, binary_operands};
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::matobj::{matrix as given, matrix, wrap};
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::functions::find_dynamicsymbols;
use crate::physics::pyval::{V, args, class, dict, f, tup, v};

use crate::printing::obj_from_py;
use crate::printing::pretty::PrettyPrinter;
use crate::printing::stringpict::Pict;

use super::dyadic::{self, DYADIC};
use super::functions::{check_frame, express, time_derivative};
use super::text;

pub(crate) const VECTOR: &str = "sympy.physics.vector.vector.Vector";

/// `(measure numbers, frame)`, an item of `Vector.args`.
pub(crate) type Part = (V, V);

/// `isinstance(o, Vector)`.
pub(crate) fn is_vector(o: &Obj) -> bool {
    isinstance(o, VECTOR)
}

/// `_check_vector(other)`.
pub(crate) fn check_vector(o: &Obj) {
    if !is_vector(o) {
        type_error("A Vector must be supplied");
    }
}

/// `vector.args`.
pub(crate) fn parts(o: &Obj) -> Vec<Part> {
    // (straight from the object: no class has another `args`)
    let args = V(match o {
        Obj::Inst(i) if i.is(VECTOR) => i.attr("args"),
        o => o.attr("args"),
    });
    if let Obj::List(l) = &args.0 {
        let part = |p: &Obj| match p {
            Obj::Tuple(t) => (V(t[0].clone()), V(t[1].clone())),
            p => (v(p.clone()).at(0), v(p.clone()).at(1)),
        };
        return l.borrow().iter().map(part).collect();
    }
    args.items().iter().map(|p| (p.at(0), p.at(1))).collect()
}

/// Whether `vector.args == []`.
fn is_empty(o: &Obj) -> bool {
    !o.attr("args").truthy()
}

/// `Vector(parts)` for a list: the parts in one frame are added.
pub(crate) fn vector(parts: Vec<Part>) -> V {
    let o = Inst::bare(VECTOR);
    init_list(&o, parts);
    V(Obj::Inst(o))
}

/// `Vector(0)`.
pub(crate) fn zero() -> V {
    vector(vec![])
}

fn init_list(o: &Rc<Inst>, parts: Vec<Part>) {
    let mut d: Vec<Part> = vec![];
    for (numbers, frame) in parts {
        match d.iter_mut().find(|(_, k)| *k == frame) {
            Some(slot) => slot.0 = &slot.0 + &numbers,
            None => d.push((numbers, frame)),
        }
    }
    init_dict(o, d);
}

/// Sets `args` from the items of a dict `{frame: numbers}`.
fn init_dict(o: &Rc<Inst>, d: Vec<Part>) {
    let args = d
        .into_iter()
        .filter(|(numbers, _)| !is_zero_column(numbers))
        .map(|(numbers, frame)| Obj::tuple(vec![numbers.0, frame.0]));
    o.set("args", Obj::list(args.collect()));
}

/// `v == Matrix([0, 0, 0])`.
fn is_zero_column(numbers: &V) -> bool {
    let known = matrix(&numbers.0).and_then(|m| {
        let flat = m.flat();
        if (m.rows(), m.cols()) != (3, 1) || flat.iter().any(|e| !e.is_Number()) {
            return Some(false);
        }
        flat.iter().all(|e| e.is_cls(C::Zero)).then_some(true)
    });
    // (a Float 0 may count as 0: that is for the matrices to say)
    known.unwrap_or_else(|| *numbers == f("ImmutableMatrix", args![vec![0i64, 0, 0]]))
}

/// `Vector.__init__(inlist)`.
fn init(o: &Rc<Inst>, inlist: &Obj) {
    let inlist = v(inlist);
    if let Obj::Dict(_) = &inlist.0 {
        return init_dict(o, inlist.pairs().into_iter().map(|(k, x)| (x, k)).collect());
    }
    if inlist == 0 {
        return init_list(o, vec![]);
    }
    let items = inlist.items();
    init_list(o, items.iter().map(|i| (i.at(0), i.at(1))).collect());
}

/// `Vector({frame: change(numbers) for numbers, frame in self.args})`.
fn map_numbers(o: &Obj, change: impl Fn(&V) -> V) -> V {
    vector(
        parts(o)
            .iter()
            .map(|(m, k)| (change(m), k.clone()))
            .collect(),
    )
}

/// `m.applyfunc(f)`.
fn matrix_applyfunc(m: &V, f: &dyn Fn(&Expr) -> Expr) -> V {
    match matrix(&m.0) {
        Some(m) => V(wrap(m.applyfunc(&mut |e| f(e)))),
        None => crate::error::not_ported("a Vector without a matrix"),
    }
}

/// `vector.applyfunc(f)`.
pub(crate) fn applyfunc(o: &Obj, f: &dyn Fn(&Expr) -> Expr) -> V {
    map_numbers(o, |m| matrix_applyfunc(m, f))
}

/// `a + b`.
fn add(a: &Obj, b: &Obj) -> V {
    if v(b) == 0 {
        return v(a);
    }
    check_vector(b);
    let mut all = parts(a);
    all.extend(parts(b));
    vector(all)
}

/// `a * scalar`.
fn mul(a: &Obj, scalar: &Obj) -> V {
    let scalar = V(sympify(scalar));
    map_numbers(a, |m| &scalar * m)
}

/// `a == b`.
fn eq(a: &Obj, b: &Obj) -> bool {
    let zero = zero();
    let b = if v(b) == 0 { &zero.0 } else { b };
    if !is_vector(b) {
        return false;
    }
    match (is_empty(a), is_empty(b)) {
        (true, true) => return true,
        (false, false) => {}
        _ => return false,
    }
    let frame = &parts(a)[0].1;
    let difference = add(a, &mul(b, &int(-1)).0).0;
    let same = |axis: &V| f("expand", vec![dot_vectors(&difference, &axis.0).0]) == 0;
    frame.items().iter().all(same)
}

/// `(m2.T * f2.dcm(f1) * m1)[0]`.
fn dot_numbers((m2, f2): (&V, &V), (m1, f1): (&V, &V)) -> V {
    let turn = super::frame::dcm_of(f2, f1);
    let (Some(a), Some(d), Some(b)) = (given(&m2.0), given(&turn.0), given(&m1.0)) else {
        return (m2.attr("T") * turn * m1).at(0);
    };
    let times = |x: Mat, y: Mat| {
        let (x, y) = (Operand::Mat(x), Operand::Mat(y));
        match binary_operands("mul", &x, &y) {
            Operand::Mat(m) => m,
            Operand::Expr(_) => unreachable!("a product of matrices"),
        }
    };
    let row = a.transpose();
    // (one turn that changes nothing; `0*oo` would)
    let zero = s::zero();
    let plain = |e: Expr| crate::ops::mul(&zero, &e) == zero;
    let same = row.cls == d.cls && row.cols() == 3 && d.is_identity();
    let turned = if same && (0..3).all(|i| plain(row.get(0, i))) {
        row
    } else {
        times(row, d)
    };
    v(times(turned, b).nth(0))
}

/// `a.dot(b)` for two Vectors.
fn dot_vectors(a: &Obj, b: &Obj) -> V {
    let mut out = v(s::zero());
    let others = parts(b);
    for (m1, f1) in parts(a) {
        for (m2, f2) in &others {
            out = out + dot_numbers((m2, f2), (&m1, &f1));
        }
    }
    out
}

/// `a.dot(b)`.
pub(crate) fn dot(a: &Obj, b: &Obj) -> V {
    if isinstance(b, DYADIC) {
        return dyadic::parts(b).iter().fold(zero(), |ol, d| {
            ol + &d.0 * &d.2 * V(d.1.0.call_method("dot", vec![a.clone()]))
        });
    }
    check_vector(b);
    dot_vectors(a, b)
}

/// `a.cross(b)`.
pub(crate) fn cross(a: &Obj, b: &Obj) -> V {
    if isinstance(b, DYADIC) {
        return dyadic::parts(b).iter().fold(dyadic::zero(), |ol, d| {
            ol + &d.0 * outer(&cross(a, &d.1.0).0, &d.2.0)
        });
    }
    check_vector(b);
    let mut outlist = vec![];
    for part in parts(b) {
        let axes = ["x", "y", "z"].map(|n| part.1.attr(n));
        let one = vector(vec![part]);
        let [a0, a1, a2] = &axes;
        let [b0, b1, b2] = &axes.each_ref().map(|t| dot(a, &t.0));
        let [c0, c1, c2] = &axes.each_ref().map(|t| dot(&one.0, &t.0));
        // _det
        let det = a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) + a2 * (b0 * c1 - b1 * c0);
        outlist.extend(parts(&det.0));
    }
    vector(outlist)
}

/// `a.outer(b)`.
pub(crate) fn outer(a: &Obj, b: &Obj) -> V {
    check_vector(b);
    let mut ol = dyadic::zero();
    let others = parts(b);
    for (m1, f1) in parts(a) {
        for (m2, f2) in &others {
            for (i, x) in ["x", "y", "z"].into_iter().enumerate() {
                for (j, y) in ["x", "y", "z"].into_iter().enumerate() {
                    let number = m1.at(i as i64) * m2.at(j as i64);
                    ol = ol + dyadic::dyadic(vec![(number, f1.attr(x), f2.attr(y))]);
                }
            }
        }
    }
    ol
}

/// `self.diff(var, frame, var_in_dcm)`.
fn diff(o: &Obj, var: &Obj, frame: &Obj, var_in_dcm: bool) -> V {
    check_frame(frame);
    let (var, frame) = (V(sympify(var)), v(frame));
    let mut inlist = vec![];
    for (numbers, component_frame) in parts(o) {
        if component_frame == frame {
            inlist.push((numbers.m("diff", args![var]), frame.clone()));
        } else if !var_in_dcm
            || frame.m("dcm", args![component_frame]).m("diff", args![var])
                == f("zeros", args![3, 3])
        {
            inlist.push((numbers.m("diff", args![var]), component_frame));
        } else {
            let part = vector(vec![(numbers, component_frame)]);
            let reexp = express(&part.0, &frame.0, None, false);
            let Some((numbers, _)) = parts(&reexp.0).into_iter().next() else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            let deriv = numbers.m("diff", args![var]);
            inlist.extend(parts(&vector(vec![(deriv, frame.clone())]).0));
        }
    }
    vector(inlist)
}

/// `self.to_matrix(reference_frame)`.
pub(crate) fn to_matrix(o: &Obj, frame: &Obj) -> V {
    let numbers: Vec<V> = v(frame).items().iter().map(|u| dot(o, &u.0)).collect();
    f("ImmutableMatrix", args![numbers]).m("reshape", args![3, 1])
}

fn magnitude(o: &Obj) -> V {
    f("sqrt", vec![dot(o, o).0])
}

/// `self / other`.
fn div(o: &Obj, other: &Obj) -> V {
    mul(o, &(v(s::one()) / other).0)
}

fn normalize(o: &Obj) -> V {
    div(&vector(parts(o)).0, &magnitude(o).0)
}

/// `callable(f)`, else a `TypeError`.
pub(crate) fn check_callable(f: &Obj) {
    if !f.callable() {
        type_error("`f` must be callable.");
    }
}

pub(crate) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let o = &Obj::Inst(obj.clone());
    // the methods that hand their arguments on
    match name {
        "doit" | "subs" => {
            let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            if name == "doit" && !pos.is_empty() {
                type_error("doit() takes 1 positional argument");
            }
            let of = |m: &V| V(dispatch::method(&m.0, name, pos.clone(), kw.clone()));
            return Some(map_numbers(o, of).0);
        }
        _ => {}
    }
    let mut one = |name: &str| {
        let [x] = args.bind([name], 1);
        x.expect("required")
    };
    let out = match name {
        "__init__" => {
            init(obj, &one("inlist"));
            v(Obj::None)
        }
        "__add__" | "__radd__" => add(o, &one("other")),
        "__sub__" => add(o, &(v(one("other")) * -1).0),
        "__rsub__" => add(&mul(o, &int(-1)).0, &one("other")),
        "__mul__" | "__rmul__" => mul(o, &one("other")),
        "__truediv__" => div(o, &one("other")),
        "__neg__" => mul(o, &int(-1)),
        "__eq__" => v(eq(o, &one("other"))),
        "dot" | "__and__" | "__rand__" => dot(o, &one("other")),
        "cross" | "__xor__" => cross(o, &one("other")),
        "outer" | "__or__" => outer(o, &one("other")),
        "separate" => {
            let one = |(m, k): Part| (k.clone(), vector(vec![(m, k)]));
            dict(parts(o).into_iter().map(one))
        }
        "diff" => {
            let [var, frame, var_in_dcm] = args.bind(["var", "frame", "var_in_dcm"], 2);
            let (var, frame) = (var.expect("required"), frame.expect("required"));
            diff(o, &var, &frame, var_in_dcm.is_none_or(|x| x.truthy()))
        }
        "express" => {
            let [frame, variables] = args.bind(["otherframe", "variables"], 1);
            let variables = variables.is_some_and(|x| x.truthy());
            express(o, &frame.expect("required"), None, variables)
        }
        "to_matrix" => to_matrix(o, &one("reference_frame")),
        "dt" => time_derivative(o, &one("otherframe"), &int(1)),
        "simplify" => map_numbers(o, |m| f("simplify", args![m])),
        "magnitude" => magnitude(o),
        "normalize" => normalize(o),
        "applyfunc" => {
            let func = one("f");
            check_callable(&func);
            map_numbers(o, |m| m.m("applyfunc", args![func]))
        }
        "angle_between" => {
            let (vec1, vec2) = (normalize(o), v(one("vec")).m("normalize", vec![]));
            f("acos", vec![dot(&vec1.0, &vec2.0).0])
        }
        "free_symbols" => to_matrix(o, &one("reference_frame")).attr("free_symbols"),
        "free_dynamicsymbols" => v(find_dynamicsymbols(o, None, Some(&one("reference_frame")))),
        "_eval_evalf" => {
            if is_empty(o) {
                return Some(o.clone());
            }
            let dps = super::dps(&one("prec"));
            map_numbers(o, |m| m.mk("evalf", vec![], vec![("n", int(dps))]))
        }
        "xreplace" => {
            let rule = one("rule");
            map_numbers(o, |m| m.m("xreplace", args![rule]))
        }
        "_sympystr" => {
            let [printer, order] = args.bind(["printer", "order"], 1);
            let printer = V(printer.expect("required"));
            let print = |x: &Obj| printer.m("_print", args![x]).str();
            v(sympystr(o, &print, order.is_none_or(|x| x.truthy())))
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
    if name != "_check_vector" {
        return None;
    }
    let [other] = args.bind(["other"], 1);
    let other = other.expect("required");
    check_vector(&other);
    Some(other)
}

pub(crate) fn property(name: &str) -> Option<Obj> {
    (name == "func").then(|| class(VECTOR).0)
}

// ---------------------------------------------------------------------------
// printing

/// One term `sign coefficient symbol` for each measure number that is not 0.
fn terms(parts: &[Part], names: &str, times: &str, print: &dyn Fn(&Obj) -> String) -> String {
    let mut out = String::new();
    for (numbers, frame) in parts {
        let names = frame.attr(names).items();
        for (j, name) in names.iter().enumerate().take(3) {
            text::term(&mut out, &numbers.at(j as i64), &name.str(), times, print);
        }
    }
    text::without_plus(out)
}

/// `self._sympystr(printer, order)`, `print` being the printer's `_print`.
pub(crate) fn sympystr(o: &Obj, print: &dyn Fn(&Obj) -> String, order: bool) -> String {
    let mut ar = parts(o);
    if order && ar.len() != 1 {
        if ar.is_empty() {
            return print(&int(0));
        }
        let index = |p: &Part| tup(vec![p.1.attr("index").0, p.0.0.clone(), p.1.0.clone()]);
        let sorted = crate::physics::pyval::sorted_by(ar.iter().map(index).collect(), |p| p.at(0));
        ar = sorted.iter().map(|p| (p.at(1), p.at(2))).collect();
    }
    terms(&ar, "str_vecs", "*", print)
}

/// `self._latex(printer)`.
pub(crate) fn latex(o: &Obj, print: &dyn Fn(&Obj) -> String) -> String {
    let ar = parts(o);
    if ar.is_empty() {
        return "0".to_string();
    }
    terms(&ar, "latex_vecs", "", print)
}

/// `self._pretty(printer)`.
pub(crate) fn pretty(o: &Obj, printer: &PrettyPrinter) -> Pict {
    let sym = printer.sym;
    let mut terms = vec![];
    for (numbers, frame) in parts(o) {
        let names = frame.attr("pretty_vecs").items();
        for (i, name) in names.iter().enumerate().take(3) {
            let number = numbers.at(i as i64);
            let name = Pict::from(name.str());
            if number == 0 {
                continue;
            }
            terms.push(if number == 1 {
                name
            } else if number == -1 {
                Pict::mul(sym, vec![Pict::from("-1"), name])
            } else {
                // juxtapose
                let mut pa = printer.print_obj(&obj_from_py(&number.0));
                if number.attr("is_Add").truthy() {
                    pa = pa.parens(sym);
                }
                pa.right(" ").right(name)
            });
        }
    }
    match terms.is_empty() {
        true => Pict::from("0"),
        false => Pict::add(sym, terms),
    }
}
