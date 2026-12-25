//! `sympy.physics.control.lti`: linear time invariant systems, and the ways
//! to connect them.
//!
//! The systems are `Basic` nodes. SymPy keeps whether a connection holds a
//! `StateSpace` in attributes of the class that the constructors change;
//! here [`is_ss`] reads it off the args.

use crate::error::{ErrorKind, needs_set_order, not_ported, raise};
use crate::expr::{AttrValue, Expr};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, type_name};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, fk, or, strict, sum, sympify, v};

pub(super) const PATH: &str = "sympy.physics.control.lti.";

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn type_error(msg: &str) -> ! {
    raise(ErrorKind::TypeError, msg)
}

fn shape_error(msg: &str) -> ! {
    raise(ErrorKind::ShapeError, msg)
}

const ONE_VARIABLE: &str = "All the transfer functions should use the same complex variable \
     of the Laplace transform.";

// ---------------------------------------------------------------------------
// classes

fn cls(x: &V) -> Option<C> {
    match &x.0 {
        Obj::Expr(e) => Some(e.cls()),
        _ => None,
    }
}

/// `isinstance(x, classes)`.
fn is(x: &V, classes: &[C]) -> bool {
    cls(x).is_some_and(|c| classes.contains(&c))
}

const TF: [C; 2] = [C::TransferFunction, C::PIDController];

fn is_tf(x: &V) -> bool {
    is(x, &TF)
}

/// `isinstance(x, SISOLinearTimeInvariant)`.
pub(super) fn is_siso_class(x: &V) -> bool {
    is_tf(x) || is(x, &[C::Series, C::Parallel, C::Feedback])
}

const MIMO: [C; 4] = [
    C::MIMOSeries,
    C::MIMOParallel,
    C::MIMOFeedback,
    C::TransferFunctionMatrix,
];

pub(super) fn is_system(c: C) -> bool {
    MIMO.contains(&c)
        || TF.contains(&c)
        || matches!(c, C::Series | C::Parallel | C::Feedback | C::StateSpace)
}

/// `x.is_StateSpace_object`.
fn is_ss_expr(e: &Expr) -> bool {
    match e.cls() {
        C::StateSpace => true,
        C::Series
        | C::Parallel
        | C::MIMOSeries
        | C::MIMOParallel
        | C::Feedback
        | C::MIMOFeedback => e.args().iter().any(is_ss_expr),
        _ => false,
    }
}

fn is_ss(x: &V) -> bool {
    matches!(&x.0, Obj::Expr(e) if is_ss_expr(e))
}

fn class(name: &str) -> Obj {
    crate::parsing::dispatch::object(&format!("{PATH}{name}"), true)
}

fn node(c: C, args: Vec<V>) -> V {
    v(crate::construct::raw(c, args.iter().map(V::expr).collect()))
}

/// `list(e.args)`.
fn list(e: &Expr) -> Vec<V> {
    e.args().iter().map(v).collect()
}

fn list_of(x: &V) -> Vec<V> {
    list(&x.expr())
}

pub(super) fn var(x: &V) -> V {
    if matches!(&x.0, Obj::Expr(e) if e.is_cls(C::StateSpace)) {
        raise(
            ErrorKind::AttributeError,
            "'StateSpace' object has no attribute 'var'",
        );
    }
    x.attr("var")
}

fn size(x: &V, name: &str) -> i64 {
    match &x.attr(name).0 {
        Obj::Int(i) => i.as_i64().expect("a size"),
        Obj::Expr(e) if e.is_Integer() => e.p().as_i64().expect("a size"),
        o => not_ported(format!("{name} that is a {}", type_name(o))),
    }
}

fn int_of(x: &V) -> i64 {
    match &x.0 {
        Obj::Int(i) => i.as_i64().expect("a size"),
        Obj::Expr(e) if e.is_Integer() => e.p().as_i64().expect("a size"),
        o => not_ported(format!("a size that is a {}", type_name(o))),
    }
}

// ---------------------------------------------------------------------------
// constructors

/// `TransferFunction.__new__`.
fn tf(num: impl crate::physics::pyval::Py, den: impl crate::physics::pyval::Py, var: &V) -> V {
    new_tf(&num.py(), &den.py(), &var.0, C::TransferFunction, None)
}

fn new_tf(num: &Obj, den: &Obj, var: &Obj, class: C, pid: Option<[V; 4]>) -> V {
    let (num, den) = (strict(num).expr(), strict(den).expr());
    let var = match var {
        Obj::Expr(e) if e.is_a(Tag::Symbol) => e.clone(),
        _ => type_error("Variable input must be a Symbol."),
    };
    if den.is_a(Tag::Expr) && v(&den) == 0 {
        value_error("TransferFunction cannot have a zero denominator.");
    }
    let supported = |e: &Expr| {
        let kind = e.is_a(Tag::Expr)
            || TF.contains(&e.cls())
            || matches!(e.cls(), C::Series | C::Parallel);
        kind && e.has_a(Tag::Symbol) || e.is_a(Tag::Expr) && e.is_number()
    };
    if !supported(&num) || !supported(&den) {
        type_error("Unsupported type for numerator or denominator of TransferFunction.");
    }
    let args = vec![num, den, var];
    v(match pid {
        None => crate::construct::raw(class, args),
        Some(k) => {
            let attrs = ["_kp", "_ki", "_kd", "_tf"]
                .into_iter()
                .zip(k.iter().map(|k| AttrValue::Expr(k.expr())))
                .collect();
            Expr::make_with_attrs(class, args, attrs)
        }
    })
}

/// `PIDController.__new__`.
fn new_pid(mut a: Args) -> V {
    let [kp, ki, kd, tf, var] = a.bind(["kp", "ki", "kd", "tf", "var"], 0);
    let sym = |o: Option<Obj>, name: &str| V(or(o, crate::symbol::symbol(name)));
    let kp = strict(&sym(kp, "kp").0);
    let ki = strict(&sym(ki, "ki").0);
    let kd = strict(&sym(kd, "kd").0);
    let tf = strict(&or(tf, 0));
    let var = sym(var, "s");
    let num = &kp * &tf * var.pow(2) + &kp * &var + &ki * &tf * &var + &ki + &kd * var.pow(2);
    let den = &tf * var.pow(2) + &var;
    new_tf(
        &num.0,
        &den.0,
        &var.0,
        C::PIDController,
        Some([kp, ki, kd, tf]),
    )
}

/// `_flatten_args(args, cls)`.
fn flatten(args: Vec<V>, c: C) -> Vec<V> {
    args.into_iter()
        .flat_map(|a| if is(&a, &[c]) { list_of(&a) } else { vec![a] })
        .collect()
}

/// `LinearTimeInvariant._check_args(args)`.
fn check_args(args: &[V], siso: bool) {
    if args.is_empty() {
        value_error("At least 1 argument must be passed.");
    }
    if !args
        .iter()
        .all(|a| if siso { is_siso_class(a) } else { is(a, &MIMO) })
    {
        type_error("All arguments must be of the same type.");
    }
    let first = var(&args[0]);
    if args.iter().any(|a| var(a) != first) {
        value_error(ONE_VARIABLE);
    }
}

/// `Series(*args)`, `Parallel(*args)`, `MIMOSeries(*args)` and
/// `MIMOParallel(*args)`.
fn connect(c: C, args: Vec<V>) -> V {
    match c {
        C::Series => {
            let args = flatten(args, c);
            if args.iter().any(is_ss) {
                if size(&args[0], "num_inputs") != 1
                    || size(&args[args.len() - 1], "num_outputs") != 1
                {
                    value_error(
                        "To use Series connection for MIMO systems use MIMOSeries instead.",
                    );
                }
                check_chain(&args);
            } else {
                check_args(&args, true);
            }
            node(c, args)
        }
        C::MIMOSeries => {
            if args.iter().any(is_ss) {
                check_chain(&args);
            } else {
                check_args(&args, false);
                // _mat_mul_compatible
                if args
                    .windows(2)
                    .any(|w| size(&w[0], "num_outputs") != size(&w[1], "num_inputs"))
                {
                    value_error(
                        "Number of input signals do not match the number of output signals \
                         of adjacent systems for some args.",
                    );
                }
            }
            node(c, args)
        }
        C::Parallel => {
            let args = flatten(args, c);
            if args.iter().any(is_ss) {
                if !args.iter().all(|a| a.attr("is_SISO").truthy()) {
                    value_error(
                        "To use Parallel connection for MIMO systems use MIMOParallel instead.",
                    );
                }
            } else {
                check_args(&args, true);
            }
            node(c, args)
        }
        _ => {
            let args = flatten(args, c);
            let shape = |a: &V| (size(a, "num_outputs"), size(a, "num_inputs"));
            if args.iter().any(is_ss) {
                if args.iter().any(|a| shape(a) != shape(&args[0])) {
                    shape_error(
                        "Systems with incompatible inputs and outputs cannot be connected \
                         in MIMOParallel.",
                    );
                }
            } else {
                check_args(&args, false);
                if args.iter().any(|a| shape(a) != shape(&args[0])) {
                    type_error("Shape of all the args is not equal.");
                }
            }
            node(c, args)
        }
    }
}

fn check_chain(args: &[V]) {
    if args
        .windows(2)
        .any(|w| size(&w[1], "num_inputs") != size(&w[0], "num_outputs"))
    {
        value_error("Systems with incompatible inputs and outputs cannot be connected in series.");
    }
}

fn series(args: Vec<V>) -> V {
    connect(C::Series, args)
}

fn parallel(args: Vec<V>) -> V {
    connect(C::Parallel, args)
}

/// The constructor of a connection with its `evaluate` keyword.
fn new_connection(c: C, mut a: Args) -> V {
    let evaluate = a.take("evaluate").is_some_and(|e| e.truthy());
    a.no_more_keywords();
    let out = connect(c, a.pos.into_iter().map(V).collect());
    if evaluate { doit(&out) } else { out }
}

fn one_or_minus_one(sign: &Obj) {
    let sign = V(sign.clone());
    if !(sign == -1 || sign == 1) {
        value_error(
            "Unsupported type for feedback. `sign` arg should either be 1 (positive \
             feedback loop) or -1 (negative feedback loop).",
        );
    }
}

/// `Feedback(sys1, sys2, sign)`.
fn feedback(sys1: V, sys2: V, sign: &Obj) -> V {
    let sys2 = if sys2.truthy() {
        sys2
    } else {
        tf(1, 1, &var(&sys1))
    };
    let supported = |x: &V| is_tf(x) || is(x, &[C::Series, C::StateSpace, C::Feedback]);
    for (x, name) in [(&sys1, "sys1"), (&sys2, "sys2")] {
        if !supported(x) {
            type_error(&format!("Unsupported type for `{name}` in Feedback."));
        }
    }
    let one = |x: &V| size(x, "num_inputs") == 1 && size(x, "num_outputs") == 1;
    if !one(&sys1) || !one(&sys2) {
        value_error("To use Feedback connection for MIMO systems use MIMOFeedback instead.");
    }
    one_or_minus_one(sign);
    if !is_ss(&sys1) && !is_ss(&sys2) {
        let product = f("Mul", args![to_expr(&sys1), to_expr(&sys2)]);
        if simplifies_to(&product, sign) {
            value_error("The equivalent system will have zero denominator.");
        }
        if var(&sys1) != var(&sys2) {
            value_error("Both `sys1` and `sys2` should be using the same complex variable.");
        }
    }
    node(C::Feedback, vec![sys1, sys2, strict(sign)])
}

/// `x.simplify() == sign`. A value of `x` at one point that is another
/// number answers it without simplifying.
fn simplifies_to(x: &V, sign: &Obj) -> bool {
    let e = x.expr();
    if !e.has_a(Tag::AppliedUndef) {
        let mut value = x.clone();
        for (i, sym) in e.free_symbols().iter().enumerate() {
            let i = i as i64;
            let at = v(Expr::rational(1009 + 97 * i, 1013 + 89 * i * i));
            value = value.m("subs", args![sym, at]);
        }
        let value = value.expr();
        if value.is_Rational() && v(&value) != V(sign.clone()) {
            return false;
        }
    }
    x.m("simplify", vec![]) == *sign
}

/// `_is_invertible(a, b, sign)`.
fn is_invertible(a: &V, b: &V, sign: &Obj) -> bool {
    let n = size(a, "num_outputs");
    let mat = f("eye", args![n])
        - V(sign.clone()) * expr_mat(&doit(a).expr()) * expr_mat(&doit(b).expr());
    mat.m("det", vec![]) != 0
}

/// `MIMOFeedback(sys1, sys2, sign)`.
fn mimo_feedback(sys1: V, sys2: V, sign: &Obj) -> V {
    for (x, name) in [(&sys1, "sys1"), (&sys2, "sys2")] {
        if !is(
            x,
            &[C::TransferFunctionMatrix, C::MIMOSeries, C::StateSpace],
        ) {
            type_error(&format!("Unsupported type for `{name}` in MIMO Feedback."));
        }
    }
    if size(&sys1, "num_inputs") != size(&sys2, "num_outputs")
        || size(&sys1, "num_outputs") != size(&sys2, "num_inputs")
    {
        value_error("Product of `sys1` and `sys2` must yield a square matrix.");
    }
    one_or_minus_one(sign);
    if !is_ss(&sys1) && !is_ss(&sys2) {
        if !is_invertible(&sys1, &sys2, sign) {
            value_error("Non-Invertible system inputted.");
        }
        if var(&sys1) != var(&sys2) {
            value_error("Both `sys1` and `sys2` should be using the same complex variable.");
        }
    }
    node(C::MIMOFeedback, vec![sys1, sys2, strict(sign)])
}

/// The items of a list, tuple or Tuple.
fn sequence(x: &V) -> Option<Vec<V>> {
    match &x.0 {
        Obj::List(_) | Obj::Tuple(_) => Some(x.items()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(list(e)),
        _ => None,
    }
}

/// `TransferFunctionMatrix.__new__`.
fn tfm(arg: &V) -> V {
    let nested = || -> ! {
        value_error(
            "`arg` param in TransferFunctionMatrix should strictly be a nested list \
             containing TransferFunction objects.",
        )
    };
    let first = |x: &V| -> V {
        match sequence(x) {
            Some(items) => items
                .into_iter()
                .next()
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range")),
            None if is(x, &[C::TransferFunctionMatrix])
                || matches!(x.0, Obj::Inst(_) | Obj::Matrix(_)) =>
            {
                not_ported("TransferFunctionMatrix of a matrix")
            }
            None => nested(),
        }
    };
    let var0 = var(&first(&first(arg)));
    let mut rows = vec![];
    for row in sequence(arg).expect("indexed above") {
        let Some(row) = sequence(&row) else {
            type_error("not iterable")
        };
        for element in &row {
            if !is_siso_class(element) {
                type_error("Each element is expected to be of type `SISOLinearTimeInvariant`.");
            }
            if var(element) != var0 {
                value_error("Conflicting value(s) found for `var`.");
            }
            to_expr(element);
        }
        rows.push(row);
    }
    // ImmutableMatrix(expr_mat_arg)
    if rows.iter().any(|r| r.len() != rows[0].len()) {
        value_error("mismatched dimensions");
    }
    let rows = rows.into_iter().map(|r| node(C::Tuple, r)).collect();
    node(C::TransferFunctionMatrix, vec![node(C::Tuple, rows)])
}

/// The rows of a `TransferFunctionMatrix`.
fn elements(e: &Expr) -> Vec<Vec<V>> {
    e.arg(0).args().iter().map(list).collect()
}

/// `self._expr_mat`.
fn expr_mat(e: &Expr) -> V {
    let rows: Vec<Vec<V>> = elements(e)
        .iter()
        .map(|r| r.iter().map(to_expr).collect())
        .collect();
    f("ImmutableMatrix", args![rows])
}

fn mat_of(x: &V) -> V {
    expr_mat(&x.expr())
}

/// `_to_TFM(mat, var)`.
fn to_tfm(mat: &V, var: &V) -> V {
    let rows = mat.m("tolist", vec![]).items();
    tfm_of(rows.iter().map(V::items).collect(), var)
}

fn tfm_of(rows: Vec<Vec<V>>, var: &V) -> V {
    let rows: Vec<Vec<V>> = rows
        .iter()
        .map(|r| r.iter().map(|x| from_expression(&x.0, Some(var))).collect())
        .collect();
    tfm(&v(rows))
}

/// `TransferFunction.from_rational_expression(expr, var)`.
fn from_expression(expr: &Obj, var: Option<&V>) -> V {
    let expr = strict(expr).expr();
    let var = match var {
        Some(x) if !x.is_none() => x.clone(),
        _ => match expr.free_symbols().as_slice() {
            [x] => v(x),
            [] => value_error("Positional argument `var` not found. Specify it manually."),
            _ => value_error("Conflicting values found for positional argument `var`."),
        },
    };
    let (num, den) = expr.as_numer_denom();
    let zoo = crate::basic::Pattern::Expr(s::complex_infinity());
    if v(&den) == 0 || crate::basic::has(&num, &[zoo]) {
        zero_denominator();
    }
    tf(num, den, &var)
}

fn zero_denominator() -> ! {
    raise(
        ErrorKind::ZeroDivisionError,
        "TransferFunction cannot have a zero denominator.",
    )
}

/// The class methods.
pub(super) fn class_method(class: &str, name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| V(o.expect("required"));
    Ok(match (class, name) {
        ("TransferFunction", "from_rational_expression") => {
            let [expr, var] = a.bind(["expr", "var"], 1);
            from_expression(&expr.expect("required"), var.map(V).as_ref())
        }
        ("TransferFunction", "from_coeff_lists") => {
            let [num, den, var] = a.bind(["num_list", "den_list", "var"], 3).map(need);
            let poly = |c: &V| {
                let c = c.items();
                sum(c
                    .iter()
                    .rev()
                    .enumerate()
                    .map(|(i, c)| c * var.pow(i as i64)))
            };
            let (num, den) = (poly(&num), poly(&den));
            if den == 0 {
                zero_denominator();
            }
            tf(num, den, &var)
        }
        ("TransferFunction", "from_zpk") => {
            let [zeros, poles, gain, var] = a.bind(["zeros", "poles", "gain", "var"], 4).map(need);
            let poly = |roots: &V| {
                let roots = roots.items();
                roots.iter().fold(v(1), |p, r| p * (&var - r))
            };
            let (num, den) = (poly(&zeros), poly(&poles));
            tf(gain * num, den, &var)
        }
        ("TransferFunctionMatrix", "from_Matrix") => {
            let [mat, var] = a.bind(["matrix", "var"], 2).map(need);
            to_tfm(&mat, &var)
        }
        _ => return Err(a),
    }
    .0)
}

/// `StateSpace.__new__`.
fn state_space(given: [Option<V>; 4]) -> V {
    let [a, b, c, d] = given.map(|x| x.filter(|x| !x.is_none()));
    let zeros = |r: V, c: V| f("zeros", args![r, c]);
    let a = a.unwrap_or_else(|| f("zeros", args![1]));
    let b = b.unwrap_or_else(|| zeros(a.attr("rows"), v(1)));
    let c = c.unwrap_or_else(|| zeros(v(1), a.attr("cols")));
    let d = d.unwrap_or_else(|| zeros(c.attr("rows"), b.attr("cols")));
    let all = [a, b, c, d].map(|m| strict(&m.0));
    if !all
        .iter()
        .all(|m| m.is_a("sympy.matrices.immutable.ImmutableDenseMatrix"))
    {
        type_error("A, B, C and D inputs must all be sympy Matrices.");
    }
    let [(ar, ac), (br, bc), (cr, cc), (dr, dc)] =
        [0, 1, 2, 3].map(|i: usize| (size(&all[i], "rows"), size(&all[i], "cols")));
    if ar != ac {
        shape_error("Matrix A must be a square matrix.");
    }
    if ar != br {
        shape_error("Matrices A and B must have the same number of rows.");
    }
    if cr != dr {
        shape_error("Matrices C and D must have the same number of rows.");
    }
    if ac != cc {
        shape_error("Matrices A and C must have the same number of columns.");
    }
    if bc != dc {
        shape_error("Matrices B and D must have the same number of columns.");
    }
    node(C::StateSpace, all.to_vec())
}

fn ss(a: V, b: V, c: V, d: V) -> V {
    state_space([Some(a), Some(b), Some(c), Some(d)])
}

/// `C(...)` for a class of the module.
pub(super) fn new(name: &str, mut a: Args) -> Result<Obj, Args> {
    Ok(match name {
        "TransferFunction" => {
            let [num, den, var] = a
                .bind(["num", "den", "var"], 3)
                .map(|o| o.expect("required"));
            new_tf(&num, &den, &var, C::TransferFunction, None)
        }
        "PIDController" => new_pid(a),
        "Series" => new_connection(C::Series, a),
        "Parallel" => new_connection(C::Parallel, a),
        "MIMOSeries" => new_connection(C::MIMOSeries, a),
        "MIMOParallel" => new_connection(C::MIMOParallel, a),
        "Feedback" => {
            let [sys1, sys2, sign] = a.bind(["sys1", "sys2", "sign"], 1);
            feedback(
                V(sys1.expect("required")),
                V(or(sys2, Obj::None)),
                &or(sign, -1),
            )
        }
        "MIMOFeedback" => {
            let [sys1, sys2, sign] = a.bind(["sys1", "sys2", "sign"], 2);
            mimo_feedback(
                V(sys1.expect("required")),
                V(sys2.expect("required")),
                &or(sign, -1),
            )
        }
        "TransferFunctionMatrix" => {
            let [arg] = a.bind(["arg"], 1);
            tfm(&V(arg.expect("required")))
        }
        "StateSpace" => state_space(a.bind(["A", "B", "C", "D"], 0).map(|o| o.map(V))),
        "LinearTimeInvariant" => raise(
            ErrorKind::NotImplementedError,
            "The LTICommon class is not meant to be used directly.",
        ),
        _ => return Err(a),
    }
    .0)
}

// ---------------------------------------------------------------------------
// attributes

/// `self.name` for a property of a system.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let c = e.cls();
    if !is_system(c) {
        return None;
    }
    let this = || v(e);
    let arg = |i: usize| v(e.arg(i));
    let last = || v(e.args().last().expect("a system has args"));
    if name == "args" {
        return Some(Obj::tuple(list(e).into_iter().map(|x| x.0).collect()));
    }
    if name == "is_StateSpace_object" {
        return Some(Obj::Bool(is_ss_expr(e)));
    }
    let siso = is_siso_class(&this());
    if siso && matches!(name, "num_inputs" | "num_outputs") {
        return Some(v(1).0);
    }
    if name == "is_SISO" {
        return Some(Obj::Bool(match c {
            C::StateSpace => (dim(e.arg(3), "rows"), dim(e.arg(3), "cols")) == (1, 1),
            _ => siso,
        }));
    }
    let shape = || {
        Some(Obj::tuple(vec![
            attribute(e, "num_outputs")?,
            attribute(e, "num_inputs")?,
        ]))
    };
    let proper = |sign: &str| {
        let degree = |i: usize| f("degree", args![e.arg(i), e.arg(2)]);
        degree(0).op(sign, degree(1))
    };
    Some(
        match (c, name) {
            (C::TransferFunction | C::PIDController, _) => match name {
                "num" => arg(0),
                "den" => arg(1),
                "var" => arg(2),
                "is_proper" => proper("<="),
                "is_strictly_proper" => proper("<"),
                "is_biproper" => proper("=="),
                "kp" | "ki" | "kd" | "tf" if c == C::PIDController => {
                    V(e.attr(&format!("_{name}"))?.to_obj())
                }
                _ => return None,
            },
            (C::Series | C::Parallel | C::MIMOSeries | C::MIMOParallel, "var") => var(&arg(0)),
            (C::Series | C::Parallel, "is_proper" | "is_strictly_proper" | "is_biproper") => {
                doit(&this()).attr(name)
            }
            (C::MIMOSeries, "num_inputs") => arg(0).attr(name),
            (C::MIMOSeries, "num_outputs") => last().attr(name),
            (C::MIMOParallel, "num_inputs" | "num_outputs") => arg(0).attr(name),
            (
                C::MIMOSeries | C::MIMOParallel | C::TransferFunctionMatrix | C::StateSpace,
                "shape",
            ) => V(shape()?),
            (C::Feedback | C::MIMOFeedback, "sys1") => arg(0),
            (C::Feedback | C::MIMOFeedback, "sys2") => arg(1),
            (C::Feedback | C::MIMOFeedback, "sign") => arg(2),
            (C::Feedback | C::MIMOFeedback, "var") => var(&arg(0)),
            (C::StateSpace, "var") => raise(
                ErrorKind::AttributeError,
                "'StateSpace' object has no attribute 'var'",
            ),
            (C::Feedback, "num") => arg(0),
            (C::Feedback, "den") => {
                let unit = tf(1, 1, &var(&arg(0)));
                let loop_ = loop_series(e);
                parallel(vec![unit, if arg(2) == 1 { -loop_ } else { loop_ }])
            }
            (C::Feedback, "sensitivity") => 1 / (1 - arg(2) * to_expr(&arg(0)) * to_expr(&arg(1))),
            (C::MIMOFeedback, "num_inputs" | "num_outputs") => arg(0).attr(name),
            (C::MIMOFeedback, "sensitivity") => {
                let sys1 = mat_of(&doit(&arg(0)));
                let sys2 = mat_of(&doit(&arg(1)));
                let n = arg(0).attr("num_inputs");
                (f("eye", args![n]) - arg(2) * sys1 * sys2).m("inv", vec![])
            }
            (C::TransferFunctionMatrix, "var") => var(&elements(e)[0][0]),
            (C::TransferFunctionMatrix, "num_inputs") => v(elements(e)[0].len() as i64),
            (C::TransferFunctionMatrix, "num_outputs") => v(elements(e).len() as i64),
            (C::TransferFunctionMatrix, "_expr_mat") => expr_mat(e),
            (C::StateSpace, "A" | "state_matrix" | "_A") => arg(0),
            (C::StateSpace, "B" | "input_matrix" | "_B") => arg(1),
            (C::StateSpace, "C" | "output_matrix" | "_C") => arg(2),
            (C::StateSpace, "D" | "feedforward_matrix" | "_D") => arg(3),
            (C::StateSpace, "num_states") => arg(0).attr("rows"),
            (C::StateSpace, "num_inputs") => arg(3).attr("cols"),
            (C::StateSpace, "num_outputs") => arg(3).attr("rows"),
            _ => return None,
        }
        .0,
    )
}

fn dim(m: &Expr, name: &str) -> i64 {
    size(&v(m), name)
}

/// `Series(self.sys2, *arg_list)` of a Feedback, with the args of `sys1` if
/// it is a Series, or `sys1`.
fn loop_series(e: &Expr) -> V {
    let sys1 = v(e.arg(0));
    let mut args = vec![v(e.arg(1))];
    if is(&sys1, &[C::Series]) {
        args.extend(list_of(&sys1));
    } else {
        args.push(sys1);
    }
    series(args)
}

// ---------------------------------------------------------------------------
// methods

/// `self.to_expr()`.
pub(super) fn to_expr(x: &V) -> V {
    let e = x.expr();
    let evaluate = || vec![("evaluate", Obj::Bool(false))];
    match e.cls() {
        C::TransferFunction | C::PIDController => {
            let inverse = fk("Pow", args![e.arg(1), -1], evaluate());
            if v(e.arg(0)) != 1 {
                fk("Mul", args![e.arg(0), inverse], evaluate())
            } else {
                inverse
            }
        }
        C::Series | C::Parallel => {
            let name = if e.is_cls(C::Series) { "Mul" } else { "Add" };
            let args = list(&e).iter().map(|a| to_expr(a).0).collect();
            fk(name, args, evaluate())
        }
        C::Feedback => to_expr(&doit(x)),
        _ => x.m("to_expr", vec![]),
    }
}

fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

/// `self.doit()`.
fn doit(x: &V) -> V {
    v(x.expr().doit(&Hints::default()))
}

/// `system.doit().rewrite(StateSpace)`, for one that is no StateSpace yet.
fn as_state_space(x: &V) -> V {
    let x = doit(x);
    if is(&x, &[C::StateSpace]) {
        x
    } else {
        v(x.expr().rewrite("StateSpace"))
    }
}

/// `self.doit(cancel, expand)` for the classes with their own.
fn eval_doit(e: &Expr, a: &mut Args) -> V {
    let flag = |a: &mut Args, name: &str, i: usize, default: bool| match a.take(name) {
        Some(o) => o.truthy(),
        None => a.pos.get(i).map_or(default, Obj::truthy),
    };
    let var = || var(&v(e));
    let args = list(e);
    let state_space = is_ss_expr(e);
    match e.cls() {
        C::PIDController => tf(e.arg(0), e.arg(1), &var()),
        C::Series if state_space => {
            // (it returns inside the loop)
            let res = if is(&args[0], &[C::StateSpace]) {
                args[0].clone()
            } else {
                as_state_space(&args[0])
            };
            match args.get(1) {
                Some(arg) => doit(&as_state_space(arg)) * res,
                None => {
                    // no arg to loop over: it goes on below
                    let one = doit(&args[0]);
                    tf(one.attr("num"), one.attr("den"), &var())
                }
            }
        }
        C::Series => {
            let args: Vec<V> = args.iter().map(doit).collect();
            let mul = |name: &str| f("Mul", args.iter().map(|a| a.attr(name).0).collect());
            tf(mul("num"), mul("den"), &var())
        }
        C::MIMOSeries if state_space => {
            let mut res = if is(&args[0], &[C::StateSpace]) {
                args[0].clone()
            } else {
                as_state_space(&args[0])
            };
            for arg in &args[1..] {
                res = as_state_space(arg) * res;
            }
            res
        }
        C::MIMOSeries => {
            let cancel = flag(a, "cancel", 0, false);
            let mats: Vec<V> = args.iter().rev().map(|x| mat_of(&doit(x))).collect();
            let evaluate = || vec![("evaluate", Obj::Bool(true))];
            let all = |m: &[V]| m.iter().map(|m| m.0.clone()).collect();
            if cancel {
                return to_tfm(&fk("MatMul", all(&mats), evaluate()), &var());
            }
            // _dummify_args
            let mut dummies = vec![];
            let mats: Vec<V> = mats
                .iter()
                .map(|m| {
                    let s = f("Dummy", vec![]);
                    dummies.push((s.0.clone(), var().0));
                    m.m("subs", args![Obj::dict(vec![(var().0, s.0)])])
                })
                .collect();
            let res = fk("MatMul", all(&mats), evaluate());
            to_tfm(&res, &var()).m("subs", vec![Obj::dict(dummies)])
        }
        C::Parallel if state_space => {
            let mut res = as_state_space(&args[0]);
            for arg in &args[1..] {
                res = res
                    + if is(arg, &[C::StateSpace]) {
                        arg.clone()
                    } else {
                        as_state_space(arg)
                    };
            }
            res
        }
        C::Parallel => {
            let exprs = args.iter().map(|a| to_expr(&doit(a)).0).collect();
            let (num, den) = f("Add", exprs).expr().as_numer_denom();
            tf(num, den, &var())
        }
        C::MIMOParallel if state_space => {
            let mut res = if is(&args[0], &[C::StateSpace]) {
                args[0].clone()
            } else {
                as_state_space(&args[0])
            };
            for arg in &args[1..] {
                res = res + as_state_space(arg);
            }
            res
        }
        C::MIMOParallel => {
            let mats = args.iter().map(|x| mat_of(&doit(x)).0).collect();
            let res = fk("MatAdd", mats, vec![("evaluate", Obj::Bool(true))]);
            to_tfm(&res, &var())
        }
        C::Feedback | C::MIMOFeedback if state_space => feedback_state_space(e),
        C::Feedback => {
            let cancel = flag(a, "cancel", 0, false);
            let expand = flag(a, "expand", 1, false);
            let f_n = doit(&args[0]);
            let unit = tf(1, 1, &self::var(&args[0]));
            let loop_ = loop_series(e);
            let f_d = doit(&parallel(vec![
                unit,
                if args[2] == -1 { loop_ } else { -loop_ },
            ]));
            let mut out = tf(
                f_n.attr("num") * f_d.attr("den"),
                f_n.attr("den") * f_d.attr("num"),
                &self::var(&f_n),
            );
            if cancel {
                out = simplify(&out);
            }
            if expand {
                out = expand_system(&out.expr(), vec![]);
            }
            out
        }
        C::MIMOFeedback => {
            let cancel = flag(a, "cancel", 0, true);
            let expand = flag(a, "expand", 1, false);
            let mat =
                V(attribute(e, "sensitivity").expect("its property")) * mat_of(&doit(&args[0]));
            let mut out = to_tfm(&mat, &var());
            if cancel {
                out = simplify(&out);
            }
            if expand {
                out = expand_system(&out.expr(), vec![]);
            }
            out
        }
        _ => unreachable!("its doit is Basic's"),
    }
}

/// `Feedback.doit()` and `MIMOFeedback.doit()` with a StateSpace.
fn feedback_state_space(e: &Expr) -> V {
    let (sys1, sys2) = (as_state_space(&v(e.arg(0))), as_state_space(&v(e.arg(1))));
    let sign = || v(e.arg(2));
    let [a1, b1, c1, d1] = ["A", "B", "C", "D"].map(|n| sys1.attr(n));
    let [a2, b2, c2, d2] = ["A", "B", "C", "D"].map(|n| sys2.attr(n));
    let this = v(e);
    let i_inputs = f("eye", args![this.attr("num_inputs")]);
    let i_outputs = f("eye", args![this.attr("num_outputs")]);
    let ff = &i_inputs - sign() * &d2 * &d1;
    let e = ff.m("inv", vec![]);
    let e_d2 = &e * &d2;
    let e_c2 = &e * &c2;
    let t1 = i_outputs + sign() * &d1 * &e_d2;
    let t2 = i_inputs + sign() * &e_d2 * &d1;
    let a = vstack(
        hstack(a1 + sign() * &b1 * &e_d2 * &c1, sign() * &b1 * &e_c2),
        hstack(&b2 * &t1 * &c1, a2 + sign() * &b2 * &d1 * &e_c2),
    );
    let b = vstack(b1 * &t2, b2 * &d1 * &t2);
    let c = hstack(t1 * c1, sign() * &d1 * e_c2);
    ss(a, b, c, d1 * t2)
}

/// `Matrix.hstack(a, b)`: `a.row_join(b)`.
fn hstack(a: V, b: V) -> V {
    let m = f("Matrix", args![a]);
    m.m("row_join", args![b])
}

/// `Matrix.vstack(a, b)`: `a.col_join(b)`.
fn vstack(a: V, b: V) -> V {
    let m = f("Matrix", args![a]);
    m.m("col_join", args![b])
}

/// `cancel(x, expand=False)`.
fn cancel(x: V) -> V {
    fk("cancel", args![x], vec![("expand", Obj::Bool(false))])
}

/// `self.simplify()`.
pub(super) fn simplify(x: &V) -> V {
    let e = x.expr();
    match e.cls() {
        C::TransferFunction | C::PIDController => {
            let m = fk(
                "Mul",
                args![e.arg(0), 1 / v(e.arg(1))],
                vec![("evaluate", Obj::Bool(false))],
            );
            let (num, den) = cancel(m).expr().as_numer_denom();
            tf(num, den, &v(e.arg(2)))
        }
        C::TransferFunctionMatrix => map_elements(&e, cancel),
        // simplify() of a Basic without `_eval_simplify` evaluates it, after
        // it has simplified the functions in it
        C::Series | C::Parallel | C::Feedback
            if !e.has_a(Tag::Function) && !e.has_a(Tag::AppliedUndef) =>
        {
            doit(x)
        }
        _ => not_ported(format!("{}.simplify", e.class_name())),
    }
}

/// `_to_TFM(self._expr_mat.applyfunc(g), self.var)`.
fn map_elements(e: &Expr, g: impl Fn(V) -> V) -> V {
    let rows = elements(e);
    let var = var(&rows[0][0]);
    let rows = rows
        .iter()
        .map(|r| r.iter().map(|x| strict(&g(to_expr(x)).0)).collect())
        .collect();
    tfm_of(rows, &var)
}

/// `self.expand(**hints)`.
fn expand_system(e: &Expr, kw: Vec<(&str, Obj)>) -> V {
    match e.cls() {
        C::TransferFunctionMatrix => map_elements(e, |x| x.mk("expand", vec![], kw.clone())),
        _ => tf(
            f("expand", args![e.arg(0)]),
            f("expand", args![e.arg(1)]),
            &v(e.arg(2)),
        ),
    }
}

/// `_roots(Poly(p, var), var)`.
fn roots(p: &Expr, var: &Expr) -> V {
    let poly = f("Poly", args![p, var]);
    let r = fk(
        "roots",
        args![poly, var],
        vec![("multiple", Obj::Bool(true))],
    );
    let n = f("degree", args![poly]);
    if matches!(&n.0, Obj::Expr(e) if e.is_cls(C::NegativeInfinity)) {
        // (the length of `roots` is no -oo, and so range is asked for)
        type_error("'NegativeInfinity' object cannot be interpreted as an integer");
    }
    let n = int_of(&n);
    let len = r.items().len() as i64;
    if len != n {
        let all: Vec<V> = (0..n).map(|k| f("rootof", args![poly, var, k])).collect();
        return v(all);
    }
    r
}

/// `x._eval_evalf(prec)`, as an argument of a constructor.
fn eval_evalf(x: &Expr, prec: i64) -> Obj {
    crate::functions::eval_evalf_of(x, prec).map_or(Obj::None, Obj::Expr)
}

/// `self._eval_evalf(prec)`.
fn evalf(e: &Expr, prec: i64) -> V {
    let dps = rsympy_mpf::prec_to_dps(prec);
    let n = |x: V| {
        x.mk(
            "evalf",
            vec![],
            vec![("n", crate::parsing::instance::int(dps))],
        )
    };
    match e.cls() {
        C::TransferFunction | C::PIDController => new_tf(
            &eval_evalf(e.arg(0), prec),
            &eval_evalf(e.arg(1), prec),
            &Obj::Expr(e.arg(2).clone()),
            C::TransferFunction,
            None,
        ),
        C::TransferFunctionMatrix => map_elements(e, n),
        C::StateSpace => {
            let [a, b, c, d] = [0, 1, 2, 3].map(|i: usize| n(v(e.arg(i))));
            ss(a, b, c, d)
        }
        _ => not_ported(format!("{}._eval_evalf", e.class_name())),
    }
}

/// `self._eval_rewrite_as_StateSpace()` of a TransferFunction.
fn rewrite_as_state_space(e: &Expr) -> V {
    let this = v(e);
    if !this.attr("is_proper").truthy() {
        value_error("Transfer Function must be proper.");
    }
    let poly = |i: usize| f("Poly", args![e.arg(i), e.arg(2)]);
    let (num, den) = (poly(0), poly(1));
    let n = int_of(&den.m("degree", vec![]));
    // (the degree of zero is -oo)
    let degree = num.m("degree", vec![]);
    if !matches!(&degree.0, Obj::Int(_)) && !degree.expr().is_Integer() {
        type_error("can't multiply sequence by non-int");
    }
    let diff = n - int_of(&degree);
    let mut b: Vec<V> = (0..diff).map(|_| v(0)).collect();
    b.extend(num.m("all_coeffs", vec![]).items());
    let a = den.m("all_coeffs", vec![]).items();
    let last: Vec<V> = a[1..].iter().rev().map(|c| -1 * c / &a[0]).collect();
    let a_mat = f("Matrix", args![vec![last]]);
    let vert = f("zeros", args![n - 1, 1]);
    let mat = f("eye", args![n - 1]);
    let am = vert.m("row_join", args![mat]).m("col_join", args![a_mat]);
    // (B[n - 1] = 1)
    if n == 0 {
        not_ported("TransferFunction.rewrite(StateSpace) of a constant");
    }
    let ones: Vec<V> = (0..n).map(|i| v(i64::from(i == n - 1))).collect();
    let bm = f("Matrix", args![n, 1, ones]);
    let c: Vec<V> = (1..=n as usize)
        .rev()
        .map(|i| &b[i] - &a[i] * &b[0])
        .collect();
    let cm = f("Matrix", args![vec![c]]);
    let dm = f("Matrix", args![vec![b[0].clone()]]);
    ss(am, bm, cm, dm)
}

/// `self._eval_rewrite_as_TransferFunction()` of a StateSpace: a list of
/// lists.
fn state_space_rewrite(e: &Expr) -> V {
    let s = v(crate::symbol::symbol("s"));
    let [a, b, c, d] = [0, 1, 2, 3].map(|i: usize| v(e.arg(i)));
    let i = f("eye", args![a.attr("rows")]);
    let g = c * (&s * i - a).m("solve", args![b]) + d;
    let g = g.m("simplify", vec![]);
    let rows: Vec<Vec<V>> = g
        .m("tolist", vec![])
        .items()
        .iter()
        .map(|r| {
            r.items()
                .iter()
                .map(|x| from_expression(&x.0, Some(&s)))
                .collect()
        })
        .collect();
    v(rows)
}

/// `StateSpace.dsolve(initial_conditions, input_vector, var)`.
fn dsolve(e: &Expr, initial: &V, input: &V, var: &V) -> V {
    if !matches!(&var.0, Obj::Expr(e) if e.is_a(Tag::Symbol)) {
        value_error("Variable for representing time must be a Symbol.");
    }
    let [a, b, c, d] = [0, 1, 2, 3].map(|i: usize| v(e.arg(i)));
    let vector = |x: &V, n: V, msg: &str| {
        let empty = x.is_none() || int_of(&x.attr("rows")) * int_of(&x.attr("cols")) == 0;
        if empty {
            f("zeros", args![n, 1])
        } else if x.attr("rows") != n || x.attr("cols") != 1 {
            shape_error(msg)
        } else {
            x.clone()
        }
    };
    let initial = vector(
        initial,
        a.attr("rows"),
        "Initial condition vector should have the same number of rows as the state matrix.",
    );
    let input = vector(
        input,
        b.attr("cols"),
        "Input vector should have the same number of columns as the input matrix.",
    );
    let sol = call(
        "sympy.solvers.ode.systems.linodesolve",
        vec![],
        vec![
            ("A", a.0.clone()),
            ("t", var.0.clone()),
            ("b", (&b * &input).0),
            ("type", Obj::str("type2")),
            ("doit", Obj::Bool(true)),
        ],
    );
    let mut mat1 = f("Matrix", args![sol]);
    let mat2 = mat1.m("replace", args![var, 0]);
    let symbols = |m: &V| match m.attr("free_symbols").0 {
        Obj::Set(s) => s.to_vec(),
        o => not_ported(format!("free symbols in a {}", type_name(&o))),
    };
    let free1: Vec<Obj> = [&a, &b, &input].into_iter().flat_map(symbols).collect();
    let dummies: Vec<V> = symbols(&mat2)
        .into_iter()
        .map(V)
        .filter(|x| !free1.iter().any(|y| *x == *y))
        .collect();
    let eqs = call(
        "sympy.solvers.solveset.linear_eq_to_matrix",
        args![mat2, dummies],
        vec![],
    );
    let (r1, r2) = (eqs.at(0), eqs.at(1));
    let sols = f("linsolve", vec![Obj::tuple(args![r1, initial + r2])]);
    let values = match sols.items().first() {
        Some(x) => list_of(x),
        None => not_ported("StateSpace.dsolve without a solution"),
    };
    for (x, value) in dummies.iter().zip(values) {
        mat1 = mat1.m("replace", args![x, value]);
    }
    c * mat1 + d * input
}

/// `self.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut a: Args) -> Result<Obj, Args> {
    let c = e.cls();
    if !is_system(c) {
        return Err(a);
    }
    let this = v(e);
    let siso_connection = matches!(c, C::Series | C::Parallel | C::Feedback);
    let mimo_connection = matches!(c, C::MIMOSeries | C::MIMOParallel | C::MIMOFeedback);
    let is_transfer = TF.contains(&c);
    Ok(match name {
        "doit" if siso_connection || mimo_connection || c == C::PIDController => {
            eval_doit(e, &mut a)
        }
        "rewrite" if a.pos.len() == 1 && a.kw.is_empty() => {
            let rule = match &a.pos[0] {
                Obj::Str(s) => s.to_string(),
                Obj::Entry(t) => t.name.to_string(),
                _ => return Err(a),
            };
            let method_name = format!("_eval_rewrite_as_{rule}");
            let args = Args {
                name: method_name.clone(),
                pos: vec![],
                kw: vec![],
            };
            match method(e, &method_name, args) {
                Ok(v) => V(v),
                Err(_) => return Err(a),
            }
        }
        "_eval_rewrite_as_StateSpace" if is_transfer => rewrite_as_state_space(e),
        "_eval_rewrite_as_TransferFunction" if c == C::StateSpace => state_space_rewrite(e),
        "_eval_rewrite_as_TransferFunction" if siso_connection => {
            let out = doit(&this);
            if is_ss_expr(e) {
                state_space_rewrite(&out.expr()).at(0).at(0)
            } else {
                out
            }
        }
        "_eval_rewrite_as_TransferFunctionMatrix" if mimo_connection => {
            let out = doit(&this);
            if is_ss_expr(e) && c != C::MIMOFeedback {
                out.m("rewrite", vec![class("TransferFunction")])
            } else {
                out
            }
        }
        "_eval_subs" if is_transfer => {
            let [old, new] = a.bind(["old", "new"], 2).map(|o| V(o.expect("required")));
            let sub = |i: usize| v(e.arg(i)).m("subs", args![old, new]);
            // (it raises for what makes no TransferFunction, even for `var`)
            let out = tf(sub(0), sub(1), &v(e.arg(2)));
            if old == *e.arg(2) { this } else { out }
        }
        "simplify" | "_eval_simplify" => simplify(&this),
        "expand" if is_transfer => {
            let [] = a.bind([], 0);
            expand_system(e, vec![])
        }
        "expand" if c == C::TransferFunctionMatrix => {
            let kw = a.kw.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
            expand_system(e, kw)
        }
        "evalf" | "n" => {
            let [n] = a.bind(["n"], 0);
            let n = int_of(&V(or(n, 15)));
            evalf(e, rsympy_mpf::dps_to_prec(n))
        }
        "to_expr" if is_transfer || siso_connection => to_expr(&this),
        "dc_gain" if is_transfer => {
            let m = to_expr_always(e);
            f("limit", args![m, e.arg(2), 0])
        }
        "poles" if is_transfer => roots(e.arg(1), e.arg(2)),
        "zeros" if is_transfer => roots(e.arg(0), e.arg(2)),
        "eval_frequency" if is_transfer => {
            let [other] = a.bind(["other"], 1);
            let other = other.expect("required");
            let sub = |i: usize| v(e.arg(i)).m("subs", args![e.arg(2), other]);
            to_expr(&tf(sub(0), sub(1), &v(e.arg(2)))).m("expand", vec![])
        }
        "is_stable" if is_transfer => {
            let poles = roots(e.arg(1), e.arg(2));
            let facts = poles.items().into_iter().map(|p| {
                let re = p.m("as_real_imag", vec![]).at(0);
                match re.attr("is_negative").0 {
                    Obj::Bool(b) => Some(b),
                    _ => None,
                }
            });
            crate::parsing::routes::fuzzy(crate::assume::fuzzy_and(facts)).into()
        }
        "transpose" if c == C::TransferFunctionMatrix => {
            let rows = elements(e);
            let turned = (0..rows[0].len())
                .map(|j| rows.iter().map(|r| to_expr(&r[j])).collect())
                .collect();
            tfm_of(turned, &var(&this))
        }
        "elem_poles" | "elem_zeros" if c == C::TransferFunctionMatrix => {
            let method = name.trim_start_matches("elem_");
            let rows: Vec<Vec<V>> = elements(&doit(&this).expr())
                .iter()
                .map(|r| r.iter().map(|x| x.m(method, vec![])).collect())
                .collect();
            v(rows)
        }
        "eval_frequency" if c == C::TransferFunctionMatrix => {
            let [other] = a.bind(["other"], 1);
            let mat = expr_mat(e).m("subs", args![var(&this), other.expect("required")]);
            mat.m("expand", vec![])
        }
        "_flat" if c == C::TransferFunctionMatrix => {
            v(elements(e).into_iter().flatten().collect::<Vec<V>>())
        }
        _ if c == C::StateSpace => return state_space_method(e, name, a),
        _ => return Err(a),
    }
    .0)
}

impl From<Obj> for V {
    fn from(o: Obj) -> V {
        V(o)
    }
}

/// `Mul(num, Pow(den, -1, evaluate=False), evaluate=False)`.
fn to_expr_always(e: &Expr) -> V {
    let evaluate = || vec![("evaluate", Obj::Bool(false))];
    let inverse = fk("Pow", args![e.arg(1), -1], evaluate());
    fk("Mul", args![e.arg(0), inverse], evaluate())
}

fn state_space_method(e: &Expr, name: &str, mut a: Args) -> Result<Obj, Args> {
    let [am, bm, cm, dm] = [0, 1, 2, 3].map(|i: usize| v(e.arg(i)));
    let n = int_of(&am.attr("rows"));
    let observability =
        || (1..n).fold(cm.clone(), |ob, i| ob.m("col_join", args![&cm * am.pow(i)]));
    let controllability =
        || (1..n).fold(bm.clone(), |co, i| co.m("row_join", args![am.pow(i) * &bm]));
    Ok(match name {
        "observability_matrix" => observability(),
        "observable_subspace" => observability().m("columnspace", vec![]),
        "is_observable" => v(observability().m("rank", vec![]) == n),
        "controllability_matrix" => controllability(),
        "controllable_subspace" => controllability().m("columnspace", vec![]),
        "is_controllable" => v(controllability().m("rank", vec![]) == n),
        "append" => {
            let [other] = a.bind(["other"], 1);
            let other = V(other.expect("required"));
            let zeros = |r: &V, c: &V| f("zeros", args![r.attr("rows"), c.attr("cols")]);
            // the blocks self, 0 over 0, other
            let block = |x: &V, y: &V| {
                x.m("row_join", args![zeros(x, y)])
                    .m("col_join", args![zeros(y, x).m("row_join", args![y])])
            };
            ss(
                block(&am, &other.attr("A")),
                block(&bm, &other.attr("B")),
                block(&cm, &other.attr("C")),
                block(&dm, &other.attr("D")),
            )
        }
        "dsolve" => {
            let [initial, input, var] = a.bind(["initial_conditions", "input_vector", "var"], 0);
            dsolve(
                e,
                &V(or(initial, Obj::None)),
                &V(or(input, Obj::None)),
                &V(or(var, crate::symbol::symbol("t"))),
            )
        }
        _ => return Err(a),
    }
    .0)
}

/// `self[key]` of a `TransferFunctionMatrix`.
pub(super) fn subscript(e: &Expr, key: &Obj) -> Obj {
    let trunc = expr_mat(e).at(key);
    let var = var(&v(e));
    if trunc.is_a("sympy.matrices.immutable.ImmutableDenseMatrix") {
        to_tfm(&trunc, &var).0
    } else {
        from_expression(&trunc.0, Some(&var)).0
    }
}

// ---------------------------------------------------------------------------
// operators

fn same_variable(a: &V, b: &V) {
    if var(a) != var(b) {
        value_error(ONE_VARIABLE);
    }
}

fn joined(first: &V, rest: Vec<V>) -> Vec<V> {
    let mut out = vec![first.clone()];
    out.extend(rest);
    out
}

/// `a.__op__(b)`; `None` for `NotImplemented` and for a class without it.
fn special(a: &V, name: &str, b: &V) -> Option<V> {
    let c = cls(a)?;
    match c {
        C::TransferFunction | C::PIDController => tf_special(a, name, b),
        C::StateSpace => ss_special(a, name, b),
        C::Series | C::Parallel => {
            let is_series = c == C::Series;
            match name {
                "__rsub__" => return Some(-a + b),
                "__truediv__" if is_series => return Some(series_div(a, b)),
                _ => {}
            }
            if !is_siso_class(b) {
                return None;
            }
            Some(match name {
                "__add__" | "__radd__" if is_series && is(b, &[C::Parallel]) => {
                    parallel(joined(a, list_of(b)))
                }
                "__add__" | "__radd__" if is_series => parallel(vec![a.clone(), b.clone()]),
                "__add__" | "__radd__" => {
                    let mut args = list_of(a);
                    args.push(b.clone());
                    parallel(args)
                }
                "__sub__" => a + -b,
                "__mul__" if is_series => {
                    let mut args = list_of(a);
                    args.push(b.clone());
                    series(args)
                }
                "__mul__" if is(b, &[C::Series]) => series(joined(a, list_of(b))),
                "__mul__" => series(vec![a.clone(), b.clone()]),
                _ => return None,
            })
        }
        C::MIMOSeries | C::MIMOParallel | C::TransferFunctionMatrix => {
            let reflected = c != C::TransferFunctionMatrix;
            if name == "__rsub__" && reflected {
                return Some(-a + b);
            }
            if !is(b, &MIMO) {
                return None;
            }
            let parallel = |args| connect(C::MIMOParallel, args);
            let series = |args| connect(C::MIMOSeries, args);
            Some(match name {
                "__radd__" if !reflected => return None,
                "__add__" | "__radd__" if c == C::MIMOParallel => {
                    let mut args = list_of(a);
                    args.push(b.clone());
                    parallel(args)
                }
                "__add__" | "__radd__" if is(b, &[C::MIMOParallel]) => {
                    parallel(joined(a, list_of(b)))
                }
                "__add__" | "__radd__" => parallel(vec![a.clone(), b.clone()]),
                "__sub__" => a + -b,
                "__mul__" => {
                    let mut args = if is(b, &[C::MIMOSeries]) {
                        list_of(b)
                    } else {
                        vec![b.clone()]
                    };
                    if c == C::MIMOSeries {
                        args.extend(list_of(a));
                    } else {
                        args.push(a.clone());
                    }
                    series(args)
                }
                _ => return None,
            })
        }
        _ => None,
    }
}

/// The operators of `TransferFunction`.
fn tf_special(a: &V, name: &str, b: &V) -> Option<V> {
    let e = a.expr();
    let own_var = v(e.arg(2));
    Some(match name {
        "__add__" | "__radd__" => {
            if is_ss(b) {
                return Some(parallel(vec![a.clone(), b.clone()]));
            }
            if is_tf(b) || is(b, &[C::Series, C::Feedback]) {
                same_variable(a, b);
                parallel(vec![a.clone(), b.clone()])
            } else if is(b, &[C::Parallel]) {
                same_variable(a, b);
                parallel(joined(a, list_of(b)))
            } else {
                value_error("TransferFunction cannot be added with this.")
            }
        }
        "__sub__" => {
            if is_ss(b) {
                return Some(parallel(vec![a.clone(), -b]));
            }
            if is_tf(b) || is(b, &[C::Series]) {
                same_variable(a, b);
                parallel(vec![a.clone(), -b])
            } else if is(b, &[C::Parallel]) {
                same_variable(a, b);
                parallel(joined(a, list_of(b).iter().map(|i| -i).collect()))
            } else {
                value_error("this cannot be subtracted from a TransferFunction.")
            }
        }
        "__rsub__" => -a + b,
        "__mul__" | "__rmul__" => {
            if is_ss(b) {
                return Some(series(vec![a.clone(), b.clone()]));
            }
            if is_tf(b) || is(b, &[C::Parallel, C::Feedback]) {
                same_variable(a, b);
                series(vec![a.clone(), b.clone()])
            } else if is(b, &[C::Series]) {
                same_variable(a, b);
                series(joined(a, list_of(b)))
            } else {
                value_error("TransferFunction cannot be multiplied with this.")
            }
        }
        "__truediv__" | "__rtruediv__" => {
            if is_tf(b) {
                same_variable(a, b);
                let inverse = tf(b.attr("den"), b.attr("num"), &own_var);
                return Some(series(vec![a.clone(), inverse]));
            }
            let parts = if is(b, &[C::Parallel]) {
                list_of(b)
            } else {
                vec![]
            };
            match parts.as_slice() {
                [first, second] if is_tf(first) && (is_tf(second) || is(second, &[C::Series])) => {
                    same_variable(a, b);
                    let minus = v(-1).0;
                    if second == a {
                        return Some(feedback(a.clone(), first.clone(), &minus));
                    }
                    if is_tf(second) {
                        return Some(feedback(a.clone(), second.clone(), &minus));
                    }
                    let mut others = list_of(second);
                    let Some(at) = others.iter().position(|x| x == a) else {
                        return Some(feedback(a.clone(), series(others), &minus));
                    };
                    others.remove(at);
                    match others.as_slice() {
                        [one] => feedback(a.clone(), one.clone(), &minus),
                        _ => feedback(a.clone(), series(others), &minus),
                    }
                }
                _ => value_error("TransferFunction cannot be divided by this."),
            }
        }
        "__pow__" => {
            let p = sympify(&b.0);
            if !matches!(&p.0, Obj::Expr(e) if e.is_Integer()) {
                value_error("Exponent must be an integer.");
            }
            let (num, den) = (v(e.arg(0)), v(e.arg(1)));
            if p == 0 {
                tf(1, 1, &own_var)
            } else if p.cmp(">", 0) {
                tf(num.pow(&p), den.pow(&p), &own_var)
            } else {
                let p = -p;
                tf(den.pow(&p), num.pow(&p), &own_var)
            }
        }
        _ => return None,
    })
}

/// `Series.__truediv__`.
fn series_div(a: &V, b: &V) -> V {
    if is_tf(b) {
        let mut args = list_of(a);
        args.push(tf(b.attr("den"), b.attr("num"), &var(b)));
        return series(args);
    }
    if is(b, &[C::Series]) {
        let transfer = |x: &V| x.m("rewrite", vec![class("TransferFunction")]);
        return transfer(a) / transfer(b);
    }
    let parts = if is(b, &[C::Parallel]) {
        list_of(b)
    } else {
        vec![]
    };
    match parts.as_slice() {
        [first, second] if is_tf(first) && is(second, &[C::Series]) => {
            same_variable(a, b);
            // set(self.args) ^ set(other.args[1].args)
            let (x, y) = (list_of(a), list_of(second));
            let mut res: Vec<V> = vec![];
            for (these, those) in [(&x, &y), (&y, &x)] {
                for t in these {
                    if !those.contains(t) && !res.contains(t) {
                        res.push(t.clone());
                    }
                }
            }
            let minus = v(-1).0;
            match res.len() {
                0 => feedback(a.clone(), first.clone(), &minus),
                1 => feedback(a.clone(), res.remove(0), &minus),
                _ => {
                    needs_set_order("Series.__truediv__: the order of a set");
                    let rest = series(res);
                    feedback(a.clone(), rest, &minus)
                }
            }
        }
        _ => value_error("This transfer function expression is invalid."),
    }
}

/// The operators of `StateSpace`.
fn ss_special(a: &V, name: &str, b: &V) -> Option<V> {
    let e = a.expr();
    let [am, bm, cm, dm] = [0, 1, 2, 3].map(|i: usize| v(e.arg(i)));
    let scalar = matches!(
        &b.0,
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..)
    ) || matches!(&b.0, Obj::Expr(e) if e.is_a(Tag::Symbol));
    // m.applyfunc(lambda element: element <sign> other)
    let apply = |m: &V, sign: &str| {
        let items: Vec<V> = m.items().iter().map(|x| x.op(sign, b)).collect();
        f("Matrix", args![m.attr("rows"), m.attr("cols"), items])
    };
    let part = |x: &V, i: usize| v(x.expr().arg(i));
    let zeros = |r: V, c: V| f("zeros", args![r, c]);
    Some(match name {
        "__add__" | "__radd__" if scalar => {
            let d = apply(&dm, "+");
            ss(am, bm, cm, d)
        }
        "__add__" | "__radd__" => {
            if !is(b, &[C::StateSpace]) {
                value_error("Addition is only supported for 2 State Space models.");
            }
            if a.attr("shape") != b.attr("shape") {
                shape_error("Systems with incompatible inputs and outputs cannot be added.");
            }
            let oa = part(b, 0);
            let m1 = am.m("row_join", args![zeros(am.attr("rows"), oa.attr("cols"))]);
            let m2 = zeros(oa.attr("rows"), am.attr("cols")).m("row_join", args![oa]);
            ss(
                m1.m("col_join", args![m2]),
                bm.m("col_join", args![part(b, 1)]),
                cm.m("row_join", args![part(b, 2)]),
                dm + part(b, 3),
            )
        }
        "__sub__" => a + -b,
        "__rsub__" => b + -a,
        "__mul__" if scalar => ss(am, bm, apply(&cm, "*"), apply(&dm, "*")),
        "__rmul__" if scalar => ss(am, apply(&bm, "*"), cm, apply(&dm, "*")),
        "__mul__" | "__rmul__" => {
            if !is(b, &[C::StateSpace]) {
                value_error("Multiplication is only supported for 2 State Space models.");
            }
            if a.attr("num_inputs") != b.attr("num_outputs") {
                shape_error("Systems with incompatible inputs and outputs cannot be multiplied.");
            }
            let [oa, ob, oc, od] = [0, 1, 2, 3].map(|i: usize| part(b, i));
            let m1 = oa.m("row_join", args![zeros(oa.attr("rows"), am.attr("cols"))]);
            let m2 = (&bm * &oc).m("row_join", args![am]);
            ss(
                m1.m("col_join", args![m2]),
                ob.m("col_join", args![&bm * &od]),
                (&dm * &oc).m("row_join", args![cm]),
                &dm * &od,
            )
        }
        _ => return None,
    })
}

/// `a <op> b` where one is a system.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let mine = |o: &Obj| matches!(o, Obj::Expr(e) if is_system(e.cls()));
    if !mine(a) && !mine(b) {
        return None;
    }
    let name = match op {
        Kind::Add => "add",
        Kind::Sub => "sub",
        Kind::Mult => "mul",
        Kind::Div => "truediv",
        Kind::Pow => "pow",
        _ => return None,
    };
    let (x, y) = (V(a.clone()), V(b.clone()));
    let mut out = special(&x, &format!("__{name}__"), &y);
    // (the core's classes and Python's answer NotImplemented to a system)
    if out.is_none() && cls(&x) != cls(&y) {
        out = special(&y, &format!("__r{name}__"), &x);
    }
    Some(
        out.unwrap_or_else(|| {
            type_error(&format!(
                "unsupported operand type(s): '{}' and '{}'",
                type_name(a),
                type_name(b)
            ))
        })
        .0,
    )
}

/// `-system`.
pub(super) fn neg(e: &Expr) -> Option<Obj> {
    let args = list(e);
    Some(
        match e.cls() {
            C::TransferFunction | C::PIDController => tf(-&args[0], &args[1], &args[2]),
            C::Series | C::Parallel => {
                let this = v(e);
                series(vec![tf(-1, 1, &var(&this)), this])
            }
            C::MIMOSeries => {
                let mut args = args;
                args[0] = -&args[0];
                connect(C::MIMOSeries, args)
            }
            C::MIMOParallel => connect(C::MIMOParallel, args.iter().map(|a| -a).collect()),
            C::Feedback => feedback(-&args[0], -&args[1], &args[2].0),
            C::MIMOFeedback => mimo_feedback(-&args[0], -&args[1], &args[2].0),
            C::TransferFunctionMatrix => to_tfm(&-&expr_mat(e), &var(&v(e))),
            C::StateSpace => ss(args[0].clone(), args[1].clone(), -&args[2], -&args[3]),
            _ => return None,
        }
        .0,
    )
}

/// `str(system)` and `repr(system)`, for the classes with their own.
pub(super) fn text(e: &Expr, name: &str) -> Option<String> {
    let all = |f: fn(&V) -> String| {
        let texts: Vec<String> = list(e).iter().map(f).collect();
        texts.join(", ")
    };
    Some(match e.cls() {
        C::Series => format!("Series({})", all(V::repr)),
        C::Parallel => format!("Parallel({})", all(V::repr)),
        C::Feedback => format!("Feedback({})", all(V::str)),
        C::PIDController => {
            let k: Vec<String> = ["kp", "ki", "kd", "tf", "var"]
                .iter()
                .map(|n| v(e).attr(n).str())
                .collect();
            format!("PIDController({})", k.join(", "))
        }
        C::StateSpace if name == "__repr__" => {
            let m: Vec<String> = list(e).iter().map(V::repr).collect();
            format!("StateSpace(\n{})", m.join(",\n\n"))
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// functions

/// `gbt(tf, sample_per, alpha)`.
fn gbt(sys: &V, t: &V, alpha: &V) -> V {
    if !sys.attr("is_SISO").truthy() {
        raise(
            ErrorKind::NotImplementedError,
            "Not implemented for MIMO systems.",
        );
    }
    let z = var(sys);
    let coeffs = |p: V| p.m("as_poly", args![z]).m("all_coeffs", vec![]).items();
    let (np, dp) = (coeffs(sys.attr("num")), coeffs(sys.attr("den")));
    let alpha = f("Rational", args![alpha]).m("limit_denominator", args![1000]);
    let n = np.len().max(dp.len()) as i64 - 1;
    let build = |p: &[V]| {
        let terms = p.iter().rev().enumerate().map(|(i, c)| {
            let i = i as i64;
            (t.pow(n - i) * c * (&z - 1).pow(i) * (&alpha * &z + 1 - &alpha).pow(n - i)).0
        });
        coeffs(f("Add", terms.collect()))
    };
    let (num, den) = (build(&np), build(&dp));
    let para = den[0].clone();
    let scaled = |c: Vec<V>| v(c.iter().map(|c| c / &para).collect::<Vec<V>>()).0;
    V(Obj::tuple(vec![scaled(num), scaled(den)]))
}

/// The part that `phase_margin` and `gain_margin` share: the system at
/// `I*w`, `w` and `20*log(Abs(..), 10)`.
fn margins(system: &V) -> (V, V, V) {
    if !is_siso_class(system) {
        value_error("Margins are only applicable for SISO LTI systems.");
    }
    let w = fk("Dummy", args!["w"], vec![("real", Obj::Bool(true))]);
    let repl = v(s::imaginary_unit()) * &w;
    let expr = to_expr(system).expr();
    if expr.has_cls(C::Exp) {
        raise(
            ErrorKind::NotImplementedError,
            "Margins for systems with Time delay terms are not supported.",
        );
    }
    if expr.free_symbols().len() > 1 {
        value_error("Extra degree of freedom found.");
    }
    let w_expr = v(expr).m("subs", args![Obj::dict(vec![(var(system).0, repl.0)])]);
    let mag = 20 * f("log", args![f("Abs", args![w_expr]), 10]);
    (w_expr, w, mag)
}

/// `solveset(e, w, Interval(0, oo, left_open=True))`, as a list.
fn positive_solutions(e: V, w: &V) -> Vec<V> {
    let domain = fk(
        "Interval",
        args![0, s::infinity()],
        vec![("left_open", Obj::Bool(true))],
    );
    f("solveset", args![e, w, domain]).items()
}

/// `phase_margin(system)`.
fn phase_margin(system: &V) -> V {
    let (w_expr, w, mag) = margins(system);
    let pm = match positive_solutions(mag, &w).first() {
        None => sympify(&v(-180).0),
        Some(wcp) => {
            let half = || sympify(&v(180).0);
            let angle = f("arg", args![w_expr]) * half() / v(s::pi());
            (angle.m("subs", args![Obj::dict(vec![(w.0, wcp.0.clone())])]) + half()).op("%", 360)
        }
    };
    if pm.cmp(">=", 180) { pm - 360 } else { pm }
}

/// `gain_margin(system)`.
fn gain_margin(system: &V) -> V {
    let (w_expr, w, mag) = margins(system);
    let im = w_expr.m("as_real_imag", vec![]).at(1);
    let eq = f("numer", args![im.m("cancel", vec![])]);
    match positive_solutions(eq, &w).first() {
        None => v(s::infinity()),
        Some(wcg) => -mag.m("subs", args![Obj::dict(vec![(w.0, wcg.0.clone())])]),
    }
}

/// The module's functions.
pub(super) fn function(name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| V(o.expect("required"));
    Ok(match name {
        "gbt" => {
            let [tf, t, alpha] = a.bind(["tf", "sample_per", "alpha"], 3).map(need);
            gbt(&tf, &t, &alpha)
        }
        "bilinear" | "forward_diff" | "backward_diff" => {
            let [tf, t] = a.bind(["tf", "sample_per"], 2).map(need);
            let alpha = match name {
                "bilinear" => s::half(),
                "forward_diff" => s::zero(),
                _ => s::one(),
            };
            gbt(&tf, &t, &v(alpha))
        }
        "phase_margin" => {
            let [system] = a.bind(["system"], 1).map(need);
            phase_margin(&system)
        }
        "gain_margin" => {
            let [system] = a.bind(["system"], 1).map(need);
            gain_margin(&system)
        }
        _ => return Err(a),
    }
    .0)
}
