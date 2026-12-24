//! `sympy.physics.quantum.spin`: angular momentum. Its operators and
//! states, rotations, and coupling states to one of a definite total.

use super::cg::cg;
use super::gate::{qapply, run, to_i64};
use super::matrixutils::{dense, to_mat, zeros};
use super::{
    Module, Options, Printer, call, class_id, class_obj, construct, construct_with, expr, is,
    items, not_implemented, objs, option, plain_args, qexpr, set_option, text_value,
};
use crate::concrete::{Limit, sum};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, Hints, misc::sqrt};
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::mul::mul;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr, type_error, type_name};
use crate::parsing::matobj::wrap;
use crate::relational::{gt, lt};
use crate::symbol::{dummy, symbol};

pub(super) static MODULE: Module = Module {
    name: "spin",
    method,
    class_method,
    print: printing,
    function,
};

// ---------------------------------------------------------------------------
// helpers

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn hbar() -> Expr {
    crate::construct::raw(C::HBar, vec![])
}

fn product(v: &[&Expr]) -> Expr {
    v[1..].iter().fold(v[0].clone(), |a, b| ops::mul(&a, b))
}

fn total(v: Vec<Expr>) -> Expr {
    crate::add::add(v)
}

fn delta(a: &Expr, b: &Expr) -> Expr {
    functions::call(C::KroneckerDelta, vec![a.clone(), b.clone()])
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn greater(a: &Expr, b: &Expr) -> bool {
    gt(a, b).truthy()
}

fn less(a: &Expr, b: &Expr) -> bool {
    lt(a, b).truthy()
}

/// `e == int(e)`, for a number.
fn is_whole(e: &Expr) -> bool {
    match e.as_rational() {
        Some(_) => e.is_Integer(),
        None if e.is_number() => not_ported(format!("int() of a {}", e.class_name())),
        None => type_error("Cannot convert symbols to int"),
    }
}

/// `2*j`.
fn twice(j: &Expr) -> Expr {
    ops::mul(&int(2), j)
}

/// `m_values(j)`: `2*j + 1` and `j, j - 1, ..., -j`.
fn m_values(j: &Expr) -> (i64, Vec<Expr>) {
    let size = ops::add(&twice(j), &s::one());
    if !size.is_Integer() || !greater(&size, &s::zero()) {
        value_error("Only integer or half-integer values allowed for j");
    }
    let size = to_i64(&size);
    (size, (0..size).map(|i| ops::sub(j, &int(i))).collect())
}

fn symmetric(x: &Expr, j: &Expr) -> Limit {
    Limit::Seq(vec![Some(x.clone()), Some(ops::neg(j)), Some(j.clone())])
}

/// `e[i]` for a matrix that is an object.
fn entry(m: &Obj, i: &Expr) -> Expr {
    let m = to_mat(m);
    let i = to_i64(i);
    let i = if i < 0 { i + m.len() as i64 } else { i };
    if !(0..m.len() as i64).contains(&i) {
        raise(ErrorKind::IndexError, "Index out of range");
    }
    m.nth(i as usize)
}

fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

fn rewrite(e: &Expr, rule: &str) -> Expr {
    expr(dispatch::method(
        &Obj::Expr(e.clone()),
        "rewrite",
        vec![Obj::str(rule)],
        vec![],
    ))
}

fn j_of(e: &Expr) -> &Expr {
    e.arg(0)
}

fn m_of(e: &Expr) -> &Expr {
    e.arg(1)
}

fn is_coupled(e: &Expr) -> bool {
    is(e, "spin.CoupledSpinState")
}

/// The class of the package whose name is `name`.
fn class(name: &str) -> C {
    crate::testing::class_by_path(&format!("sympy.physics.quantum.spin.{name}"))
        .expect("a class of spin.py")
}

// ---------------------------------------------------------------------------
// methods

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    match class {
        "SpinOpBase" => return base_method(name, e, a),
        "Rotation" => return rotation_method(name, e, a),
        "WignerD" => {
            return Some(Obj::Expr(match name {
                "doit" => eval_wignerd(e),
                "_eval_wignerd" => eval_wignerd(e),
                "j" => e.arg(0).clone(),
                "m" => e.arg(1).clone(),
                "mp" => e.arg(2).clone(),
                "alpha" => e.arg(3).clone(),
                "beta" => e.arg(4).clone(),
                "gamma" => e.arg(5).clone(),
                _ => return None,
            }));
        }
        "SpinState" => return state_method(name, e, a),
        "CoupledSpinState" => return coupled_method(name, e, a),
        _ => {}
    }
    if let Some(basis) = name.strip_prefix("_represent_")
        && (class.contains("Ket") || class.contains("Bra"))
    {
        return ket_represent(class, basis, e, &a.kw);
    }
    operator_method(class, name, e, a)
}

/// `SpinOpBase`.
fn base_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    Some(match name {
        "name" => Obj::Expr(e.arg(0).clone()),
        "_represent_base" => {
            let j = match option(&a.kw, "j") {
                Some(j) => expr(j.clone()),
                None => s::half(),
            };
            let (size, mvals) = m_values(&j);
            let mut flat = vec![];
            for m in &mvals {
                for mp in &mvals {
                    flat.push(matrix_element(e, [&j, m, &j, mp])?);
                }
            }
            wrap(dense(size as usize, size as usize, flat))
        }
        "_apply_operator_TensorProduct" => {
            // Uncoupling operator is only easily found for coordinate basis
            // spin operators
            if !["JxOp", "JyOp", "JzOp"].contains(&e.class_name()) {
                not_implemented("");
            }
            let tp = expr(a.pos[0].clone());
            let result = (0..tp.args().len()).map(|n| {
                let mut arg = objs(tp.args());
                arg[n] = call(e, "_apply_operator", vec![arg[n].clone()], &vec![]);
                expr(construct_with(tp.cls(), &plain_args(arg)))
            });
            Obj::Expr(expand(&total(result.collect())))
        }
        "_apply_operator_Sum" => {
            let sum_ = expr(a.pos[0].clone());
            Obj::Expr(apply_operator_sum(e, &sum_))
        }
        "_eval_trace" => {
            let m = call(e, "_represent_default_basis", vec![], &vec![]);
            Obj::Expr(to_mat(&m).trace())
        }
        _ => {
            // _apply_operator_JxKet, _apply_operator_JxKetCoupled, ...
            let ket = name.strip_prefix("_apply_operator_")?;
            let orig_basis = ket.get(..2)?;
            Obj::Expr(apply_op(e, &expr(a.pos[0].clone()), orig_basis))
        }
    })
}

/// `SpinOpBase._apply_op(ket, orig_basis)`.
fn apply_op(e: &Expr, ket: &Expr, orig_basis: &str) -> Expr {
    let state = rewrite(ket, text_value(e, "basis"));
    let applied = ops::mul(e, &state);
    let ret = if is(&state, "state.State") {
        // If the state has only one term
        product(&[&ops::mul(&hbar(), m_of(&state)), &state])
    } else if state.is_cls(C::Sum) {
        apply_operator_sum(e, &state)
    } else {
        // state is a linear combination of states
        qapply(&applied)
    };
    if ret == applied {
        not_implemented("");
    }
    rewrite(&ret, orig_basis)
}

/// `SpinOpBase._apply_operator_Sum(s)`.
fn apply_operator_sum(e: &Expr, sum_: &Expr) -> Expr {
    let applied = ops::mul(e, sum_.arg(0));
    let new_func = qapply(&applied);
    if new_func == applied {
        not_implemented("");
    }
    let limits: Vec<Limit> = sum_.args()[1..].iter().cloned().map(Limit::Expr).collect();
    sum(&new_func, &limits)
}

/// `j*(j + 1) - m*(m + step)`.
fn ladder(j: &Expr, m: &Expr, step: i64) -> Expr {
    let one = s::one();
    let shifted = if step > 0 {
        ops::add(m, &one)
    } else {
        ops::sub(m, &one)
    };
    ops::sub(&ops::mul(j, &ops::add(j, &one)), &ops::mul(m, &shifted))
}

/// `e.matrix_element(j, m, jp, mp)`.
fn matrix_element(e: &Expr, [j, m, jp, mp]: [&Expr; 4]) -> Option<Expr> {
    let h = hbar();
    let shifted = |step| ops::add(mp, &int(step));
    let (result, column) = match e.class_name() {
        "JplusOp" => (ops::mul(&h, &sqrt(&ladder(j, mp, 1), None)), shifted(1)),
        "JminusOp" => (ops::mul(&h, &sqrt(&ladder(j, mp, -1), None)), shifted(-1)),
        "JzOp" => (ops::mul(&h, mp), mp.clone()),
        "J2Op" => {
            let square = ops::pow(&h, &int(2));
            let j1 = ops::add(j, &s::one());
            (product(&[&square, j, &j1]), mp.clone())
        }
        "Rotation" => {
            let d = wigner_d([jp, m, mp, e.arg(0), e.arg(1), e.arg(2)]);
            return Some(ops::mul(&d, &delta(j, jp)));
        }
        _ => return None,
    };
    Some(product(&[&result, &delta(m, &column), &delta(j, jp)]))
}

/// The methods of the operators themselves.
fn operator_method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let this = e.arg(0);
    let op = |cls| construct(cls, std::slice::from_ref(this));
    let (h, i) = (hbar(), s::imaginary_unit());
    let ih = ops::mul(&i, &h);
    let minus_ih = ops::mul(&ops::neg(&i), &h);
    let two = int(2);
    let square = |cls| ops::pow(&op(cls), &int(2));
    let r = match (class, name) {
        // commutators
        ("JplusOp", "_eval_commutator_JminusOp") => product(&[&two, &h, &op(C::JzOp)]),
        ("JxOp", "_eval_commutator_JyOp") => ops::mul(&ih, &op(C::JzOp)),
        ("JxOp", "_eval_commutator_JzOp") => ops::mul(&minus_ih, &op(C::JyOp)),
        ("JyOp", "_eval_commutator_JzOp") => ops::mul(&ih, &op(C::JxOp)),
        ("JyOp", "_eval_commutator_JxOp") => ops::mul(&minus_ih, &op(C::J2Op)),
        ("JzOp", "_eval_commutator_JxOp") => ops::mul(&ih, &op(C::JyOp)),
        ("JzOp", "_eval_commutator_JyOp") => ops::mul(&minus_ih, &op(C::JxOp)),
        ("JzOp", "_eval_commutator_JplusOp") => ops::mul(&h, &op(C::JplusOp)),
        ("JzOp", "_eval_commutator_JminusOp") => ops::mul(&ops::neg(&h), &op(C::JminusOp)),
        ("J2Op", name) if name.starts_with("_eval_commutator_") => s::zero(),
        // rewriting
        ("JplusOp", "_eval_rewrite_as_xyz") => ops::add(&op(C::JxOp), &ops::mul(&i, &op(C::JyOp))),
        ("JminusOp", "_eval_rewrite_as_xyz") => ops::sub(&op(C::JxOp), &ops::mul(&i, &op(C::JyOp))),
        ("JxOp", "_eval_rewrite_as_plusminus") => {
            ops::div(&ops::add(&op(C::JplusOp), &op(C::JminusOp)), &two)
        }
        ("JyOp", "_eval_rewrite_as_plusminus") => ops::div(
            &ops::sub(&op(C::JplusOp), &op(C::JminusOp)),
            &ops::mul(&two, &i),
        ),
        ("J2Op", "_eval_rewrite_as_xyz") => ops::add(
            &ops::add(&square(C::JxOp), &square(C::JyOp)),
            &square(C::JzOp),
        ),
        ("J2Op", "_eval_rewrite_as_plusminus") => {
            let (p, m) = (op(C::JplusOp), op(C::JminusOp));
            let both = ops::add(&ops::mul(&p, &m), &ops::mul(&m, &p));
            ops::add(&square(C::JzOp), &ops::mul(&s::half(), &both))
        }
        (_, "matrix_element") => {
            let v: Vec<Expr> = a.pos.iter().map(sympify_expr).collect();
            let [j, m, jp, mp] = v.as_slice() else {
                type_error("matrix_element() takes 5 positional arguments");
            };
            matrix_element(e, [j, m, jp, mp])?
        }
        // representing
        (_, "_represent_default_basis") => {
            return Some(call(e, "_represent_JzOp", vec![Obj::None], &a.kw));
        }
        ("JxOp" | "JyOp", "_represent_JzOp") => {
            let part = |cls| call(&op(cls), name, a.pos.clone(), &a.kw);
            let (jp, jm) = (part(C::JplusOp), part(C::JminusOp));
            let (sign, by) = if class == "JxOp" {
                ("+", two)
            } else {
                ("-", ops::mul(&two, &i))
            };
            return Some(dispatch::binary(
                "/",
                &dispatch::binary(sign, &jp, &jm),
                &Obj::Expr(by),
            ));
        }
        (_, "_represent_JzOp") => return Some(call(e, "_represent_base", a.pos.clone(), &a.kw)),
        // applying
        ("J2Op", name) if name.starts_with("_apply_operator_") => {
            let ket = expr(a.pos[0].clone());
            let j = j_of(&ket);
            let j1 = ops::add(j, &s::one());
            product(&[&ops::pow(&h, &two), j, &j1, &ket])
        }
        ("JplusOp" | "JminusOp", "_apply_operator_JzKet" | "_apply_operator_JzKetCoupled") => {
            let ket = expr(a.pos[0].clone());
            let (j, m) = (j_of(&ket), m_of(&ket));
            let numbers = [j, m].iter().all(|x| x.is_a(crate::generated::Tag::Number));
            let up = class == "JplusOp";
            if numbers {
                let end = if up {
                    crate::relational::ge(m, j)
                } else {
                    crate::relational::le(m, &ops::neg(j))
                };
                if end.truthy() {
                    return Some(Obj::Expr(s::zero()));
                }
            }
            let mut v = ket.args().to_vec();
            v[1] = if up {
                ops::add(m, &s::one())
            } else {
                ops::sub(m, &s::one())
            };
            let factor = sqrt(&ladder(j, m, if up { 1 } else { -1 }), None);
            product(&[&h, &factor, &construct(ket.cls(), &v)])
        }
        ("JxOp" | "JyOp", "_apply_operator_JzKet" | "_apply_operator_JzKetCoupled") => {
            let part = |cls| expr(call(&op(cls), name, a.pos.clone(), &a.kw));
            let (jp, jm) = (part(C::JplusOp), part(C::JminusOp));
            if class == "JxOp" {
                ops::div(&ops::add(&jp, &jm), &two)
            } else {
                ops::div(&ops::sub(&jp, &jm), &ops::mul(&two, &i))
            }
        }
        _ => return None,
    };
    Some(Obj::Expr(r))
}

// ---------------------------------------------------------------------------
// rotations

/// `WignerD(j, m, mp, alpha, beta, gamma)`.
fn wigner_d(v: [&Expr; 6]) -> Expr {
    crate::construct::raw(C::WignerD, v.into_iter().cloned().collect())
}

fn rotation_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let (alpha, beta, gamma) = (e.arg(0), e.arg(1), e.arg(2));
    Some(match name {
        "alpha" => Obj::Expr(alpha.clone()),
        "beta" => Obj::Expr(beta.clone()),
        "gamma" => Obj::Expr(gamma.clone()),
        "_eval_inverse" => Obj::Expr(construct(
            C::Rotation,
            &[ops::neg(gamma), ops::neg(beta), ops::neg(alpha)],
        )),
        "matrix_element" => return operator_method("Rotation", name, e, a),
        "_represent_default_basis" => call(e, "_represent_JzOp", vec![Obj::None], &a.kw),
        "_represent_JzOp" => call(e, "_represent_base", a.pos.clone(), &a.kw),
        "_represent_base" => {
            let j = option(&a.kw, "j").map_or_else(s::half, sympify_expr);
            let evaluate = option(&a.kw, "doit").is_some_and(Obj::truthy);
            let (size, mvals) = m_values(&j);
            let mut flat = vec![];
            for m in &mvals {
                for mp in &mvals {
                    let me = matrix_element(e, [&j, m, &j, mp])?;
                    flat.push(if evaluate {
                        me.doit(&Hints::default())
                    } else {
                        me
                    });
                }
            }
            wrap(dense(size as usize, size as usize, flat))
        }
        "_apply_operator_uncoupled" | "_apply_operator_coupled" => {
            let state = class_id(&a.pos[0])?;
            Obj::Expr(rotate(e, state, &expr(a.pos[1].clone()), &a.kw))
        }
        _ => {
            // _apply_operator_JxKet, _apply_operator_JxKetCoupled, ...
            let state = class(name.strip_prefix("_apply_operator_")?);
            Obj::Expr(rotate(e, state, &expr(a.pos[0].clone()), &a.kw))
        }
    })
}

/// `Rotation._apply_operator_uncoupled(state, ket, dummy=True)`, and
/// `_apply_operator_coupled`, which only passes more args on.
fn rotate(e: &Expr, state: C, ket: &Expr, options: &Options) -> Expr {
    let (j, m) = (j_of(ket), m_of(ket));
    let term = |mp: &Expr| {
        let d = wigner_d([j, m, mp, e.arg(0), e.arg(1), e.arg(2)]);
        let mut v = ket.args().to_vec();
        v[1] = mp.clone();
        (d, construct(state, &v))
    };
    if j.is_number() {
        let mvals = m_values(j).1;
        let terms = mvals.iter().map(|mp| {
            let (d, state) = term(mp);
            ops::mul(&eval_wignerd(&d), &state)
        });
        return total(terms.collect());
    }
    let mp = if option(options, "dummy").is_none_or(Obj::truthy) {
        dummy(Some("mp"), &[])
    } else {
        symbol("mp")
    };
    let (d, state) = term(&mp);
    sum(&ops::mul(&d, &state), &[symmetric(&mp, j)])
}

/// `binomial(n, k)`.
fn binomial(n: &Expr, k: &Expr) -> Expr {
    functions::call(C::Binomial, vec![n.clone(), k.clone()])
}

fn factorial(n: &Expr) -> Expr {
    functions::call(C::Factorial, vec![n.clone()])
}

fn exp(e: &Expr) -> Expr {
    functions::exp(e)
}

/// `d^j_{m,mp}(pi/2)`: Varshalovich Equation (5), Section 4.16, page 113,
/// setting alpha=gamma=0.
fn small_d(j: &Expr, m: &Expr, mp: &Expr) -> Expr {
    let minus = s::negative_one();
    let (j_plus, j_minus) = (ops::add(j, mp), ops::sub(j, mp));
    let last = ops::add(&twice(j), &s::one());
    if !last.is_Integer() {
        type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            last.class_name()
        ));
    }
    let mut r = s::zero();
    for k in 0..to_i64(&last) {
        let k = int(k);
        if greater(&k, &j_plus) || greater(&k, &ops::sub(j, m)) || less(&k, &ops::sub(mp, m)) {
            continue;
        }
        let term = product(&[
            &ops::pow(&minus, &k),
            &binomial(&j_plus, &k),
            &binomial(&j_minus, &ops::sub(&ops::add(&k, m), mp)),
        ]);
        r = ops::add(&r, &term);
    }
    let ratio = ops::div(
        &ops::mul(&factorial(&ops::add(j, m)), &factorial(&ops::sub(j, m))),
        &ops::mul(&factorial(&j_plus), &factorial(&j_minus)),
    );
    let sign = ops::pow(&minus, &ops::sub(m, mp));
    let factor = ops::mul(&ops::div(&sign, &ops::pow(&int(2), j)), &sqrt(&ratio, None));
    ops::mul(&r, &factor)
}

/// `WignerD._eval_wignerd()`.
fn eval_wignerd(e: &Expr) -> Expr {
    let [j, m, mp, alpha, beta, gamma] = [0, 1, 2, 3, 4, 5].map(|i| e.arg(i));
    let zero = s::zero();
    let i = s::imaginary_unit();
    if py_eq(alpha, &zero) && py_eq(beta, &zero) && py_eq(gamma, &zero) {
        return delta(m, mp);
    }
    if !j.is_number() {
        value_error(format!(
            "j parameter must be numerical to evaluate, got {j}"
        ));
    }
    let half_pi = ops::div(&s::pi(), &int(2));
    let r = if *beta == half_pi {
        small_d(j, m, mp)
    } else {
        // Varshalovich Equation(5), Section 4.7.2, page 87, where we set
        // beta1=beta2=pi/2, and we get alpha=gamma=pi/2 and beta=phi+pi,
        // then we use the Eq. (1), Section 4.4. page 79, to simplify:
        // d(j, m, mp, beta+pi) = (-1)**(j-mp)*d(j, m, -mp, beta)
        // This happens to be almost the same as in Eq.(10), Section 4.16,
        // except that we need to substitute -mp for mp.
        let minus_mp = ops::neg(mp);
        let mut r = zero;
        for mpp in &m_values(j).1 {
            let angle = ops::mul(&ops::neg(mpp), beta);
            let cos = functions::call(C::Cos, vec![angle.clone()]);
            let sin = functions::call(C::Sin, vec![angle]);
            let term = product(&[
                &small_d(j, m, mpp),
                &ops::add(&cos, &ops::mul(&i, &sin)),
                &small_d(j, mpp, &minus_mp),
            ]);
            r = ops::add(&r, &term);
        }
        // Empirical normalization factor so results match Varshalovich
        // Tables 4.3-4.12
        let power = ops::pow(&i, &ops::sub(&ops::sub(&twice(j), m), mp));
        let sign = ops::pow(&int(-1), &twice(m));
        // Finally, simplify the whole expression
        simplify(&product(&[&r, &power, &sign]))
    };
    let phase = |x: &Expr, angle: &Expr| exp(&product(&[&ops::neg(&i), x, angle]));
    ops::mul(&r, &ops::mul(&phase(m, alpha), &phase(mp, gamma)))
}

/// `simplify(r)`.
///
/// What it does to numbers is known without it: an atom comes back at once,
/// and `p/q*sqrt(n)`, which is all that angles of whole quarter turns give,
/// is never changed (checked on SymPy for 34 `n` with 132 fractions each).
fn simplify(r: &Expr) -> Expr {
    let root = |e: &Expr| e.is_Pow() && e.arg(0).is_Integer() && *e.arg(1) == s::half();
    let known = r.args().is_empty()
        || root(r)
        || r.is_Mul() && r.args().len() == 2 && r.arg(0).is_Rational() && root(r.arg(1));
    if known {
        return r.clone();
    }
    let f = dispatch::object("sympy.simplify.simplify.simplify", false);
    expr(dispatch::call(&f, vec![Obj::Expr(r.clone())], vec![]))
}

// ---------------------------------------------------------------------------
// states

/// The checks of `SpinState.__new__(cls, j, m)`.
fn check_state(j: &Expr, m: &Expr) {
    if j.is_number() {
        if !is_whole(&twice(j)) {
            value_error(format!("j must be integer or half-integer, got: {j}"));
        }
        if less(j, &s::zero()) {
            value_error(format!("j must be >= 0, got: {j}"));
        }
    }
    if m.is_number() && !is_whole(&twice(m)) {
        value_error(format!("m must be integer or half-integer, got: {m}"));
    }
    if j.is_number() && m.is_number() {
        if greater(&ops::abs(m), j) {
            value_error(format!(
                "Allowed values for m are -j <= m <= j, got j, m: {j}, {m}"
            ));
        }
        if !is_whole(&ops::sub(j, m)) {
            value_error(format!(
                "Both j and m must be integer or half-integer, got j, m: {j}, {m}"
            ));
        }
    }
}

/// Two spaces coupled, by the numbers of the spins in each.
type Coupling = (Vec<i64>, Vec<i64>);

/// `list[n - 1]`.
fn at<T>(v: &[T], n: i64) -> usize {
    let i = if n < 1 { n - 1 + v.len() as i64 } else { n - 1 };
    if !(0..v.len() as i64).contains(&i) {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    i as usize
}

/// `sorted(n1 + n2)`.
pub(super) fn joined(n1: &[i64], n2: &[i64]) -> Vec<i64> {
    let mut v = [n1, n2].concat();
    v.sort_unstable();
    v
}

/// `_build_coupled(jcoupling, length)`: `coupled_n` and `coupled_jn`.
fn build_coupled(jcoupling: &[(i64, i64, Expr)], length: usize) -> (Vec<Coupling>, Vec<Expr>) {
    let mut n_list: Vec<Vec<i64>> = (1..=length as i64).map(|n| vec![n]).collect();
    let mut coupled_jn = vec![];
    let mut coupled_n = vec![];
    for (n1, n2, j_new) in jcoupling {
        coupled_jn.push(j_new.clone());
        let pair = (
            n_list[at(&n_list, *n1)].clone(),
            n_list[at(&n_list, *n2)].clone(),
        );
        let n_sort = joined(&pair.0, &pair.1);
        coupled_n.push(pair);
        let first = at(&n_list, n_sort[0]);
        n_list[first] = n_sort;
    }
    (coupled_n, coupled_jn)
}

/// The triples of a coupled state's fourth arg.
fn triples(jcoupling: &Expr) -> Vec<(i64, i64, Expr)> {
    jcoupling
        .args()
        .iter()
        .map(|t| (to_i64(t.arg(0)), to_i64(t.arg(1)), t.arg(2).clone()))
        .collect()
}

/// `state.coupled_n` and `state.coupled_jn`.
pub(super) fn couplings(e: &Expr) -> (Vec<Coupling>, Vec<Expr>) {
    build_coupled(&triples(e.arg(3)), e.arg(2).args().len())
}

fn is_sequence(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_) | Obj::List(_) => true,
        Obj::Expr(e) => e.is_cls(C::Tuple),
        _ => false,
    }
}

/// The checks and the args of `CoupledSpinState.__new__(cls, j, m, jn,
/// *jcoupling)`.
fn coupled_args(a: &Args) -> Vec<Expr> {
    if a.pos.len() < 3 {
        type_error("__new__() missing required positional arguments: 'j', 'm', 'jn'");
    }
    // Check j and m values using SpinState
    let (j, m) = (sympify_expr(&a.pos[0]), sympify_expr(&a.pos[1]));
    check_state(&j, &m);
    // Build and check coupling scheme from arguments
    let jn = &a.pos[2];
    if !is_sequence(jn) {
        type_error(format!(
            "jn must be Tuple, list or tuple, got {}",
            type_name(jn)
        ));
    }
    let jn: Vec<Expr> = items(jn).iter().map(sympify_expr).collect();
    let len = jn.len() as i64;
    let jcoupling: Vec<[Expr; 3]> = match &a.pos[3..] {
        [] => {
            // Use default coupling scheme
            let mut v: Vec<[Expr; 3]> = (2..len)
                .map(|n| [int(1), int(n), total(jn[..n as usize].to_vec())])
                .collect();
            v.push([int(1), int(len), j.clone()]);
            if v.len() as i64 != len - 1 {
                value_error("jcoupling must have length of len(jn) - 1");
            }
            v
        }
        // Use specified coupling scheme
        [jcoupling] => {
            if !is_sequence(jcoupling) {
                type_error("jcoupling must be Tuple, list or tuple");
            }
            let terms = items(jcoupling);
            if !terms.iter().all(is_sequence) {
                type_error("All elements of jcoupling must be list, tuple or Tuple");
            }
            if terms.len() as i64 != len - 1 {
                value_error("jcoupling must have length of len(jn) - 1");
            }
            let terms = terms.iter().map(|t| {
                let v: Vec<Expr> = items(t).iter().map(sympify_expr).collect();
                <[Expr; 3]>::try_from(v)
                    .unwrap_or_else(|_| value_error("All elements of jcoupling must have length 3"))
            });
            terms.collect()
        }
        more => type_error(format!(
            "CoupledSpinState only takes 3 or 4 arguments, got: {}",
            more.len() + 3
        )),
    };
    // Check values in coupling scheme give physical state
    let half_integer = |ji: &Expr| !ji.is_number() || is_whole(&twice(ji));
    if !jn.iter().all(half_integer) {
        value_error("All elements of jn must be integer or half-integer");
    }
    if jcoupling
        .iter()
        .any(|[n1, n2, _]| !is_whole(n1) || !is_whole(n2))
    {
        value_error("Indices in jcoupling must be integers");
    }
    let numbers: Vec<(i64, i64, Expr)> = jcoupling
        .iter()
        .map(|[n1, n2, ji]| (to_i64(n1), to_i64(n2), ji.clone()))
        .collect();
    if numbers
        .iter()
        .any(|(n1, n2, _)| [n1, n2].iter().any(|n| **n < 1 || **n > len))
    {
        value_error("Indices must be between 1 and the number of coupled spin spaces");
    }
    if !numbers.iter().all(|(_, _, ji)| half_integer(ji)) {
        value_error("All coupled j values in coupling scheme must be integer or half-integer");
    }
    let (coupled_n, coupled_jn) = build_coupled(&numbers, jn.len());
    let mut jvals = jn.clone();
    for ((n1, n2), j3) in coupled_n.iter().zip(&coupled_jn) {
        let first = |n: &[i64]| *n.iter().min().expect("not empty") as usize - 1;
        let (j1, j2) = (&jvals[first(n1)], &jvals[first(n2)]);
        if [j1, j2, j3].iter().all(|j| j.is_number()) {
            if less(&ops::add(j1, j2), j3) {
                value_error("All couplings must have j1+j2 >= j3");
            }
            if greater(&ops::abs(&ops::sub(j1, j2)), j3) {
                value_error("All couplings must have |j1+j2| <= j3");
            }
        }
        jvals[first(&joined(n1, n2))] = j3.clone();
    }
    if jcoupling.last().is_some_and(|t| t[2] != j) {
        value_error("Last j value coupled together must be the final j of the state");
    }
    let tuple = |v: Vec<Expr>| crate::construct::raw(C::Tuple, v);
    let jcoupling = tuple(jcoupling.into_iter().map(|t| tuple(t.to_vec())).collect());
    vec![j, m, tuple(jn), jcoupling]
}

fn state_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    Some(match name {
        "j" => Obj::Expr(j_of(e).clone()),
        "m" => Obj::Expr(m_of(e).clone()),
        "_represent_base" => wrap(represent_base(e, &a.kw)),
        "_eval_rewrite_as_Jx" | "_eval_rewrite_as_Jy" | "_eval_rewrite_as_Jz" => {
            let basis = &name["_eval_rewrite_as_".len()..];
            let coupled = if is_coupled(e) { "Coupled" } else { "" };
            let kind = if super::is_bra(e) { "Bra" } else { "Ket" };
            let evect = class(&format!("{basis}{kind}{coupled}"));
            Obj::Expr(rewrite_basis(e, basis, evect, &a.kw))
        }
        "_eval_innerproduct_JxBra" | "_eval_innerproduct_JyBra" | "_eval_innerproduct_JzBra" => {
            let basis = &name["_eval_innerproduct_".len()..][..2];
            let bra = expr(a.pos[0].clone());
            let (j, bra_j) = (j_of(e), j_of(&bra));
            let same = delta(j, bra_j);
            let dual = class_id(&call(&bra, "dual_class", vec![], &vec![]))?;
            let by = if dual != e.cls() {
                let represent = format!("_represent_{basis}Op");
                let column = call(e, &represent, vec![Obj::None], &vec![]);
                entry(&column, &ops::sub(bra_j, m_of(&bra)))
            } else {
                ops::mul(&delta(j, bra_j), &delta(m_of(e), m_of(&bra)))
            };
            Obj::Expr(ops::mul(&same, &by))
        }
        "_eval_trace" => {
            let bra = expr(a.pos[0].clone());
            Obj::Expr(ops::mul(&bra, e).doit(&Hints::default()))
        }
        _ => return None,
    })
}

/// `SpinState._represent_base(alpha=0, beta=0, gamma=0)`.
fn represent_base(e: &Expr, options: &Options) -> Mat {
    let angle = |name| option(options, name).map_or_else(s::zero, sympify_expr);
    let (alpha, beta, gamma) = (angle("alpha"), angle("beta"), angle("gamma"));
    let (j, m) = (j_of(e), m_of(e));
    let (size, mvals) = m_values(j);
    let column = mvals.iter().map(|mval| {
        let d = wigner_d([j, mval, m, &alpha, &beta, &gamma]);
        if m.is_number() { eval_wignerd(&d) } else { d }
    });
    dense(size as usize, 1, column.collect())
}

/// `represent(state, basis=basis, **options)`, `basis` being `Jx`, `Jy` or
/// `Jz`.
fn represent_in(e: &Expr, basis: &str, options: &Options) -> Obj {
    let mut options = options.clone();
    let basis = construct(class(&format!("{basis}Op")), &[symbol("J")]);
    set_option(&mut options, "basis", Obj::Expr(basis));
    run("represent.represent", vec![Obj::Expr(e.clone())], &options)
}

/// Where the states of total `j` start in the basis of a coupled space.
fn coupled_start(j: &Expr) -> Expr {
    if is_whole(j) {
        return ops::pow(j, &int(2));
    }
    let one = s::one();
    let (below, above) = (ops::sub(&twice(j), &one), ops::add(&twice(j), &one));
    ops::div(&ops::mul(&below, &above), &int(4))
}

/// `SpinState._rewrite_basis(basis, evect, **options)`.
fn rewrite_basis(e: &Expr, basis: &str, evect: C, options: &Options) -> Expr {
    let j = j_of(e);
    let rest = &e.args()[2..];
    let state = |m: Expr| construct(evect, &[&[j.clone(), m], rest].concat());
    if j.is_number() {
        let start = if is_coupled(e) {
            coupled_start(j)
        } else {
            s::zero()
        };
        let vect = represent_in(e, basis, options);
        let terms = (0..to_i64(&ops::add(&twice(j), &s::one()))).map(|i| {
            let i = int(i);
            ops::mul(
                &entry(&vect, &ops::add(&start, &i)),
                &state(ops::sub(j, &i)),
            )
        });
        let result = total(terms.collect());
        if is_coupled(e) && matches!(option(options, "coupled"), Some(Obj::Bool(false))) {
            return uncouple(&result, None, None);
        }
        return result;
    }
    // make sure not to introduce a symbol already in the state
    let mut mi = symbol("mi");
    if e.subs(&mi, &s::zero()) != *e {
        mi = symbol("mi1");
    }
    let mut test_args = vec![Obj::Expr(s::zero()), Obj::Expr(mi.clone())];
    if is_coupled(e) {
        let zero = Obj::Expr(s::zero());
        test_args.push(Obj::tuple(vec![zero.clone(), zero]));
    }
    let test = expr(construct_with(e.cls(), &plain_args(test_args)));
    let mut d = entry(&represent_in(&test, basis, &vec![]), &s::zero());
    if !is(e, "state.Ket") {
        d = d.arg(0).clone();
    }
    let Some(angles) = d.args().get(3..6) else {
        not_ported("SpinState._rewrite_basis: the angles of the rotation");
    };
    if angles.iter().all(|a| py_eq(a, &s::zero())) {
        return e.clone();
    }
    let lt = wigner_d([j, &mi, m_of(e), &angles[0], &angles[1], &angles[2]]);
    sum(&ops::mul(&lt, &state(mi.clone())), &[symmetric(&mi, j)])
}

/// The `_represent_...` methods of the kets: the angles that turn the state
/// to the basis.
fn ket_represent(class: &str, basis: &str, e: &Expr, options: &Options) -> Option<Obj> {
    let coupled = class.ends_with("Coupled");
    if basis == "default_basis" {
        let own = if coupled { "Jz" } else { &class[..2] };
        let name = format!("_represent_{own}Op");
        return Some(call(e, &name, vec![Obj::None], options));
    }
    // in halves of pi
    let (alpha, beta, gamma) = match (&class[..2], basis) {
        ("Jx", "JxOp") | ("Jy", "JyOp") | ("Jz", "JzOp") => (0, 0, 0),
        ("Jx", "JyOp") => (3, 0, 0),
        ("Jx", "JzOp") => (0, 1, 0),
        ("Jy", "JxOp") => (0, 0, 1),
        ("Jy", "JzOp") => (3, -1, 1),
        ("Jz", "JxOp") => (0, 3, 0),
        ("Jz", "JyOp") => (3, 1, 1),
        _ => return None,
    };
    let mut options = options.clone();
    for (name, n) in [("alpha", alpha), ("beta", beta), ("gamma", gamma)] {
        if n != 0 {
            let angle = ops::mul(&s::pi(), &Expr::rational(n, 2));
            set_option(&mut options, name, Obj::Expr(angle));
        }
    }
    let base = if coupled {
        "_represent_coupled_base"
    } else {
        "_represent_base"
    };
    Some(call(e, base, vec![], &options))
}

fn coupled_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let ints = |v: &[i64]| Obj::list(v.iter().map(|n| Obj::Int((*n).into())).collect());
    Some(match name {
        "jn" => Obj::Expr(e.arg(2).clone()),
        "coupling" => Obj::Expr(e.arg(3).clone()),
        "coupled_jn" => Obj::list(objs(&couplings(e).1)),
        "coupled_n" => {
            let v = couplings(e).0;
            Obj::list(
                v.iter()
                    .map(|(x, y)| Obj::tuple(vec![ints(x), ints(y)]))
                    .collect(),
            )
        }
        "_represent_coupled_base" => {
            let j = j_of(e);
            if !j.is_number() {
                value_error("State must not have symbolic j value to represent");
            }
            let dimension = super::hilbert::dimension(&qexpr::hilbert_space(e));
            if !dimension.is_number() {
                value_error("State must not have symbolic j values to represent");
            }
            let mut result = zeros(to_i64(&dimension) as usize, 1);
            let start = to_i64(&coupled_start(j)) as usize;
            let evect = class_id(&call(e, "uncoupled_class", vec![], &vec![]))?;
            let state = construct(evect, &[j.clone(), m_of(e).clone()]);
            let column = represent_base(&state, &a.kw);
            if start + column.rows() > result.rows() {
                raise(
                    ErrorKind::ValueError,
                    "The Matrix `value` doesn't have the same dimensions as the in sub-Matrix",
                );
            }
            for i in 0..column.rows() {
                result.set(start + i, 0, column.nth(i));
            }
            wrap(result)
        }
        _ => return state_method(name, e, a),
    })
}

// ---------------------------------------------------------------------------
// class methods

fn class_method(owner: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    let infinite = || Obj::Expr(construct(C::ComplexSpace, &[s::infinity()]));
    Some(match (owner, name) {
        ("SpinOpBase" | "Rotation", "_eval_hilbert_space") => infinite(),
        ("Rotation", "_eval_args") => {
            let v = qexpr::qsympify_sequence(&items(a.pos.first()?));
            if v.len() != 3 {
                value_error("3 Euler angles required");
            }
            Obj::tuple(objs(&v))
        }
        ("Rotation", "D") => {
            let v = a
                .clone()
                .bind(["j", "m", "mp", "alpha", "beta", "gamma"], 6);
            let v = v.map(|x| sympify_expr(&x.expect("required")));
            Obj::Expr(crate::construct::raw(C::WignerD, v.to_vec()))
        }
        ("Rotation", "d") => {
            let v = a.clone().bind(["j", "m", "mp", "beta"], 4);
            let [j, m, mp, beta] = v.map(|x| sympify_expr(&x.expect("required")));
            let zero = s::zero();
            Obj::Expr(wigner_d([&j, &m, &mp, &zero, &beta, &zero]))
        }
        ("WignerD", "__new__") => {
            if a.pos.len() != 6 {
                value_error("6 parameters expected");
            }
            let e = crate::construct::raw(cls, a.pos.iter().map(sympify_expr).collect());
            Obj::Expr(if option(&a.kw, "evaluate").is_some_and(Obj::truthy) {
                eval_wignerd(&e)
            } else {
                e
            })
        }
        ("SpinState", "__new__") => {
            let v = a.clone().bind(["j", "m"], 2);
            let [j, m] = v.map(|x| sympify_expr(&x.expect("required")));
            check_state(&j, &m);
            Obj::Expr(qexpr::new(cls, objs(&[j, m])))
        }
        ("CoupledSpinState", "__new__") => {
            a.no_more_keywords();
            Obj::Expr(qexpr::new(cls, objs(&coupled_args(a))))
        }
        ("SpinState", "_eval_hilbert_space") => {
            let j = expr(items(a.pos.first()?)[0].clone());
            let size = ops::add(&twice(&j), &s::one());
            Obj::Expr(construct(C::ComplexSpace, &[size]))
        }
        ("CoupledSpinState", "_eval_hilbert_space") => {
            let jn = expr(items(a.pos.first()?)[2].clone());
            let j = total(jn.args().to_vec());
            let size = ops::add(&twice(&j), &s::one());
            let space = |x: Expr| construct(C::ComplexSpace, &[x]);
            Obj::Expr(if j.is_number() {
                let spaces = (1..=to_i64(&size)).rev().step_by(2).map(|x| space(int(x)));
                construct(C::DirectSumHilbertSpace, &spaces.collect::<Vec<_>>())
            } else {
                space(size)
            })
        }
        (_, "dual_class") => class_obj(class(&if owner.contains("Ket") {
            owner.replace("Ket", "Bra")
        } else {
            owner.replace("Bra", "Ket")
        })),
        (_, "coupled_class") => class_obj(class(&format!("{owner}Coupled"))),
        (_, "uncoupled_class") => class_obj(class(owner.strip_suffix("Coupled")?)),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// printing

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    let numbers = |v: &[i64]| v.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
    Some(match (class, name) {
        ("SpinOpBase", "_print_contents") => format!("{}{}", e.arg(0), text_value(e, "_coord")),
        ("SpinOpBase", "_print_contents_latex") => {
            format!("{}_{}", e.arg(0), text_value(e, "_coord"))
        }
        ("J2Op", "_print_contents_latex") => format!("{}^2", e.arg(0)),
        ("Rotation", "_print_operator_name") => "R".to_string(),
        ("Rotation", "_print_operator_name_latex") => r"\mathcal{R}".to_string(),
        ("WignerD", "_latex") => {
            let v: Vec<String> = e.args().iter().map(|a| p.print(a)).collect();
            let zero = |i: usize| py_eq(e.arg(i), &s::zero());
            if zero(3) && zero(5) {
                format!(r"d^{{{}}}_{{{},{}}}\left({}\right)", v[0], v[1], v[2], v[4])
            } else {
                format!(
                    r"D^{{{}}}_{{{},{}}}\left({},{},{}\right)",
                    v[0], v[1], v[2], v[3], v[4], v[5]
                )
            }
        }
        ("CoupledSpinState", "_print_label" | "_print_label_latex") => {
            let latex = name == "_print_label_latex";
            let mut label = vec![p.print(j_of(e)), p.print(m_of(e))];
            for (i, ji) in e.arg(2).args().iter().enumerate() {
                let ji = p.print(ji);
                label.push(if latex {
                    format!("j_{{{}}}={ji}", i + 1)
                } else {
                    format!("j{}={ji}", i + 1)
                });
            }
            let (coupled_n, coupled_jn) = couplings(e);
            let inner = coupled_jn.len() - 1;
            for (jn, (n1, n2)) in coupled_jn[..inner].iter().zip(&coupled_n) {
                let (n, jn) = (numbers(&joined(n1, n2)), p.print(jn));
                label.push(if latex {
                    format!("j_{{{n}}}={jn}")
                } else {
                    format!("j({n})={jn}")
                });
            }
            label.join(",")
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// Coupling/uncoupling

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    Some(match name {
        "m_values" => {
            let [j] = a.bind(["j"], 1);
            let (size, v) = m_values(&sympify_expr(&j?));
            Obj::tuple(vec![Obj::Expr(int(size)), Obj::list(objs(&v))])
        }
        "couple" => {
            let [e, list] = a.bind(["expr", "jcoupling_list"], 1);
            Obj::Expr(couple(&expr(e?), given(list).as_ref()))
        }
        "uncouple" => {
            let [e, jn, list] = a.bind(["expr", "jn", "jcoupling_list"], 1);
            let (jn, list) = (given(jn), given(list));
            Obj::Expr(uncouple(&expr(e?), jn.as_ref(), list.as_ref()))
        }
        _ => return None,
    })
}

/// `couple(expr, jcoupling_list)`.
fn couple(e: &Expr, jcoupling_list: Option<&Obj>) -> Expr {
    let mut e = e.clone();
    for tp in e.atoms_where(|t| t.is_cls(C::QuantumTensorProduct)) {
        // Allow other tensor products to be in expression
        if !tp.args().iter().all(|state| is(state, "spin.SpinState")) {
            continue;
        }
        // If tensor product has all spin states, raise error for invalid
        // tensor product state
        if tp.args().iter().any(|state| state.cls() != tp.arg(0).cls()) {
            type_error("All states must be the same basis");
        }
        e = e.subs(&tp, &couple_state(&tp, jcoupling_list));
    }
    e
}

fn number(o: &Obj) -> i64 {
    to_i64(&sympify_expr(o))
}

/// `Add(*[v[n - 1] for n in numbers])`.
fn sum_at(v: &[Expr], numbers: &[i64]) -> Expr {
    total(numbers.iter().map(|n| v[at(v, *n)].clone()).collect())
}

fn min(v: &[i64]) -> i64 {
    *v.iter().min().expect("not empty")
}

/// `coeff*state` for the args of its coefficients.
fn cg_product(terms: &[[Expr; 6]], evaluate: bool) -> Expr {
    mul(terms
        .iter()
        .map(|t| {
            let c = cg(t.each_ref());
            if evaluate { super::cg::doit(&c) } else { c }
        })
        .collect())
}

/// `_couple(tp, jcoupling_list)`.
fn couple_state(tp: &Expr, jcoupling_list: Option<&Obj>) -> Expr {
    let states = tp.args();
    let len = states.len();
    let coupled_evect = class_id(&call(&states[0], "coupled_class", vec![], &vec![]))
        .expect("coupled_class gives a class");
    // Define default coupling if none is specified
    let pairs: Vec<(i64, i64)> = match jcoupling_list {
        None => (2..=len as i64).map(|n| (1, n)).collect(),
        Some(list) => {
            let list: Vec<Vec<Obj>> = items(list).iter().map(items).collect();
            // Check jcoupling_list valid
            if list.len() != len - 1 {
                type_error(format!("jcoupling_list must be length {}", len - 1));
            }
            if list.iter().any(|c| c.len() != 2) {
                value_error("Each coupling must define 2 spaces");
            }
            list.iter()
                .map(|c| (number(&c[0]), number(&c[1])))
                .collect()
        }
    };
    if pairs.iter().any(|(n1, n2)| n1 == n2) {
        value_error("Spin spaces cannot couple to themselves");
    }
    let mut used = vec![false; len];
    for (n1, n2) in &pairs {
        if used[at(&used, *n1)] || used[at(&used, *n2)] {
            value_error("Spaces coupling j_n's are referenced by smallest n value");
        }
        let last = at(&used, *n1.max(n2));
        used[last] = true;
    }
    // j values of states to be coupled together
    let jn: Vec<Expr> = states.iter().map(|s| j_of(s).clone()).collect();
    let mn: Vec<Expr> = states.iter().map(|s| m_of(s).clone()).collect();
    let jn_tuple = crate::construct::raw(C::Tuple, jn.clone());
    // Create coupling_list, which defines all the couplings between all
    // the spaces from jcoupling_list
    let mut coupling_list: Vec<Coupling> = vec![];
    let mut n_list: Vec<Vec<i64>> = (1..=len as i64).map(|n| vec![n]).collect();
    for (n1, n2) in &pairs {
        // List of all n's coupled in first and second spaces
        let j1_n = n_list[at(&n_list, *n1)].clone();
        let j2_n = n_list[at(&n_list, *n2)].clone();
        // Set new j_n to be coupling of all j_n in both first and second
        let first = at(&n_list, *n1.min(n2));
        n_list[first] = joined(&j1_n, &j2_n);
        coupling_list.push((j1_n, j2_n));
    }
    let coupled = |j: &Expr, m: &Expr, jcoupling: Vec<Obj>| {
        let v = vec![
            Obj::Expr(j.clone()),
            Obj::Expr(m.clone()),
            Obj::Expr(jn_tuple.clone()),
            Obj::list(jcoupling),
        ];
        expr(construct_with(coupled_evect, &plain_args(v)))
    };
    let triple = |j1_n: &[i64], j2_n: &[i64], j3: &Expr| {
        let n = |v| Obj::Int(min(v).into());
        Obj::tuple(vec![n(j1_n), n(j2_n), Obj::Expr(j3.clone())])
    };
    let numerical = jn.iter().chain(&mn).all(Expr::is_number);
    // One product of coefficients: `third` gives the total of a coupling
    let term = |third: &mut dyn FnMut(usize, &Expr, &Expr) -> Expr| {
        let mut cg_terms: Vec<[Expr; 6]> = vec![];
        let mut coupled_j = jn.clone();
        let mut jcoupling = vec![];
        for (i, (j1_n, j2_n)) in coupling_list.iter().enumerate() {
            let j1 = coupled_j[min(j1_n) as usize - 1].clone();
            let j2 = coupled_j[min(j2_n) as usize - 1].clone();
            let j3 = third(i, &j1, &j2);
            coupled_j[min(j1_n).min(min(j2_n)) as usize - 1] = j3.clone();
            let (m1, m2) = (sum_at(&mn, j1_n), sum_at(&mn, j2_n));
            let m3 = ops::add(&m1, &m2);
            jcoupling.push(triple(j1_n, j2_n, &j3));
            cg_terms.push([j1, m1, j2, m2, j3, m3]);
        }
        (cg_terms, jcoupling)
    };
    if !numerical {
        // Symbolic coupling
        let (cg_terms, jcoupling) = term(&mut |i, _, _| {
            let n = [&coupling_list[i].0[..], &coupling_list[i].1[..]].concat();
            if n.len() == len {
                symbol("j")
            } else {
                let n: String = n.iter().map(i64::to_string).collect();
                symbol(&format!("j{n}"))
            }
        });
        let sum_terms: Vec<Limit> = cg_terms
            .iter()
            .map(|[j1, _, j2, _, j3, m3]| {
                Limit::Seq(vec![
                    Some(j3.clone()),
                    Some(m3.clone()),
                    Some(ops::add(j1, j2)),
                ])
            })
            .collect();
        let [.., j3, m3] = cg_terms.last().expect("two states or more");
        let state = coupled(j3, m3, jcoupling);
        return sum(&ops::mul(&cg_product(&cg_terms, false), &state), &sum_terms);
    }
    // Numerical coupling
    // Iterate over difference between maximum possible j value of each
    // coupling and the actual value
    let diff_max: Vec<i64> = coupling_list
        .iter()
        .map(|(n1, n2)| {
            let n = [&n1[..], &n2[..]].concat();
            let v = n
                .iter()
                .map(|n| ops::sub(&jn[at(&jn, *n)], &mn[at(&mn, *n)]));
            to_i64(&total(v.collect()))
        })
        .collect();
    let mut result = vec![];
    let n = coupling_list.len() as i64;
    for diff in 0..=*diff_max.last().expect("two states or more") {
        // Determine available configurations
        for config_num in 0..choose(diff + n - 1, diff) {
            let diff_list = confignum_to_difflist(config_num, diff, n);
            // Skip the configuration if non-physical
            // This is a lazy check for physical states given the loose
            // restrictions of diff_max
            if diff_list.iter().zip(&diff_max).any(|(d, m)| d > m) {
                continue;
            }
            // Determine term
            let (cg_terms, jcoupling) =
                term(&mut |i, j1, j2| ops::sub(&ops::add(j1, j2), &int(diff_list[i])));
            // Better checks that state is physical
            let unphysical = |[j1, _, j2, _, j3, m3]: &[Expr; 6]| {
                greater(&ops::abs(m3), j3)
                    || less(&ops::add(j1, j2), j3)
                    || greater(&ops::abs(&ops::sub(j1, j2)), j3)
            };
            if cg_terms.iter().any(unphysical) {
                continue;
            }
            let coeff = cg_product(&cg_terms, true);
            let [.., j3, m3] = cg_terms.last().expect("two states or more");
            result.push(ops::mul(&coeff, &coupled(j3, m3, jcoupling)));
        }
    }
    total(result)
}

/// `uncouple(expr, jn, jcoupling_list)`.
fn uncouple(e: &Expr, jn: Option<&Obj>, jcoupling_list: Option<&Obj>) -> Expr {
    let mut e = e.clone();
    for state in e.atoms_where(|t| is(t, "spin.SpinState")) {
        e = e.subs(&state, &uncouple_state(&state, jn, jcoupling_list));
    }
    e
}

/// `_uncouple(state, jn, jcoupling_list)`.
fn uncouple_state(state: &Expr, jn: Option<&Obj>, jcoupling_list: Option<&Obj>) -> Expr {
    let is_list = |o: &Obj| matches!(o, Obj::Tuple(_) | Obj::List(_));
    let (jn, coupled_n, coupled_jn, evect): (Vec<Expr>, _, _, _) = if is_coupled(state) {
        let (coupled_n, coupled_jn) = couplings(state);
        let evect = class_id(&call(state, "uncoupled_class", vec![], &vec![]));
        (
            state.arg(2).args().to_vec(),
            coupled_n,
            coupled_jn,
            evect.expect("uncoupled_class gives a class"),
        )
    } else {
        let Some(jn) = jn else {
            value_error("Must specify j-values for coupled state");
        };
        if !is_list(jn) {
            type_error("jn must be list or tuple");
        }
        let jn: Vec<Expr> = items(jn).iter().map(sympify_expr).collect();
        let list: Vec<(i64, i64, Expr)> = match jcoupling_list {
            // Use default
            None => (1..jn.len())
                .map(|i| (1, 1 + i as i64, total(jn[..=i].to_vec())))
                .collect(),
            Some(list) => {
                if !is_list(list) {
                    type_error("jcoupling must be a list or tuple");
                }
                let list = items(list);
                if list.len() + 1 != jn.len() {
                    value_error("Must specify 2 fewer coupling terms than the number of j values");
                }
                list.iter()
                    .map(|t| match items(t).as_slice() {
                        [n1, n2, j] => (number(n1), number(n2), sympify_expr(j)),
                        _ => value_error("not enough values to unpack"),
                    })
                    .collect()
            }
        };
        let (coupled_n, coupled_jn) = build_coupled(&list, jn.len());
        (jn, coupled_n, coupled_jn, state.cls())
    };
    let (j, m) = (j_of(state), m_of(state));
    // Create coupling, which defines all the couplings between all the spaces
    let mut j_list = jn.clone();
    let mut coupling_list: Vec<(Coupling, [Expr; 3])> = vec![];
    for (j3, (n1, n2)) in coupled_jn.into_iter().zip(coupled_n) {
        // j's which are coupled as first and second spaces
        let j1 = j_list[at(&j_list, n1[0])].clone();
        let j2 = j_list[at(&j_list, n2[0])].clone();
        // Set new value in j_list
        let first = at(&j_list, min(&n1).min(min(&n2)));
        j_list[first] = j3.clone();
        coupling_list.push(((n1, n2), [j1, j2, j3]));
    }
    // the args of the coefficients for these m, one for each j in jn
    let cg_terms = |mvals: &[Expr]| -> Vec<[Expr; 6]> {
        coupling_list
            .iter()
            .map(|((n1, n2), [j1, j2, j3])| {
                let (m1, m2) = (sum_at(mvals, n1), sum_at(mvals, n2));
                let m3 = ops::add(&m1, &m2);
                [j1.clone(), m1, j2.clone(), m2, j3.clone(), m3]
            })
            .collect()
    };
    let tensor = |mvals: &[Expr]| {
        let states: Vec<Expr> = jn
            .iter()
            .zip(mvals)
            .map(|(j, m)| construct(evect, &[j.clone(), m.clone()]))
            .collect();
        construct(C::QuantumTensorProduct, &states)
    };
    if j.is_number() && m.is_number() {
        let diff = ops::sub(&total(jn.clone()), m);
        let n = jn.len() as i64;
        let configs = binomial(&ops::add(&diff, &int(n - 1)), &diff);
        if !configs.is_Integer() {
            // (range of it)
            let class = configs.class_name();
            type_error(format!(
                "'{class}' object cannot be interpreted as an integer"
            ));
        }
        let diff = to_i64(&diff);
        let mut result = vec![];
        for config_num in 0..choose(diff + n - 1, diff) {
            let diff_list = confignum_to_difflist(config_num, diff, n);
            if diff_list
                .iter()
                .zip(&jn)
                .any(|(d, x)| greater(&int(*d), &twice(x)))
            {
                continue;
            }
            let mvals: Vec<Expr> = jn
                .iter()
                .zip(&diff_list)
                .map(|(j, d)| ops::sub(j, &int(*d)))
                .collect();
            let coeff = cg_product(&cg_terms(&mvals), true);
            result.push(ops::mul(&coeff, &tensor(&mvals)));
        }
        return total(result);
    }
    // Symbolic coupling
    let mvals: Vec<Expr> = (1..=jn.len()).map(|n| symbol(&format!("m{n}"))).collect();
    let mut terms = cg_terms(&mvals);
    let Some(last) = terms.last_mut() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    last[4] = j.clone();
    last[5] = m.clone();
    let coeff = cg_product(&terms, false);
    let sum_terms: Vec<Limit> = jn
        .iter()
        .zip(&mvals)
        .map(|(j, m)| symmetric(m, j))
        .collect();
    sum(&ops::mul(&coeff, &tensor(&mvals)), &sum_terms)
}

/// `binomial(n, k)` for ints.
fn choose(n: i64, k: i64) -> i64 {
    if k < 0 {
        return 0;
    }
    (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
}

/// `_confignum_to_difflist(config_num, diff, list_len)`: distributes `diff`
/// into `list_len` slots.
fn confignum_to_difflist(mut config_num: i64, mut diff: i64, list_len: i64) -> Vec<i64> {
    let mut diff_list = vec![];
    for n in 0..list_len {
        let prev_diff = diff;
        // Number of spots after current one
        let rem_spots = list_len - n - 1;
        // Number of configurations of distributing diff among the remaining
        // spots
        let mut rem_configs = choose(diff + rem_spots - 1, diff);
        while config_num >= rem_configs {
            config_num -= rem_configs;
            diff -= 1;
            rem_configs = choose(diff + rem_spots - 1, diff);
        }
        diff_list.push(prev_diff - diff);
    }
    diff_list
}
