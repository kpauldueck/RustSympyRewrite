//! `sympy.physics.quantum.state`: kets, bras and wave functions.

use super::{
    Module, Printer, call, class_call, class_id, dispatch_method, expr, function, not_implemented,
    objs, operator, plain_args, print, qexpr, text_value,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Head, Hints, conjugate};
use crate::generated::{ClassId as C, Tag};
use crate::kind::Kind;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr};

pub(super) static MODULE: Module = Module {
    name: "state",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

/// `e.dual`.
pub(crate) fn dual(e: &Expr) -> Expr {
    expr(call(e, "dual", vec![], &vec![]))
}

/// `e.dual_class()`.
pub(crate) fn dual_class(e: &Expr) -> C {
    class_id(&class_call(e.cls(), "dual_class", &plain_args(vec![]))).expect("a class")
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let last = |e: &Expr| e.args().last().expect("a time").clone();
    Some(match (class, name) {
        ("StateBase", "_state_to_operators") => {
            not_implemented("Cannot map this state to operators. Method not implemented!")
        }
        ("StateBase", "operators") => function(
            "operatorset",
            "state_to_operators",
            vec![Obj::Expr(e.clone())],
        ),
        ("StateBase", "_enumerate_state") => not_implemented("Cannot enumerate this state!"),
        ("StateBase", "_represent_default_basis") => {
            let basis = call(e, "operators", vec![], &vec![]);
            call(e, "_represent", vec![], &vec![("basis".into(), basis)])
        }
        ("StateBase", "_apply_operator") => Obj::None,
        ("StateBase", "dual") => Obj::Expr(qexpr::dual(e)),
        ("StateBase", "_eval_adjoint") => call(e, "dual", vec![], &vec![]),
        ("KetBase", "kind") => Kind::Ket.to_obj(),
        ("BraBase", "kind") => Kind::Bra.to_obj(),
        ("KetBase", "_eval_innerproduct" | "_apply_from_right_to") => {
            dispatch_method(e, name, &a.pos[0], &a.kw)
        }
        ("BraBase", "_state_to_operators") => call(&dual(e), name, a.pos.clone(), &a.kw),
        ("BraBase", "_enumerate_state") => {
            let states = super::items(&call(&dual(e), name, a.pos.clone(), &a.kw));
            Obj::list(
                states
                    .into_iter()
                    .map(|x| Obj::Expr(dual(&expr(x))))
                    .collect(),
            )
        }
        ("BraBase", "_represent") => {
            super::dagger::dagger_obj(&call(&dual(e), "_represent", vec![], &a.kw))
        }
        ("TimeDepState", "label") => {
            Obj::tuple(objs(&e.args()[..e.args().len().saturating_sub(1)]))
        }
        ("TimeDepState", "time") => Obj::Expr(last(e)),
        ("OrthogonalKet", "_eval_innerproduct") => {
            orthogonal(e, &expr(a.pos[0].clone())).map_or(Obj::None, Obj::Expr)
        }
        ("Wavefunction", _) => return wavefunction_method(name, e, a),
        _ => return None,
    })
}

/// `OrthogonalKet._eval_innerproduct(ket, bra)`.
fn orthogonal(ket: &Expr, bra: &Expr) -> Option<Expr> {
    if ket.args().len() != bra.args().len() {
        raise(
            ErrorKind::ValueError,
            "Cannot multiply a ket that has a different number of labels.",
        );
    }
    for (x, y) in ket.args().iter().zip(bra.args()) {
        let diff = ops::sub(x, y).expand(true, &Hints::default());
        match diff.is_zero() {
            Some(false) => return Some(s::zero()),
            None => return None,
            Some(true) => {}
        }
    }
    Some(s::one())
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if (class, name) == ("Wavefunction", "__new__") {
        let mut a = a.clone();
        let evaluate = a.take("evaluate").map(|v| v.truthy());
        a.no_more_keywords();
        return Some(Obj::Expr(WavefunctionHead.new(a.sympify(), evaluate)));
    }
    let default = |v: &[&str]| Obj::tuple(v.iter().map(|x| Obj::str(x)).collect());
    let dual = |c: C| super::class_obj(c);
    Some(match (class, name) {
        ("StateBase", "_operators_to_state") => {
            not_implemented("Cannot map operators to states in this class. Method not implemented!")
        }
        ("StateBase", "dual_class") => {
            not_implemented("dual_class must be implemented in a subclass")
        }
        ("KetBase", "default_args") => default(&["psi"]),
        ("TimeDepState", "default_args") => default(&["psi", "t"]),
        ("BraBase", "default_args") => class_call(of_dual(cls), name, a),
        ("BraBase", "_operators_to_state") => {
            Obj::Expr(self::dual(&expr(class_call(of_dual(cls), name, a))))
        }
        ("KetBase", "dual_class") => dual(C::BraBase),
        ("BraBase", "dual_class") => dual(C::KetBase),
        ("Ket", "dual_class") => dual(C::Bra),
        ("Bra", "dual_class") => dual(C::Ket),
        ("TimeDepKet", "dual_class") => dual(C::TimeDepBra),
        ("TimeDepBra", "dual_class") => dual(C::TimeDepKet),
        ("OrthogonalKet", "dual_class") => dual(C::OrthogonalBra),
        ("OrthogonalBra", "dual_class") => dual(C::OrthogonalKet),
        ("Wavefunction", "eval") => Obj::None,
        _ => return None,
    })
}

/// `cls.dual_class()`.
fn of_dual(cls: C) -> C {
    class_id(&class_call(cls, "dual_class", &plain_args(vec![]))).expect("a class")
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    let time = || p.print(e.args().last().expect("a time"));
    Some(match (class, name) {
        ("StateBase", "_sympystr") => format!(
            "{}{}{}",
            text_value(e, "lbracket"),
            print(e, "_print_contents", p),
            text_value(e, "rbracket")
        ),
        ("StateBase", "_latex") => format!(
            "{{{}{}{}}}",
            text_value(e, "lbracket_latex"),
            print(e, "_print_contents_latex", p),
            text_value(e, "rbracket_latex")
        ),
        ("TimeDepState", "_print_time" | "_print_time_repr" | "_print_time_latex") => time(),
        ("TimeDepState", "_print_contents") => {
            format!(
                "{};{}",
                print(e, "_print_label", p),
                print(e, "_print_time", p)
            )
        }
        ("TimeDepState", "_print_label_repr") => format!(
            "{},{}",
            qexpr::print_sequence(&qexpr::label(e), ",", p),
            print(e, "_print_time_repr", p)
        ),
        ("TimeDepState", "_print_contents_latex") => format!(
            "{};{}",
            qexpr::print_sequence(&qexpr::label(e), text_value(e, "_label_separator"), p),
            print(e, "_print_time_latex", p)
        ),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// Wavefunction

/// `Wavefunction(expr, *variables)`.
pub(crate) fn wavefunction(e: Expr, rest: &[Expr]) -> Expr {
    let mut v = vec![e];
    v.extend(rest.iter().cloned());
    WavefunctionHead.new(v, None)
}

/// The function class `Wavefunction`.
pub(crate) struct WavefunctionHead;

impl Head for WavefunctionHead {
    fn class_id(&self) -> C {
        C::Wavefunction
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        crate::functions::application::function_new(self, args, evaluate)
    }

    fn eval(&self, _: &[Expr]) -> Option<Expr> {
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(wavefunction(conjugate(e.arg(0)), &e.args()[1..]))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }

    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        let d = crate::derivative::eval_derivative(e.arg(0), sym)
            .unwrap_or_else(|| not_ported("Wavefunction(None)"));
        Some(wavefunction(d, &e.args()[1..]))
    }
}

/// `e.variables`.
pub(crate) fn variables(e: &Expr) -> Vec<Expr> {
    let first = |g: &Expr| {
        if g.is_cls(C::Tuple) {
            g.arg(0).clone()
        } else {
            g.clone()
        }
    };
    e.args()[1..].iter().map(first).collect()
}

/// `e.limits`: a `dict`, so a variable given twice has its last limits.
fn limits(e: &Expr) -> Vec<(Expr, Expr, Expr)> {
    let mut out: Vec<(Expr, Expr, Expr)> = vec![];
    for g in &e.args()[1..] {
        let (v, lower, upper) = if g.is_cls(C::Tuple) {
            (g.arg(0).clone(), g.arg(1).clone(), g.arg(2).clone())
        } else {
            (g.clone(), s::negative_infinity(), s::infinity())
        };
        match out.iter_mut().find(|x| x.0 == v) {
            Some(x) => *x = (v, lower, upper),
            None => out.push((v, lower, upper)),
        }
    }
    out
}

fn wavefunction_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let rest = &e.args()[1..];
    let density = || ops::mul(e.arg(0), &conjugate(e.arg(0)));
    Some(match name {
        "__call__" => Obj::Expr(value(e, a)),
        "is_commutative" => Obj::Bool(false),
        "variables" => Obj::tuple(objs(&variables(e))),
        "limits" => Obj::dict(
            limits(e)
                .into_iter()
                .map(|(v, l, u)| (Obj::Expr(v), Obj::tuple(vec![Obj::Expr(l), Obj::Expr(u)])))
                .collect(),
        ),
        "expr" => Obj::Expr(e.arg(0).clone()),
        "is_normalized" => Obj::Bool(crate::numbers::equal_valued(&norm(e), &s::one())),
        "norm" => Obj::Expr(norm(e)),
        "normalize" => {
            let n = norm(e);
            if n.is_cls(C::Infinity) {
                not_implemented("The function is not normalizable!");
            }
            let factor = ops::pow(&n, &s::negative_one());
            Obj::Expr(wavefunction(ops::mul(&factor, e.arg(0)), rest))
        }
        "prob" => Obj::Expr(wavefunction(density(), &variables(e))),
        "_eval_derivative" => WavefunctionHead
            .eval_derivative(e, &expr(a.pos[0].clone()))
            .map(Obj::Expr)?,
        "_eval_conjugate" => WavefunctionHead.eval_conjugate(e).map(Obj::Expr)?,
        "_eval_transpose" => Obj::Expr(e.clone()),
        _ => return None,
    })
}

/// `e.norm`.
fn norm(e: &Expr) -> Expr {
    let mut exp = ops::mul(e.arg(0), &conjugate(e.arg(0)));
    let limits = limits(e);
    for v in variables(e) {
        let (v, l, u) = limits.iter().find(|x| x.0 == v).expect("a variable");
        let limit = crate::construct::raw(C::Tuple, vec![v.clone(), l.clone(), u.clone()]);
        exp = operator::integrate(&exp, &limit);
    }
    crate::functions::misc::sqrt(&exp, None)
}

/// `e(*args, **options)`.
fn value(e: &Expr, a: &Args) -> Expr {
    let var = variables(e);
    if a.pos.len() != var.len() {
        not_implemented("Incorrect number of arguments to function!");
    }
    let limits = limits(e);
    let mut ct = 0;
    for v in &var {
        let (_, lower, upper) = limits.iter().find(|x| x.0 == *v).expect("a variable");
        let arg = &a.pos[ct];
        if let Obj::Expr(x) = arg
            && x.is_a(Tag::Expr)
        {
            let free = x.free_symbols();
            if !(free.contains(lower) || free.contains(upper)) {
                // (goes on to the next variable but not to the next argument)
                continue;
            }
        }
        let x = sympify_expr(arg);
        let holds = |rel: Expr| rel.is_cls(C::BooleanTrue);
        if holds(ops::lt(&x, lower)) || holds(ops::gt(&x, upper)) {
            return s::zero();
        }
        ct += 1;
    }
    let mut out = e.arg(0).clone();
    for symbol in out.free_symbols() {
        let name = crate::printing::str::sstr(&symbol);
        if let Some((_, v)) = a.kw.iter().find(|(k, _)| *k == name) {
            out = out.subs(&symbol, &sympify_expr(v));
        }
    }
    let pairs = var
        .into_iter()
        .zip(a.pos.iter().map(sympify_expr))
        .collect();
    crate::basic::subs(&out, crate::basic::SubsArgs::Sequence(pairs), false)
}
