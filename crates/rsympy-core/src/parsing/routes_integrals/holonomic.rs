//! Names of the holonomic area. Its objects are Python objects with
//! attributes ([`crate::holonomic`]); their operators and methods are here.

use std::rc::Rc;

use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::holonomic::function::Function;
use crate::holonomic::operators::{Algebra, Operator};
use crate::holonomic::recurrence::{RecurrenceAlgebra, RecurrenceOperator, Sequence};
use crate::holonomic::ring::Ring;
use crate::holonomic::{Request, expr_to_holonomic, from_hyper, from_meijerg, text};
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, index, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr};

use super::Method;

pub(super) const METHODS: &[Method] = &[];

const MODULE: &str = "sympy.holonomic.";

fn is_true(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| o.truthy())
}

/// The base ring `o` of an algebra.
fn ring(o: Option<Obj>) -> Ring {
    let o = o.unwrap_or(Obj::None);
    Ring::of(&o).unwrap_or_else(|| {
        // (the first thing asked for is its zero)
        if plain(&o) || is_algebra(&o) {
            raise(ErrorKind::AttributeError, "no attribute 'zero'");
        }
        not_ported(format!("operators over {o:?}"))
    })
}

/// [`ring`] for differential operators, which look at its generators.
fn ring_with_gens(o: Option<Obj>) -> Ring {
    if let Some(Obj::Domain(Dom::ZZ | Dom::QQ)) = o {
        raise(ErrorKind::AttributeError, "no attribute 'gens'");
    }
    ring(o)
}

/// Python's own objects and expressions, which are no rings.
fn plain(o: &Obj) -> bool {
    match o {
        Obj::Tuple(v) => v.iter().all(|o| plain(o) || matches!(o, Obj::Inst(_))),
        Obj::Str(_) | Obj::None | Obj::Int(_) | Obj::Expr(_) | Obj::List(_) => true,
        _ => false,
    }
}

fn is_algebra(o: &Obj) -> bool {
    Algebra::of(o).is_some() || RecurrenceAlgebra::of(o).is_some()
}

/// What the constructor of an operator does with other arguments: it asks
/// the parent for its base, and goes through the list.
fn no_operator(what: &str, list: Option<Obj>, parent: Option<Obj>) -> ! {
    let is_operator = |o: &Obj| Operator::of(o).is_some() || RecurrenceOperator::of(o).is_some();
    let no_list = |o: &Obj| is_operator(o) || is_algebra(o);
    match (&list, &parent) {
        (_, Some(p)) if plain(p) || is_operator(p) => {
            raise(ErrorKind::AttributeError, "no attribute 'base'")
        }
        // (`listofpoly` is set only for a list)
        (Some(l), Some(_)) if no_list(l) && what == "RecurrenceOperator" => {
            raise(ErrorKind::AttributeError, "no attribute 'listofpoly'")
        }
        (Some(l), Some(p)) if no_list(l) && is_algebra(p) => {
            raise(ErrorKind::TypeError, "object is not iterable")
        }
        _ => not_ported(format!("{what}({list:?}, {parent:?})")),
    }
}

fn function_obj(e: Option<Obj>, class: C) -> Expr {
    let e = basic(e, "a hypergeometric function");
    if !e.is_cls(class) {
        raise(
            ErrorKind::AttributeError,
            format!("{e} has no attribute 'ap'"),
        );
    }
    e
}

fn domain(o: Obj) -> Dom {
    match o {
        Obj::Domain(k) => k,
        o => not_ported(format!("{o:?} as a domain")),
    }
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if matches!(target, "sympy.sstr" | "sympy.printing.str.sstr") {
        return match (&args.pos[..], args.kw.is_empty()) {
            ([Obj::Inst(i)], true) if let Some(t) = text(i) => Ok(Obj::str(&t)),
            _ => Err(args),
        };
    }
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let name = name.split_once('.').map_or(name, |(_, n)| n);
    let zero = || Obj::Int(0.into());
    Ok(match name {
        "DifferentialOperators" => {
            let [base, generator] = args.bind(["base", "generator"], 2);
            let a = Algebra::new(&ring_with_gens(base), &generator.unwrap_or(Obj::None));
            let d = a.derivative_operator().obj();
            Obj::tuple(vec![Obj::Inst(a.0), d])
        }
        "DifferentialOperatorAlgebra" => {
            let [base, generator] = args.bind(["base", "generator"], 2);
            Obj::Inst(Algebra::new(&ring_with_gens(base), &generator.unwrap_or(Obj::None)).0)
        }
        "DifferentialOperator" => {
            let [list, parent] = args.bind(["list_of_poly", "parent"], 2);
            match (list, parent.as_ref().and_then(Algebra::of)) {
                (Some(Obj::List(l)), Some(p)) => Operator::new(l, &p).obj(),
                (l, _) => no_operator("DifferentialOperator", l, parent),
            }
        }
        "HolonomicFunction" => {
            let [ann, x, x0, y0] = args.bind(["annihilator", "x", "x0", "y0"], 2);
            let or_none = |o: Option<Obj>| o.unwrap_or(Obj::None);
            let x0 = x0.unwrap_or_else(zero);
            Function::raw(or_none(ann), or_none(x), x0, or_none(y0)).obj()
        }
        "RecurrenceOperators" => {
            let [base, generator] = args.bind(["base", "generator"], 2);
            let a = RecurrenceAlgebra::new(&ring(base), &generator.unwrap_or(Obj::None));
            let d = a.0.get("shift_operator");
            Obj::tuple(vec![Obj::Inst(a.0), d])
        }
        "RecurrenceOperatorAlgebra" => {
            let [base, generator] = args.bind(["base", "generator"], 2);
            Obj::Inst(RecurrenceAlgebra::new(&ring(base), &generator.unwrap_or(Obj::None)).0)
        }
        "RecurrenceOperator" => {
            let [list, parent] = args.bind(["list_of_poly", "parent"], 2);
            match (list, parent.as_ref().and_then(RecurrenceAlgebra::of)) {
                (Some(Obj::List(l)), Some(p)) => RecurrenceOperator::new(l, &p).obj(),
                (l, _) => no_operator("RecurrenceOperator", l, parent),
            }
        }
        "HolonomicSequence" => {
            let [r, u0] = args.bind(["recurrence", "u0"], 1);
            let r = r.unwrap_or(Obj::None);
            let Some(r) = RecurrenceOperator::of(&r) else {
                not_ported(format!("HolonomicSequence({r:?})"));
            };
            // (the default is one list that all such sequences share)
            Sequence::new(&r, u0.unwrap_or_else(|| Obj::list(vec![]))).obj()
        }
        "expr_to_holonomic" => {
            let names = ["func", "x", "x0", "y0", "lenics", "domain", "initcond"];
            let [f, x, x0, y0, lenics, k, initcond] = args.bind(names, 1);
            let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
            let r = Request {
                x: given(x).map(|x| basic(Some(x), "expr_to_holonomic")),
                x0: x0.unwrap_or_else(zero),
                y0: y0.unwrap_or(Obj::None),
                lenics: given(lenics),
                domain: given(k).map(domain),
                initcond: is_true(initcond, true),
            };
            expr_to_holonomic(&sympify_expr(&f.expect("required")), r).obj()
        }
        "from_hyper" => {
            let [f, x0, evalf] = args.bind(["func", "x0", "evalf"], 1);
            let f = function_obj(f, C::Hyper);
            from_hyper(&f, &x0.unwrap_or_else(zero), is_true(evalf, false)).obj()
        }
        "from_meijerg" => {
            let names = ["func", "x0", "evalf", "initcond", "domain"];
            let [f, x0, evalf, initcond, k] = args.bind(names, 1);
            let f = function_obj(f, C::Meijerg);
            from_meijerg(
                &f,
                &x0.unwrap_or_else(zero),
                is_true(evalf, false),
                is_true(initcond, true),
                &k.map_or(Dom::QQ, domain),
            )
            .obj()
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}

/// `o.name`, for the attributes that are no methods and were not set.
pub(super) fn object_attribute(_o: &Obj, _name: &str) -> Option<Obj> {
    None
}

/// `ring(a)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    if let Some(ring) = Ring::of(o) {
        // `self.new(element)` for a list of ints, which it takes as it is
        if let [Obj::List(v)] = &args.pos[..]
            && args.kw.is_empty()
            && ring.gens.len() == 1
            && ring.dom == Dom::ZZ
        {
            let v = v.borrow();
            let int = |x: &Obj| match x {
                Obj::Int(n) => Some(El::Int(n.clone())),
                _ => None,
            };
            let rep: Option<Vec<El>> = v.iter().map(int).collect();
            if let Some(rep) = rep
                && v.first().is_some_and(Obj::truthy)
            {
                return Ok(Obj::Dmp(Rc::new(ring.from_list(rep))));
            }
        }
        not_ported("GlobalPolynomialRing.__call__");
    }
    Err(args)
}

/// `domain.old_poly_ring(*gens)`.
fn old_poly_ring(k: &Dom, args: Args) -> Obj {
    if !args.kw.is_empty() {
        not_ported("old_poly_ring with an order");
    }
    let gens: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
    if gens.iter().any(|g| !g.is_Symbol()) {
        not_ported("old_poly_ring with a generator that is no Symbol");
    }
    Ring::new(k, &gens).obj()
}

/// `o.name(*args)`.
pub(super) fn object_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Domain(k) = o {
        return match name {
            "old_poly_ring" => Ok(old_poly_ring(k, args)),
            _ => Err(args),
        };
    }
    if !matches!(o, Obj::Inst(_)) {
        return Err(args);
    }
    let first = |o: Option<Obj>| o.expect("required");
    if let Some(f) = Operator::of(o)
        && name == "is_singular"
    {
        let [x0] = args.bind(["x0"], 1);
        return Ok(Obj::Bool(f.is_singular(&first(x0))));
    }
    let Some(f) = Function::of(o) else {
        return Err(args);
    };
    let int = |o: Option<Obj>, default: i64| match o {
        None => default,
        Some(o) if let Some(i) = index(&o).and_then(|i| i.as_i64()) => i,
        Some(o) => not_ported(format!(
            "a holonomic function's method with {o:?} for an int"
        )),
    };
    Ok(match name {
        "integrate" => {
            let [limits, initcond] = args.bind(["limits", "initcond"], 1);
            f.integrate(&first(limits), is_true(initcond, false))
        }
        // (the keywords of these two are not looked at)
        "diff" => {
            args.take("evaluate");
            args.no_more_keywords();
            f.diff(&args.pos)
        }
        "composition" => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                raise(
                    ErrorKind::TypeError,
                    "missing 1 required positional argument",
                );
            }
            f.composition(&sympify_expr(&args.pos[0]), &args.pos[1..])
                .obj()
        }
        "unify" => {
            let [other] = args.bind(["other"], 1);
            let Some(other) = Function::of(&first(other)) else {
                raise(ErrorKind::AttributeError, "annihilator");
            };
            let (a, b) = f.unify(&other);
            Obj::tuple(vec![a.obj(), b.obj()])
        }
        "is_singularics" => {
            let [] = args.bind([], 0);
            f.is_singularics().map_or(Obj::None, Obj::Bool)
        }
        "_have_init_cond" => {
            let [] = args.bind([], 0);
            Obj::Bool(f.have_init_cond())
        }
        "_singularics_to_ord" => {
            let [] = args.bind([], 0);
            f.singularics_to_ord().map_or(Obj::None, |f| f.obj())
        }
        "degree" => {
            let [] = args.bind([], 0);
            Obj::Int(f.degree().into())
        }
        "to_sequence" => {
            let [lb] = args.bind(["lb"], 0);
            f.to_sequence(is_true(lb, true))
        }
        "_frobenius" => {
            let [lb] = args.bind(["lb"], 0);
            f.frobenius(is_true(lb, true))
        }
        "_indicial" => {
            let [] = args.bind([], 0);
            let pair = |(r, n): (Expr, i64)| (expr(r), Obj::Int(n.into()));
            Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
                f.indicial().into_iter().map(pair).collect(),
            )))
        }
        "series" => {
            let [n, coefficient, order, recur] =
                args.bind(["n", "coefficient", "order", "_recur"], 0);
            f.series(
                int(n, 6),
                is_true(coefficient, false),
                is_true(order, true),
                recur.filter(|r| !matches!(r, Obj::None)),
            )
        }
        "evalf" => {
            let [points, method, h, derivatives] =
                args.bind(["points", "method", "h", "derivatives"], 1);
            let method = match method {
                None => None,
                Some(Obj::Str(m)) => Some(m.to_string()),
                Some(m) => not_ported(format!("evalf with the method {m:?}")),
            };
            crate::holonomic::numerical::evalf(
                &f,
                &first(points),
                method.as_deref(),
                h.as_ref(),
                is_true(derivatives, false),
            )
        }
        "change_x" => {
            let [z] = args.bind(["z"], 1);
            f.change_x(&sympify_expr(&first(z))).obj()
        }
        "shift_x" => {
            let [a] = args.bind(["a"], 1);
            f.shift_x(&first(a)).obj()
        }
        "to_hyper" => {
            let [as_list, recur] = args.bind(["as_list", "_recur"], 0);
            let recur = recur.filter(|r| !matches!(r, Obj::None));
            if is_true(as_list, false) {
                let list = f.to_hyper_list(recur).into_iter();
                let tuple = |v: Vec<Expr>| Obj::tuple(v.into_iter().map(expr).collect());
                Obj::list(list.map(tuple).collect())
            } else {
                expr(f.to_hyper(recur))
            }
        }
        "to_expr" => {
            let [] = args.bind([], 0);
            expr(f.to_expr())
        }
        "change_ics" => {
            let [b, lenics] = args.bind(["b", "lenics"], 1);
            let lenics = lenics.filter(|l| !matches!(l, Obj::None));
            f.change_ics(&first(b), lenics).obj()
        }
        "to_meijerg" => {
            let [] = args.bind([], 0);
            expr(f.to_meijerg())
        }
        _ => return Err(args),
    })
}

/// `a == b` where one of them is an object of this package.
pub(super) fn object_eq(a: &Obj, b: &Obj) -> Option<bool> {
    let one = |a: &Obj, b: &Obj| -> Option<bool> {
        if let Some(f) = Operator::of(a) {
            return Some(f.eq(b));
        }
        if let Some(f) = RecurrenceOperator::of(a) {
            return Some(f.eq(b));
        }
        if let Some(f) = Function::of(a) {
            return Some(f.eq(b));
        }
        if let Some(f) = Sequence::of(a) {
            return Some(f.eq(b));
        }
        fn no_base<T>() -> T {
            raise(ErrorKind::AttributeError, "no attribute 'base'")
        }
        if let Some(f) = Algebra::of(a) {
            return Some(f.eq(&Algebra::of(b).unwrap_or_else(no_base)));
        }
        if let Some(f) = RecurrenceAlgebra::of(a) {
            return Some(f.eq(&RecurrenceAlgebra::of(b).unwrap_or_else(no_base)));
        }
        let f = Ring::of(a)?;
        Some(Ring::of(b).is_some_and(|b| f.same(&b)))
    };
    if !matches!(a, Obj::Inst(_)) && !matches!(b, Obj::Inst(_)) {
        return None;
    }
    one(a, b).or_else(|| one(b, a))
}

fn unsupported(op: Kind) -> ! {
    raise(
        ErrorKind::TypeError,
        format!("unsupported operand type(s) for {op:?}"),
    )
}

/// `a <op> b` where one of them is an operator or a function.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !matches!(a, Obj::Inst(_)) && !matches!(b, Obj::Inst(_)) {
        return None;
    }
    let number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Expr(_));
    if is_algebra(a) && number(b) || number(a) && is_algebra(b) {
        unsupported(op);
    }
    let foreign = |o: &Obj, own: bool| {
        if !own && matches!(o, Obj::Inst(_)) {
            not_ported(format!("{op:?} of {a:?} and {b:?}"));
        }
    };
    if let Some(f) = Operator::of(a) {
        foreign(b, Operator::of(b).is_some());
        return Some(
            match op {
                Kind::Add => f.add(b),
                Kind::Sub => f.sub(b),
                Kind::Mult => f.mul(b),
                Kind::Div => f.truediv(b),
                Kind::Pow => f.pow(b),
                _ => unsupported(op),
            }
            .obj(),
        );
    }
    if let Some(f) = RecurrenceOperator::of(a) {
        foreign(b, RecurrenceOperator::of(b).is_some());
        return Some(
            match op {
                Kind::Add => f.add(b),
                Kind::Sub => f.sub(b),
                Kind::Mult => f.mul(b),
                Kind::Pow => f.pow(b),
                _ => unsupported(op),
            }
            .obj(),
        );
    }
    if let Some(f) = Function::of(a) {
        foreign(b, Function::of(b).is_some());
        return Some(
            match op {
                Kind::Add => f.add(b),
                Kind::Sub => f.sub(b),
                Kind::Mult => f.mul(b),
                Kind::Div => f.truediv(b),
                Kind::Pow => f.pow(b),
                _ => unsupported(op),
            }
            .obj(),
        );
    }
    if let Some(f) = Operator::of(b) {
        foreign(a, false);
        return Some(
            match op {
                Kind::Add => f.add(a),
                Kind::Sub => f.rsub(a),
                Kind::Mult => f.rmul(a),
                _ => unsupported(op),
            }
            .obj(),
        );
    }
    if let Some(f) = RecurrenceOperator::of(b) {
        foreign(a, false);
        return Some(
            match op {
                Kind::Add => f.add(a),
                Kind::Sub => f.rsub(a),
                Kind::Mult => f.rmul(a),
                _ => unsupported(op),
            }
            .obj(),
        );
    }
    let f = Function::of(b)?;
    foreign(a, false);
    Some(
        match op {
            Kind::Sub => f.rsub(a),
            Kind::Mult => f.mul(a),
            _ => unsupported(op),
        }
        .obj(),
    )
}

/// `<op>a`.
pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let negative = op == Kind::USub;
    if let Some(f) = Operator::of(a) {
        return Some(if negative {
            f.neg().obj()
        } else {
            unsupported(op)
        });
    }
    if let Some(f) = Function::of(a) {
        return Some(if negative {
            f.neg().obj()
        } else {
            unsupported(op)
        });
    }
    RecurrenceOperator::of(a).map(|_| unsupported(op))
}
