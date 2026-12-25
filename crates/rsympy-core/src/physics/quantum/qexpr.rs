//! `sympy.physics.quantum.qexpr`: `QExpr`, the base of states and operators.
//!
//! `hilbert_space` is a slot that `QExpr.__new__` fills with
//! `cls._eval_hilbert_space(args)`. Here it is computed when asked for, and
//! only kept on the node when it was set to something else.

use super::{
    Module, Options, Printer, call, class_call, dispatch_method, expr, format_of, is_qexpr, lookup,
    not_implemented, objs, plain_args, print, text_value,
};
use crate::error::not_ported;
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify, sympify_expr};

pub(super) static MODULE: Module = Module {
    name: "qexpr",
    method,
    class_method,
    print: printing,
    function,
};

/// `_qsympify_sequence(seq)`: strings become symbols (they are not
/// parsed), sequences `Tuple`s, the rest is sympified.
pub(crate) fn qsympify_sequence(seq: &[Obj]) -> Vec<Expr> {
    seq.iter().map(helper).collect()
}

fn helper(o: &Obj) -> Expr {
    let tuple = |v: Vec<Expr>| crate::construct::raw(C::Tuple, v);
    match o {
        Obj::Str(s) => crate::symbol::symbol(s),
        Obj::Tuple(v) => tuple(qsympify_sequence(v)),
        Obj::List(v) => tuple(qsympify_sequence(&v.borrow())),
        Obj::Expr(e) if is_qexpr(e) => e.clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => tuple(qsympify_sequence(&objs(e.args()))),
        // (`is_sequence` holds for a matrix)
        Obj::Matrix(m) => tuple(m.borrow().flat()),
        Obj::Expr(e) if e.as_mat().is_some() => tuple(e.as_mat().expect("just seen").flat()),
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Expr(_) => sympify_expr(o),
        o => match sympify(o) {
            Obj::Expr(e) => e,
            _ => not_ported("_qsympify_sequence of this object"),
        },
    }
}

/// The expressions of a tuple or list.
pub(crate) fn exprs(o: &Obj) -> Vec<Expr> {
    super::items(o).into_iter().map(expr).collect()
}

/// `cls._eval_args(args)`.
pub(crate) fn eval_args(cls: C, a: Vec<Obj>) -> Vec<Expr> {
    eval_args_with(cls, a, &vec![])
}

/// `cls._eval_args(args, **kwargs)`.
fn eval_args_with(cls: C, a: Vec<Obj>, options: &Options) -> Vec<Expr> {
    let a = super::args(vec![Obj::tuple(a)], options);
    exprs(&class_call(cls, "_eval_args", &a))
}

/// `QExpr.__new__(cls, *args)`.
pub(crate) fn new(cls: C, a: Vec<Obj>) -> Expr {
    new_with(cls, a, &vec![])
}

/// `QExpr.__new__(cls, *args, **kwargs)`.
pub(crate) fn new_with(cls: C, a: Vec<Obj>, options: &Options) -> Expr {
    let mut v = eval_args_with(cls, a, options);
    if v.is_empty() {
        let default = class_call(cls, "default_args", &plain_args(vec![]));
        v = eval_args(cls, super::items(&default));
    }
    if lookup(cls, "_eval_hilbert_space").map(|m| m.0) != Some("qexpr.QExpr") {
        // for its errors
        eval_hilbert_space(cls, &v);
    }
    node(cls, v)
}

/// `Expr.__new__(cls, *args)`.
fn node(cls: C, v: Vec<Expr>) -> Expr {
    match super::derived(cls) {
        Some(c) => crate::parsing::pyrun::class_nodes::node(&c, v),
        None => crate::construct::raw(cls, v),
    }
}

/// `cls._eval_hilbert_space(args)`.
fn eval_hilbert_space(cls: C, v: &[Expr]) -> Expr {
    expr(class_call(
        cls,
        "_eval_hilbert_space",
        &plain_args(vec![Obj::tuple(objs(v))]),
    ))
}

/// `e.hilbert_space`.
pub(crate) fn hilbert_space(e: &Expr) -> Expr {
    match e.attr("hilbert_space") {
        Some(AttrValue::Expr(h)) => h.clone(),
        _ => eval_hilbert_space(e.cls(), e.args()),
    }
}

/// `cls._new_rawargs(hilbert_space, *args)`.
pub(crate) fn new_rawargs(cls: C, space: &Expr, v: Vec<Expr>) -> Expr {
    if eval_hilbert_space(cls, &v) == *space {
        node(cls, v)
    } else {
        if super::derived(cls).is_some() {
            not_ported("an object of Python code's class in another Hilbert space");
        }
        with_space(cls, space, v)
    }
}

fn with_space(cls: C, space: &Expr, v: Vec<Expr>) -> Expr {
    let slot = ("hilbert_space", AttrValue::Expr(space.clone()));
    Expr::make_with_attrs(cls, v, vec![slot])
}

/// `e.dual_class()._new_rawargs(e.hilbert_space, *e.args)`.
pub(crate) fn dual(e: &Expr) -> Expr {
    let of = call(e, "dual_class", vec![], &vec![]);
    if let Obj::Run(p) = &of
        && let Some(c) = p.class()
    {
        let Some(cls) = crate::parsing::pyrun::class_nodes::base(c) else {
            not_ported(format!("a {} in an expression", c.name));
        };
        let space = hilbert_space(e);
        return super::within(Some((cls, c.clone())), || {
            new_rawargs(cls, &space, e.args().to_vec())
        });
    }
    let cls = super::class_id(&of).expect("a class");
    let owner = |c| lookup(c, "_eval_hilbert_space").map(|m| m.0);
    if e.attr("hilbert_space").is_none() && owner(cls) == owner(e.cls()) {
        return crate::construct::raw(cls, e.args().to_vec());
    }
    new_rawargs(cls, &hilbert_space(e), e.args().to_vec())
}

/// `e.label`.
pub(crate) fn label(e: &Expr) -> Vec<Expr> {
    exprs(&call(e, "label", vec![], &vec![]))
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "QExpr" {
        return None;
    }
    Some(match name {
        "hilbert_space" => Obj::Expr(hilbert_space(e)),
        "label" => Obj::tuple(objs(&if e.args().is_empty() {
            let default = call(e, "default_args", vec![], &vec![]);
            eval_args(e.cls(), super::items(&default))
        } else {
            e.args().to_vec()
        })),
        "is_symbolic" => Obj::Bool(true),
        "_eval_adjoint" => Obj::Expr(eval_adjoint(e)),
        "_represent_default_basis" => not_implemented("This object does not have a default basis"),
        "_represent" => represent(e, &a.kw),
        "_format_represent" => {
            let format = match &a.pos[1] {
                Obj::Str(s) => s.to_string(),
                _ => return None,
            };
            format_represent(&a.pos[0], &format)
        }
        _ => return None,
    })
}

/// `QExpr._eval_adjoint(e)`. (The result gets `e`'s Hilbert space, which a
/// `QExpr` made by `Expr._eval_adjoint` has already: it is `e` or `-e`.)
fn eval_adjoint(e: &Expr) -> Expr {
    crate::functions::expr_eval_adjoint_of(e).unwrap_or_else(|| super::dagger::unevaluated(e))
}

/// `QExpr._represent(e, basis=None, **options)`.
pub(crate) fn represent(e: &Expr, options: &Options) -> Obj {
    let mut rest = options.clone();
    let format = format_of(&rest);
    // (the matrices of sho1d are made in the format; any other is changed
    // to it at the end)
    if format != "sympy" && !e.info().path.contains(".sho1d.") {
        super::set_option(&mut rest, "format", Obj::str("sympy"));
    }
    let basis = super::pop_option(&mut rest, "basis").filter(|b| !matches!(b, Obj::None));
    let result = match basis {
        None => call(e, "_represent_default_basis", vec![], &rest),
        Some(b) => dispatch_method(e, "_represent", &b, &rest),
    };
    format_represent(&result, &format)
}

/// `QExpr._format_represent(result, format)`.
fn format_represent(result: &Obj, format: &str) -> Obj {
    match (format, result) {
        // to_sympy: a scalar stays
        ("sympy", o) => o.clone(),
        ("numpy" | "scipy.sparse", o) if crate::parsing::numpy::on() => {
            let name = match format {
                "numpy" => "to_numpy",
                _ => "to_scipy_sparse",
            };
            let path = format!("sympy.physics.quantum.matrixutils.{name}");
            super::call_path(crate::py::intern(&path), false, vec![o.clone()])
        }
        _ => not_ported(format!("the format {format}")),
    }
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if class != "QExpr" {
        return None;
    }
    Some(match name {
        "__new__" => Obj::Expr(new_with(cls, a.pos.clone(), &a.kw)),
        "_new_rawargs" => {
            let v: Vec<Expr> = a.pos.iter().cloned().map(expr).collect();
            Obj::Expr(new_rawargs(cls, &v[0], v[1..].to_vec()))
        }
        "default_args" => not_implemented("No default arguments for this class!"),
        "_eval_args" => {
            a.no_more_keywords();
            Obj::tuple(objs(&qsympify_sequence(&super::items(&a.pos[0]))))
        }
        "_eval_hilbert_space" => Obj::Expr(super::hilbert::space()),
        _ => return None,
    })
}

/// `e._print_sequence(seq, sep, printer)`.
pub(crate) fn print_sequence(seq: &[Expr], sep: &str, p: &Printer) -> String {
    seq.iter().map(|x| p.print(x)).collect::<Vec<_>>().join(sep)
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    if class != "QExpr" {
        return None;
    }
    Some(match name {
        "_print_label" | "_print_label_latex" => {
            print_sequence(&label(e), text_value(e, "_label_separator"), p)
        }
        "_print_label_repr" => print_sequence(&label(e), ",", p),
        "_print_contents" => print(e, "_print_label", p),
        "_print_contents_latex" => print(e, "_print_label_latex", p),
        "_sympystr" => print(e, "_print_contents", p),
        "_sympyrepr" => format!("{}({})", e.class_name(), print(e, "_print_label_repr", p)),
        "_latex" => print(e, "_print_contents_latex", p),
        _ => return None,
    })
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    Some(match name {
        "_qsympify_sequence" => Obj::tuple(objs(&qsympify_sequence(&super::items(&a.pos[0])))),
        "split_commutative_parts" => {
            let (c, nc) = super::args_cnc(&expr(a.pos[0].clone()));
            Obj::tuple(vec![Obj::list(objs(&c)), Obj::list(objs(&nc))])
        }
        "split_qexpr_parts" => {
            let e = expr(a.pos[0].clone());
            let (q, other): (Vec<_>, Vec<_>) = e.args().iter().cloned().partition(is_qexpr);
            Obj::tuple(vec![Obj::list(objs(&other)), Obj::list(objs(&q))])
        }
        "dispatch_method" => {
            let Obj::Str(base) = &a.pos[1] else {
                return None;
            };
            dispatch_method(&expr(a.pos[0].clone()), base, &a.pos[2], &a.kw)
        }
        _ => return None,
    })
}
