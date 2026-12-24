//! `lambdify._EvaluatorPrinter`: the source of the function.

use super::super::dispatch;
use super::super::eval;
use super::super::pyobj::Obj;
use super::super::utilities::{self, ordered};
use super::Printer;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::printing::codeprinter::CodePrinter;
use crate::py::PyDict;

/// The names of the arguments, nested as the arguments are.
enum ArgStr {
    One(String),
    Many(Vec<ArgStr>),
}

/// The assignments of `cse`: a value of `None` deletes the name.
pub(super) type Cses = Vec<(Obj, Obj)>;

pub(super) struct EvaluatorPrinter<'a> {
    printer: &'a Printer,
    dummify: bool,
    /// `_TensorflowEvaluatorPrinter`
    tensorflow: bool,
}

/// `str(o)`.
fn text(o: &Obj) -> String {
    super::super::pyrun::text(o, "str")
}

/// `isinstance(o, DeferredVector)`.
pub(super) fn is_deferred(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.class_name() == "DeferredVector")
}

/// `isinstance(o, (Function, Derivative))`.
pub(super) fn is_function(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.is_a(Tag::Function) || e.is_a(Tag::AppliedUndef)
        || e.is_cls(C::Derivative))
}

/// `iterable(o)`.
pub(super) fn iterable(o: &Obj) -> bool {
    match o {
        // MatrixExpr._iterable
        Obj::Expr(e) if e.is_a(Tag::MatrixExpr) && e.as_mat().is_none() => false,
        o if is_deferred(o) => false,
        o => utilities::iterable(o),
    }
}

/// `flatten(args)`.
pub(super) fn flatten(args: &[Obj]) -> Vec<Obj> {
    let mut out = Vec::new();
    for a in args {
        // (is_sequence)
        match a {
            Obj::Set(_) => out.push(a.clone()),
            a if iterable(a) => out.extend(flatten(&dispatch::iterate(a))),
            a => out.push(a.clone()),
        }
    }
    out
}

/// `keyword.iskeyword`, `str.isidentifier`.
fn is_safe_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let start = chars
        .next()
        .is_some_and(|c| c == '_' || c.is_alphabetic());
    start
        && chars.all(|c| c == '_' || c.is_alphanumeric())
        && !super::super::pyrepr::iskeyword(s)
}

/// `LambdaPrinter().doprint(e)`.
fn argrepr(e: &Expr) -> String {
    let p = CodePrinter::new("LambdaPrinter", vec![]);
    match p.doprint(e) {
        crate::printing::Obj::Str(s) => s,
        _ => unreachable!("human=True gives text"),
    }
}

/// `expr.xreplace(rule)` for what has one.
fn xreplace(expr: &Obj, rule: &PyDict<Expr, Expr>) -> Obj {
    match expr {
        Obj::Expr(e) => Obj::Expr(e.xreplace(rule)),
        o => {
            let pairs = rule
                .iter()
                .map(|(k, v)| (Obj::Expr(k.clone()), Obj::Expr(v.clone())))
                .collect();
            dispatch::method(o, "xreplace", vec![Obj::dict(pairs)], vec![])
        }
    }
}

/// `self._subexpr(expr, dummies_dict)`.
fn subexpr(expr: &Obj, rule: &PyDict<Expr, Expr>) -> Obj {
    match eval::sympify(expr) {
        Obj::List(v) => Obj::list(v.borrow().iter().map(|a| subexpr(a, rule)).collect()),
        Obj::Tuple(v) => Obj::tuple(v.iter().map(|a| subexpr(a, rule)).collect()),
        Obj::Dict(d) => Obj::dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (subexpr(k, rule), subexpr(v, rule)))
                .collect(),
        ),
        e if is_deferred(&e) => e,
        o @ (Obj::Expr(_) | Obj::Matrix(_)) => xreplace(&o, rule),
        // (no `xreplace`)
        o @ (Obj::None | Obj::Bool(_) | Obj::Str(_) | Obj::Int(_) | Obj::Float(_)) => o,
        o => not_ported(format!(
            "lambdify of a {} with arguments that need other names",
            eval::type_name(&o)
        )),
    }
}

impl<'a> EvaluatorPrinter<'a> {
    pub fn new(printer: &'a Printer, dummify: bool, tensorflow: bool) -> Self {
        EvaluatorPrinter {
            printer,
            dummify,
            tensorflow,
        }
    }

    /// `doprint(funcname, args, expr, *, cses=())`.
    pub fn doprint(&self, funcname: &str, args: &Obj, expr: &Obj, cses: Cses) -> String {
        let mut funcbody: Vec<String> = Vec::new();
        let args = if iterable(args) {
            dispatch::iterate(args)
        } else {
            vec![args.clone()]
        };
        let mut rule = PyDict::new();
        let (argstrs, expr, cses) = if cses.is_empty() {
            let (argstrs, expr) = self.preprocess(&args, expr.clone(), &[], &mut rule);
            (argstrs, expr, cses)
        } else {
            let mut exprs = vec![expr.clone()];
            exprs.extend(cses.iter().map(|(_, e)| e.clone()));
            let (argstrs, exprs) =
                self.preprocess(&args, Obj::list(exprs), &cses, &mut rule);
            let mut exprs = dispatch::iterate(&exprs).into_iter();
            let expr = exprs.next().expect("the expression");
            let vars = cses.into_iter().map(|(v, _)| v);
            (argstrs, expr, vars.zip(exprs).collect())
        };
        // Generate argument unpacking and final argument list
        let mut funcargs: Vec<String> = Vec::new();
        let mut unpackings: Vec<String> = Vec::new();
        for argstr in argstrs {
            match argstr {
                ArgStr::Many(v) => {
                    let name = argrepr(&crate::symbol::dummy(None, &[]));
                    unpackings.push(self.print_unpacking(&v, &name));
                    funcargs.push(name);
                }
                ArgStr::One(s) => funcargs.push(s),
            }
        }
        let funcsig = format!("def {funcname}({}):", funcargs.join(", "));
        // (_print_funcargwrapping gives no lines)
        funcbody.extend(unpackings);
        for (s, e) in &cses {
            funcbody.push(match e {
                Obj::None => format!("del {}", self.printer.exprrepr(s)),
                e => format!(
                    "{} = {}",
                    self.printer.exprrepr(s),
                    self.printer.exprrepr(e)
                ),
            });
        }
        // Subs may appear in expressions generated by .diff()
        let mut subs_assignments: Vec<(Expr, Expr)> = Vec::new();
        let expr = handle_subs(&expr, &mut subs_assignments);
        for (lhs, rhs) in subs_assignments {
            funcbody.push(format!(
                "{} = {}",
                self.printer.exprrepr(&Obj::Expr(lhs)),
                self.printer.exprrepr(&Obj::Expr(rhs))
            ));
        }
        let mut str_expr = recursive_to_string(self.printer, &expr);
        if str_expr.contains('\n') {
            str_expr = format!("({str_expr})");
        }
        funcbody.push(format!("return {str_expr}"));
        let mut out = funcsig;
        for line in funcbody {
            out.push_str("\n    ");
            out.push_str(&line);
        }
        out + "\n"
    }

    /// `_preprocess(args, expr, cses, _dummies_dict)`: arguments that do not
    /// map to valid Python identifiers are replaced.
    fn preprocess(
        &self,
        args: &[Obj],
        mut expr: Obj,
        cses: &[(Obj, Obj)],
        rule: &mut PyDict<Expr, Expr>,
    ) -> (Vec<ArgStr>, Obj) {
        // Args of type Dummy can cause name collisions with args of type
        // Symbol. Force dummify of everything in this situation.
        let dummify = self.dummify
            || flatten(args)
                .iter()
                .any(|a| matches!(a, Obj::Expr(e) if e.is_cls(C::Dummy)));
        let mut argstrs: Vec<Option<ArgStr>> = args.iter().map(|_| None).collect();
        let update = |rule: &mut PyDict<Expr, Expr>, arg: &Obj, dummy: &Expr| {
            let Obj::Expr(arg) = arg else {
                // (a str equals no part of an expression)
                if !cses.is_empty() {
                    raise(ErrorKind::AttributeError, "no attribute 'xreplace'");
                }
                return;
            };
            rule.insert(arg.clone(), dummy.clone());
            let mut arg = arg.clone();
            for (repl, sub) in cses {
                if let (Obj::Expr(repl), Obj::Expr(sub)) = (repl, sub) {
                    let mut one = PyDict::new();
                    one.insert(sub.clone(), repl.clone());
                    arg = arg.xreplace(&one);
                }
                rule.insert(arg.clone(), dummy.clone());
            }
        };
        // reversed(list(ordered(zip(args, range(len(args))))))
        let pairs = args
            .iter()
            .enumerate()
            .map(|(i, a)| Obj::tuple(vec![a.clone(), Obj::Int((i as i64).into())]))
            .collect();
        for pair in ordered(pairs).into_iter().rev() {
            let Obj::Tuple(pair) = pair else {
                unreachable!("a pair")
            };
            let arg = &pair[0];
            let i = eval::index(&pair[1])
                .and_then(|i| i.as_usize())
                .expect("a position");
            let s = if iterable(arg) {
                let (s, e) = self.preprocess(&dispatch::iterate(arg), expr, cses, rule);
                expr = e;
                ArgStr::Many(s)
            } else if is_deferred(arg) {
                ArgStr::One(text(arg))
            } else if let Obj::Expr(a) = arg
                && is_symbol(a)
            {
                let mut s = text(arg);
                if dummify || !is_safe_ident(&s) {
                    let mut dummy = crate::symbol::dummy(None, &[]);
                    if let Obj::Expr(e) = &expr
                        && e.is_a(Tag::Expr)
                    {
                        dummy = unique(dummy.name().expect("a Dummy's name"), e);
                    }
                    s = argrepr(&dummy);
                    update(rule, arg, &dummy);
                    expr = subexpr(&expr, rule);
                }
                ArgStr::One(s)
            } else if dummify || is_function(arg) {
                let dummy = crate::symbol::dummy(None, &[]);
                let s = argrepr(&dummy);
                update(rule, arg, &dummy);
                expr = subexpr(&expr, rule);
                ArgStr::One(s)
            } else {
                ArgStr::One(text(arg))
            };
            argstrs[i] = Some(s);
        }
        let argstrs = argstrs.into_iter().map(|s| s.expect("all seen"));
        (argstrs.collect(), expr)
    }

    /// `_print_unpacking(unpackto, arg)`.
    fn print_unpacking(&self, unpackto: &[ArgStr], arg: &str) -> String {
        fn lhs(values: &[ArgStr]) -> String {
            let one = |v: &ArgStr| match v {
                ArgStr::One(s) => s.clone(),
                ArgStr::Many(v) => lhs(v),
            };
            format!("[{}]", values.iter().map(one).collect::<Vec<_>>().join(", "))
        }
        fn flat<'a>(v: &'a [ArgStr], at: &str, out: &mut Vec<(String, &'a str)>) {
            for (n, a) in v.iter().enumerate() {
                let at = format!("{at}[{n}]");
                match a {
                    ArgStr::One(s) => out.push((at, s)),
                    ArgStr::Many(v) => flat(v, &at, out),
                }
            }
        }
        if !self.tensorflow {
            return format!("{} = {arg}", lhs(unpackto));
        }
        let mut found = Vec::new();
        flat(unpackto, "", &mut found);
        let names: Vec<&str> = found.iter().map(|(_, s)| *s).collect();
        let indexed: Vec<String> = found.iter().map(|(at, _)| format!("{arg}{at}")).collect();
        format!("[{}] = [{}]", names.join(", "), indexed.join(", "))
    }
}

/// `e.is_symbol`.
fn is_symbol(e: &Expr) -> bool {
    if e.is_a(Tag::Symbol) {
        return true;
    }
    match eval::getattr(&Obj::Expr(e.clone()), "is_symbol") {
        Obj::Bool(b) => b,
        o => o.truthy(),
    }
}

/// `uniquely_named_symbol(name, expr, modify=lambda s: '_' + s)`.
fn unique(name: &str, expr: &Expr) -> Expr {
    let taken: Vec<String> = expr
        .preorder()
        .iter()
        .filter(|e| e.is_a(Tag::Symbol) || e.is_a(Tag::AppliedUndef))
        .filter_map(|e| e.name().map(str::to_string))
        .collect();
    let mut name = name.to_string();
    while taken.contains(&name) {
        name.insert(0, '_');
    }
    crate::symbol::symbol(&name)
}

/// `_handle_Subs(expr, out)`: any instance of Subs is extracted and returned
/// as assignment pairs.
fn handle_subs(expr: &Obj, out: &mut Vec<(Expr, Expr)>) -> Obj {
    match expr {
        Obj::Expr(e) if e.has_cls(C::Subs) => Obj::Expr(replace_subs(e, out)),
        Obj::Expr(_) => expr.clone(),
        o if super::super::matobj::is_matrix(o) => {
            let has = dispatch::iterate(o)
                .iter()
                .any(|e| matches!(e, Obj::Expr(e) if e.has_cls(C::Subs)));
            if has {
                not_ported("lambdify of a Matrix with a Subs in it");
            }
            expr.clone()
        }
        Obj::List(v) => Obj::list(v.borrow().iter().map(|e| handle_subs(e, out)).collect()),
        Obj::Tuple(v) => Obj::tuple(v.iter().map(|e| handle_subs(e, out)).collect()),
        o if iterable(o) => not_ported(format!("lambdify of a {}", eval::type_name(o))),
        o => o.clone(),
    }
}

/// `expr.replace(Subs, _replace)`.
fn replace_subs(e: &Expr, out: &mut Vec<(Expr, Expr)>) -> Expr {
    let found = std::cell::RefCell::new(std::mem::take(out));
    let e = crate::simplify::replace_cls(e, C::Subs, &|args| {
        let mut safe = PyDict::new();
        for (lhs, rhs) in args[1].args().iter().zip(args[2].args()) {
            let dummy = crate::symbol::dummy(None, &[]);
            safe.insert(lhs.clone(), dummy.clone());
            found.borrow_mut().push((dummy, rhs.clone()));
        }
        args[0].xreplace(&safe)
    });
    *out = found.into_inner();
    e
}

/// `_recursive_to_string(doprint, arg)`.
pub(super) fn recursive_to_string(printer: &Printer, arg: &Obj) -> String {
    let all = |v: &[Obj]| -> String {
        let v: Vec<String> = v.iter().map(|e| recursive_to_string(printer, e)).collect();
        v.join(", ")
    };
    match arg {
        Obj::Expr(_) | Obj::Matrix(_) => printer.exprrepr(arg),
        Obj::List(v) => format!("[{}]", all(&v.borrow())),
        Obj::Tuple(v) if v.is_empty() => "()".to_string(),
        Obj::Tuple(v) => format!("({},)", all(v)),
        Obj::Str(s) => s.to_string(),
        o if !super::super::pyrun::classes::is_basic_object(o) && iterable(o) => raise(
            ErrorKind::NotImplementedError,
            format!("unhandled type: {}", eval::type_name(o)),
        ),
        o => printer.exprrepr(o),
    }
}
