//! The names, methods and operators of `sympy.codegen` (see
//! `parsing::areas`).

use std::rc::Rc;

use super::algorithms::{self, NewtonOptions, StepFn};
use super::approximations::SeriesApprox;
use super::ast;
use super::rewriting::{self, Optim};
use super::{cnodes, fnodes};
use crate::construct;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{CLASSES, ClassId as C, Tag};
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::calls;
use crate::parsing::eval::{Args, sympify_expr, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyrun::{self, Origin};
use crate::parsing::routes;
use crate::printing::codeprinter::CodePrinter;
use crate::printing::latex::{LatexPrinter, latex_escape};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    head: super::head,
    eq: ast::eq,
    subscript,
    contains,
    iterate,
    latex,
    ..Area::NONE
};

/// `String._latex` and `Type._latex`.
fn latex(_: &LatexPrinter, e: &Expr, _: Option<&str>) -> Option<String> {
    if ast::is_string(e) {
        return Some(format!("\\texttt{{\"{}\"}}", latex_escape(ast::text(e))));
    }
    crate::generated_mro::MRO_NAMES[e.cls() as usize]
        .contains(&"Type")
        .then(|| {
            let [class, name] = [e.class_name(), ast::text(e.arg(0))].map(latex_escape);
            format!("\\text{{{class}}}\\left(\\texttt{{{name}}}\\right)")
        })
}

pub(crate) const SUM_APPROX: &str = "sympy.codegen.approximations.SumApprox";
pub(crate) const SERIES_APPROX: &str = "sympy.codegen.approximations.SeriesApprox";
pub(crate) const REPLACE_OPTIM: &str = "sympy.codegen.rewriting.ReplaceOptim";
pub(crate) const MINUS_ONE_OPTIM: &str = "sympy.codegen.rewriting.FuncMinusOneOptim";

const REWRITING: &str = "sympy.codegen.rewriting";
/// Where the functions of a `FuncMinusOneOptim` are defined.
const MINUS_ONE: &str = "FuncMinusOneOptim.__init__.<locals>.<lambda>";
/// Where the functions that `create_expand_pow_optimization` makes are.
const EXPAND_POW: &str = "create_expand_pow_optimization.<locals>.<lambda>";

/// A Python number as a float.
fn number(o: &Obj) -> f64 {
    match o {
        Obj::Float(x) => *x,
        Obj::Int(i) => match i.as_i64() {
            Some(i) if i.abs() < 1 << 53 => i as f64,
            _ => not_ported("SeriesApprox with a number of this size"),
        },
        o => not_ported(format!("SeriesApprox with a {}", type_name(o))),
    }
}

/// `sympy.codegen.futils.render_as_module(definitions, name,
/// declarations=(), printer_settings=None)`.
fn fortran_module(mut args: Args) -> Obj {
    use crate::printing::obj_from_py;
    let [definitions, name, declarations, settings] = args.bind(
        ["definitions", "name", "declarations", "printer_settings"],
        2,
    );
    let (definitions, name) = (definitions.expect("required"), name.expect("required"));
    if matches!(&definitions, Obj::Expr(e) if e.is_cls(C::Module)) {
        crate::error::raise(
            crate::error::ErrorKind::ValueError,
            "This function expects to construct a module on its own.",
        );
    }
    let settings = match settings {
        Some(Obj::Dict(d)) if !d.borrow().is_empty() => {
            let d = d.borrow();
            let pairs = d.iter().map(|(k, v)| match k {
                Obj::Str(k) => (k.to_string(), obj_from_py(v)),
                k => not_ported(format!("the setting {k:?}")),
            });
            pairs.collect()
        }
        o if o.as_ref().is_some_and(|o| o.truthy()) => not_ported("these printer_settings"),
        _ => {
            use crate::printing::Obj as P;
            vec![
                ("standard".to_string(), P::Int(2003.into())),
                ("source_format".to_string(), P::Str("free".to_string())),
            ]
        }
    };
    let dummy = crate::symbol::dummy(None, &[]);
    let mut all = declarations.as_ref().map_or_else(Vec::new, ast::items);
    all.push(Obj::Expr(dummy.clone()));
    let nodes: Vec<Expr> = ast::items(&definitions).iter().map(sympify_expr).collect();
    let module = ast::new_token(C::Module, vec![name, Obj::list(all), definitions], vec![]);
    Obj::str(&CodePrinter::fortran_module(
        &module, &dummy, &nodes, settings,
    ))
}

fn given(o: &Option<Obj>) -> Option<&Obj> {
    o.as_ref().filter(|o| !matches!(o, Obj::None))
}

/// Whether `cls` is one of this package's classes.
fn is_ours(cls: C) -> bool {
    CLASSES[cls as usize].path.starts_with("sympy.codegen.")
}

/// Whether `e` is of one of the classes that are neither nodes nor
/// functions (`List`, `PreIncrement`, ...).
fn is_basic(e: &Expr) -> bool {
    is_ours(e.cls())
        && !e.is_a(Tag::CodegenAST)
        && !is_function(e.cls())
        && !fnodes::is_literal(e.cls())
}

/// Whether `cls` is a function class.
fn is_function(cls: C) -> bool {
    CLASSES[cls as usize].tags >> Tag::Application as u8 & 1 == 1
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.codegen.") else {
        return Err(args);
    };
    if let Some(cls) = crate::testing::class_by_path(target) {
        return construct_class(cls, args);
    }
    let required = |o: Option<Obj>| o.expect("required");
    Ok(Obj::Expr(match name {
        // Basic.__new__
        "ast.CodegenAST" => crate::construct::raw(C::CodegenAST, args.sympify()),
        "ast.aug_assign" => {
            let [lhs, op, rhs] = args.bind(["lhs", "op", "rhs"], 3).map(required);
            let Obj::Str(op) = op else {
                not_ported("aug_assign with this operator")
            };
            ast::aug_assign(&lhs, &op, &rhs)
        }
        "cnodes.alignof" => {
            let [arg] = args.bind(["arg"], 1).map(required);
            cnodes::alignof(&arg)
        }
        "cnodes.sizeof" => {
            let [arg] = args.bind(["arg"], 1).map(required);
            cnodes::sizeof(&arg)
        }
        "fnodes.dimension" => {
            args.no_more_keywords();
            fnodes::dimension(&args.pos)
        }
        "fnodes.array" => {
            let [attrs, value, type_] = ["attrs", "value", "type"].map(|k| args.take(k));
            let [symbol, dim, intent] = args.bind(["symbol", "dim", "intent"], 2);
            fnodes::array(
                &required(symbol),
                &required(dim),
                intent.as_ref(),
                attrs.as_ref(),
                value.as_ref(),
                type_.as_ref(),
            )
        }
        "fnodes.allocated" => {
            let [array] = args.bind(["array"], 1).map(required);
            fnodes::intrinsic("allocated", &array, &[])
        }
        "fnodes.lbound" | "fnodes.ubound" | "fnodes.size" => {
            let [array, dim, kind] = args.bind(["array", "dim", "kind"], 1);
            fnodes::intrinsic(&name["fnodes.".len()..], &required(array), &[dim, kind])
        }
        "fnodes.shape" => {
            let [source, kind] = args.bind(["source", "kind"], 1);
            fnodes::intrinsic("shape", &required(source), &[kind])
        }
        "fnodes.reshape" => {
            let [source, shape, pad, order] = args.bind(["source", "shape", "pad", "order"], 2);
            fnodes::reshape(
                &required(source),
                &required(shape),
                pad.as_ref(),
                order.as_ref(),
            )
        }
        "fnodes.bind_C" => {
            let [name] = args.bind(["name"], 0);
            fnodes::bind_c(name.as_ref())
        }
        "algorithms.newtons_method" => {
            let mut options = newton_options(&mut args);
            let [expr, wrt, atol, delta] = args.bind(["expr", "wrt", "atol", "delta"], 2);
            let [expr, wrt] = [expr, wrt].map(required);
            if let Some(atol) = given(&atol) {
                options.atol = sympify_expr(atol);
            }
            options.delta = given(&delta).map(sympify_expr).or(options.delta);
            algorithms::newtons_method(&sympify_expr(&expr), &sympify_expr(&wrt), &options)
        }
        "algorithms.newtons_method_function" => {
            let options = newton_options(&mut args);
            let [expr, wrt, params, func_name, attrs] =
                args.bind(["expr", "wrt", "params", "func_name", "attrs"], 2);
            let params: Option<Vec<Expr>> =
                given(&params).map(|p| ast::items(p).iter().map(sympify_expr).collect());
            let func_name = match &func_name {
                None => "newton".to_string(),
                Some(Obj::Str(t)) => t.to_string(),
                Some(_) => not_ported("newtons_method_function with this func_name"),
            };
            algorithms::newtons_method_function(
                &sympify_expr(&required(expr)),
                &sympify_expr(&required(wrt)),
                params.as_deref(),
                &func_name,
                &attrs.unwrap_or_else(|| Obj::tuple(vec![])),
                options,
            )
        }
        "approximations.SumApprox" => {
            let [bounds, reltol] = args.bind(["bounds", "reltol"], 2).map(required);
            // Optimization.__init__, then the attributes
            let attributes = vec![
                ("cost_function", Obj::None),
                ("priority", Obj::Int(1.into())),
                ("bounds", bounds),
                ("reltol", reltol),
            ];
            return Ok(Obj::Inst(Instance::new(SUM_APPROX, Obj::None, attributes)));
        }
        "approximations.SeriesApprox" => {
            let names = ["bounds", "reltol", "max_order", "n_point_checks"];
            let [bounds, reltol, order, checks] = args.bind(names, 2);
            let (bounds, reltol) = (required(bounds), required(reltol));
            let [order, checks] = [order, checks].map(|o| o.unwrap_or(Obj::Int(4.into())));
            SeriesApprox::check_points(number(&checks) as i64);
            let prec = SeriesApprox::prec(number(&reltol));
            let attributes = vec![
                ("cost_function", Obj::None),
                ("priority", Obj::Int(1.into())),
                ("bounds", bounds),
                ("reltol", reltol),
                ("max_order", order),
                ("n_point_checks", checks),
                ("_prec", Obj::Int(prec.into())),
            ];
            let new = Instance::new(SERIES_APPROX, Obj::None, attributes);
            return Ok(Obj::Inst(new));
        }
        "rewriting.FuncMinusOneOptim" => {
            let names = ["func", "func_m_1", "opportunistic"];
            let [func, func_m_1, opportunistic] = args.bind(names, 2);
            let (func, func_m_1) = (required(func), required(func_m_1));
            let captured = vec![
                ("func_m_1".to_string(), func_m_1.clone()),
                ("weight".to_string(), Obj::Int(10.into())),
            ];
            let new = Instance::new(MINUS_ONE_OPTIM, Obj::None, vec![]);
            let replace = Obj::Method(Rc::new((
                Obj::Inst(new.clone()),
                "replace_in_Add".to_string(),
            )));
            for (name, value) in [
                ("cost_function", closure(MINUS_ONE, 1, captured)),
                ("priority", Obj::Int(1.into())),
                ("query", closure(MINUS_ONE, 0, vec![])),
                ("value", replace),
                ("func", func),
                ("func_m_1", func_m_1),
                ("opportunistic", opportunistic.unwrap_or(Obj::Bool(true))),
            ] {
                new.set(name, value);
            }
            return Ok(Obj::Inst(new));
        }
        "rewriting.ReplaceOptim" => {
            let names = ["query", "value", "cost_function", "priority"];
            let [query, value, cost, priority] = args.bind(names, 2);
            let attributes = vec![
                ("cost_function", cost.unwrap_or(Obj::None)),
                ("priority", priority.unwrap_or(Obj::Int(1.into()))),
                ("query", required(query)),
                ("value", required(value)),
            ];
            let new = Instance::new(REPLACE_OPTIM, Obj::None, attributes);
            return Ok(Obj::Inst(new));
        }
        "rewriting.create_expand_pow_optimization" => {
            let base_req = args.take("base_req");
            let [limit] = args.bind(["limit"], 1).map(required);
            let captured = vec![
                (
                    "base_req".to_string(),
                    base_req.unwrap_or_else(|| closure("<lambda>", 10, vec![])),
                ),
                ("limit".to_string(), limit),
            ];
            let attributes = vec![
                ("cost_function", Obj::None),
                ("priority", Obj::Int(1.into())),
                ("query", closure(EXPAND_POW, 0, captured)),
                ("value", closure(EXPAND_POW, 1, vec![])),
            ];
            return Ok(Obj::Inst(Instance::new(
                REPLACE_OPTIM,
                Obj::None,
                attributes,
            )));
        }
        "cutils.render_as_source_file" => {
            let [content, printer, settings] = args.bind(["content", "Printer", "settings"], 1);
            let printer = printer.unwrap_or_else(|| {
                crate::parsing::dispatch::object("sympy.printing.c.C99CodePrinter", true)
            });
            let settings = match settings {
                Some(s) if s.truthy() => s,
                _ => Obj::Dict(Rc::default()),
            };
            let printer = crate::parsing::eval::call(&printer, vec![settings], vec![]);
            let code = crate::parsing::dispatch::method(
                &printer,
                "doprint",
                vec![required(content)],
                vec![],
            );
            let headers = ast::items(&crate::parsing::dispatch::attribute(&printer, "headers"));
            if headers.len() > 1 {
                not_ported("several headers, in the order of a Python set");
            }
            let text = |o: &Obj| match o {
                Obj::Str(s) => s.to_string(),
                _ => not_ported("printed code that is no text"),
            };
            let includes: Vec<String> = (headers.iter())
                .map(|h| format!("#include <{}>", text(h)))
                .collect();
            let code = text(&code);
            return Ok(Obj::str(&format!("{}\n\n{code}", includes.join("\n"))));
        }
        "pyutils.render_as_module" => {
            let [content, standard] = args.bind(["content", "standard"], 1);
            if standard.is_some_and(|s| !matches!(s, Obj::Str(s) if &*s == "python3")) {
                not_ported("render_as_module for this standard");
            }
            let content = sympify_expr(&required(content));
            return Ok(Obj::str(&CodePrinter::python_module(&content)));
        }
        "futils.render_as_module" => return Ok(fortran_module(args)),
        "rewriting.optimize" => {
            let [e, optimizations] = args.bind(["expr", "optimizations"], 2).map(required);
            let optims = optims(&optimizations);
            rewriting::optimize(&sympify_expr(&e), &optims)
        }
        _ => return Err(args),
    }))
}

/// The keyword arguments of `newtons_method`.
fn newton_options(args: &mut Args) -> NewtonOptions {
    let mut o = NewtonOptions::default();
    let mut take = |k: &str| args.take(k).filter(|v| !matches!(v, Obj::None));
    o.delta_fn = take("delta_fn").map(|f| -> StepFn {
        Box::new(move |e, x| {
            let args = vec![Obj::Expr(e.clone()), Obj::Expr(x.clone())];
            sympify_expr(&crate::parsing::eval::call(&f, args, vec![]))
        })
    });
    if let Some(v) = take("atol") {
        o.atol = sympify_expr(&v);
    }
    if let Some(v) = take("rtol") {
        o.rtol = sympify_expr(&v);
    }
    o.delta = take("delta").map(|v| sympify_expr(&v));
    o.debug = take("debug").is_some_and(|v| v.truthy());
    o.itermax = take("itermax").map(|v| sympify_expr(&v));
    o.counter = take("counter").map(|v| sympify_expr(&v));
    o.cse = take("cse").is_some_and(|v| v.truthy());
    o.handle_nan = take("handle_nan").map(|v| sympify_expr(&v));
    o.bounds = take("bounds").map(|v| match ast::items(&v).as_slice() {
        [a, b] => (sympify_expr(a), sympify_expr(b)),
        _ => not_ported("newtons_method with these bounds"),
    });
    o
}

/// `cls(*args, **kwargs)`; the function classes go through the core.
fn construct_class(cls: C, mut args: Args) -> Result<Obj, Args> {
    if is_function(cls) {
        return Err(args);
    }
    if ast::is_token_class(cls) {
        return Ok(Obj::Expr(ast::new_token(cls, args.pos, args.kw)));
    }
    if fnodes::is_literal(cls) {
        let [num, dps, precision] = args.bind(["num", "dps", "precision"], 1);
        return Ok(Obj::Expr(fnodes::literal(
            cls,
            &num.expect("required"),
            dps,
            precision,
        )));
    }
    if ast::is_assignment_class(cls) {
        let [lhs, rhs] = args.bind(["lhs", "rhs"], 2).map(|o| o.expect("required"));
        return Ok(Obj::Expr(ast::assignment(cls, &lhs, &rhs)));
    }
    // Tuple.__new__(cls, *args, **kwargs) only looks at `sympify`
    if matches!(cls, C::CodegenList | C::PyList) && args.take("sympify").is_none() {
        args.kw.clear();
    }
    args.no_more_keywords();
    Ok(Obj::Expr(match cls {
        C::Extent => fnodes::extent(&args.pos),
        C::CodegenList | C::PyList | C::CommaOperator => {
            construct::raw(cls, args.pos.iter().map(sympify_expr).collect())
        }
        // Basic.__new__: the arguments as they are
        _ => {
            let args = args.pos.iter().map(|o| match o {
                Obj::Expr(e) => e.clone(),
                o => not_ported(format!(
                    "a {} that holds a {}",
                    CLASSES[cls as usize].name,
                    type_name(o)
                )),
            });
            construct::raw(cls, args.collect())
        }
    }))
}

/// A `SumApprox` whose object keeps the bounds that it finds.
struct KeptSumApprox {
    approx: super::approximations::SumApprox,
    object: Rc<Instance>,
}

impl rewriting::Optimization for KeptSumApprox {
    fn apply(&self, expr: &Expr) -> Expr {
        let answer = self.approx.apply(expr);
        self.keep();
        answer
    }

    fn value(&self, add: &Expr) -> Option<Expr> {
        let answer = super::approximations::SumApprox::value(&self.approx, add);
        self.keep();
        Some(answer)
    }
}

impl KeptSumApprox {
    /// The bounds that were found are kept by the object.
    fn keep(&self) {
        if let Obj::Dict(kept) = self.object.get("bounds") {
            let mut kept = kept.borrow_mut();
            // (new ones come after those it was made with)
            let known = kept.len();
            for (term, (lo, hi)) in self.approx.bounds.borrow().iter().skip(known) {
                let [term, lo, hi] = [term, lo, hi].map(|e| Obj::Expr(e.clone()));
                kept.push((term, Obj::tuple(vec![lo, hi])));
            }
        }
    }
}

/// The function at this place in `sympy.codegen.rewriting`.
fn closure(name: &str, index: i64, captured: Vec<(String, Obj)>) -> Obj {
    pyrun::inner(REWRITING, name, index, captured).expect("one of them")
}

/// A function's name, its number under that name, and what it captured.
type Place = (&'static str, i64, Vec<(String, Obj)>);

/// The place in `sympy.codegen.rewriting` that `o` is the function of.
fn place(o: &Obj) -> Option<Place> {
    match o {
        Obj::Lambda(f) => match f.origin {
            Origin::SymPy(at) if at.module == REWRITING => Some((at.name, at.index, f.captured())),
            _ => None,
        },
        _ => None,
    }
}

/// A `ReplaceOptim` object as the optimization it is.
fn replace_optim(i: &Rc<Instance>) -> Option<Vec<Optim>> {
    let (query, value) = (i.get("query"), i.get("value"));
    let first = matches!(i.get("priority"), Obj::Int(p) if p.is_one());
    let cost = match i.get("cost_function") {
        Obj::None => None,
        // (log2_opt's)
        f if matches!(place(&f)?, ("<lambda>", 5, _)) => {
            Some(rewriting::log2_cost as fn(&Expr) -> i64)
        }
        _ => return None,
    };
    if let (Obj::Expr(query), Obj::Expr(value)) = (&query, &value) {
        return first.then(|| {
            vec![Rc::new(rewriting::ReplaceOptim {
                rule: rewriting::Rule::Exprs(query.clone(), value.clone()),
                cost_function: cost,
                priority: 1,
            }) as Optim]
        });
    }
    if !first || cost.is_some() {
        return None;
    }
    if let (Obj::Entry(q), Obj::Entry(v)) = (&query, &value) {
        let matinv = q.target == "sympy.codegen.rewriting._matinv_predicate"
            && v.target == "sympy.codegen.rewriting._matinv_transform";
        return matinv.then(|| rewriting::named("matinv_opt")).flatten();
    }
    let (at, index, captured) = place(&query)?;
    let (at_value, index_value, _) = place(&value)?;
    if at_value != at || index_value != index + 1 {
        return None;
    }
    match (at, index) {
        ("<lambda>", 0) => rewriting::named("exp2_opt"),
        ("<lambda>", 8) => rewriting::named("log1p_opt"),
        (EXPAND_POW, 0) => {
            let [(_, base_req), (_, limit)] = <[_; 2]>::try_from(captured).ok()?;
            let Obj::Int(limit) = limit else { return None };
            let base_req: rewriting::BaseReq = if let Some(("<lambda>", 10, _)) = place(&base_req) {
                Rc::new(|b| b.is_symbol())
            } else {
                Rc::new(move |b| {
                    crate::parsing::eval::call(&base_req, vec![Obj::Expr(b.clone())], vec![])
                        .truthy()
                })
            };
            let limit = limit.as_i64()?;
            Some(vec![rewriting::create_expand_pow_optimization(
                limit, base_req,
            )])
        }
        _ => None,
    }
}

/// `optimizations`: the name of a tuple of the module, or a list.
fn optims(o: &Obj) -> Vec<Optim> {
    match o {
        Obj::Entry(e) => e
            .target
            .strip_prefix("sympy.codegen.rewriting.")
            .and_then(rewriting::named)
            .unwrap_or_else(|| not_ported(format!("optimize with {}", e.target))),
        Obj::List(l) => l.borrow().iter().flat_map(optims).collect(),
        Obj::Tuple(t) => t.iter().flat_map(optims).collect(),
        Obj::Inst(i) if i.is(SUM_APPROX) => {
            let Obj::Dict(bounds) = i.get("bounds") else {
                not_ported("SumApprox with bounds that are no dict")
            };
            let mut known = super::approximations::Bounds::new();
            for (k, v) in bounds.borrow().iter() {
                let [lo, hi] = &ast::items(v)[..] else {
                    not_ported("SumApprox with these bounds")
                };
                known.insert(sympify_expr(k), (sympify_expr(lo), sympify_expr(hi)));
            }
            vec![Rc::new(KeptSumApprox {
                approx: super::approximations::SumApprox {
                    bounds: std::cell::RefCell::new(known),
                    reltol: sympify_expr(&i.get("reltol")),
                },
                object: i.clone(),
            })]
        }
        Obj::Inst(i) if i.is(SERIES_APPROX) => {
            let Obj::Dict(bounds) = i.get("bounds") else {
                not_ported("SeriesApprox with bounds that are no dict")
            };
            let mut known = crate::py::PyDict::new();
            for (k, v) in bounds.borrow().iter() {
                let [lo, hi] = &ast::items(v)[..] else {
                    not_ported("SeriesApprox with these bounds")
                };
                known.insert(sympify_expr(k), (lo.clone(), hi.clone()));
            }
            vec![Rc::new(SeriesApprox {
                bounds: known,
                reltol: number(&i.get("reltol")),
                max_order: number(&i.get("max_order")) as i64,
                n_point_checks: number(&i.get("n_point_checks")) as i64,
            })]
        }
        Obj::Inst(i) if i.is(REPLACE_OPTIM) => {
            replace_optim(i).unwrap_or_else(|| not_ported("this ReplaceOptim"))
        }
        Obj::Inst(i) if i.is(MINUS_ONE_OPTIM) => {
            let class = |name: &str| match i.get(name) {
                Obj::Entry(e) => crate::testing::class_by_path(e.target),
                _ => None,
            };
            let (Some(func), Some(func_m_1)) = (class("func"), class("func_m_1")) else {
                not_ported("FuncMinusOneOptim of these functions")
            };
            vec![Rc::new(rewriting::FuncMinusOneOptim {
                func,
                func_m_1,
                opportunistic: i.get("opportunistic").truthy(),
            })]
        }
        o => not_ported(format!("optimize with a {}", type_name(o))),
    }
}

/// `o.query(expr)`, `o.value(expr)`, `o.replace_in_Add(expr)` and
/// `o.cheapest(*args)` of an optimization.
fn optim_method(i: &Rc<Instance>, name: &str, mut args: Args) -> Result<Obj, Args> {
    let approx = i.is(SUM_APPROX) || i.is(SERIES_APPROX);
    let value = approx && name == "value" || i.is(MINUS_ONE_OPTIM) && name == "replace_in_Add";
    Ok(match name {
        "query" if approx => {
            let [e] = args.bind(["expr"], 1).map(|o| o.expect("required"));
            let e = sympify_expr(&e);
            if i.is(SUM_APPROX) {
                return Ok(Obj::Bool(e.is_Add()));
            }
            Obj::Bool(e.is_a(Tag::Function) && e.args().len() == 1)
        }
        _ if value => {
            let [e] = args.bind([if name == "value" { "expr" } else { "e" }], 1);
            let e = sympify_expr(&e.expect("required"));
            let [optim] = &optims(&Obj::Inst(i.clone()))[..] else {
                unreachable!("one for each object")
            };
            Obj::Expr(optim.value(&e).expect("these have one"))
        }
        // min(args, key=self.cost_function)
        "cheapest" if (approx || i.is(REPLACE_OPTIM) || i.is(MINUS_ONE_OPTIM)) => {
            args.no_more_keywords();
            let cost = i.get("cost_function");
            if matches!(cost, Obj::None) && args.pos.len() != 1 {
                not_ported("the cheapest for an optimization without a cost function");
            }
            let mut best: Option<(Obj, Obj)> = None;
            for a in args.pos {
                let c = match &cost {
                    Obj::None => Obj::None,
                    f => crate::parsing::eval::call(f, vec![a.clone()], vec![]),
                };
                let less = |b: &Obj| {
                    crate::parsing::eval::order(crate::relational::CmpOp::Lt, &c, b).truthy()
                };
                if best.as_ref().is_none_or(|(_, b)| less(b)) {
                    best = Some((a, c));
                }
            }
            let Some((best, _)) = best else {
                raise(ErrorKind::ValueError, "min() iterable argument is empty")
            };
            best
        }
        _ => return Err(args),
    })
}

/// `o(expr)` of an optimization.
pub(crate) fn call_optim(o: &Obj, mut args: Args) -> Option<Obj> {
    let ours = [SUM_APPROX, SERIES_APPROX, REPLACE_OPTIM, MINUS_ONE_OPTIM];
    if !matches!(o, Obj::Inst(i) if ours.iter().any(|c| i.is(c))) {
        return None;
    }
    let [e] = args.bind(["expr"], 1);
    let e = e.expect("required");
    // (functions and classes that `replace` takes itself)
    if let Obj::Inst(i) = o
        && i.is(REPLACE_OPTIM)
        && replace_optim(i).is_none()
    {
        let given = vec![i.get("query"), i.get("value")];
        return Some(crate::parsing::dispatch::method(
            &e,
            "replace",
            given,
            vec![],
        ));
    }
    let e = sympify_expr(&e);
    let all = optims(o);
    Some(Obj::Expr(all.iter().fold(e, |e, optim| optim.apply(&e))))
}

/// The class of this package that `o` is.
fn as_class(o: &Obj) -> Option<C> {
    match o {
        Obj::Entry(e) => crate::testing::class_by_path(e.target).filter(|c| is_ours(*c)),
        _ => None,
    }
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Inst(i) = obj {
        return optim_method(i, name, args);
    }
    // class methods, on a class or an object
    let cls = match obj {
        Obj::Expr(e) => Some(e.cls()).filter(|c| is_ours(*c)),
        o => as_class(o),
    };
    let Some(cls) = cls else { return Err(args) };
    let tags = CLASSES[cls as usize].tags;
    let is = |t: Tag| tags >> t as u8 & 1 == 1;
    let required = |o: Option<Obj>| o.expect("required");
    match name {
        "from_expr" if is(Tag::TypeToken) => {
            let [e] = args.bind(["expr"], 1).map(required);
            return Ok(Obj::Expr(ast::from_expr(&e)));
        }
        "deduced" if matches!(cls, C::Variable | C::Pointer) => {
            let [symbol, value, attrs, check] =
                args.bind(["symbol", "value", "attrs", "cast_check"], 1);
            let check = check.is_none_or(|c| c.truthy());
            let (value, attrs) = (value.as_ref(), attrs.as_ref());
            return Ok(Obj::Expr(ast::deduced(
                cls,
                &required(symbol),
                value,
                attrs,
                check,
            )));
        }
        "topological_sort" if cls == C::CodeBlock => {
            let [a] = args.bind(["assignments"], 1).map(required);
            let a: Vec<Expr> = ast::items(&a).iter().map(sympify_expr).collect();
            return Ok(Obj::Expr(ast::topological_sort(&a)));
        }
        "from_FunctionDefinition"
            if matches!(cls, C::FunctionPrototype | C::FunctionDefinition) =>
        {
            let [def] = args.bind(["func_def"], 1).map(required);
            return Ok(Obj::Expr(ast::from_function_definition(cls, &def)));
        }
        "from_FunctionPrototype" if cls == C::FunctionDefinition => {
            let [proto, body] = args.bind(["func_proto", "body"], 2).map(required);
            return Ok(Obj::Expr(ast::from_function_prototype(cls, &proto, body)));
        }
        _ => {}
    }
    let Obj::Expr(e) = obj else { return Err(args) };
    Ok(match name {
        "func" if ast::is_string(e) => {
            args.bind::<0>([], 0);
            obj.clone()
        }
        "func" if e.is_a(Tag::CodegenAST) || is_basic(e) => {
            crate::parsing::dispatch::call(&routes::class_of(e), args.pos, args.kw)
        }
        "kwargs" if e.is_a(Tag::Token) => {
            let [exclude, apply] = args.bind(["exclude", "apply"], 0);
            if given(&apply).is_some() {
                not_ported("Token.kwargs with apply");
            }
            let exclude = exclude.map_or_else(Vec::new, |x| ast::items(&x));
            let exclude: Vec<&str> = exclude
                .iter()
                .filter_map(|x| match x {
                    Obj::Str(t) => Some(&**t),
                    _ => None,
                })
                .collect();
            let items = ast::kwargs(e, &exclude);
            let items = items.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect();
            Obj::Dict(Rc::new(std::cell::RefCell::new(items)))
        }
        "diff" if e.is_cls(C::MatrixSolve) => {
            args.no_more_keywords();
            let by: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            Obj::Expr(crate::derivative::diff(e, &by))
        }
        "cse" if e.is_cls(C::CodeBlock) => {
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("CodeBlock.cse with arguments");
            }
            Obj::Expr(ast::cse(e))
        }
        "cast_check" if e.is_a(Tag::TypeToken) => {
            let [value, rtol, atol, _] =
                args.bind(["value", "rtol", "atol", "precision_targets"], 1);
            let atol = atol.unwrap_or_else(|| Obj::Int(0.into()));
            ast::cast_check(e, &required(value), given(&rtol), &atol)
        }
        "cast_nocheck" if e.is_a(Tag::TypeToken) => {
            let [value] = args.bind(["value"], 1).map(required);
            ast::cast_nocheck(e, &value)
        }
        "as_Declaration" if ast::is_variable(e) => {
            if !args.pos.is_empty() {
                crate::parsing::eval::type_error("as_Declaration() takes 1 positional argument");
            }
            Obj::Expr(ast::as_declaration(e, args.kw))
        }
        "attr_params"
            if e.is_instance("sympy.codegen.ast.Node") && ast::field(e, "attrs").is_none() =>
        {
            crate::error::raise(
                crate::error::ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'attrs'", e.class_name()),
            )
        }
        "attr_params" if ast::field(e, "attrs").is_some() => {
            let [name] = args.bind(["looking_for"], 1).map(required);
            let name = match &name {
                Obj::Str(t) => t.to_string(),
                Obj::Expr(e) => e.to_string(),
                _ => not_ported("attr_params of this object"),
            };
            ast::attr_params(e, &name).map_or(Obj::None, Obj::Expr)
        }
        // The functions of this package only override what their heads and
        // the rewrite and expand tables have.
        _ if is_function(e.cls()) && routes::METHODS.contains(&name) => {
            routes::call_method(e, name, args)
        }
        _ => return Err(args),
    })
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Some(cls) = as_class(obj) {
        return (name == "__name__").then(|| Obj::str(CLASSES[cls as usize].name));
    }
    let Obj::Expr(e) = obj else { return None };
    if !is_ours(e.cls()) {
        return None;
    }
    let bound = || Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    if let Some(v) = ast::field(e, name) {
        return Some(Obj::Expr(v.clone()));
    }
    match name {
        "args" => {
            let args = e.args().iter().cloned().map(Obj::Expr).collect();
            return Some(Obj::tuple(args));
        }
        "func" if ast::is_string(e) => return bound(),
        "func" | "__class__" => return Some(routes::class_of(e)),
        "shape" if e.is_cls(C::MatrixSolve) => {
            let (rows, cols) = crate::parsing::routes_matrices::dims(e);
            return Some(Obj::tuple(vec![rows, cols]));
        }
        "text" if ast::is_string(e) => return Some(Obj::str(ast::text(e))),
        // Token.is_Atom: len(self._fields) == 0
        "is_Atom" if e.is_a(Tag::Token) => {
            return Some(Obj::Bool(
                ast::is_string(e) || ast::info(e.cls()).fields.is_empty(),
            ));
        }
        _ => {}
    }
    if ast::is_assignment_class(e.cls()) {
        match name {
            "lhs" => return Some(Obj::Expr(e.arg(0).clone())),
            "rhs" => return Some(Obj::Expr(e.arg(1).clone())),
            "op" => return Some(Obj::str(&ast::op(e))),
            "binop" => {
                return Some(match ast::binop(e.cls()) {
                    Some(b) => Obj::str(b),
                    None => crate::error::raise(
                        crate::error::ErrorKind::AttributeError,
                        "'Assignment' object has no attribute 'binop'",
                    ),
                });
            }
            _ => {}
        }
    }
    if e.is_cls(C::CodeBlock) {
        match name {
            "left_hand_sides" => return Some(Obj::Expr(ast::left_hand_sides(e))),
            "free_symbols" => {
                let free = e.free_symbols().into_iter().map(Obj::Expr).collect();
                return Some(Obj::Set(Rc::new(free)));
            }
            "right_hand_sides" => return Some(Obj::Expr(ast::right_hand_sides(e))),
            _ => {}
        }
    }
    if e.is_a(Tag::TypeToken)
        && let Some(v) = ast::type_attribute(e, name)
    {
        return Some(v);
    }
    if is_function(e.cls()) {
        return Some(calls::expr_attribute(e, name));
    }
    if e.info().own.binary_search(&name).is_ok() {
        return None;
    }
    // what Basic has
    if let Some(fact) = name.strip_prefix("is_").and_then(Fact::from_name) {
        return Some(e.is(fact).map_or(Obj::None, Obj::Bool));
    }
    match name {
        "free_symbols" => {
            let free = e.free_symbols().into_iter().map(Obj::Expr).collect();
            Some(Obj::Set(Rc::new(free)))
        }
        "has" | "subs" | "xreplace" | "replace" | "atoms" | "find" => bound(),
        _ => None,
    }
}

/// Arithmetic of a Fortran literal gives an ordinary Float.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let literal = |o: &Obj| matches!(o, Obj::Expr(e) if fnodes::is_literal(e.cls()));
    if !literal(a) && !literal(b) {
        return None;
    }
    if !crate::ctx::evaluate() {
        not_ported("unevaluated arithmetic of a Fortran literal");
    }
    let plain = |o: &Obj| match o {
        Obj::Expr(e) => Obj::Expr(fnodes::plain_float(e)),
        o => o.clone(),
    };
    Some(crate::parsing::eval::binop(op, &plain(a), &plain(b)))
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    match obj {
        Obj::Expr(e) if e.is_cls(C::Pointer) => Some(Obj::Expr(ast::pointer_item(e, index))),
        _ => None,
    }
}

/// `item in obj` for a Tuple (`item in self.args`) and a node of this
/// package.
fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    let ours = |e: &Expr| is_ours(e.cls());
    match (obj, item) {
        (Obj::Expr(t), Obj::Expr(i)) if t.is_cls(C::Tuple) && ours(i) => Some(t.args().contains(i)),
        _ => None,
    }
}

fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    match obj {
        Obj::Expr(e) if matches!(e.cls(), C::CodeBlock | C::CodegenList | C::PyList) => {
            Some(e.args().iter().cloned().map(Obj::Expr).collect())
        }
        _ => None,
    }
}
