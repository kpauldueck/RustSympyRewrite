//! `sympy.codegen.algorithms`: syntax trees of numerical algorithms.

use super::ast;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::relational;
use crate::symbol;

/// The keyword arguments of [`newtons_method`].
pub struct NewtonOptions {
    /// `delta_fn(expr, wrt)`: the step, `-e/e.diff(x)` if not given.
    pub delta_fn: Option<StepFn>,
    pub atol: Expr,
    pub rtol: Expr,
    pub delta: Option<Expr>,
    pub debug: bool,
    pub itermax: Option<Expr>,
    pub counter: Option<Expr>,
    pub cse: bool,
    pub handle_nan: Option<Expr>,
    pub bounds: Option<(Expr, Expr)>,
}

impl Default for NewtonOptions {
    fn default() -> Self {
        NewtonOptions {
            delta_fn: None,
            atol: crate::numbers::float_from_f64(1e-12),
            rtol: crate::numbers::float_from_f64(4e-16),
            delta: None,
            debug: false,
            itermax: None,
            counter: None,
            cse: false,
            handle_nan: None,
            bounds: None,
        }
    }
}

/// A function of the expression and the variable.
pub type StepFn = Box<dyn Fn(&Expr, &Expr) -> Expr>;

fn block(args: Vec<Expr>) -> Expr {
    ast::code_block(args)
}

/// `Print(args, format)`.
fn print(args: Vec<Expr>, format: &str) -> Expr {
    let args = Obj::list(args.into_iter().map(Obj::Expr).collect());
    ast::new_token(C::PrintToken, vec![args, Obj::str(format)], vec![])
}

fn name(e: &Expr) -> &str {
    e.name().unwrap_or_else(|| {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'name'", e.class_name()),
        )
    })
}

fn add_assign(lhs: &Expr, rhs: &Expr) -> Expr {
    ast::aug_assign(&Obj::Expr(lhs.clone()), "+", &Obj::Expr(rhs.clone()))
}

/// `newtons_method(expr, wrt, **options)`.
pub fn newtons_method(expr: &Expr, wrt: &Expr, options: &NewtonOptions) -> Expr {
    let o = options;
    let (delta, name_d) = match &o.delta {
        None => (symbol::dummy(None, &[]), "delta".to_string()),
        Some(d) => (d.clone(), name(d).to_string()),
    };
    let delta_expr = match &o.delta_fn {
        Some(step) => step(expr, wrt),
        None => ops::div(
            &ops::neg(expr),
            &crate::derivative::diff(expr, std::slice::from_ref(wrt)),
        ),
    };
    let mut body = Vec::new();
    if o.cse {
        let options = crate::cse::CseOptions::default();
        let (cses, red) = crate::cse::cse(&[super::factor(&delta_expr)], options);
        body.extend(cses.iter().map(|(dum, e)| ast::assign(dum, e)));
        body.push(ast::assign(&delta, &red[0]));
    } else {
        body.push(ast::assign(&delta, &delta_expr));
    }
    if let Some(handler) = &o.handle_nan {
        let is_nan = functions::call(C::IsNan, vec![delta.clone()]);
        let handler = block(vec![
            handler.clone(),
            crate::construct::raw(C::BreakToken, vec![]),
        ]);
        body.push(ast::token(C::While, vec![is_nan, handler]));
    }
    body.push(add_assign(wrt, &delta));
    if let Some((low, high)) = &o.bounds {
        let x = functions::call(C::Max, vec![wrt.clone(), low.clone()]);
        let x = functions::call(C::Min, vec![x, high.clone()]);
        body.push(ast::assign(wrt, &x));
    }
    if o.debug {
        let format = format!("{}=%12.5g {name_d}=%12.5g\\n", name(wrt));
        body.push(print(vec![wrt.clone(), delta.clone()], &format));
    }
    let tolerance = ops::add(&o.atol, &ops::mul(&o.rtol, &ops::abs(wrt)));
    let mut condition = relational::gt(&ops::abs(&delta), &tolerance);
    let value = s::infinity();
    let mut out = vec![ast::token(
        C::Declaration,
        vec![ast::variable(&delta, &ast::real(), Some(&value))],
    )];
    if let Some(itermax) = &o.itermax {
        let counter = o
            .counter
            .clone()
            .unwrap_or_else(|| symbol::dummy(None, &[(Fact::Integer, true)]));
        let v = ast::deduced(
            C::Variable,
            &Obj::Expr(counter.clone()),
            Some(&Obj::Int(0.into())),
            None,
            true,
        );
        out.push(ast::token(C::Declaration, vec![v]));
        body.push(add_assign(&counter, &s::one()));
        let limit = relational::lt(&counter, itermax);
        condition = crate::logic::boolalg::new_boolfunc(C::And, vec![condition, limit], None);
    }
    if o.debug {
        out.push(print(
            vec![wrt.clone()],
            &format!("{}=%12.5g\\n", name(wrt)),
        ));
    }
    out.push(ast::token(C::While, vec![condition, block(body)]));
    let out = block(out);
    match o.delta {
        None => ast::token(C::Scope, vec![out]),
        Some(_) => out,
    }
}

/// `newtons_method_function(expr, wrt, params, func_name, attrs, delta=None,
/// **options)`.
pub fn newtons_method_function(
    expr: &Expr,
    wrt: &Expr,
    params: Option<&[Expr]>,
    func_name: &str,
    attrs: &Obj,
    mut options: NewtonOptions,
) -> Expr {
    let own = [wrt.clone()];
    let params = params.unwrap_or(&own);
    let mut pointers = crate::matching::Repl::new();
    for p in params.iter().filter(|p| p.is_cls(C::Pointer)) {
        let x = p.arg(0);
        pointers.insert(x.clone(), symbol::symbol(&format!("(*{})", name(x))));
    }
    if options.delta.is_none() {
        let delta = symbol::symbol(&format!("d_{}", name(wrt)));
        if !expr.has(&delta) {
            options.delta = Some(delta);
        } // else will use Dummy
    }
    let mut algo = newtons_method(expr, wrt, &options).xreplace(&pointers);
    if algo.is_cls(C::Scope) {
        algo = algo.arg(0).clone();
    }
    // _symbol_of(p)
    let known: Vec<&Expr> = params
        .iter()
        .map(|p| match p.cls() {
            C::Declaration => p.arg(0).arg(0),
            _ if ast::is_variable(p) => p.arg(0),
            _ => p,
        })
        .collect();
    if expr.free_symbols().iter().any(|x| !known.contains(&x)) {
        raise(ErrorKind::ValueError, "Missing symbols in params");
    }
    let parameters = params
        .iter()
        .map(|p| Obj::Expr(ast::variable(p, &ast::real(), None)));
    let body = block(vec![algo, ast::token(C::Return, vec![wrt.clone()])]);
    ast::new_token(
        C::FunctionDefinition,
        vec![
            Obj::Expr(ast::real()),
            Obj::str(func_name),
            Obj::tuple(parameters.collect()),
            Obj::Expr(body),
        ],
        vec![("attrs".to_string(), attrs.clone())],
    )
}
