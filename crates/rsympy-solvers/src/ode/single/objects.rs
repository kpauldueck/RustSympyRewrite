//! `SingleODEProblem` and the solver classes as Python objects: calling
//! them, their attributes and methods, and the text in which the recorder
//! of SymPy's tests (`oracle/suite/codec.py`) writes them.

use rsympy_num::InOrder;
use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::Tag;
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, index, type_name};
use rsympy_core::parsing::ext::{self, PyObject};
use rsympy_core::testing;

use super::first::linear_coeff_match;
use super::{
    Attr, Attrs, ClassRow, Coeffs, Kind, SOLVERS, SingleODEProblem, SingleODESolver, Solver, cache,
};
use crate::deutils::{Key, expr_arg};
use crate::ode::need_single::coeff_key;

const PROBLEM: &str = "sympy.solvers.ode.single.SingleODEProblem";

/// Adds the reader of the recorded objects.
pub fn install() {
    ext::register_reader(read);
}

/// The functions of this module, by the name after `sympy.solvers.ode.single.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "SingleODEProblem" {
        let params = match (args.take("xi"), args.take("eta")) {
            (None, None) => None,
            (Some(xi), Some(eta)) => Some((optional(xi), optional(eta))),
            _ => not_ported("SingleODEProblem with only one of xi and eta"),
        };
        let [eq, func, sym, prep] = args.bind(["eq", "func", "sym", "prep"], 3);
        let [eq, func, sym] = [eq, func, sym].map(|o| match o {
            Some(Obj::Expr(e)) => e,
            // assert isinstance(...)
            _ => raise(ErrorKind::AssertionError, ""),
        });
        let prep = prep.is_none_or(|p| p.truthy());
        let problem = SingleODEProblem::with_params(&eq, &func, &sym, prep, params);
        return Ok(Obj::Py(Rc::new(Problem(Rc::new(problem)))));
    }
    let Some(row) = class_row(name) else {
        return Err(args);
    };
    let [problem] = args.bind(["ode_problem"], 1);
    Ok(new_solver(row, &problem.expect("required")))
}

/// The object of a solver, for the dicts of `classify_ode(dict=True)`.
pub fn solver_obj(solver: &Rc<RefCell<dyn SingleODESolver>>) -> Obj {
    Obj::Py(Rc::new(SolverObject(solver.clone())))
}

fn class_row(name: &str) -> Option<&'static ClassRow> {
    let named = |row: &&ClassRow| row.1.rsplit_once('.').is_some_and(|(_, n)| n == name);
    SOLVERS
        .iter()
        .chain(std::iter::once(&super::BASE))
        .find(named)
}

/// `cls(problem)`
fn new_solver(row: &'static ClassRow, problem: &Obj) -> Obj {
    match problem {
        Obj::Py(p) if p.as_any().is::<Problem>() => {
            let Problem(p) = p.as_any().downcast_ref().expect("checked");
            solver_obj(&(row.5)(p.clone()))
        }
        // (a test makes `LinearCoefficients(eq)` to call `_linear_coeff_match`)
        Obj::Expr(e) => Obj::Py(Rc::new(Bare(row, e.clone()))),
        o => not_ported(format!("a solver of a {}", type_name(o))),
    }
}

fn optional(o: Obj) -> Option<Expr> {
    match o {
        Obj::None => None,
        o => Some(expr_arg(Some(o), "SingleODEProblem parameter")),
    }
}

fn is_same<T: PyObject>(a: &T, b: &Obj) -> bool {
    // (classes without __eq__: identity)
    matches!(b, Obj::Py(b) if std::ptr::addr_eq(Rc::as_ptr(b), a))
}

fn to_int(o: Option<Obj>) -> i64 {
    o.as_ref()
        .and_then(index)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported("a number that is no small int"))
}

// ---------------------------------------------------------------------------
// the problem

struct Problem(Rc<SingleODEProblem>);

impl PyObject for Problem {
    fn class(&self) -> &'static str {
        PROBLEM
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        problem_text(&self.0, 1)
    }

    fn eq(&self, other: &Obj) -> bool {
        is_same(self, other)
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let p = &self.0;
        let e = match name {
            "eq" => p.eq.clone(),
            "func" => p.func.clone(),
            "sym" => p.sym.clone(),
            "eq_preprocessed" => p.eq_preprocessed(),
            "eq_high_order_free" => p.eq_high_order_free(),
            "eq_expanded" => p.eq_expanded(),
            "prep" => return Some(Obj::Bool(p.prep)),
            "order" => return Some(Obj::Int(p.order().into())),
            "is_autonomous" => return Some(Obj::Bool(p.is_autonomous())),
            _ => return None,
        };
        Some(Obj::Expr(e))
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match name {
            "get_numbered_constants" => {
                let [num, start, prefix] = args.bind(["num", "start", "prefix"], 0);
                if start.is_some() || prefix.is_some() {
                    not_ported("get_numbered_constants(start, prefix)");
                }
                let num = usize::try_from(num.map_or(1, |n| to_int(Some(n)))).unwrap_or(0);
                let found = self.0.get_numbered_constants(num);
                Obj::list(found.into_iter().map(Obj::Expr).collect())
            }
            "get_linear_coefficients" => {
                let [eq, func, order] = args.bind(["eq", "func", "order"], 3);
                let [eq, func] = [eq, func].map(|o| expr_arg(o, name));
                match self.0.get_linear_coefficients(&eq, &func, to_int(order)) {
                    Some(c) => coeffs_obj(c),
                    None => Obj::None,
                }
            }
            _ => not_ported(format!("SingleODEProblem.{name}")),
        }
    }
}

fn coeffs_obj(c: Coeffs) -> Obj {
    let pair = |(k, v): (i64, Expr)| (Obj::Int(k.into()), Obj::Expr(v));
    Obj::Dict(Rc::new(RefCell::new(c.into_iter().map(pair).collect())))
}

// ---------------------------------------------------------------------------
// the solvers

struct SolverObject(Rc<RefCell<dyn SingleODESolver>>);

impl PyObject for SolverObject {
    fn class(&self) -> &'static str {
        self.0.borrow_mut().solver().row().1
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        solver_text(self.0.borrow_mut().solver())
    }

    fn eq(&self, other: &Obj) -> bool {
        is_same(self, other)
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let mut s = self.0.borrow_mut();
        if name == "ode_problem" {
            return Some(Obj::Py(Rc::new(Problem(s.solver().ode_problem.clone()))));
        }
        let base = s.solver().kind == Kind::SingleODESolver;
        match name {
            "hint" if !base => Some(Obj::str(s.hint())),
            "has_integral" if !base => Some(Obj::Bool(s.has_integral())),
            "_wilds_match" => match s.solver().attrs.get("_wilds_match")? {
                Attr::Wilds(m) => {
                    let pair =
                        |(k, v): (&Expr, &Expr)| (Obj::Expr(k.clone()), Obj::Expr(v.clone()));
                    Some(Obj::dict(m.iter().map(pair).collect()))
                }
                _ => Some(Obj::None),
            },
            _ => None,
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        let mut s = self.0.borrow_mut();
        let expected = |m: Option<bool>| m.map_or(Obj::None, Obj::Bool);
        match name {
            "matches" => {
                let [] = args.bind([], 0);
                s.matches();
                // (a method that ends without a `return` gives None)
                match s.solver().attrs.get("_matched") {
                    Some(Attr::Bool(b)) => Obj::Bool(*b),
                    _ => Obj::None,
                }
            }
            "_matches" => {
                let [] = args.bind([], 0);
                expected(s.solver()._matches())
            }
            "get_general_solution" | "_get_general_solution" => {
                let flag = if name.starts_with('_') {
                    "simplify_flag"
                } else {
                    "simplify"
                };
                let [simplify] = args.bind([flag], 0);
                let simplify = simplify.is_none_or(|o| o.truthy());
                let sols = if name.starts_with('_') {
                    s.solver()._get_general_solution(simplify)
                } else {
                    s.get_general_solution(simplify)
                };
                if s.solver().kind == Kind::HomogeneousCoeffBest && sols.len() == 1 {
                    return Obj::Expr(sols[0].clone());
                }
                Obj::list(sols.into_iter().map(Obj::Expr).collect())
            }
            "_linear_coeff_match" if s.solver().kind == Kind::LinearCoefficients => {
                linear_coeff_match_method(args)
            }
            _ => not_ported(format!("{}.{name}", s.solver().row().1)),
        }
    }
}

/// `LinearCoefficients._linear_coeff_match(expr, func)`
fn linear_coeff_match_method(mut args: Args) -> Obj {
    let [e, func] = args
        .bind(["expr", "func"], 2)
        .map(|o| expr_arg(o, "_linear_coeff_match"));
    match linear_coeff_match(&e, &func) {
        Some((a, b)) => Obj::tuple(vec![Obj::Expr(a), Obj::Expr(b)]),
        None => Obj::None,
    }
}

/// A solver that was given an expression for its problem.
struct Bare(&'static ClassRow, Expr);

impl PyObject for Bare {
    fn class(&self) -> &'static str {
        self.0.1
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        let problem = testing::encode(&self.1);
        format!(
            "New_(1, '{}', None, {{'ode_problem': {problem}}})",
            self.0.1
        )
    }

    fn eq(&self, other: &Obj) -> bool {
        is_same(self, other)
    }

    fn truthy(&self) -> bool {
        true
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        if name == "_linear_coeff_match" && self.0.0 == Kind::LinearCoefficients {
            return linear_coeff_match_method(args);
        }
        not_ported(format!("{}.{name} without a SingleODEProblem", self.0.1))
    }
}

// ---------------------------------------------------------------------------
// the recorder's text

fn problem_text(p: &SingleODEProblem, n: usize) -> String {
    let mut items = vec![
        format!("'eq': {}", testing::encode(&p.eq)),
        format!("'func': {}", testing::encode(&p.func)),
        format!("'sym': {}", testing::encode(&p.sym)),
        format!("'prep': {}", bool_text(p.prep)),
        match &p.params {
            None => "'params': {}".to_string(),
            Some((xi, eta)) => format!(
                "'params': {{'xi': {}, 'eta': {}}}",
                attr_text(&Attr::opt(xi.clone())),
                attr_text(&Attr::opt(eta.clone()))
            ),
        },
    ];
    items.extend(attrs_text(&cache(p)));
    format!("New_({n}, '{PROBLEM}', None, {{{}}})", items.join(", "))
}

fn solver_text(s: &Solver) -> String {
    let mut items = vec![format!(
        "'ode_problem': {}",
        problem_text(&s.ode_problem, 2)
    )];
    items.extend(attrs_text(&s.attrs));
    format!("New_(1, '{}', None, {{{}}})", s.row().1, items.join(", "))
}

fn attrs_text(attrs: &Attrs) -> Vec<String> {
    attrs
        .iter()
        .map(|(name, v)| format!("'{name}': {}", attr_text(v)))
        .collect()
}

fn bool_text(b: bool) -> &'static str {
    if b { "True" } else { "False" }
}

fn dict_text(items: impl Iterator<Item = (String, String)>) -> String {
    let items: Vec<String> = items.map(|(k, v)| format!("{k}: {v}")).collect();
    format!("{{{}}}", items.join(", "))
}

fn attr_text(a: &Attr) -> String {
    let texts = |v: &[Expr]| v.iter().map(testing::encode).collect::<Vec<_>>();
    match a {
        Attr::None => "None".to_string(),
        Attr::Bool(b) => bool_text(*b).to_string(),
        Attr::Int(i) => i.to_string(),
        Attr::Str(s) => format!("'{s}'"),
        Attr::Expr(e) => testing::encode(e),
        Attr::List(v) => format!("[{}]", texts(v).join(", ")),
        Attr::Set(v) => {
            let mut v = texts(v);
            v.in_order();
            format!("Set_([{}])", v.join(", "))
        }
        Attr::Coeffs(c) => dict_text(c.iter().map(|(k, v)| (k.to_string(), testing::encode(v)))),
        Attr::Wilds(d) => dict_text(
            d.iter()
                .map(|(k, v)| (testing::encode(k), testing::encode(v))),
        ),
        Attr::Separated(d) => {
            let key = |k: &Expr| {
                if *k == coeff_key() {
                    "'coeff'".to_string()
                } else {
                    testing::encode(k)
                }
            };
            dict_text(d.iter().map(|(k, v)| (key(k), testing::encode(v))))
        }
        Attr::Named(d) => {
            let key = |k: &Key| match k {
                Key::Str(s) => format!("'{s}'"),
                Key::Expr(e) => testing::encode(e),
            };
            dict_text(d.iter().map(|(k, v)| (key(k), attr_text(v))))
        }
        Attr::Opaque(what) => not_ported(format!("the text of {what}")),
    }
}

/// The object of a recorded text.
fn read(class: &str, text: &str) -> Option<Obj> {
    let name = class.strip_prefix("sympy.solvers.ode.single.")?;
    if name == "SingleODEProblem" {
        return Some(Obj::Py(Rc::new(Problem(Rc::new(read_problem(text))))));
    }
    let row = class_row(name)?;
    let mut problem = None;
    for (key, value) in attributes_of(text) {
        if key != "ode_problem" {
            not_ported(format!("reading a {name} that has {key}"));
        }
        problem = Some(if value.starts_with("New_(") {
            Obj::Py(Rc::new(Problem(Rc::new(read_problem(value)))))
        } else {
            Obj::Expr(testing::parse(value))
        });
    }
    Some(new_solver(row, &problem.expect("an ode_problem")))
}

fn read_problem(text: &str) -> SingleODEProblem {
    let mut fields: Vec<Expr> = Vec::new();
    let mut prep = true;
    let mut params = None;
    let mut cached = Attrs::new();
    for (key, value) in attributes_of(text) {
        let mut keep = |name, v| {
            cached.insert(name, v);
        };
        let boolean = value == "True";
        match key {
            "eq" | "func" | "sym" => fields.push(testing::parse(value)),
            "prep" => prep = boolean,
            "params" => {
                let get = |k: &str| {
                    let found = split_items(&value[1..value.len() - 1]);
                    let (_, v) = found.into_iter().find(|i| i.0 == k)?;
                    (v != "None").then(|| testing::parse(v))
                };
                params = (value != "{}").then(|| (get("xi"), get("eta")));
            }
            "__order" => keep("__order", Attr::Int(value.parse().expect("an int"))),
            "__is_autonomous" => keep("__is_autonomous", Attr::Bool(boolean)),
            "__eq_preprocessed" => {
                keep("__eq_preprocessed", Attr::Expr(testing::parse(value)));
            }
            "__eq_expanded" => keep("__eq_expanded", Attr::Expr(testing::parse(value))),
            "__eq_high_order_free" => {
                keep("__eq_high_order_free", Attr::Expr(testing::parse(value)));
            }
            _ => not_ported(format!("reading a SingleODEProblem that has {key}")),
        }
    }
    let [eq, func, sym] = fields.as_slice() else {
        not_ported("reading a SingleODEProblem without all its fields");
    };
    debug_assert!(func.is_a(Tag::AppliedUndef));
    let problem = SingleODEProblem::with_params(eq, func, sym, prep, params);
    *problem.cache.borrow_mut() = cached;
    problem
}

/// The attributes in `New_(n, 'class', None, {'name': value, ...})`.
fn attributes_of(text: &str) -> Vec<(&str, &str)> {
    let start = text.find('{').expect("attributes");
    split_items(&text[start + 1..text.len() - 2])
}

/// Splits `'key': value, 'key': value` (a value may hold brackets and
/// quotes).
fn split_items(text: &str) -> Vec<(&str, &str)> {
    let mut items = Vec::new();
    let (mut depth, mut quoted, mut start) = (0, false, 0);
    let ends = text.char_indices().chain([(text.len(), ',')]);
    for (i, c) in ends {
        match c {
            '\'' => quoted = !quoted,
            _ if quoted => {}
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                if let Some((k, v)) = text[start..i].trim().split_once(": ") {
                    items.push((k.trim_matches('\''), v));
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    items
}
