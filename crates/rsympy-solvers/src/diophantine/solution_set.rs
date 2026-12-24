//! `DiophantineSolutionSet`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::compare;
use rsympy_core::containers;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch;
use rsympy_core::parsing::eval::{Args, type_name};
use rsympy_core::parsing::ext::{self, PyObject};

use super::value::{TupleSet, V, items, tuple, type_error};

pub(super) const CLASS: &str = "sympy.solvers.diophantine.diophantine.DiophantineSolutionSet";

/// A `set` of `Tuple`s that knows its symbols and parameters.
#[derive(Clone)]
pub struct SolutionSet {
    pub symbols: Vec<V>,
    pub parameters: Vec<V>,
    pub set: RefCell<TupleSet>,
}

/// `is_sequence(o)`
pub(super) fn is_sequence(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_) | Obj::List(_) => true,
        Obj::Expr(e) => e.class_name() == "Tuple",
        Obj::None | Obj::Set(_) | Obj::Int(_) | Obj::Str(_) => false,
        o => rsympy_core::error::not_ported(format!("is_sequence of a {}", type_name(o))),
    }
}

fn value_error(m: String) -> ! {
    raise(ErrorKind::ValueError, m)
}

impl SolutionSet {
    /// `DiophantineSolutionSet(symbols_seq, parameters)`
    pub fn new(symbols: &Obj, parameters: &Obj) -> SolutionSet {
        for (o, what) in [(symbols, "Symbols"), (parameters, "Parameters")] {
            if !is_sequence(o) {
                value_error(format!("{what} must be given as a sequence."));
            }
        }
        SolutionSet {
            symbols: items(symbols),
            parameters: items(parameters),
            set: RefCell::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.set.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The solutions, each a `Tuple`, in the set's order.
    pub fn solutions(&self) -> Vec<Obj> {
        self.set.borrow().iter().cloned().collect()
    }

    /// `list(s)[0]`
    pub fn first(&self) -> Option<Vec<V>> {
        self.solutions().first().map(items)
    }

    /// `s.add(solution)`
    pub fn add(&self, solution: &[V]) {
        if solution.len() != self.symbols.len() {
            value_error(format!(
                "Solution should have a length of {}, not {}",
                self.symbols.len(),
                solution.len()
            ));
        }
        // make solution canonical wrt sign (i.e. no -x unless x is also
        // present as an arg)
        let args = solution;
        let mut solution = solution.to_vec();
        for i in 0..solution.len() {
            let x = solution[i].clone();
            if matches!(x.0, Obj::Int(_)) {
                continue;
            }
            let minus = -&x;
            let symbol = match (x.expr(), minus.expr()) {
                (Some(x), Some(m)) if m.is_Symbol() => (m.clone(), x.clone()),
                _ => continue,
            };
            if args.iter().any(|a| a.equals(&minus)) {
                continue;
            }
            for s in &mut solution {
                let Some(e) = s.expr() else {
                    raise(ErrorKind::AttributeError, "object has no attribute 'subs'");
                };
                *s = e.subs(&symbol.0, &symbol.1).into();
            }
        }
        let t = containers::tuple(solution.iter().map(V::s).collect());
        self.set.borrow_mut().add(Obj::Expr(t));
    }

    fn empty_like(&self) -> SolutionSet {
        SolutionSet {
            symbols: self.symbols.clone(),
            parameters: self.parameters.clone(),
            set: RefCell::default(),
        }
    }

    /// `s.subs(*args, **kwargs)`
    pub fn subs(&self, args: &[Obj], kwargs: &[(String, Obj)]) -> SolutionSet {
        let result = self.empty_like();
        for solution in self.solutions() {
            let new = dispatch::method(&solution, "subs", args.to_vec(), kwargs.to_vec());
            result.add(&items(&new));
        }
        result
    }

    /// `s(*args)`
    pub fn call(&self, args: &[V]) -> SolutionSet {
        if args.len() > self.parameters.len() {
            value_error(format!(
                "Evaluation should have at most {} values, not {}",
                self.parameters.len(),
                args.len()
            ));
        }
        let rep = self
            .parameters
            .iter()
            .zip(args)
            .filter(|(_, v)| !v.is_none())
            .map(|(p, v)| (p.0.clone(), v.0.clone()))
            .collect();
        self.subs(&[Obj::Dict(Rc::new(RefCell::new(rep)))], &[])
    }

    /// `s.dict_iterator()`: each solution as a dict, in the order of
    /// `ordered`.
    pub fn dicts(&self) -> Vec<Obj> {
        let solutions = self.solutions();
        let exprs = solutions.iter().map(|s| V(s.clone()).s()).collect();
        compare::ordered(exprs)
            .into_iter()
            .map(|s| {
                let pairs = self.symbols.iter().map(|v| v.0.clone());
                let pairs = pairs.zip(s.args().iter().cloned().map(Obj::Expr));
                Obj::Dict(Rc::new(RefCell::new(pairs.collect())))
            })
            .collect()
    }

    pub(super) fn read(text: &str) -> Option<Obj> {
        let (_, base, attributes) = ext::parse_new(text)?;
        let Obj::Set(solutions) = base else {
            return None;
        };
        let [(a, symbols), (b, parameters)] = &attributes[..] else {
            return None;
        };
        if a != "symbols" || b != "parameters" {
            return None;
        }
        let s = SolutionSet::new(symbols, parameters);
        *s.set.borrow_mut() = solutions.iter().cloned().collect();
        Some(Obj::Py(Rc::new(s)))
    }
}

impl PyObject for SolutionSet {
    fn class(&self) -> &'static str {
        CLASS
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        let attributes = vec![
            ("symbols", tuple(&self.symbols)),
            ("parameters", tuple(&self.parameters)),
        ];
        ext::new_text(CLASS, &self.set.borrow().obj(), attributes, &mut 1)
    }

    fn builtin(&self) -> Option<Obj> {
        Some(self.set.borrow().obj())
    }

    fn eq(&self, other: &Obj) -> bool {
        let mine = self.set.borrow();
        let theirs = match other {
            Obj::Set(v) => v.to_vec(),
            Obj::Py(o) => match o.as_any().downcast_ref::<SolutionSet>() {
                Some(s) => s.solutions(),
                None => return false,
            },
            _ => return false,
        };
        // (only tuples can be equal to a solution)
        theirs.len() == mine.len()
            && theirs.iter().all(|t| {
                matches!(t, Obj::Tuple(_) | Obj::Expr(_))
                    && (matches!(t, Obj::Tuple(_)) || is_sequence(t))
                    && mine.contains(t)
            })
    }

    fn truthy(&self) -> bool {
        !self.is_empty()
    }

    fn length(&self) -> usize {
        self.len()
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match name {
            "symbols" => Some(tuple(&self.symbols)),
            "parameters" => Some(tuple(&self.parameters)),
            _ => None,
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match name {
            "add" => {
                let [s] = args.bind(["solution"], 1);
                self.add(&items(&s.expect("required")));
                Obj::None
            }
            "update" => {
                args.no_more_keywords();
                for s in &args.pos {
                    self.add(&items(s));
                }
                Obj::None
            }
            "dict_iterator" => {
                args.bind::<0>([], 0);
                Obj::list(self.dicts())
            }
            "subs" => Obj::Py(Rc::new(self.subs(&args.pos, &args.kw))),
            _ => rsympy_core::error::not_ported(format!("DiophantineSolutionSet.{name}")),
        }
    }

    fn call(&self, args: Args) -> Obj {
        if !args.kw.is_empty() {
            type_error("__call__() got an unexpected keyword argument");
        }
        let args: Vec<V> = args.pos.into_iter().map(V).collect();
        Obj::Py(Rc::new(SolutionSet::call(self, &args)))
    }

    fn iterate(&self) -> Vec<Obj> {
        self.solutions()
    }
}
