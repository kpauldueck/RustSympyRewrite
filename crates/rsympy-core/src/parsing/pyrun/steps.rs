//! The body of a generator function, which runs up to its next `yield` when
//! an item is asked for.
//!
//! Statements without a `yield` run as in any function. The others are
//! taken apart here: where the generator stands is a stack of the blocks,
//! loops, `try`s and `with`s around that `yield`.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, SympyError, catch, not_ported, reraise};
use crate::parsing::ast::{self, Kind, N};
use crate::parsing::dispatch;
use crate::parsing::pyobj::{Obj, PyIter, Resume};

use super::code::{Running, Simple};
use super::{Code, Flow, Found, Frame, Function, Scope, error_object, items};

type Items = Box<dyn Iterator<Item = Obj>>;

/// What the last part that ran leads to.
enum Signal {
    Go,
    Flow(Flow),
    Raise(SympyError),
}

impl Signal {
    fn of(r: Result<Flow, SympyError>) -> Signal {
        match r {
            Ok(Flow::Next) => Signal::Go,
            Ok(Flow::Raised(e)) => Signal::Raise(*e),
            Ok(flow) => Signal::Flow(flow),
            Err(e) => Signal::Raise(e),
        }
    }
}

/// A statement that has begun.
enum At {
    /// The statements, and the next one's place.
    Block(Vec<N>, usize),
    For(N, Items),
    While(N),
    /// `yield from`
    From(Rc<PyIter>),
    /// `target = yield ...`
    Assign(N),
    /// `return (yield ...)`
    Return,
    Try(N),
    /// The body of an `except`, with the error that was handled before and
    /// the name of this one.
    Handler(N, Option<Obj>, Option<String>),
    Else(N),
    /// What follows after it.
    Finally(Signal),
    /// The object that is asked to `__exit__`.
    With(Obj),
}

struct Steps {
    code: Code,
    stack: Vec<At>,
    returned: Rc<RefCell<Obj>>,
    function: Rc<Function>,
}

const HANDLED: &str = super::HANDLED;

/// A call of the generator function `f`, whose arguments `scope` has.
pub(super) fn generator(f: &Rc<Function>, body: &[N], scope: Rc<Scope>) -> Obj {
    scope.catch();
    let returned = Rc::new(RefCell::new(Obj::None));
    if let Some(simple) = f.steps.get_or_init(|| Simple::of(body)) {
        let running = Running::new(Code(scope), simple, returned.clone());
        let running = RefCell::new(running);
        let resume = move |how| {
            let Ok(mut running) = running.try_borrow_mut() else {
                crate::error::raise(ErrorKind::ValueError, "generator already executing");
            };
            match how {
                Resume::Send(_) => running.next(),
                Resume::Throw(e) => {
                    running.end();
                    reraise(e)
                }
                Resume::Close => {
                    running.end();
                    reraise(super::generator_exit())
                }
            }
        };
        return Obj::Iter(Rc::new(PyIter::resumed(resume, returned)));
    }
    let steps = Rc::new(RefCell::new(Steps {
        code: Code(scope),
        stack: vec![At::Block(body.to_vec(), 0)],
        returned: returned.clone(),
        function: f.clone(),
    }));
    let resume = move |how| {
        let Ok(mut steps) = steps.try_borrow_mut() else {
            crate::error::raise(ErrorKind::ValueError, "generator already executing");
        };
        steps.resume(how)
    };
    Obj::Iter(Rc::new(PyIter::resumed(resume, returned)))
}

impl Steps {
    /// Runs up to the next `yield`; `None` at the end.
    fn resume(&mut self, how: Resume) -> Option<Obj> {
        let _frame = Frame::enter(false);
        let mut sent = Obj::None;
        let mut signal = match how {
            Resume::Send(v) => {
                sent = v;
                Signal::Go
            }
            Resume::Throw(e) => Signal::Raise(e),
            Resume::Close => {
                // (one that has not begun has nothing to leave)
                if let [At::Block(_, 0)] = self.stack.as_slice() {
                    self.stack.clear();
                }
                Signal::Raise(super::generator_exit())
            }
        };
        loop {
            let Some(top) = self.stack.pop() else {
                return match signal {
                    Signal::Raise(e) => reraise(e),
                    Signal::Flow(Flow::Return(v)) => {
                        *self.returned.borrow_mut() = v;
                        None
                    }
                    _ => None,
                };
            };
            signal = match self.step(top, signal, &mut sent) {
                Ok(next) => next,
                Err(item) => return Some(item),
            };
        }
    }

    /// One step from the innermost statement, which is off the stack; or the
    /// item to give.
    fn step(&mut self, top: At, signal: Signal, sent: &mut Obj) -> Result<Signal, Obj> {
        Ok(match (top, signal) {
            (At::Block(body, i), Signal::Go) => {
                let Some(s) = body.get(i).cloned() else {
                    return Ok(Signal::Go);
                };
                self.stack.push(At::Block(body, i + 1));
                if !self.yields(&s) {
                    return Ok(Signal::of(catch(|| self.code.statement(&s))));
                }
                match catch(|| self.begin(&s)) {
                    Ok(None) => Signal::Go,
                    Ok(Some(item)) => return Err(item),
                    Err(e) => Signal::Raise(e),
                }
            }
            (At::For(n, items), Signal::Go | Signal::Flow(Flow::Continue)) => {
                let mut items = items;
                let next = catch(|| {
                    let x = items.next();
                    let ended = x.is_none();
                    if let Some(x) = x {
                        self.code.assign(&n.borrow().child("target"), x);
                    }
                    ended
                });
                match next {
                    Ok(true) => self.enter(&n, "orelse"),
                    Ok(false) => {
                        self.stack.push(At::For(n.clone(), items));
                        self.enter(&n, "body");
                    }
                    Err(e) => return Ok(Signal::Raise(e)),
                }
                Signal::Go
            }
            (At::While(n), Signal::Go | Signal::Flow(Flow::Continue)) => {
                match catch(|| self.code.eval(&n.borrow().child("test")).truthy()) {
                    Ok(false) => self.enter(&n, "orelse"),
                    Ok(true) => {
                        self.stack.push(At::While(n.clone()));
                        self.enter(&n, "body");
                    }
                    Err(e) => return Ok(Signal::Raise(e)),
                }
                Signal::Go
            }
            (At::For(..) | At::While(_), Signal::Flow(Flow::Break)) => Signal::Go,
            // (nothing catches this one)
            (_, Signal::Raise(e)) if e.kind == ErrorKind::NotPortedYet => {
                self.stack.clear();
                Signal::Raise(e)
            }
            (At::From(it), signal @ (Signal::Go | Signal::Raise(_))) => {
                // (what is sent or thrown goes to the generator behind it)
                let next = match signal {
                    Signal::Raise(e) if e.kind == super::GENERATOR_EXIT => {
                        if let Err(e) = catch(|| it.resume(Resume::Close))
                            && e.kind != super::GENERATOR_EXIT
                        {
                            return Ok(Signal::Raise(e));
                        }
                        Err(e)
                    }
                    Signal::Raise(e) => {
                        let mut error = Some(e);
                        let thrown =
                            catch(|| it.resume(Resume::Throw(error.clone().expect("not taken"))));
                        match thrown {
                            Ok(Some(next)) => Ok(next),
                            Ok(None) => Err(error.take().expect("not taken")),
                            Err(e) => Err(e),
                        }
                    }
                    _ => {
                        let v = std::mem::replace(sent, Obj::None);
                        catch(|| match v {
                            Obj::None => it.next(),
                            v => it.resume(Resume::Send(v)).unwrap_or_else(|| it.next()),
                        })
                    }
                };
                match next {
                    Ok(Some(x)) => {
                        self.stack.push(At::From(it));
                        return Err(x);
                    }
                    Ok(None) => {
                        *sent = it.returned();
                        Signal::Go
                    }
                    Err(e) => Signal::Raise(e),
                }
            }
            (At::Return, Signal::Go) => {
                Signal::Flow(Flow::Return(std::mem::replace(sent, Obj::None)))
            }
            (At::Assign(n), Signal::Go) => {
                let v = std::mem::replace(sent, Obj::None);
                let set = catch(|| {
                    for t in n.borrow().children("targets") {
                        self.code.assign(&t, v.clone());
                    }
                    Flow::Next
                });
                Signal::of(set)
            }
            (At::Try(n), Signal::Go) => {
                self.stack.push(At::Else(n.clone()));
                self.enter(&n, "orelse");
                Signal::Go
            }
            (At::Try(n), Signal::Raise(e)) => {
                let mut error = Some(e);
                match catch(|| self.handler(&n, error.as_ref().expect("not taken"))) {
                    Ok(true) => Signal::Go,
                    Ok(false) => {
                        let e = error.take().expect("not taken");
                        self.finally(&n, Signal::Raise(e))
                    }
                    Err(e) => self.finally(&n, Signal::Raise(e)),
                }
            }
            (At::Handler(n, before, name), signal) => {
                if let Some(name) = name {
                    self.code.0.remove(&name);
                }
                match before {
                    Some(b) => self.code.0.set(HANDLED, b),
                    None => {
                        self.code.0.remove(HANDLED);
                    }
                }
                self.finally(&n, signal)
            }
            (At::Try(n) | At::Else(n), signal) => self.finally(&n, signal),
            (At::Finally(after), Signal::Go) => after,
            (At::With(manager), signal) => {
                let exit = |args: Vec<Obj>| dispatch::method(&manager, "__exit__", args, vec![]);
                match signal {
                    Signal::Raise(e) => {
                        let object = error_object(&e);
                        let args = vec![object.class(), Obj::Inst(object), Obj::None];
                        match catch(|| exit(args).truthy()) {
                            Ok(true) => Signal::Go,
                            Ok(false) => Signal::Raise(e),
                            Err(e) => Signal::Raise(e),
                        }
                    }
                    signal => match catch(|| exit(vec![Obj::None, Obj::None, Obj::None])) {
                        Ok(_) => signal,
                        Err(e) => Signal::Raise(e),
                    },
                }
            }
            (_, signal) => signal,
        })
    }

    fn yields(&mut self, s: &N) -> bool {
        let mut known = self.function.yielding.borrow_mut();
        *known.entry(Rc::as_ptr(s) as usize).or_insert_with(|| {
            let mut found = Found::default();
            found.node(s);
            found.yields
        })
    }

    /// Puts a block of the statement `n` on the stack.
    fn enter(&mut self, n: &N, block: &str) {
        let body = n.borrow().children(block);
        self.stack.push(At::Block(body, 0));
    }

    fn finally(&mut self, n: &N, after: Signal) -> Signal {
        self.stack.push(At::Finally(after));
        self.enter(n, "finalbody");
        Signal::Go
    }

    /// Enters the `except` that takes the error; false if none does.
    fn handler(&mut self, n: &N, e: &SympyError) -> bool {
        for h in n.borrow().children("handlers") {
            let h = h.borrow();
            let takes = match h.get("type").node() {
                None => true,
                Some(t) => super::is_caught(e, &self.code.eval(t)),
            };
            if !takes {
                continue;
            }
            let object = Obj::Inst(error_object(e));
            let scope = &self.code.0;
            let before = scope.own(HANDLED);
            scope.set(HANDLED, object.clone());
            let name = h.get("name").str().map(String::from);
            if let Some(name) = &name {
                self.code.assign_name(name, object);
            }
            self.stack.push(At::Handler(n.clone(), before, name));
            self.stack.push(At::Block(h.children("body"), 0));
            return true;
        }
        false
    }

    /// Begins a statement that has a `yield`: the item, if it is one itself.
    fn begin(&mut self, n: &N) -> Option<Obj> {
        let node = n.borrow();
        match node.kind {
            Kind::ExprStmt | Kind::Assign | Kind::Return => {
                let value = node.child("value");
                let value = value.borrow();
                let after = match node.kind {
                    Kind::Assign => Some(At::Assign(n.clone())),
                    Kind::Return => Some(At::Return),
                    _ => None,
                };
                match value.kind {
                    Kind::Yield => {
                        let v = value.get("value").node().map(|v| self.plain(v));
                        self.stack.extend(after);
                        return Some(v.unwrap_or(Obj::None));
                    }
                    Kind::YieldFrom => {
                        let it = match self.plain(&value.child("value")) {
                            Obj::Iter(it) => it,
                            v => Rc::new(PyIter::new(items(&v))),
                        };
                        self.stack.extend(after);
                        self.stack.push(At::From(it));
                    }
                    _ => inside(),
                }
            }
            Kind::If => {
                let test = self.plain(&node.child("test")).truthy();
                self.enter(n, if test { "body" } else { "orelse" });
            }
            Kind::Match => {
                if let Some(case) = self.code.matching_case(&node) {
                    self.enter(&case, "body");
                }
            }
            Kind::While => {
                if self.yields(&node.child("test")) {
                    inside();
                }
                self.stack.push(At::While(n.clone()));
            }
            Kind::For => {
                let over = self.plain(&node.child("iter"));
                self.stack.push(At::For(n.clone(), items(&over)));
            }
            Kind::Try => {
                self.stack.push(At::Try(n.clone()));
                self.enter(n, "body");
            }
            Kind::With => {
                let entered = node.children("items").len();
                let at = self.stack.len();
                for item in node.children("items") {
                    let item = item.borrow();
                    let manager = self.plain(&item.child("context_expr"));
                    if !matches!(manager, Obj::Inst(_)) {
                        not_ported("this with statement around a yield");
                    }
                    let v = dispatch::method(&manager, "__enter__", vec![], vec![]);
                    self.stack.push(At::With(manager));
                    if let Some(target) = item.get("optional_vars").node() {
                        self.code.assign(target, v);
                    }
                }
                debug_assert_eq!(self.stack.len(), at + entered);
                self.enter(n, "body");
            }
            _ => inside(),
        }
        None
    }

    /// The value of an expression that has no `yield` of its own.
    fn plain(&mut self, n: &N) -> Obj {
        if self.yields(n) {
            inside();
        }
        self.code.eval(n)
    }
}

fn inside() -> ! {
    not_ported("a yield inside of an expression")
}

/// The statements of a function.
pub(super) fn body(f: &Function) -> &[N] {
    match &f.body {
        super::Body::Block(body) => body,
        super::Body::Value(n) => {
            debug_assert!(ast::kind(n) != Kind::Yield);
            inside()
        }
    }
}
