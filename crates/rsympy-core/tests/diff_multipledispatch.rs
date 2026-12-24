//! Replays `oracle/diff/core_multipledispatch.json`
//! (`oracle/gen_diff_multipledispatch.py`): `sympy.multipledispatch`, on
//! classes and functions that both sides build from a vector's `params`.

mod common;

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use common::{Value, Vector};
use rsympy_core::error::{ErrorKind, catch, raise};
use rsympy_core::multipledispatch::conflict::{self, Ambiguities, Signature};
use rsympy_core::multipledispatch::core::{Namespace, dispatch, dispatch_in};
use rsympy_core::multipledispatch::dispatcher::{
    self, Dispatcher, Func, Function, Info, OnAmbiguity, Param, Type, Warning,
};
use rsympy_core::multipledispatch::utils::{self, Item};
use rsympy_core::multipledispatch::{Class, halt_ordering, restart_ordering};
use rsympy_core::parsing::pyobj::Obj;
use rsympy_core::parsing::{dispatch as py, instance};
use rsympy_core::py::PyDict;
use rsympy_core::testing;
use rsympy_num::Int;
use serde_json::{Value as Json, json};

fn text(s: &str) -> Value {
    Value::Str(s.to_string())
}

fn texts(v: impl IntoIterator<Item = impl AsRef<str>>) -> Value {
    Value::List(v.into_iter().map(|s| text(s.as_ref())).collect())
}

fn names(sig: &[Class]) -> Value {
    texts(sig.iter().map(Class::name))
}

fn list<T>(v: &[T], f: impl Fn(&T) -> Value) -> Value {
    Value::List(v.iter().map(f).collect())
}

fn pairs(amb: &Ambiguities) -> Value {
    let pair = |(a, b): &(Signature, Signature)| Value::List(vec![names(a), names(b)]);
    Value::List(amb.iter().map(pair).collect())
}

/// `build(rows)`.
struct Classes(HashMap<String, Class>);

impl Classes {
    fn build(rows: &Json) -> Classes {
        let mut found = Classes(HashMap::new());
        for row in rows.as_array().expect("rows") {
            let name = row[0].as_str().expect("a name");
            let bases = row[1].as_array().expect("bases").iter();
            let bases: Vec<Class> = bases
                .map(|b| found.get(b.as_str().expect("base")))
                .collect();
            let hash = row[2].as_i64().expect("a hash");
            let class = Class::with_hash(name, &bases, hash);
            found.0.insert(name.to_string(), class);
        }
        found
    }

    fn get(&self, name: &str) -> Class {
        let made = self.0.get(name).cloned();
        made.unwrap_or_else(|| Class::builtin(name))
    }

    fn signature(&self, v: &Value) -> Signature {
        items(v).iter().map(|c| self.get(string(c))).collect()
    }

    fn signatures(&self, v: &Value) -> Vec<Signature> {
        items(v).iter().map(|s| self.signature(s)).collect()
    }

    fn types(&self, v: &Json) -> Signature {
        let names = v.as_array().expect("types").iter();
        names
            .map(|n| self.get(n.as_str().expect("a name")))
            .collect()
    }
}

fn items(v: &Value) -> &[Value] {
    match v {
        Value::List(l) | Value::Tuple(l) => l,
        v => panic!("not a list: {v:?}"),
    }
}

fn string(v: &Value) -> &str {
    match v {
        Value::Str(s) => s,
        v => panic!("not a str: {v:?}"),
    }
}

// ---------------------------------------------------------------------------
// scripts

/// An object of a made class: what it is goes with it, as only the test
/// knows such a class.
fn made(name: &str) -> Obj {
    Obj::tuple(vec![Obj::str("is"), Obj::str(name)])
}

#[derive(Default)]
struct Log(Rc<RefCell<Vec<Value>>>);

struct Script {
    classes: Classes,
    functions: HashMap<String, Func>,
    dispatchers: HashMap<String, Dispatcher>,
    namespaces: HashMap<String, Namespace>,
    made: i64,
    log: Log,
}

fn str_of(v: &Json) -> &str {
    v.as_str().expect("a str")
}

/// `self.type(t)`.
fn item(classes: &Classes, t: &Json) -> Item<Type> {
    match t {
        Json::Array(v) => Item::Tuple(v.iter().map(|t| item(classes, t)).collect()),
        Json::String(s) => Item::One(Ok(classes.get(s))),
        t => Item::One(Err(t.to_string())),
    }
}

fn function(classes: &Classes, spec: &Json) -> Func {
    let id = str_of(&spec["id"]).to_string();
    let does = str_of(&spec["does"]).to_string();
    let default = json!([["x", "any", null]]);
    let params = spec.get("params").unwrap_or(&default);
    let param = |p: &Json| Param {
        name: str_of(&p[0]).to_string(),
        positional: matches!(str_of(&p[1]), "pos" | "any"),
        annotation: (!p[2].is_null()).then(|| item(classes, &p[2])),
    };
    let info = Info {
        params: (params.as_array().expect("params").iter())
            .map(param)
            .collect(),
        doc: spec.get("doc").map(|d| str_of(d).to_string()),
        source: None,
    };
    let name = spec.get("name").map_or(id.clone(), |n| str_of(n).into());
    Function::new(&name, info, move |args, kwargs| {
        let odd = |o: &Obj| match o {
            Obj::Int(i) => !i.is_even(),
            Obj::Bool(b) => *b,
            _ => false,
        };
        match does.as_str() {
            "pass" => raise(ErrorKind::MDNotImplementedError, ""),
            "even" if odd(args.last().expect("one")) => raise(ErrorKind::MDNotImplementedError, ""),
            "error" => raise(ErrorKind::NotImplementedError, "mine"),
            "value" => raise(ErrorKind::ValueError, "mine"),
            _ => {}
        }
        let mut out = vec![Obj::str(&id)];
        out.extend(args.iter().map(|a| Obj::str(&type_name(a))));
        out.extend(kwargs.iter().map(|(k, _)| Obj::str(k)));
        Obj::list(out)
    })
}

fn type_name(o: &Obj) -> String {
    match o {
        Obj::Tuple(t) => format!("{:?}", t[1]).trim_matches('\'').to_string(),
        o => Class::type_of(o).name().to_string(),
    }
}

fn value(v: &Json) -> Obj {
    match v {
        Json::Object(o) => made(str_of(&o["is"])),
        Json::Null => Obj::None,
        Json::Bool(b) => Obj::Bool(*b),
        Json::String(s) => Obj::str(s),
        Json::Array(v) => Obj::list(v.iter().map(value).collect()),
        Json::Number(n) => match n.as_i64() {
            Some(i) => Obj::Int(Int::from(i)),
            None => Obj::Float(n.as_f64().expect("a float")),
        },
    }
}

fn answer(o: &Obj) -> Value {
    match o {
        Obj::List(v) => list(&v.borrow(), answer),
        Obj::Str(s) => text(s),
        o => panic!("no answer of our functions: {o:?}"),
    }
}

impl Script {
    fn new(params: &Json) -> Script {
        let classes = Classes::build(&params["classes"]);
        let specs = params["functions"].as_array().expect("functions").iter();
        let functions = specs
            .map(|s| (str_of(&s["id"]).to_string(), function(&classes, s)))
            .collect();
        Script {
            classes,
            functions,
            dispatchers: HashMap::new(),
            namespaces: HashMap::new(),
            made: 0,
            log: Log::default(),
        }
    }

    /// `self.types(sig)`.
    fn signature(&self, sig: &Json) -> Vec<Item<Type>> {
        let sig = sig.as_array().expect("a signature");
        sig.iter().map(|t| item(&self.classes, t)).collect()
    }

    fn handler(&self, name: Option<&Json>) -> OnAmbiguity {
        let log = self.log.0.clone();
        match name.map(str_of) {
            None | Some("warn") => dispatcher::ambiguity_warn(),
            Some("ignore") => dispatcher::ambiguity_register_error_ignore_dup(),
            Some("raise") => Rc::new(|_, _| raise(ErrorKind::ValueError, "ambiguous")),
            Some("log") => Rc::new(move |d, amb| {
                let call = vec![text(d.name()), pairs(amb)];
                log.borrow_mut().push(Value::List(call));
            }),
            Some("count") => Rc::new(move |d, amb| {
                let n = Value::Int(Int::from(amb.len() as i64));
                log.borrow_mut().push(Value::List(vec![text(d.name()), n]));
            }),
            Some(h) => panic!("no handler {h}"),
        }
    }

    fn name_of(&self, f: &Option<Func>) -> Value {
        let Some(f) = f else {
            return Value::None;
        };
        let known = self.functions.iter().find(|(_, g)| Rc::ptr_eq(f, g));
        text(known.map_or(&f.name, |(id, _)| id))
    }

    fn keep(&mut self, name: String, d: Dispatcher) {
        d.set_hash(self.made * 7919 + 5);
        self.made += 1;
        self.dispatchers.insert(name, d);
    }

    /// The arguments of a call, and their types.
    fn args(&self, v: &Json) -> (Vec<Obj>, Signature) {
        let v = v.as_array().expect("arguments");
        let class = |v: &Json| match v.get("is") {
            Some(name) => self.classes.get(str_of(name)),
            None => Class::type_of(&value(v)),
        };
        (v.iter().map(value).collect(), v.iter().map(class).collect())
    }

    fn step(&mut self, step: &[Json]) -> Value {
        let (op, args) = (str_of(&step[0]), &step[1..]);
        let d = args.first().and_then(Json::as_str);
        let d = d.and_then(|d| self.dispatchers.get(d)).cloned();
        let d = || d.clone().expect("a dispatcher");
        match op {
            "new" | "new_method" => {
                let name = str_of(&args[0]);
                let doc = args.get(1).map(str_of);
                let d = match op {
                    "new" => Dispatcher::new(name, doc),
                    _ => Dispatcher::new_method(name, doc),
                };
                self.keep(name.to_string(), d);
            }
            "add" | "register" => {
                let sig = self.signature(&args[1]);
                let f = self.functions[str_of(&args[2])].clone();
                let handler = self.handler(args.get(3));
                if op == "register" {
                    return Value::Bool(Rc::ptr_eq(&d().register(&sig, &f, &handler), &f));
                }
                d().add(&sig, &f, &handler);
            }
            "call" => {
                let (values, types) = self.args(&args[1]);
                let one = Obj::Int(Int::from(1));
                let kwargs: Vec<(String, Obj)> = (args[2..].iter())
                    .map(|k| (str_of(k).to_string(), one.clone()))
                    .collect();
                return answer(&d().call_typed(&types, &values, &kwargs));
            }
            "call_bound" => {
                let bound = d().get(value(&args[2]), Obj::str(str_of(&args[1])));
                let (values, types) = self.args(&args[3]);
                return answer(&bound.call_typed(&types, &values, &[]));
            }
            "bind" => return Value::Bool(d().get(value(&args[1]), Obj::None) == d()),
            "dispatch" => return self.name_of(&d().dispatch(&self.classes.types(&args[1]))),
            "dispatch_iter" => {
                let found = d().dispatch_iter(&self.classes.types(&args[1]));
                return list(&found, |f| self.name_of(&Some(f.clone())));
            }
            "resolve" => return self.name_of(&d().resolve(&self.classes.types(&args[1]))),
            "ordering" => return list(&d().ordering(), |s| names(s)),
            "funcs" => {
                let funcs = d().funcs();
                let pair = |(s, f): (&Signature, &Func)| {
                    Value::List(vec![names(s), self.name_of(&Some(f.clone()))])
                };
                return Value::List(funcs.iter().map(pair).collect());
            }
            "doc" => return text(&d().doc()),
            "help" => {
                let doc = d().help(&self.args(&args[1]).1);
                return doc.map_or(Value::None, |d| text(&d));
            }
            "source" => return text(&d().source(&self.args(&args[1]).1)),
            "str" => return texts([d().to_string(), d().to_string()]),
            "copy" => {
                let new = Dispatcher::from_state(d().getstate(), d().is_method());
                self.keep(str_of(&args[1]).to_string(), new);
            }
            "halt" => halt_ordering(),
            "restart" => restart_ordering(&self.handler(args.first())),
            "decorate" => {
                let sig = self.signature(&args[0]);
                let f = self.functions[str_of(&args[1])].clone();
                let handler = self.handler(args.get(3));
                let (ns, d) = match args[2].as_str() {
                    None => ("None", dispatch(&sig, &f, &handler)),
                    Some(ns) => {
                        let space = self.namespaces.entry(ns.to_string()).or_default();
                        let locals = PyDict::new();
                        (ns, dispatch_in(&sig, &f, space, &locals, &handler))
                    }
                };
                self.dispatchers
                    .insert(format!("{ns}.{}", d.name()), d.clone());
                return text(kind(&d));
            }
            "class_body" => {
                let mut body = Namespace::new();
                for method in args[1].as_array().expect("methods") {
                    let sig = self.signature(&method[0]);
                    let f = self.functions[str_of(&method[1])].clone();
                    let handler = self.handler(None);
                    let d = match f.info.as_ref().expect("known").params[0].name == "self" {
                        true => dispatch_in(&sig, &f, &mut Namespace::new(), &body, &handler),
                        false => dispatch(&sig, &f, &handler),
                    };
                    body.insert(f.name.clone(), d);
                }
                let mut out = Vec::new();
                for (k, d) in body.iter() {
                    let key = format!("{}.{k}", str_of(&args[0]));
                    self.dispatchers.insert(key, d.clone());
                    let n = Value::Int(Int::from(d.funcs().len() as i64));
                    out.push(Value::List(vec![text(k), n, text(kind(d))]));
                }
                return Value::List(out);
            }
            op => panic!("unknown step {op}"),
        }
        Value::None
    }

    fn run(&mut self, steps: &Json) -> Value {
        let mut out = Vec::new();
        for step in steps.as_array().expect("steps") {
            let step = step.as_array().expect("a step");
            self.log.0.borrow_mut().clear();
            let (answer, warnings) =
                dispatcher::catch_warnings(|| match catch(|| self.step(step)) {
                    Ok(v) => v,
                    Err(e) if e.kind == ErrorKind::NotPortedYet => rsympy_core::error::reraise(e),
                    Err(e) if e.kind == ErrorKind::AttributeError => {
                        texts([e.kind.python_name(), ""])
                    }
                    Err(e) => texts([e.kind.python_name(), &e.message]),
                });
            let mut outcome = vec![answer];
            outcome.extend(warnings.iter().map(|(class, message)| {
                let class = match class {
                    Warning::Ambiguity => "AmbiguityWarning",
                    Warning::Deprecation => "DeprecationWarning",
                };
                texts([class, message])
            }));
            outcome.extend(self.log.0.borrow().iter().cloned());
            out.push(Value::List(outcome));
        }
        Value::List(out)
    }
}

fn kind(d: &Dispatcher) -> &'static str {
    match d.is_method() {
        true => "MethodDispatcher",
        false => "Dispatcher",
    }
}

// ---------------------------------------------------------------------------
// single functions

/// A key of a graph.
fn key(v: &Value) -> Item<String> {
    match v {
        Value::Tuple(t) => Item::Tuple(t.iter().map(key).collect()),
        Value::Int(i) => Item::One(i.to_string()),
        Value::Str(s) => Item::One(format!("'{s}'")),
        v => panic!("not a key: {v:?}"),
    }
}

fn unkey(k: &str) -> Value {
    match k.strip_prefix('\'') {
        Some(s) => text(s.trim_end_matches('\'')),
        None => Value::Int(k.parse().expect("an int")),
    }
}

fn graph(v: &Value) -> PyDict<String, Vec<String>> {
    let node = |v: &Value| match key(v) {
        Item::One(k) => k,
        Item::Tuple(_) => panic!("not a node"),
    };
    let row = |p: &Value| {
        let p = items(p);
        (node(&p[0]), items(&p[1]).iter().map(node).collect())
    };
    items(v).iter().map(row).collect()
}

fn unitem(i: &Item<String>) -> Value {
    match i {
        Item::One(k) => unkey(k),
        Item::Tuple(t) => Value::Tuple(t.iter().map(unitem).collect()),
    }
}

fn paths(sigs: &Value) -> Vec<Signature> {
    let sig = |s: &Value| items(s).iter().map(|c| Class::known(string(c))).collect();
    items(sigs).iter().map(sig).collect()
}

fn path_names(sig: &Signature) -> Vec<String> {
    let path = |c: &Class| format!("{c:?}")["<class '".len()..].replace("'>", "");
    sig.iter().map(path).collect()
}

fn event(v: &Vector) -> Value {
    instance::forget();
    let d = rsympy_core::testing::parse_object(v.str(0));
    let args: Vec<Json> = serde_json::from_str(v.str(2)).expect("JSON");
    fn decode(j: &Json) -> Obj {
        let (tag, v) = j.as_object().and_then(|o| o.iter().next()).expect("tagged");
        match tag.as_str() {
            "tuple" => Obj::tuple(v.as_array().expect("items").iter().map(decode).collect()),
            "class" => py::object(str_of(v), true),
            "global" => py::object(str_of(v), false),
            "int" => Obj::Int(str_of(v).parse().expect("an int")),
            "float" => Obj::Float(str_of(v).parse().expect("a float")),
            tag => panic!("unknown tag {tag}"),
        }
    }
    let args = args.iter().map(decode).collect();
    let answer = match catch(|| py::method(&d, v.str(1), args, vec![])) {
        Ok(Obj::None) => r#"{"none": null}"#.to_string(),
        Ok(Obj::Expr(e)) => format!(r#"{{"expr": "{}"}}"#, testing::encode(&e)),
        Ok(Obj::Entry(e)) => format!(r#"{{"class": "{}"}}"#, e.target),
        Ok(o) => panic!("no answer: {o:?}"),
        Err(e) if e.kind == ErrorKind::NotPortedYet => rsympy_core::error::reraise(e),
        Err(e) => e.kind.python_name().to_string(),
    };
    let after = testing::number_objects(&instance::encode(&d));
    texts([answer, after])
}

fn run(v: &Vector) -> Value {
    let op = v.op.as_str();
    match op {
        "script" => return Script::new(&v.params).run(&v.params["run"]),
        "event" => return event(v),
        "expand_tuples" => {
            let given: Vec<Item<String>> = items(&v.args[0]).iter().map(key).collect();
            let all = utils::expand_tuples(&given);
            return list(&all, |t| Value::Tuple(t.iter().map(unitem).collect()));
        }
        "toposort" => return list(&utils::toposort(&graph(&v.args[0])), |k| unkey(k)),
        "reverse_dict" => {
            let d = utils::reverse_dict(&graph(&v.args[0]));
            let pair = |(k, v): (&String, &Vec<String>)| {
                (unkey(k), Value::Tuple(v.iter().map(|k| unkey(k)).collect()))
            };
            return Value::Dict(d.iter().map(pair).collect());
        }
        "groupby_mod3" => {
            let small = |v: &Value| match v {
                Value::Int(i) => i.as_i64().expect("small"),
                v => panic!("not an int: {v:?}"),
            };
            let ints = items(&v.args[0]).iter().map(small);
            let int = |i: &i64| Value::Int(Int::from(*i));
            let d = utils::groupby(|n| n.rem_euclid(3), ints);
            return Value::Dict(d.iter().map(|(k, v)| (int(k), list(v, int))).collect());
        }
        "real_ordering" => {
            let order = conflict::ordering(&paths(&v.args[0]));
            return list(&order, |s| texts(path_names(s)));
        }
        "real_ambiguities" => {
            let amb = conflict::ambiguities(&paths(&v.args[0]));
            let mut found: Vec<Vec<Vec<String>>> = (amb.iter())
                .map(|(a, b)| {
                    let mut pair = vec![path_names(a), path_names(b)];
                    pair.sort();
                    pair
                })
                .collect();
            found.sort();
            return list(&found, |p| list(p, |s| texts(s)));
        }
        "real_dispatch" => {
            let d = Dispatcher::new("f", None);
            for sig in paths(&v.args[0]) {
                let f = Function::new(&path_names(&sig).join("-"), Info::default(), |_, _| {
                    Obj::None
                });
                let types: Vec<Item<Type>> = sig.into_iter().map(|c| Item::One(Ok(c))).collect();
                d.add(&types, &f, &dispatcher::ambiguity_warn());
            }
            return list(&paths(&v.args[1]), |t| {
                d.dispatch(t).map_or(Value::None, |f| text(&f.name))
            });
        }
        "real_issubclass" => {
            return Value::Bool(Class::known(v.str(0)).is_subclass(&Class::known(v.str(1))));
        }
        _ => {}
    }
    let classes = Classes::build(&v.params["classes"]);
    match op {
        "mro" => return names(&classes.get(v.str(0)).mro()),
        "ambiguities" => return pairs(&conflict::ambiguities(&classes.signatures(&v.args[0]))),
        "super_signature" => {
            return names(&conflict::super_signature(&classes.signatures(&v.args[0])));
        }
        "ordering" => {
            return list(&conflict::ordering(&classes.signatures(&v.args[0])), |s| {
                names(s)
            });
        }
        _ => {}
    }
    let (a, b) = (classes.signature(&v.args[0]), classes.signature(&v.args[1]));
    let by_name = |s: &Signature| s.iter().map(|c| c.name().to_string()).collect::<Vec<_>>();
    Value::Bool(match op {
        "supercedes" => conflict::supercedes(&a, &b),
        "consistent" => conflict::consistent(&a, &b),
        "ambiguous" => conflict::ambiguous(&a, &b),
        "edge" => conflict::edge(&a, &b),
        "edge_by_name" => conflict::edge_with(&a, &b, by_name),
        _ => return v.unknown_op(),
    })
}

#[test]
fn multipledispatch_matches_sympy() {
    common::run("multipledispatch", run);
}
