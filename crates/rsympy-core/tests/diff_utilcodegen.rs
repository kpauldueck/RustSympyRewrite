//! Differential tests against SymPy: replays `oracle/diff/core_utilcodegen.json`
//! (`sympy.utilities.codegen` and `sympy.utilities.autowrap`; see
//! `oracle/gen_diff_utilcodegen.py`). Each vector is a small program.

mod common;
#[path = "common/route.rs"]
mod route;

use std::collections::HashMap;
use std::rc::Rc;

use common::{Value, Vector, run_partial};
use route::to_value;
use rsympy_core::parsing::instance::Inst;
use rsympy_core::parsing::stringio::StringIO;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing;
use rsympy_core::utilities::autowrap;
use serde_json::Value as Json;

/// The values that the steps so far have.
struct Values(HashMap<String, Obj>);

impl Values {
    fn look(&self, v: &Json) -> Obj {
        match v {
            Json::Array(v) => Obj::list(v.iter().map(|u| self.look(u)).collect()),
            v => self.0[text(v)].clone(),
        }
    }

    fn positional(&self, v: &Json) -> Vec<Obj> {
        dispatch::iterate(&self.look(v))
    }

    fn keywords(&self, v: &Json) -> Vec<(String, Obj)> {
        let v = v.as_object().expect("keywords");
        v.iter().map(|(k, v)| (k.clone(), self.look(v))).collect()
    }

    fn objects(&self, v: &Json) -> Vec<Rc<Inst>> {
        let object = |o: &Obj| match o {
            Obj::Inst(i) => i.clone(),
            o => panic!("{o:?} is no object"),
        };
        self.positional(v).iter().map(object).collect()
    }
}

/// A value that `oracle/suite/codec.py` wrote.
fn decode(v: &Json) -> Obj {
    let (tag, v) = v.as_object().and_then(|v| v.iter().next()).expect("a tag");
    let all = || v.as_array().expect("a list").iter();
    match &**tag {
        "expr" => Obj::Expr(testing::parse(text(v))),
        "obj" => testing::parse_object(text(&v[1])),
        "none" => Obj::None,
        "bool" => Obj::Bool(v.as_bool().expect("a bool")),
        "int" => Obj::Int(text(v).parse().expect("an int")),
        "str" => Obj::str(text(v)),
        "tuple" => Obj::tuple(all().map(decode).collect()),
        "list" => Obj::list(all().map(decode).collect()),
        "dict" => Obj::dict(all().map(|p| (decode(&p[0]), decode(&p[1]))).collect()),
        tag => panic!("the tag {tag}"),
    }
}

fn text(v: &Json) -> &str {
    v.as_str().expect("a text")
}

fn call(path: &str, pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    if path == "io.StringIO" {
        return StringIO::object("", 0);
    }
    let last = path.rsplit('.').next().expect("a name");
    let is_class = last.starts_with(|c: char| c.is_ascii_uppercase()) || last == "str";
    let path = match path.contains('.') {
        true => format!("sympy.{path}"),
        false => format!("builtins.{path}"),
    };
    dispatch::call(&dispatch::object(&path, is_class), pos, kw)
}

fn step(values: &Values, step: &[Json]) -> Obj {
    let named = |v: &Json| values.look(v);
    match (text(&step[0]), &step[1..]) {
        ("call", [path, pos, kw]) => call(text(path), values.positional(pos), values.keywords(kw)),
        ("method", [o, name, pos, kw]) => dispatch::method(
            &named(o),
            text(name),
            values.positional(pos),
            values.keywords(kw),
        ),
        ("get", [o, name]) => named(o).attr(text(name)),
        ("files", [w, routines, helpers]) => {
            let Obj::Inst(w) = named(w) else {
                panic!("no wrapper")
            };
            let (routines, helpers) = (values.objects(routines), values.objects(helpers));
            let mut files = autowrap::files(&w, &routines, &helpers, "wrapped_1");
            files.sort();
            let file = |(k, v): &(String, String)| Obj::tuple(vec![Obj::str(k), Obj::str(v)]);
            Obj::list(files.iter().map(file).collect())
        }
        (kind, _) => panic!("the step {kind}"),
    }
}

fn replay(v: &Vector) -> Value {
    let args = v.params["args"]
        .as_array()
        .expect("args")
        .iter()
        .enumerate();
    let mut values = Values(args.map(|(k, a)| (format!("a{k}"), decode(a))).collect());
    let mut last = Obj::None;
    for (k, s) in v.params["steps"]
        .as_array()
        .expect("steps")
        .iter()
        .enumerate()
    {
        last = step(&values, s.as_array().expect("a step"));
        values.0.insert(format!("r{k}"), last.clone());
    }
    to_value(&last)
}

#[test]
fn codegen_matches_sympy() {
    run_partial("utilcodegen", 2, replay);
}

/// `to_files=True` writes the texts that `codegen` returns otherwise.
#[test]
fn codegen_writes_its_files() {
    let dir = std::env::temp_dir().join(format!("rsympy-codegen-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let prefix = dir.join("test").to_str().expect("a path").to_string();
    let codegen = |to_files: bool| {
        let name_expr = Obj::tuple(vec![
            Obj::str("f"),
            Obj::Expr(rsympy_core::symbol::symbol("x")),
        ]);
        let args = vec![name_expr, Obj::str("C"), Obj::str(&prefix)];
        let to_files = ("to_files".to_string(), Obj::Bool(to_files));
        let f = dispatch::object("sympy.utilities.codegen.codegen", false);
        dispatch::call(&f, args, vec![to_files])
    };
    assert!(matches!(codegen(true), Obj::None));
    let files = dispatch::iterate(&codegen(false));
    assert_eq!(files.len(), 2);
    for file in files {
        let [Obj::Str(name), Obj::Str(text)] = &dispatch::iterate(&file)[..] else {
            panic!("no pair of texts");
        };
        assert_eq!(std::fs::read_to_string(&**name).expect("a file"), **text);
    }
    std::fs::remove_dir_all(&dir).expect("the directory");
}
