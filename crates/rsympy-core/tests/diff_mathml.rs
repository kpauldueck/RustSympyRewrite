//! Differential tests against SymPy: replays `oracle/diff/core_mathml.json`
//! (`sympy.printing.mathml` and `xml.dom.minidom`; see
//! `oracle/gen_diff_mathml.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::ctx;
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::parsing::{Obj, dispatch, minidom};
use rsympy_core::printing::mathml;

/// `MathMLContentPrinter(settings)` or `MathMLPresentationPrinter(settings)`.
fn printer(presentation: bool, settings: &Value) -> Obj {
    let name = if presentation {
        "Presentation"
    } else {
        "Content"
    };
    let class = format!("sympy.printing.mathml.MathML{name}Printer");
    dispatch::call(
        &dispatch::object(&class, true),
        vec![to_obj(settings)],
        vec![],
    )
}

/// `each(f)` of the generator.
fn each(f: impl Fn(bool) -> Obj) -> Value {
    let one = |presentation| match catch(|| f(presentation)) {
        Ok(o) => to_value(&o),
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => Value::Str(format!("!{}", e.kind.python_name())),
    };
    Value::Tuple(vec![one(false), one(true)])
}

fn call(o: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    dispatch::method(o, name, args, vec![])
}

/// `walk(node)` of the generator.
fn walk(node: &Obj) -> Obj {
    let get = |name: &str| dispatch::attribute(node, name);
    let attributes = match get("attributes") {
        o if !o.truthy() => Obj::list(vec![]),
        o => {
            let Obj::List(keys) = call(&o, "keys", vec![]) else {
                panic!("the keys are a list")
            };
            let keys = keys.borrow().clone();
            let pair = |k: Obj| {
                let v = dispatch::attribute(&dispatch::subscript(&o, &k), "value");
                Obj::tuple(vec![k, v])
            };
            Obj::list(keys.into_iter().map(pair).collect())
        }
    };
    let Obj::List(children) = get("childNodes") else {
        panic!("the children are a list")
    };
    let children = children.borrow().iter().map(walk).collect();
    Obj::tuple(vec![
        get("nodeType"),
        get("nodeName"),
        get("nodeValue"),
        attributes,
        Obj::list(children),
    ])
}

fn is_node(o: &Obj) -> bool {
    minidom::find(o).is_some()
}

fn to_xml(o: Obj) -> Obj {
    match is_node(&o) {
        true => call(&o, "toxml", vec![]),
        false => o,
    }
}

/// `dom(steps)` of the generator.
fn dom(steps: &[Value]) -> Value {
    const ATTRIBUTES: [&str; 10] = [
        "nodeName",
        "nodeValue",
        "firstChild",
        "lastChild",
        "nextSibling",
        "previousSibling",
        "parentNode",
        "ownerDocument",
        "tagName",
        "data",
    ];
    let own = dispatch::attribute(&printer(false, &Value::Dict(vec![])), "dom");
    let plain = dispatch::object("xml.dom.minidom.Document", true);
    let mut nodes = vec![own, dispatch::call(&plain, vec![], vec![])];
    let mut out = Vec::new();
    for step in steps {
        let Value::Tuple(step) = step else {
            panic!("a step is a tuple")
        };
        let [Value::Int(at), Value::Str(name), Value::List(args)] = &step[..] else {
            panic!("(node, name, args)")
        };
        let node = |i: &rsympy_num::Int| nodes[i.as_i64().expect("small") as usize].clone();
        let arg = |v: &Value| match v {
            Value::Int(i) if !name.ends_with("Data") => node(i),
            v => to_obj(v),
        };
        let at = node(at);
        let got = match ATTRIBUTES.contains(&name.as_str()) {
            true => dispatch::attribute(&at, name),
            false => call(&at, name, args.iter().map(arg).collect()),
        };
        nodes.push(if is_node(&got) {
            got.clone()
        } else {
            Obj::None
        });
        out.push(to_value(&to_xml(got)));
    }
    let all = nodes.into_iter().filter(is_node);
    out.extend(all.map(|n| to_value(&to_xml(n))));
    Value::List(out)
}

fn replay(v: &Vector) -> Value {
    match v.op.as_str() {
        "both" => {
            let o = to_obj(&v.args[0]);
            each(|p| call(&printer(p, &v.args[1]), "doprint", vec![o.clone()]))
        }
        "pretty" => {
            let o = to_obj(&v.args[0]);
            each(|p| {
                let printer = printer(p, &v.args[1]);
                let node = call(&printer, "_print", vec![o.clone()]);
                call(&node, "toprettyxml", vec![])
            })
        }
        "print_mathml" => {
            let [o, Value::Bool(presentation), settings] = &v.args[..] else {
                panic!("(e, presentation, settings)")
            };
            let Obj::Dict(settings) = to_obj(settings) else {
                unreachable!("a dict")
            };
            let printer = if *presentation {
                "presentation"
            } else {
                "content"
            };
            let mut kw = vec![("printer".to_string(), Obj::str(printer))];
            kw.extend(settings.borrow().iter().map(|(k, v)| match k {
                Obj::Str(k) => (k.to_string(), v.clone()),
                k => panic!("{k:?} as a keyword"),
            }));
            let f = dispatch::object("sympy.printing.mathml.print_mathml", false);
            let o = to_obj(o);
            assert!(matches!(dispatch::call(&f, vec![o.clone()], kw), Obj::None));
            let sympify = dispatch::object("sympy.core.sympify.sympify", false);
            let o = dispatch::call(&sympify, vec![o], vec![]);
            let text = mathml::pretty_mathml(&o, *presentation, &settings.borrow());
            // print() adds the newline
            Value::Str(text + "\n")
        }
        "tree" => {
            let o = to_obj(&v.args[0]);
            each(|p| {
                let printer = printer(p, &Value::Dict(vec![]));
                walk(&call(&printer, "_print", vec![o.clone()]))
            })
        }
        "method" => {
            let [
                Value::Bool(p),
                settings,
                Value::Str(name),
                Value::List(args),
            ] = &v.args[..]
            else {
                panic!("(presentation, settings, name, args)")
            };
            let args = args.iter().map(to_obj).collect();
            to_value(&to_xml(call(&printer(*p, settings), name, args)))
        }
        "dom" => match &v.args[0] {
            Value::List(steps) => dom(steps),
            _ => panic!("the steps are a list"),
        },
        _ => v.unknown_op(),
    }
}

#[test]
fn mathml_matches_sympy() {
    // (the generator imports sympy.physics.quantum)
    run_partial("mathml", 0, |v| {
        ctx::with_adjoint_is_dagger(true, || replay(v))
    });
}
