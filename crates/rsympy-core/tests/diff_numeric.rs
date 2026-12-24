//! Differential tests against SymPy with numpy: replays
//! `oracle/diff/core_numeric.json` (functions made by `lambdify`, and the data
//! series of `sympy.plotting`; see `oracle/gen_diff_numeric.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::expr::Expr;
use rsympy_core::parsing::instance::Inst;
use rsympy_core::parsing::{Obj, dispatch, pyrepr, pyrun};
use rsympy_core::testing;

fn string(v: &Value) -> &str {
    match v {
        Value::Str(s) => s,
        v => panic!("not a string: {v:?}"),
    }
}

/// The object that an argument stands for: see the generator.
fn read(v: &Value) -> Obj {
    let all = |v: &[Value]| -> Vec<Obj> { v.iter().map(read).collect() };
    let items = match v {
        Value::List(v) => return Obj::list(all(v)),
        Value::Dict(v) => {
            return Obj::dict(v.iter().map(|(k, x)| (to_obj(k), read(x))).collect());
        }
        Value::Tuple(v) => v,
        v => return to_obj(v),
    };
    let float = |v: &Value| match to_obj(v) {
        Obj::Float(x) => x,
        o => panic!("not a float: {o:?}"),
    };
    let scalar = |x: Obj| {
        Obj::Inst(Inst::plain(
            &format!("numpy.{}", string(&items[0])),
            vec![x],
        ))
    };
    match items.first() {
        Some(Value::Str(tag)) => match &**tag {
            "complex" => Obj::Complex(float(&items[1]), float(&items[2])),
            "complex128" => scalar(Obj::Complex(float(&items[1]), float(&items[2]))),
            "float64" | "int64" => scalar(to_obj(&items[1])),
            "lambda" => function(string(&items[1])),
            "array" => {
                let Value::List(shape) = &items[2] else {
                    panic!("not a shape")
                };
                let numbers: Vec<String> = dispatch::iterate(&to_obj(&items[3]))
                    .iter()
                    .map(|x| match x {
                        Obj::Float(x) => pyrepr::float_repr(*x),
                        Obj::Int(n) => n.to_string(),
                        x => panic!("not a number: {x:?}"),
                    })
                    .collect();
                let base = vec![
                    to_obj(&items[1]),
                    Obj::tuple(all(shape)),
                    Obj::str(&numbers.join(" ")),
                ];
                Obj::Inst(Inst::with_base("numpy.ndarray", Obj::tuple(base)))
            }
            _ => Obj::tuple(all(items)),
        },
        _ => Obj::tuple(all(items)),
    }
}

fn function(source: &str) -> Obj {
    let np = testing::parse_object("Module_('numpy')");
    Obj::Lambda(pyrun::function(source, vec![("np".to_string(), np)]))
}

fn tagged(tag: &str, rest: Vec<Value>) -> Value {
    let tag = Value::Str(tag.to_string());
    Value::Tuple(std::iter::once(tag).chain(rest).collect())
}

/// The answer as the generator writes it.
fn show(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(show).collect();
    let float = |x: &f64| Value::Float(pyrepr::float_repr(*x));
    match o {
        Obj::Complex(x, y) => tagged("complex", vec![float(x), float(y)]),
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Dict(v) => {
            let pair = |(k, x): &(Obj, Obj)| (to_value(k), show(x));
            Value::Dict(v.borrow().iter().map(pair).collect())
        }
        Obj::Inst(i) if i.path() == "numpy.ndarray" => {
            let [Obj::Str(dtype), Obj::Tuple(shape), Obj::Str(numbers)] = &i.args()[..] else {
                panic!("not an array")
            };
            let number = |x: &str| match &**dtype {
                "int64" => Value::Int(x.parse().expect("an int")),
                "bool" => Value::Bool(x == "True"),
                _ => Value::Float(x.to_string()),
            };
            tagged(
                "array",
                vec![
                    Value::Str(dtype.to_string()),
                    Value::List(all(shape)),
                    Value::List(numbers.split_ascii_whitespace().map(number).collect()),
                ],
            )
        }
        Obj::Inst(i) if i.path().starts_with("numpy.") => {
            let name = &i.path()["numpy.".len()..];
            match &i.args()[0] {
                Obj::Complex(x, y) => tagged(name, vec![float(x), float(y)]),
                x => tagged(name, vec![to_value(x)]),
            }
        }
        o => to_value(o),
    }
}

fn run(name: &Value, args: &Value, kwargs: &Value, steps: &Value) -> Value {
    let class = format!("sympy.plotting.series.{}", string(name));
    let args = dispatch::iterate(&read(args));
    let Value::Dict(kwargs) = kwargs else {
        panic!("not a dict")
    };
    let kwargs: Vec<(String, Obj)> = kwargs
        .iter()
        .map(|(k, v)| (string(k).to_string(), read(v)))
        .collect();
    let attempt = |f: &dyn Fn() -> Obj| match catch(f) {
        Ok(o) => (show(&o), Some(o)),
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => (Value::Str(format!("error {}", e.kind.python_name())), None),
    };
    let new = || {
        dispatch::call(
            &dispatch::object(&class, true),
            args.clone(),
            kwargs.clone(),
        )
    };
    let made = match catch(new) {
        Ok(o) => o,
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => {
            return Value::List(vec![Value::Str(format!("error {}", e.kind.python_name()))]);
        }
    };
    let mut out = vec![Value::None];
    let Value::List(steps) = steps else {
        panic!("not a list")
    };
    for step in steps {
        out.push(
            attempt(&|| match step {
                Value::Tuple(v) => {
                    let Obj::Inst(i) = &made else {
                        panic!("not an object")
                    };
                    rsympy_core::parsing::protocol::setattr(i, string(&v[0]), read(&v[1]));
                    Obj::None
                }
                step => match string(step) {
                    "str" => {
                        let str = dispatch::object("builtins.str", true);
                        dispatch::call(&str, vec![made.clone()], vec![])
                    }
                    "latex" => dispatch::method(&made, "get_label", vec![Obj::Bool(true)], vec![]),
                    name => match name.strip_suffix("()") {
                        Some(name) => dispatch::method(&made, name, vec![], vec![]),
                        None => dispatch::attribute(&made, name),
                    },
                },
            })
            .0,
        );
    }
    Value::List(out)
}

fn symbol() -> Expr {
    rsympy_core::symbol::symbol("x")
}

/// `(num, den)` of a transfer function in `x`, or the name of a connection and
/// its systems.
fn system(spec: &Value) -> Obj {
    let Value::Tuple(items) = spec else {
        panic!("not a system: {spec:?}")
    };
    let (name, args) = match &items[0] {
        Value::Str(name) => (&**name, items[1..].iter().map(system).collect()),
        _ => {
            let mut args: Vec<Obj> = items.iter().map(to_obj).collect();
            args.push(Obj::Expr(symbol()));
            ("TransferFunction", args)
        }
    };
    let path = format!("sympy.physics.control.lti.{name}");
    dispatch::call(&dispatch::object(&path, true), args, vec![])
}

fn control(name: &str, spec: &Value, kwargs: &Value) -> Value {
    let Value::Dict(kwargs) = kwargs else {
        panic!("not a dict")
    };
    let kwargs = kwargs.iter();
    let kwargs = kwargs.map(|(k, v)| (string(k).to_string(), to_obj(v)));
    let path = format!("sympy.physics.control.control_plots.{name}");
    let f = dispatch::object(&path, false);
    let out = dispatch::call(&f, vec![system(spec)], kwargs.collect());
    if !name.ends_with("_expr") {
        return show(&out);
    }
    let mut out = dispatch::iterate(&out);
    let w = out.pop().expect("the frequency");
    let value = Obj::Expr(Expr::rational(3, 7));
    let at = |e: &Obj| dispatch::method(e, "subs", vec![w.clone(), value.clone()], vec![]);
    Value::Tuple(out.iter().map(|e| show(&at(e))).collect())
}

fn answer(v: &Vector) -> Value {
    let args = &v.args;
    match &*v.op {
        "function" => {
            let pairs = dispatch::iterate(&match &args[2] {
                Value::List(v) => Obj::list(v.iter().map(read).collect()),
                v => panic!("not a list: {v:?}"),
            });
            let part = |i: usize| {
                pairs
                    .iter()
                    .map(|p| dispatch::iterate(p)[i].clone())
                    .collect::<Vec<Obj>>()
            };
            let dummify = matches!(&args[1], Value::Str(s) if s == "sympy");
            let f = vec![
                Obj::tuple(part(0)),
                to_obj(&args[0]),
                to_obj(&args[1]),
                Obj::Bool(dummify),
            ];
            let f = Obj::Inst(Inst::plain("Lambdified_", f));
            show(&dispatch::call(&f, part(1), vec![]))
        }
        "lambda" => {
            let values = dispatch::iterate(&read(&args[1]));
            show(&dispatch::call(&function(string(&args[0])), values, vec![]))
        }
        "discretize" => {
            let path = "sympy.plotting.series.BaseSeries";
            let class = dispatch::object(path, true);
            let values = args.iter().map(read).collect();
            show(&dispatch::method(&class, "_discretize", values, vec![]))
        }
        "series" => run(&args[0], &args[1], &args[2], &args[3]),
        "textplot" => {
            let f = dispatch::object("sympy.plotting.textplot.textplot_str", false);
            show(&dispatch::call(
                &f,
                args.iter().map(to_obj).collect(),
                vec![],
            ))
        }
        "operator" => {
            let (a, b) = (read(&args[1]), read(&args[2]));
            show(&dispatch::binary(string(&args[0]), &a, &b))
        }
        "subs" => {
            let (e, x) = (read(&args[0]), Obj::Expr(symbol()));
            let new = read(&args[1]);
            let pairs = Obj::dict(vec![(x.clone(), new.clone())]);
            Value::Tuple(vec![
                show(&dispatch::method(&e, "subs", vec![x, new], vec![])),
                show(&dispatch::method(&e, "subs", vec![pairs], vec![])),
            ])
        }
        "control" => control(string(&args[0]), &args[1], &args[2]),
        op => panic!("unknown operation {op}"),
    }
}

#[test]
fn numeric_matches_sympy() {
    // math.gamma and math.erf, which CPython computes itself; numpy.arcsin of
    // complex numbers; integers past 64 bits
    run_partial("numeric", 17, answer);
}
