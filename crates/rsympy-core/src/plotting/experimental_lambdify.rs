//! `sympy.plotting.experimental_lambdify`: an expression's printed text is
//! translated to Python code with the functions of another module, and
//! compiled. What the code may call beyond `intervalmath` (`math`, `cmath`,
//! `numpy`) is not ported.

use std::rc::Rc;

use super::generated_lambdify::{TABLES, Table};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::objects::module;
use crate::parsing::protocol::{ObjectArea, dict_set};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun;
use crate::physics::pyval::{V, class, sym, tup, v};

const LAMBDIFIER: &str = "sympy.plotting.experimental_lambdify.Lambdifier";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.experimental_lambdify.",
    function: |path, args| {
        (path == "sympy.plotting.experimental_lambdify.experimental_lambdify").then(|| {
            let obj = Inst::bare(LAMBDIFIER);
            init(&obj, args);
            Obj::Inst(obj)
        })
    },
    method: |owner, name, obj, args| match owner {
        LAMBDIFIER => method(name, obj, args),
        _ => None,
    },
    class_method: |owner, name, _, args| match owner {
        LAMBDIFIER => class_method(name, args),
        _ => None,
    },
    class_value: |owner, name| match owner {
        LAMBDIFIER => table(name),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// A class attribute that holds names of functions.
fn table(name: &str) -> Option<Obj> {
    let (_, table) = TABLES.iter().find(|(n, _)| *n == name)?;
    Some(match table {
        Table::List(items) => Obj::list(items.iter().map(|x| Obj::str(x)).collect()),
        Table::Dict(pairs) => Obj::dict(
            pairs
                .iter()
                .map(|(k, x)| (Obj::str(k), Obj::str(x)))
                .collect(),
        ),
    })
}

fn required(args: &mut Args, name: &str) -> V {
    let [x] = args.bind([name], 1);
    v(x.expect("required"))
}

fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let this = v(Obj::Inst(obj.clone()));
    Some(match name {
        "__init__" => {
            init(obj, args);
            Obj::None
        }
        "__call__" => {
            let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            crate::parsing::eval::call(&obj.attr("lambda_func"), pos, kw)
        }
        "get_dict_str" => {
            args.bind([], 0);
            dict_str(&this).0
        }
        "get_dict_fun" => {
            args.bind([], 0);
            dict_fun(&this).0
        }
        "str2tree" => str2tree(&string(&required(args, "exprstr"))),
        "tree2str_translate" => {
            Obj::str(&translate(&this, &required(args, "tree"), Wrap::of(&this)))
        }
        "translate_str" => Obj::str(&translate_str(&this, string(&required(args, "estr")))),
        "translate_func" => {
            let [func, tree] = args
                .bind(["func_name", "argtree"], 2)
                .map(|x| v(x.expect("required")));
            Obj::str(&translate_func(
                &this,
                &string(&func),
                &tree,
                Wrap::of(&this),
            ))
        }
        _ => return None,
    })
}

fn class_method(name: &str, args: &mut Args) -> Option<Obj> {
    let names = |pairs: Vec<(String, Obj)>| {
        let d = Obj::dict(vec![]);
        for (k, x) in pairs {
            dict_set(d.as_dict(), &Obj::str(&k), x);
        }
        d
    };
    Some(match name {
        "tree2str" => Obj::str(&tree2str(&required(args, "tree"))),
        "sympy_atoms_namespace" => names(atoms_namespace(&required(args, "expr"))),
        "sympy_expression_namespace" => names(expression_namespace(&required(args, "expr"))),
        _ => return None,
    })
}

fn string(x: &V) -> String {
    match &x.0 {
        Obj::Str(s) => s.to_string(),
        _ => type_error("expected string or bytes-like object"),
    }
}

const FLAGS: [&str; 8] = [
    "print_lambda",
    "use_evalf",
    "float_wrap_evalf",
    "complex_wrap_evalf",
    "use_np",
    "use_python_math",
    "use_python_cmath",
    "use_interval",
];

/// `Lambdifier.__init__`
fn init(obj: &Rc<Inst>, args: &mut Args) {
    let [syms, expr, flags @ ..] = args.bind(
        [
            "args", "expr", FLAGS[0], FLAGS[1], FLAGS[2], FLAGS[3], FLAGS[4], FLAGS[5], FLAGS[6],
            FLAGS[7],
        ],
        2,
    );
    let (syms, expr) = (v(syms.expect("required")), v(expr.expect("required")));
    for (name, value) in FLAGS.iter().zip::<[Option<Obj>; 8]>(flags) {
        obj.set(name, value.unwrap_or(Obj::Bool(false)));
    }
    let this = v(Obj::Inst(obj.clone()));
    let on = |name: &str| this.attr(name).truthy();

    let syms = syms.items();
    if !syms.iter().all(|a| a.is_a("sympy.core.symbol.Symbol")) {
        raise(ErrorKind::ValueError, "The arguments must be Symbols.");
    }
    // numbered_symbols(exclude=expr.free_symbols)
    let exclude = expr.attr("free_symbols").members();
    let mut numbered = (0..)
        .map(|i| sym(&format!("x{i}")))
        .filter(|s| !exclude.contains(s));
    let newargs: Vec<V> = numbered.by_ref().take(syms.len()).collect();
    let reps = Obj::dict(vec![]);
    for (a, b) in syms.iter().zip(&newargs) {
        dict_set(reps.as_dict(), &a.0, b.0.clone());
    }
    let expr = expr.m("xreplace", vec![reps]);
    let argstr: Vec<String> = newargs.iter().map(V::str).collect();
    let argstr = argstr.join(", ");

    obj.set("dict_str", dict_str(&this).0);
    obj.set("dict_fun", dict_fun(&this).0);
    let tree = v(str2tree(&expr.str()));
    let newexpr = translate(&this, &tree, Wrap::of(&this));

    let mut namespace = atoms_namespace(&expr);
    namespace.extend(expression_namespace(&expr));
    let mut add = |name: &str, x: Obj| namespace.push((name.to_string(), x));
    let sqrt = "sympy.functions.elementary.miscellaneous.sqrt";
    add("sqrt", crate::parsing::dispatch::object(sqrt, false));
    add("Eq", pyrun::compiled("lambda x, y: x == y", vec![]));
    add("Ne", pyrun::compiled("lambda x, y: x != y", vec![]));
    for (flag, name, path) in [
        ("use_python_math", "math", "math"),
        ("use_python_cmath", "cmath", "cmath"),
        ("use_np", "np", "numpy"),
        ("use_interval", "imath", "sympy.plotting.intervalmath"),
        ("use_interval", "math", "math"),
    ] {
        if on(flag) {
            add(name, module(path));
        }
    }
    if on("print_lambda") {
        not_ported("Lambdifier with print_lambda");
    }
    let eval_str = format!("lambda {argstr} : ( {newexpr} )");
    obj.set("eval_str", Obj::str(&eval_str));
    obj.set("lambda_func", pyrun::compiled(&eval_str, namespace));
}

/// `dict_str.update(...)` for each module that is used.
fn dict_str(this: &V) -> V {
    let mut names = vec!["builtin_not_functions"];
    for (flag, name) in [
        ("use_np", "numpy_not_functions"),
        ("use_python_math", "math_not_functions"),
        ("use_python_cmath", "cmath_not_functions"),
        ("use_interval", "interval_not_functions"),
    ] {
        if this.attr(flag).truthy() {
            names.push(name);
        }
    }
    let out = v(Obj::dict(vec![]));
    for name in names {
        for (k, x) in this.attr(name).pairs() {
            out.put(k, x);
        }
    }
    out
}

/// `Lambdifier.get_dict_fun`
fn dict_fun(this: &V) -> V {
    let out = v(Obj::dict(
        this.attr("builtin_functions_different")
            .0
            .as_dict()
            .borrow()
            .to_vec(),
    ));
    for (flag, same, different, module) in [
        (
            "use_np",
            "numpy_functions_same",
            "numpy_functions_different",
            "np",
        ),
        (
            "use_python_math",
            "math_functions_same",
            "math_functions_different",
            "math",
        ),
        (
            "use_python_cmath",
            "cmath_functions_same",
            "cmath_functions_different",
            "cmath",
        ),
        (
            "use_interval",
            "interval_functions_same",
            "interval_functions_different",
            "imath",
        ),
    ] {
        if !this.attr(flag).truthy() {
            continue;
        }
        for s in this.attr(same).items() {
            out.put(&s, format!("{module}.{}", s.str()));
        }
        for (k, x) in this.attr(different).pairs() {
            out.put(k, format!("{module}.{}", x.str()));
        }
    }
    out
}

/// `Lambdifier.str2tree(exprstr)`
fn str2tree(exprstr: &str) -> Obj {
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    // re.search(r'(\w+\()', exprstr)
    let mut found = None;
    let mut start = None;
    for (i, c) in exprstr.char_indices() {
        match (c, start) {
            ('(', Some(s)) => {
                found = Some((s, i + 1));
                break;
            }
            (c, None) if is_word(c) => start = Some(i),
            (c, Some(_)) if is_word(c) => {}
            _ => start = None,
        }
    }
    let Some((start, end)) = found else {
        return Obj::str(exprstr);
    };
    let tail = &exprstr[end..];
    let mut count = 0;
    let mut at = None;
    for (i, c) in tail.char_indices() {
        at = Some(i);
        match c {
            '(' => count += 1,
            ')' => count -= 1,
            _ => {}
        }
        if count == -1 {
            break;
        }
    }
    let at = at.unwrap_or_else(|| not_ported("str2tree: the UnboundLocalError of an open call"));
    let func = tup(vec![Obj::str(&exprstr[start..end]), str2tree(&tail[..at])]);
    tup(vec![
        Obj::str(&exprstr[..start]),
        func.0,
        str2tree(&tail[at..]),
    ])
    .0
}

/// `Lambdifier.tree2str(tree)`
fn tree2str(tree: &V) -> String {
    match &tree.0 {
        Obj::Str(s) => s.to_string(),
        _ => tree.items().iter().map(tree2str).collect(),
    }
}

/// What the outermost function's `evalf` is wrapped in.
#[derive(Clone, Copy)]
enum Wrap {
    No,
    Float,
    Complex,
}

impl Wrap {
    fn of(this: &V) -> Wrap {
        if this.attr("float_wrap_evalf").truthy() {
            Wrap::Float
        } else if this.attr("complex_wrap_evalf").truthy() {
            Wrap::Complex
        } else {
            Wrap::No
        }
    }
}

/// `Lambdifier.tree2str_translate(tree)`
fn translate(this: &V, tree: &V, wrap: Wrap) -> String {
    match &tree.0 {
        Obj::Str(s) => translate_str(this, s.to_string()),
        Obj::Tuple(t) if t.len() == 2 => {
            let func = string(&v(&t[0]));
            // tree[0][:-1]
            let mut name = func.chars();
            name.next_back();
            translate_func(this, name.as_str(), &v(&t[1]), wrap)
        }
        _ => tree
            .items()
            .iter()
            .map(|t| translate(this, t, wrap))
            .collect(),
    }
}

/// `Lambdifier.translate_str(estr)`: the patterns are plain names, found
/// inside of longer names too.
fn translate_str(this: &V, mut estr: String) -> String {
    for (pattern, repl) in this.attr("dict_str").pairs() {
        estr = estr.replace(&string(&pattern), &string(&repl));
    }
    estr
}

/// `Lambdifier.translate_func(func_name, argtree)`, which leaves the last
/// parenthesis to the text that follows.
fn translate_func(this: &V, func_name: &str, argtree: &V, wrap: Wrap) -> String {
    let mut known = this.attr("dict_fun").pairs().into_iter();
    if let Some((_, new_name)) = known.find(|(k, _)| string(k) == func_name) {
        let args = translate(this, argtree, wrap);
        return format!("{}({args}", string(&new_name));
    }
    if let "Eq" | "Ne" = func_name {
        let op = if func_name == "Eq" { "==" } else { "!=" };
        let args = translate(this, argtree, wrap);
        return format!("(lambda x, y: x {op} y)({args}");
    }
    let args = translate(this, argtree, Wrap::No);
    let call = if this.attr("use_evalf").truthy() {
        format!("({func_name}({args})).evalf(")
    } else {
        format!("{func_name}({args}")
    };
    match wrap {
        Wrap::No => call,
        Wrap::Float => format!("float({call})"),
        Wrap::Complex => format!("complex({call})"),
    }
}

/// `isinstance(a, (Symbol, NumberSymbol)) or a in [I, zoo, oo]`
fn is_atom(a: &V) -> bool {
    a.is_a("sympy.core.symbol.Symbol")
        || a.is_a("sympy.core.numbers.NumberSymbol")
        || ["ImaginaryUnit", "ComplexInfinity", "Infinity"]
            .iter()
            .any(|name| a.is_a(&format!("sympy.core.numbers.{name}")))
}

/// `Lambdifier.sympy_expression_namespace(expr)`
fn expression_namespace(expr: &V) -> Vec<(String, Obj)> {
    if expr.is_none() {
        return vec![];
    }
    let func = expr.attr("func");
    // (`str(func)` for a function, and the last word of `<class '...'>`)
    let name = func.attr("__name__").str();
    let mut out = vec![];
    for a in expr.attr("args").items() {
        if !is_atom(&a) {
            out.extend(expression_namespace(&a));
        }
    }
    out.push((name, func.0));
    out
}

/// `Lambdifier.sympy_atoms_namespace(expr)`
fn atoms_namespace(expr: &V) -> Vec<(String, Obj)> {
    let types = [
        "symbol.Symbol",
        "numbers.NumberSymbol",
        "numbers.ImaginaryUnit",
        "numbers.ComplexInfinity",
        "numbers.Infinity",
    ];
    let types = types.map(|t| class(&format!("sympy.core.{t}")).0);
    let atoms = expr.m("atoms", types.to_vec());
    atoms
        .members()
        .into_iter()
        .map(|a| (a.str(), a.0))
        .collect()
}
