//! `sympy.physics.vector.functions`.

use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::pyobj::Obj;
use crate::symbol::symbol;

/// `dynamicsymbols._t`.
pub(crate) fn time() -> Obj {
    Obj::Expr(symbol("t"))
}

/// `dynamicsymbols(names)`.
pub(crate) fn dynamicsymbols(names: &str) -> Obj {
    call_dynamicsymbols(&mut Args {
        name: "dynamicsymbols".to_string(),
        pos: vec![Obj::str(names)],
        kw: vec![],
    })
}

/// `dynamicsymbols(names, level=0, **assumptions)`.
pub(crate) fn call_dynamicsymbols(args: &mut Args) -> Obj {
    let (names, level) = {
        let (names, level) = (args.take("names"), args.take("level"));
        let kw = std::mem::take(&mut args.kw);
        args.kw.extend(names.map(|v| ("names".to_string(), v)));
        args.kw.extend(level.map(|v| ("level".to_string(), v)));
        let [names, level] = args.bind(["names", "level"], 1);
        args.kw = kw;
        (names.expect("required"), level)
    };
    let level = match level {
        None => 0,
        Some(l) => match crate::parsing::eval::index(&l).and_then(|i| i.as_i64()) {
            Some(n) => n,
            None => type_error("can't multiply sequence by this level"),
        },
    };
    let function = |name: &str, is_class| dispatch::object(name, is_class);
    let mut kw = std::mem::take(&mut args.kw);
    kw.push((
        "cls".to_string(),
        function("sympy.core.function.Function", true),
    ));
    let esses = dispatch::call(
        &function("sympy.core.symbol.symbols", false),
        vec![names],
        kw,
    );
    let t = time();
    let one = |e: &Obj| {
        let diff = function("sympy.core.function.diff", false);
        (0..level).fold(dispatch::call(e, vec![t.clone()], vec![]), |e, _| {
            dispatch::call(&diff, vec![e, t.clone()], vec![])
        })
    };
    match &esses {
        Obj::Tuple(_) | Obj::List(_) => {
            Obj::list(dispatch::iterate(&esses).iter().map(one).collect())
        }
        e => one(e),
    }
}
