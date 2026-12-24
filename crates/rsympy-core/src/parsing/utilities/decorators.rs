//! `sympy.utilities.decorator` and `sympy.utilities.memoization`: what turns a
//! Python function into another. Their results only run where Python
//! functions do, so they are Python functions here too.

use super::super::pyrun;
use super::super::pyrun::Native;
use super::*;

const THREADED: &str = "\
def threaded_factory(func, use_add):
    @wraps(func)
    def threaded_func(expr, *args, **kwargs):
        if isinstance(expr, MatrixBase):
            return expr.applyfunc(lambda f: func(f, *args, **kwargs))
        elif iterable(expr):
            try:
                return expr.__class__([func(f, *args, **kwargs) for f in expr])
            except TypeError:
                return expr
        else:
            expr = sympify(expr)
            if use_add and expr.is_Add:
                return expr.__class__(*[func(f, *args, **kwargs) for f in expr.args])
            elif expr.is_Relational:
                return expr.__class__(func(expr.lhs, *args, **kwargs),
                                      func(expr.rhs, *args, **kwargs))
            else:
                return func(expr, *args, **kwargs)
    return threaded_func
";

const RECURRENCE: &str = "\
def recurrence_memo(initial):
    cache = initial
    def decorator(f):
        @wraps(f)
        def g(n):
            L = len(cache)
            if n < L:
                return cache[n]
            for i in range(L, n + 1):
                cache.append(f(i, cache))
            return cache[-1]
        g.cache_length = lambda: len(cache)
        g.fetch_item = lambda x: cache[x]
        return g
    return decorator
";

const ASSOC_RECURRENCE: &str = "\
def assoc_recurrence_memo(base_seq):
    cache = []
    def decorator(f):
        @wraps(f)
        def g(n, m):
            L = len(cache)
            if n < L:
                return cache[n][m]
            for i in range(L, n + 1):
                # get base sequence
                F_i0 = base_seq(i)
                F_i_cache = [F_i0]
                cache.append(F_i_cache)
                # XXX only works for m <= n cases
                # generate assoc sequence
                for j in range(1, i + 1):
                    F_ij = f(i, j, cache)
                    F_i_cache.append(F_ij)
            return cache[n][m]
        return g
    return decorator
";

const CONSERVE: &str = "\
def conserve_mpmath_dps(func):
    @wraps(func)
    def func_wrapper(*args, **kwargs):
        dps = mp.dps
        try:
            return func(*args, **kwargs)
        finally:
            mp.dps = dps
    return func_wrapper
";

const DEPRECATED: &str = "\
def deprecated(message, deprecated_since_version, active_deprecations_target, stacklevel):
    decorator_kwargs = {'deprecated_since_version': deprecated_since_version,
                        'active_deprecations_target': active_deprecations_target}
    def deprecated_decorator(wrapped):
        if isinstance(wrapped, type):  # wrapped is actually a class
            class wrapper(wrapped):
                __doc__ = wrapped.__doc__
                _sympy_deprecated_func = wrapped
                if has_own_new(wrapped):
                    def __new__(cls, *args, **kwargs):
                        sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                        return super().__new__(cls, *args, **kwargs)
                else:
                    def __init__(self, *args, **kwargs):
                        sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                        super().__init__(*args, **kwargs)
            wrapper.__name__ = wrapped.__name__
        else:
            @wraps(wrapped)
            def wrapper(*args, **kwargs):
                sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                return wrapped(*args, **kwargs)
            wrapper._sympy_deprecated_func = wrapped
        return wrapper
    return deprecated_decorator
";

/// Calls the function with this source.
fn run(source: &str, args: Vec<Obj>) -> Obj {
    run_with(source, args, vec![])
}

fn run_with(source: &str, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    let sympy = [
        (
            "sympy_deprecation_warning",
            "sympy.utilities.exceptions.sympy_deprecation_warning",
            false,
        ),
        ("sympify", "sympy.core.sympify.sympify", false),
        ("iterable", "sympy.utilities.iterables.iterable", false),
        ("MatrixBase", "sympy.matrices.matrixbase.MatrixBase", true),
        ("wraps", Native::WRAPS, false),
        (
            "has_own_new",
            "sympy.utilities.decorator.has_own_new",
            false,
        ),
    ];
    let names = sympy.map(|(name, path, class)| (name.to_string(), dispatch::object(path, class)));
    let mut names = names.to_vec();
    names.push(("mp".to_string(), super::super::core::mpctx::context()));
    let f = Obj::Lambda(pyrun::function(source, names));
    dispatch::call(&f, args, kw)
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let mut one = |name: &str| {
        let [f] = args.bind([name], 1);
        f.expect("required")
    };
    Ok(match target {
        "decorator.threaded_factory" => {
            let [func, use_add] = args.bind(["func", "use_add"], 2);
            run(
                THREADED,
                [func, use_add].map(|o| o.expect("required")).to_vec(),
            )
        }
        "decorator.threaded" => run(THREADED, vec![one("func"), Obj::Bool(true)]),
        "decorator.xthreaded" => run(THREADED, vec![one("func"), Obj::Bool(false)]),
        "decorator.conserve_mpmath_dps" => run(CONSERVE, vec![one("func")]),
        "decorator.deprecated" => {
            let (pos, mut kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            if !kw.iter().any(|(k, _)| k == "stacklevel") {
                kw.push(("stacklevel".to_string(), Obj::Int(3.into())));
            }
            run_with(DEPRECATED, pos, kw)
        }
        // (`'__new__' in cls.__dict__`, for DEPRECATED)
        "decorator.has_own_new" => match &one("cls") {
            Obj::Run(p) if let Some(c) = p.class() => Obj::Bool(c.own("__new__").is_some()),
            _ => crate::error::not_ported("deprecated for a class of SymPy"),
        },
        "exceptions.sympy_deprecation_warning" => Obj::None,
        "timeutils.timed" => {
            let [func, _, limit] = args.bind(["func", "setup", "limit"], 1);
            let func = func.expect("required");
            let limit = match limit {
                None | Some(Obj::None) => i64::MAX,
                Some(Obj::Int(n)) if n.as_i64().is_some() => n.as_i64().expect("just seen"),
                Some(_) => crate::error::not_ported("timed with this limit"),
            };
            timed(&func, limit)
        }
        "memoization.recurrence_memo" => run(RECURRENCE, vec![one("initial")]),
        "memoization.assoc_recurrence_memo" => run(ASSOC_RECURRENCE, vec![one("base_seq")]),
        _ => return Err(args),
    })
}

/// `timed(func, limit=limit)`.
fn timed(func: &Obj, limit: i64) -> Obj {
    if matches!(func, Obj::Str(_)) {
        crate::error::not_ported("timed of source code");
    }
    let timeit = |number: i64| {
        let start = std::time::Instant::now();
        for _ in 0..number {
            dispatch::call(func, vec![], vec![]);
        }
        start.elapsed().as_secs_f64()
    };
    let mut number = 1;
    for _ in 1..10 {
        if timeit(number) >= 0.2 || number >= limit {
            break;
        }
        number *= 10;
    }
    let best = (0..3).map(|_| timeit(number)).fold(f64::INFINITY, f64::min);
    let time = best / number as f64;
    let order = match time > 0.0 {
        true => (-(time.log10().floor() as i64).div_euclid(3)).min(3),
        false => 3,
    };
    let Ok(order) = usize::try_from(order) else {
        crate::error::not_ported("timed of a function that takes so long");
    };
    let (scale, unit) = [(1e0, "s"), (1e3, "ms"), (1e6, "\u{3bc}s"), (1e9, "ns")][order];
    Obj::tuple(vec![
        Obj::Int(number.into()),
        Obj::Float(time),
        Obj::Float(time * scale),
        Obj::str(unit),
    ])
}
