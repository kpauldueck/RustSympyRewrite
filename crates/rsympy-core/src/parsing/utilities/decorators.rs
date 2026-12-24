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

/// Calls the function with this source.
fn run(source: &str, args: Vec<Obj>) -> Obj {
    let sympy = [
        ("sympify", "sympy.core.sympify.sympify", false),
        ("iterable", "sympy.utilities.iterables.iterable", false),
        ("MatrixBase", "sympy.matrices.matrixbase.MatrixBase", true),
        ("wraps", Native::WRAPS, false),
    ];
    let names = sympy.map(|(name, path, class)| (name.to_string(), dispatch::object(path, class)));
    let f = Obj::Lambda(pyrun::function(source, names.to_vec()));
    dispatch::call(&f, args, vec![])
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
        // (no function here leaves another precision)
        "decorator.conserve_mpmath_dps" => one("func"),
        "memoization.recurrence_memo" => run(RECURRENCE, vec![one("initial")]),
        "memoization.assoc_recurrence_memo" => run(ASSOC_RECURRENCE, vec![one("base_seq")]),
        _ => return Err(args),
    })
}
