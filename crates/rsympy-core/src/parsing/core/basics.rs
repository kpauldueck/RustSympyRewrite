//! Methods of `Basic` and `Expr`, and Python's builtins, with arguments or
//! answers that are not SymPy objects.

use std::cmp::Ordering;
use std::rc::Rc;

use rsympy_num::Int;

use crate::compare;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::FUNCTION_INFO;
use crate::traversal::{self, Keys};

use super::super::dispatch;
use super::super::eval::{Args, basic_class, py_eq, sympify, type_error, type_name};
use super::super::instance::Inst;
use super::super::members;
use super::super::namespace::NsKind;
use super::super::pyobj::Obj;
use super::super::routes::{basic, exprs, given, string};
use super::{expr, int};

/// The items of what `iterable(o)` is true for, but SymPy objects.
fn items(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::Tuple(v) => v.to_vec(),
        Obj::List(v) => v.borrow().clone(),
        _ => return None,
    })
}

/// `postorder_traversal(node, keys)` and `preorder_traversal(node, keys)`.
fn traverse(o: &Obj, sorted: bool, pre: bool, out: &mut Vec<Obj>) {
    if pre {
        out.push(o.clone());
    }
    let args: Vec<Obj> = match o {
        Obj::Expr(e) => {
            let mut v = e.args().to_vec();
            if sorted {
                // ordered(args, default_sort_key, default=False)
                compare::sorted_default(&mut v);
            }
            exprs(v)
        }
        o => match super::super::pyrun::classes::basic_args(o) {
            Some(mut v) => {
                if sorted {
                    let key = dispatch::object("sympy.core.sorting.default_sort_key", false);
                    let sorted = dispatch::object("builtins.sorted", false);
                    let kw = vec![("key".to_string(), key)];
                    v = dispatch::iterate(&dispatch::call(&sorted, vec![Obj::list(v)], kw));
                }
                v
            }
            None => items(o).unwrap_or_default(),
        },
    };
    for a in &args {
        traverse(a, sorted, pre, out);
    }
    if !pre {
        out.push(o.clone());
    }
}

/// The metaclass of an undefined function or a function class.
fn metaclass(target: &str, o: &Obj) -> Option<bool> {
    let undefined = match o {
        Obj::UndefFunction(_) => true,
        Obj::Entry(e) if e.kind == NsKind::Type => false,
        _ => return None,
    };
    match target {
        "sympy.core.function.UndefinedFunction" => Some(undefined),
        "sympy.core.function.FunctionClass" if undefined => Some(true),
        _ => None,
    }
}

/// The base classes of Python's that SymPy's exceptions have.
fn exception(target: &str) -> Option<ErrorKind> {
    Some(match target {
        "sympy.core.function.BadSignatureError" => ErrorKind::BadSignatureError,
        "sympy.core.function.BadArgumentsError" => ErrorKind::BadArgumentsError,
        "builtins.TypeError" => ErrorKind::TypeError,
        "builtins.ValueError" => ErrorKind::ValueError,
        _ => return None,
    })
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    // (the old names of functions of `sympy.core.traversal`)
    if let "sympy.simplify.simplify.bottom_up"
    | "sympy.simplify.simplify.walk"
    | "sympy.simplify.traversaltools.use" = target
    {
        ctx::warn_deprecated();
        let name = target.rsplit('.').next().expect("a path");
        let f = dispatch::object(&format!("sympy.core.traversal.{name}"), true);
        return Ok(dispatch::call(&f, args.pos, args.kw));
    }
    Ok(match target {
        "sympy.core.traversal.preorder_traversal"
        | "sympy.core.traversal.postorder_traversal"
        | "sympy.utilities.iterables.preorder_traversal"
        | "sympy.utilities.iterables.postorder_traversal" => {
            if target.starts_with("sympy.utilities") {
                ctx::warn_deprecated();
            }
            let keys = (args.pos.get(1).cloned()).or_else(|| {
                (args.kw.iter())
                    .find(|(k, _)| k == "keys")
                    .map(|p| p.1.clone())
            });
            let by_key = matches!(&keys, Some(Obj::Entry(e))
                if e.target == "sympy.core.sorting.default_sort_key");
            let plain = keys.as_ref().is_none_or(|k| matches!(k, Obj::None));
            if !(by_key || plain) || args.pos.is_empty() {
                return Err(args);
            }
            let mut out = vec![];
            // (`preorder_traversal(e, None)` is `preorder_traversal(e)`)
            if !by_key && keys.is_some() && matches!(args.pos[0], Obj::Expr(_)) {
                args.pos.truncate(1);
                args.kw.clear();
                return Err(args);
            }
            let pre = target.ends_with("preorder_traversal");
            traverse(&args.pos[0], by_key, pre, &mut out);
            Obj::list(out)
        }
        "sympy.core.sorting.ordered" => {
            let default = !(args.kw.iter()).any(|(k, v)| k == "default" && !v.truthy());
            let warn = (args.kw.iter()).any(|(k, v)| k == "warn" && v.truthy());
            let [seq] = args.pos.as_slice() else {
                return Err(args);
            };
            let v = items(seq).unwrap_or_default();
            // (dicts and Python numbers)
            let number = |o: &Obj| matches!(o, Obj::Int(_));
            let dict = |o: &Obj| matches!(o, Obj::Dict(_));
            if v.is_empty() || !default || !(v.iter().all(number) || v.iter().all(dict)) {
                return Err(args);
            }
            let _ = warn; // (equal items are no ties)
            let key = |o: &Obj| (super::super::objects::default_sort_key(o, None), o.clone());
            let nodes = |o: &Obj| match o {
                // _nodes(dict): over its keys and values
                Obj::Dict(d) => 1 + 2 * d.borrow().len(),
                _ => 1,
            };
            let mut keyed: Vec<_> = v.iter().map(|o| (nodes(o), key(o))).collect();
            compare::py_sort_by(&mut keyed, |a, b| {
                a.0 < b.0 || a.0 == b.0 && dispatch::binary("<", &a.1.0, &b.1.0).truthy()
            });
            Obj::list(keyed.into_iter().map(|k| k.1.1).collect())
        }
        "builtins.repr" if matches!(args.pos.as_slice(), [Obj::Entry(e)] if e.target == "object:SingletonRegistry") => {
            Obj::str("S")
        }
        "itertools.chain.from_iterable" => {
            let [parts] = args.bind(["iterable"], 1);
            let parts = dispatch::iterate(&parts.expect("required"));
            Obj::iter(parts.into_iter().flat_map(|p| dispatch::iterate(&p)))
        }
        "builtins.type" => match args.pos.as_slice() {
            [k @ Obj::Kind(_)] if let Some(class) = members::path_of(k) => {
                dispatch::object(&class, true)
            }
            [Obj::UndefFunction(_)] => {
                dispatch::object("sympy.core.function.UndefinedFunction", true)
            }
            [Obj::Str(name), Obj::Tuple(bases), Obj::Dict(d)] if args.kw.is_empty() => {
                let plain = |b: &Obj| match b {
                    Obj::Entry(e) => {
                        e.target == "builtins.object" || e.target.ends_with(".assume.Predicate")
                    }
                    Obj::Run(p) => p.class().is_some_and(|c| !c.is_basic()),
                    _ => false,
                };
                if !bases.iter().all(plain) {
                    not_ported("type() with a class of SymPy as a base");
                }
                let name_of = |k: &Obj| match k {
                    Obj::Str(k) => k.to_string(),
                    _ => type_error("attribute name must be string"),
                };
                let own = d
                    .borrow()
                    .iter()
                    .map(|(k, v)| (name_of(k), v.clone()))
                    .collect();
                super::super::pyrun::classes::made(name, bases.to_vec(), own)
            }
            _ => return Err(args),
        },
        "builtins.isinstance" => match args.pos.as_slice() {
            [o, Obj::Entry(c)] => match metaclass(c.target, o) {
                Some(b) => Obj::Bool(b),
                None => return Err(args),
            },
            _ => return Err(args),
        },
        "builtins.issubclass" => match args.pos.as_slice() {
            [Obj::Entry(a), Obj::Entry(b)] => match (exception(a.target), exception(b.target)) {
                (Some(a), Some(b)) => Obj::Bool(a.is_subclass_of(b)),
                _ => return Err(args),
            },
            _ => return Err(args),
        },
        "builtins.hasattr" => match args.pos.as_slice() {
            // `Basic.__slots__`
            [Obj::Expr(e), Obj::Str(name)]
                if e.class_name() == "Basic" && e.is_cls(C::Basic) && &**name == "__dict__" =>
            {
                Obj::Bool(false)
            }
            _ => return Err(args),
        },
        "builtins.sorted" => match args.pos.as_slice() {
            // Dict.__lt__ is Basic.__lt__ by the sort key
            [o] if args.kw.is_empty() => {
                let v = items(o).unwrap_or_default();
                let dict = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_cls(C::Dict));
                if v.len() < 2 || !v.iter().all(dict) || !v.iter().all(|x| py_eq(x, &v[0])) {
                    return Err(args);
                }
                Obj::list(v)
            }
            _ => return Err(args),
        },
        "sympy.core.symbol.symbols" => match args.pos.as_slice() {
            [Obj::Set(v)] => {
                let f = dispatch::object(target, false);
                let v = v
                    .iter()
                    .map(|n| dispatch::call(&f, vec![n.clone()], args.kw.clone()));
                Obj::set(v.collect())
            }
            _ => return Err(args),
        },
        "sympy.core.function.Derivative" | "sympy.core.function.diff"
            if args.pos.len() > 1 && matches!(args.pos[0], Obj::UndefFunction(_)) =>
        {
            // `expr.free_symbols` is the empty set, and the class is no Expr
            type_error("a function class has no derivative")
        }
        "sympy.core.function.arity" => {
            let [c] = args.bind(["cls"], 1);
            arity(&c.expect("required"))
        }
        "sympy.core.function.Lambda" if matches!(args.pos.first(), Some(Obj::List(_))) => {
            ctx::warn_deprecated();
            args.pos[0] = Obj::tuple(items(&args.pos[0]).expect("a list"));
            dispatch::call(&dispatch::object(target, true), args.pos, args.kw)
        }
        "sympy.core.function.UndefinedFunction" if args.pos.len() == 1 => dispatch::call(
            &dispatch::object("sympy.core.function.Function", true),
            args.pos,
            args.kw,
        ),
        "sympy.functions.elementary.miscellaneous.Min"
        | "sympy.functions.elementary.miscellaneous.Max"
            if matches!(args.pos.first(), Some(Obj::List(_))) =>
        {
            let text = super::super::objects::py_str(&args.pos[0], false);
            raise(
                ErrorKind::ValueError,
                format!("The argument '{text}' is not comparable."),
            )
        }
        _ if let Some(name) = target.strip_prefix("sympy.core.random.")
            && RANDOM_NAMES.contains(&name) =>
        {
            let pos = random_args(name, args);
            ctx::with_nt(|nt| random_number(&mut nt.rng, name, &pos))
        }
        "sympy.core.random._assumptions_shuffle" => {
            let pos = random_args("shuffle", args);
            ASSUMPTIONS_RANDOM.with_borrow_mut(|rng| random_number(rng, "shuffle", &pos))
        }
        // (Python's own generator, which starts anywhere)
        _ if let Some(name) = target.strip_prefix("random.")
            && RANDOM_NAMES.contains(&name) =>
        {
            let pos = random_args(name, args);
            ctx::with_py_random(|rng| random_number(rng, name, &pos))
        }
        "random._new" => {
            let [a] = args.bind(["seed"], 1);
            let mut rng = ctx::with_py_random(|rng| rng.clone());
            if let Some(Obj::Int(i)) = given(a) {
                rng.seed(&i);
            }
            OWN_RANDOM.with_borrow_mut(|all| {
                all.push(rng);
                Obj::Int(Int::from(all.len() as i64 - 1))
            })
        }
        "random._own" => {
            let [Obj::Int(at), Obj::Str(name)] = [args.pos.remove(0), args.pos.remove(0)] else {
                not_ported("random._own of these arguments");
            };
            let pos = random_args(&name, args);
            let at = at.as_usize().expect("a place");
            // (taken out: it is not in use twice)
            let mut rng = OWN_RANDOM.with_borrow(|all| all[at].clone());
            let v = random_number(&mut rng, &name, &pos);
            OWN_RANDOM.with_borrow_mut(|all| all[at] = rng);
            v
        }
        "random.seed" => {
            let [a] = args.bind(["a"], 0);
            match given(a) {
                Some(Obj::Int(i)) => ctx::with_py_random(|rng| rng.seed(&i)),
                None => {}
                _ => not_ported("random.seed with other than an int"),
            }
            Obj::None
        }
        "sympy.core.random.seed" => {
            let [a, _version] = args.bind(["a", "version"], 0);
            match given(a) {
                Some(Obj::Int(i)) => {
                    ctx::with_nt(|nt| {
                        nt.rng.seed(&i);
                        nt.seeded = true;
                    });
                    seed_assumptions(&i);
                }
                _ => not_ported("random.seed without a number"),
            }
            Obj::None
        }
        // (the methods of the generator that all of SymPy shares)
        "sympy.core.random._randint" | "sympy.core.random._randrange"
            if matches!(args.pos.as_slice(), [Obj::Int(_) | Obj::None] | [])
                && args.kw.is_empty() =>
        {
            let state = ctx::with_nt(|nt| {
                nt.seeded = true;
                if let Some(Obj::Int(seed)) = args.pos.first() {
                    nt.rng.seed(seed);
                }
                nt.rng.state()
            });
            let state = state.into_iter().map(|n| Obj::Int(Int::from(n)));
            let state = vec![Obj::Int(3.into()), Obj::tuple(state.collect()), Obj::None];
            let rng = Inst::with_base(super::super::objects::RANDOM, Obj::tuple(state));
            let name = target.rsplit("._").next().expect("a name");
            Obj::Method(Rc::new((Obj::Inst(rng), name.to_string())))
        }
        // (a function that takes its numbers from the list)
        "sympy.core.random._randint" | "sympy.core.random._randrange"
            if matches!(args.pos.as_slice(), [Obj::List(_) | Obj::Tuple(_)]) =>
        {
            let mut numbers = dispatch::iterate(&args.pos[0]);
            numbers.reverse();
            let name = match target.ends_with("_randint") {
                true => LISTED_RANDINT,
                false => LISTED_RANDRANGE,
            };
            let give = Inst::with_base(name, Obj::list(numbers));
            Obj::Method(Rc::new((Obj::Inst(give), "give".to_string())))
        }
        _ => return Err(args),
    })
}

thread_local! {
    /// The generators of the `random.Random` objects.
    static OWN_RANDOM: std::cell::RefCell<Vec<rsympy_num::PyRandom>> =
        const { std::cell::RefCell::new(vec![]) };
}

thread_local! {
    /// `sympy.core.random._assumptions_rng`.
    static ASSUMPTIONS_RANDOM: std::cell::RefCell<rsympy_num::PyRandom> =
        std::cell::RefCell::new(rsympy_num::PyRandom::new(&Int::ZERO));
}

/// What `sympy.core.random.seed` does to it.
fn seed_assumptions(seed: &Int) {
    ASSUMPTIONS_RANDOM.with_borrow_mut(|rng| rng.seed(seed));
}

const RANDOM_NAMES: &[&str] = &[
    "random",
    "uniform",
    "choice",
    "shuffle",
    "sample",
    "randint",
    "randrange",
    "getrandbits",
];

/// The arguments of [`random_number`], as Python's own numbers and lists.
fn random_args(name: &str, args: Args) -> Vec<Obj> {
    args.no_more_keywords();
    let float = dispatch::object("builtins.float", true);
    let from_sequence = matches!(name, "choice" | "sample");
    let pos = args.pos.into_iter().enumerate();
    pos.map(|(i, o)| match o {
        o if name == "uniform" => dispatch::call(&float, vec![o], vec![]),
        o if from_sequence && i == 0 => Obj::list(dispatch::iterate(&o)),
        o => o,
    })
    .collect()
}

/// `rng.name(*args)` of a `random.Random`.
fn random_number(rng: &mut rsympy_num::PyRandom, name: &str, args: &[Obj]) -> Obj {
    let number = |o: &Obj| match o {
        Obj::Float(x) => *x,
        _ => unreachable!("random_args makes a float"),
    };
    let whole = |o: &Obj| {
        super::super::eval::index(o).unwrap_or_else(|| type_error("an integer is needed"))
    };
    match (name, args) {
        ("random", []) => Obj::Float(rng.random()),
        ("uniform", [a, b]) => {
            let (a, b) = (number(a), number(b));
            Obj::Float(a + (b - a) * rng.random())
        }
        ("choice", [from]) => {
            let from = dispatch::iterate(from);
            if from.is_empty() {
                raise(
                    ErrorKind::IndexError,
                    "Cannot choose from an empty sequence",
                );
            }
            let i = rng.randbelow(&Int::from(from.len() as i64));
            from[i.as_usize().expect("a place")].clone()
        }
        ("shuffle", [Obj::List(l)]) => {
            let mut l = l.borrow_mut();
            for i in (1..l.len()).rev() {
                let j = rng.randbelow(&Int::from(i as i64 + 1));
                l.swap(i, j.as_usize().expect("a place"));
            }
            Obj::None
        }
        ("sample", [from, k]) => {
            let from = dispatch::iterate(from);
            let k = whole(k).as_usize();
            match k.and_then(|k| rng.sample(from.len(), k)) {
                Some(places) => Obj::list(places.into_iter().map(|i| from[i].clone()).collect()),
                None => raise(
                    ErrorKind::ValueError,
                    "Sample larger than population or is negative",
                ),
            }
        }
        ("getrandbits", [k]) => match whole(k).as_usize() {
            Some(k) => Obj::Int(rng.getrandbits(k as u64)),
            None => raise(ErrorKind::ValueError, "number of bits must be non-negative"),
        },
        ("randint", [a, b]) => match rng.randint(&whole(a), &whole(b)) {
            Ok(i) => Obj::Int(i),
            Err(_) => raise(ErrorKind::ValueError, "empty range for randrange()"),
        },
        ("randrange", [a, more @ ..]) if more.len() <= 1 => {
            let (a, b) = match more {
                [b] => (whole(a), whole(b)),
                _ => (Int::ZERO, whole(a)),
            };
            match rng.randrange(&a, &b) {
                Ok(i) => Obj::Int(i),
                Err(_) => raise(ErrorKind::ValueError, "empty range for randrange()"),
            }
        }
        _ => not_ported(format!("random.{name} with these arguments")),
    }
}

const LISTED_RANDINT: &str = "sympy.core.random._randint.<locals>.give";
const LISTED_RANDRANGE: &str = "sympy.core.random._randrange.<locals>.give";

/// A number from the shared generator, or from the end of a list, for the
/// functions that `_randint` and `_randrange` return.
fn random_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Inst(i) = o else {
        return Err(args);
    };
    if i.is(super::super::objects::RANDOM)
        && RANDOM_NAMES.contains(&name)
        && !matches!(name, "randint" | "randrange")
    {
        let pos = random_args(name, args);
        return Ok(ctx::with_nt(|nt| random_number(&mut nt.rng, name, &pos)));
    }
    let listed = i.is(LISTED_RANDINT) || i.is(LISTED_RANDRANGE);
    let below = match name {
        "randint" if i.is(super::super::objects::RANDOM) => false,
        "randrange" if i.is(super::super::objects::RANDOM) => true,
        "give" if listed => i.is(LISTED_RANDRANGE),
        _ => return Err(args),
    };
    let number = |o: Obj| {
        super::super::eval::index(&o)
            .unwrap_or_else(|| not_ported("a random number between other than ints"))
    };
    let [a, b] = args.bind(["a", "b"], if below { 1 } else { 2 });
    let (a, b) = match (a.map(number), b.map(number)) {
        (Some(a), Some(b)) => (a, b),
        (Some(b), None) => (Int::ZERO, b),
        _ => unreachable!("bound above"),
    };
    let last = if below { &b - &Int::from(1) } else { b };
    if a > last {
        raise(ErrorKind::ValueError, format!("empty range for {name}"));
    }
    if !listed {
        return Ok(Obj::Int(
            ctx::with_nt(|nt| nt.rng.randint(&a, &last)).expect("not empty"),
        ));
    }
    let Obj::List(numbers) = i.base() else {
        unreachable!("made with a list")
    };
    loop {
        let Some(x) = numbers.borrow_mut().pop() else {
            raise(ErrorKind::ValueError, "the sequence was too short")
        };
        let n = number(x);
        if a <= n && n <= last {
            return Ok(Obj::Int(n));
        }
    }
}

/// `arity(cls)`: how many arguments `cls.eval` takes.
fn arity(c: &Obj) -> Obj {
    let class = match c {
        Obj::Entry(e) => basic_class(e),
        Obj::Lambda(f) => return f.sympy_arity(),
        _ => None,
    };
    let Some(class) = class
        .filter(|c| crate::generated::CLASSES[*c as usize].tags >> Tag::Application as u8 & 1 == 1)
    else {
        not_ported(format!("arity of a {}", type_name(c)));
    };
    // (the numbers of arguments that Application.nargs takes from it)
    match FUNCTION_INFO[class as usize].nargs {
        None => Obj::None,
        Some([n]) => int(*n),
        Some(v) => Obj::tuple(v.iter().map(|n| int(*n)).collect()),
    }
}

/// `Basic.compare(self, other)` for an `other` of Python's: by the names of
/// the classes.
fn compare_foreign(e: &Expr, o: &Obj) -> Obj {
    let c = match compare::cmp_name(e.class_name(), &type_name(o)) {
        Ordering::Equal => not_ported("compare of equal class names"),
        c => c,
    };
    int(if c == Ordering::Less { -1 } else { 1 })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::UndefFunction(_), "xreplace") => return Ok(xreplace_class(o, args)),
        (Obj::Entry(e), "xreplace")
            if e.kind == NsKind::Type && super::super::eval::application_class(o).is_some() =>
        {
            return Ok(xreplace_class(o, args));
        }
        // (`S` has every class of SymPy already)
        (Obj::Entry(e), "register") if e.target == "object:SingletonRegistry" => {
            let [cls] = args.bind(["cls"], 1);
            return match cls {
                Some(Obj::Entry(c)) if c.target.starts_with("sympy.") => Ok(Obj::None),
                _ => not_ported("S.register of a class of one's own"),
            };
        }
        (Obj::Entry(e), "compare") if e.target == "sympy.core.basic.Basic" => {
            return match args.pos.as_slice() {
                [Obj::Expr(a), b @ (Obj::FrozenSet(_) | Obj::Set(_))] => Ok(compare_foreign(a, b)),
                _ => Err(args),
            };
        }
        (Obj::Entry(e), "fromiter") if e.target == "sympy.core.containers.Tuple" => {
            return fromiter(args);
        }
        (Obj::Entry(e), "fromiter")
            if matches!(e.target, "sympy.core.mul.Mul" | "sympy.core.add.Add")
                && args.pos.len() == 1 =>
        {
            // return cls(*list(args), **assumptions)
            return Ok(dispatch::call(o, dispatch::iterate(&args.pos[0]), args.kw));
        }
        _ => {}
    }
    let Obj::Expr(e) = o else {
        return random_method(o, name, args);
    };
    Ok(match name {
        "fromiter" if e.is_cls(C::Tuple) => return fromiter(args),
        "__repr__" if e.is_cls(C::Dict) || e.is_cls(C::Tuple) => {
            args.bind::<0>([], 0);
            dispatch::call(
                &dispatch::object("builtins.repr", false),
                vec![o.clone()],
                vec![],
            )
        }
        "compare" => match args.pos.as_slice() {
            [b @ (Obj::FrozenSet(_) | Obj::Set(_))] => compare_foreign(e, b),
            _ => return Err(args),
        },
        "subs"
            if args.pos.len() > 2
                || args.pos.is_empty() && !args.kw.iter().any(|(k, _)| k == "arg1") =>
        {
            type_error("Basic.subs() takes 1 or 2 positional arguments")
        }
        "xreplace" => match args.pos.as_slice() {
            // `self in rule` is true of a list, `rule[self]` is not
            [l @ Obj::List(_)] => {
                let l = items(l).expect("a list");
                let held = |a: &Expr| l.iter().any(|x| py_eq(x, &expr(a.clone())));
                if traversal::preorder_traversal(e, Keys::None).any(|a| held(&a)) {
                    type_error("list indices must be integers or slices");
                }
                if !l.is_empty() {
                    not_ported("xreplace with a list");
                }
                o.clone()
            }
            [t @ Obj::Inst(_)] if super::rules::is_transform(t) => {
                expr(crate::basic::xreplace_with(
                    e,
                    &crate::basic::Transform {
                        transform: &|x| {
                            let v = super::rules::subscript(t, &expr(x.clone()));
                            super::super::eval::sympify_expr(&v.expect("a Transform"))
                        },
                        filter: &|x| super::rules::contains(t, &expr(x.clone())) == Some(true),
                    },
                ))
            }
            _ => return Err(args),
        },
        "has" if args.pos.iter().any(is_python_class) => {
            args.pos.retain(|o| !is_python_class(o));
            args.no_more_keywords();
            if args.pos.is_empty() {
                return Ok(Obj::Bool(false));
            }
            dispatch::method(o, "has", args.pos, vec![])
        }
        "as_ordered_terms"
            if args.pos.get(1).is_some_and(Obj::truthy)
                || (args.kw.iter()).any(|(k, v)| k == "data" && v.truthy()) =>
        {
            let [order, _] = args.bind(["order", "data"], 0);
            let order = given(order).map(|o| string(&o, "an order"));
            ordered_data(e, order.as_deref())
        }
        "as_poly" if e.is_a(Tag::Relational) => {
            let d = crate::ops::sub(e.arg(0), e.arg(1));
            dispatch::method(&expr(d), name, args.pos, args.kw)
        }
        _ => return Err(args),
    })
}

/// A class of Python's own.
fn is_python_class(o: &Obj) -> bool {
    matches!(o, Obj::Entry(e) if e.kind == NsKind::Type && e.target.starts_with("builtins."))
}

/// `FunctionClass.xreplace`: `lambda rule, **_: rule.get(self, self)`.
fn xreplace_class(o: &Obj, args: Args) -> Obj {
    let [Obj::Dict(d)] = args.pos.as_slice() else {
        not_ported("xreplace of a class with this rule");
    };
    let found = d
        .borrow()
        .iter()
        .find(|(k, _)| py_eq(k, o))
        .map(|p| p.1.clone());
    found.unwrap_or_else(|| o.clone())
}

/// `Tuple.fromiter(args)`.
fn fromiter(mut args: Args) -> Result<Obj, Args> {
    let [v] = args.bind(["args"], 1);
    let v = v.expect("required");
    let v = dispatch::iterate(&v);
    let v = v
        .iter()
        .map(|o| basic(Some(sympify(o)), "Tuple.fromiter"))
        .collect();
    Ok(expr(crate::construct::raw(C::Tuple, v)))
}

/// `e.as_ordered_terms(order, data=True)`.
fn ordered_data(e: &Expr, order: Option<&str>) -> Obj {
    let (terms, gens) = match compare::ordered_term_data(e, order) {
        Ok(v) => v,
        Err(terms) => return Obj::list(exprs(terms)),
    };
    let term = |t: compare::TermData| {
        let coeff = Obj::tuple(vec![Obj::Float(t.coeff.0), Obj::Float(t.coeff.1)]);
        let monom = Obj::tuple(
            t.monom
                .dense(gens.len())
                .into_iter()
                .map(Obj::Int)
                .collect(),
        );
        let repr = Obj::tuple(vec![coeff, monom, Obj::tuple(exprs(t.ncpart))]);
        Obj::tuple(vec![expr(t.term), repr])
    };
    Obj::tuple(vec![
        Obj::list(terms.into_iter().map(term).collect()),
        Obj::list(exprs(gens)),
    ])
}

/// `e.expr_free_symbols`.
fn expr_free_symbols(e: &Expr, out: &mut Vec<Expr>) {
    if !e.is_a(Tag::Expr) {
        return; // Basic.expr_free_symbols
    }
    if e.is_cls(C::Subs) {
        let mut inner = vec![];
        expr_free_symbols(e.arg(0), &mut inner);
        inner.retain(|x| !e.arg(1).args().contains(x));
        // (the point is a Tuple, no Expr)
        inner.retain(|x| !out.contains(x));
        out.extend(inner);
        return;
    }
    let owner = crate::parsing::members::owner(e.info().path, "expr_free_symbols");
    let atomic = match owner {
        Some("sympy.core.expr.Expr") if e.python().is_none() => false,
        Some("sympy.core.expr.AtomicExpr") => true,
        _ if e.info().area => {
            not_ported(format!("expr_free_symbols of a {}", e.class_name()));
        }
        _ => e.is_Symbol(),
    };
    if atomic || matches!(e.cls(), C::Indexed | C::IndexedBase | C::MatrixElement) {
        if e.is_cls(C::MatrixElement) || e.is_a(Tag::MatrixExpr) {
            not_ported("expr_free_symbols of a matrix");
        }
        if !out.contains(e) {
            out.push(e.clone());
        }
        return;
    }
    for a in e.args() {
        expr_free_symbols(a, out);
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match (o, name) {
        (Obj::Expr(e), "expr_free_symbols") => {
            ctx::warn_deprecated();
            let mut out = vec![];
            expr_free_symbols(e, &mut out);
            Some(Obj::set(exprs(out)))
        }
        (Obj::Expr(e), "dummy_index") if e.is_cls(C::Dummy) => {
            e.symbol_data()?.dummy_index.map(int)
        }
        // (how many there were, for the class and all objects)
        (Obj::Expr(e), "_count") if e.is_cls(C::Dummy) => Some(int(ctx::dummy_count())),
        (Obj::Expr(e), "_args") => Some(Obj::tuple(exprs(e.args().to_vec()))),
        (Obj::Expr(e), "_assumptions_orig") => {
            let item =
                |(k, v): &(crate::expr::AssumptionKey, bool)| (Obj::str(k.name()), Obj::Bool(*v));
            let given = &e.symbol_data()?.assumptions_orig;
            Some(Obj::dict(given.iter().map(item).collect()))
        }
        (Obj::Entry(e), "is_same") if e.target == "sympy.core.basic.Basic" => {
            Some(dispatch::object("sympy.core.basic.Basic.is_same", false))
        }
        (Obj::Entry(e), "_name") => Some(Obj::str(match e.target {
            "sympy.integrals.laplace.LaplaceTransform" => "Laplace",
            "sympy.integrals.laplace.InverseLaplaceTransform" => "Inverse Laplace",
            "sympy.integrals.transforms.MellinTransform" => "Mellin",
            "sympy.integrals.transforms.InverseMellinTransform" => "Inverse Mellin",
            "sympy.integrals.transforms.FourierTransform" => "Fourier",
            "sympy.integrals.transforms.InverseFourierTransform" => "Inverse Fourier",
            "sympy.integrals.transforms.SineTransform" => "Sine",
            "sympy.integrals.transforms.InverseSineTransform" => "Inverse Sine",
            "sympy.integrals.transforms.CosineTransform" => "Cosine",
            "sympy.integrals.transforms.InverseCosineTransform" => "Inverse Cosine",
            "sympy.integrals.transforms.HankelTransform" => "Hankel",
            "sympy.integrals.transforms.InverseHankelTransform" => "Inverse Hankel",
            _ => return None,
        })),
        // the class attributes that say which class it is
        (Obj::Entry(e), "is_Add" | "is_Mul" | "is_Pow")
            if matches!(
                e.target,
                "sympy.core.add.Add" | "sympy.core.mul.Mul" | "sympy.core.power.Pow"
            ) =>
        {
            Some(Obj::Bool(e.target.ends_with(&name[3..])))
        }
        _ => None,
    }
}

/// `o[index] = value`.
pub(crate) fn set_subscript(o: &Obj) {
    if matches!(o, Obj::Expr(e) if e.is_cls(C::Dict)) {
        raise(ErrorKind::NotImplementedError, "SymPy Dicts are Immutable");
    }
}
