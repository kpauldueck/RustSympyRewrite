//! Routes of `sympy.sets`: the constructors with rules of their own, and the
//! methods, properties and operators of sets: see [`super::routes`].

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::FunctionClass;
use crate::functions::lambda;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::relational;
use crate::sets::{self, arith, iter, range};
use crate::symbol;

use super::ast::Kind;
use super::eval::{Args, basic_class, convert, index, sympify_expr, sympify_strict, type_error};
use super::namespace::NsKind;
use super::pyobj::Obj;
use super::routes::{basic, expr, exprs, fuzzy, given, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(expr(match target {
        "sympy.sets.sets.Set._infimum_key" => {
            let [e] = args.bind(["expr"], 1);
            let e = e.expect("required");
            sets::infimum_key(&match super::objects::as_finite_set(&e) {
                Some(set) => set,
                None => sympify_expr(&e),
            })
        }
        "sympy.sets.sets.set_function" => {
            let [f, x] = args.bind(["f", "x"], 2);
            let [f, x] = [f, x].map(|o| sympify_expr(&o.expect("required")));
            if [Tag::Set, Tag::Number, Tag::Symbol]
                .iter()
                .any(|t| f.is_a(*t))
            {
                raise(
                    ErrorKind::NotImplementedError,
                    "Could not find signature for _set_function",
                );
            }
            if !f.is_cls(C::Lambda) {
                not_ported("set_function of what is no Lambda");
            }
            return Ok(arith::set_function(&f, &x).map_or(Obj::None, Obj::Expr));
        }
        "sympy.sets.sets.imageset" => {
            args.no_more_keywords();
            let count = args.pos.len();
            if count < 2 {
                raise(
                    ErrorKind::ValueError,
                    format!("imageset expects at least 2 args, got: {count}"),
                );
            }
            // isinstance(args[0], (Symbol, tuple)) and len(args) > 2
            let two_steps = count > 2
                && match &args.pos[0] {
                    Obj::Expr(x) => x.is_a(Tag::Symbol),
                    Obj::Tuple(_) => true,
                    _ => false,
                };
            let (f, rest) = if two_steps {
                let sig = sympify_expr(&args.pos[0]);
                let f = lambda::lambda(&sig, &sympify_expr(&args.pos[1]));
                (f, &args.pos[2..])
            } else {
                (as_lambda(&args.pos[0]), &args.pos[1..])
            };
            let sets = rest.iter().map(|o| match o {
                Obj::Expr(s) => s.clone(),
                _ => raise(
                    ErrorKind::ValueError,
                    "arguments after mapping should be sets",
                ),
            });
            arith::imageset(&f, sets.collect())
        }
        "sympy.sets.fancysets.Range" => {
            args.no_more_keywords();
            if let [Obj::PyRange(..)] = args.pos.as_slice() {
                type_error("use sympify(range(...)) to convert range to Range");
            }
            // slc.start or 0, slc.stop, slc.step or 1
            let stop = args.pos.len().min(2).saturating_sub(1);
            for (i, o) in args.pos.iter_mut().enumerate() {
                if matches!(o, Obj::None) {
                    if i == stop {
                        raise(ErrorKind::AttributeError, "a Range without an end");
                    }
                    *o = Obj::Int(i64::from(i == 2).into());
                }
                if let Obj::List(_) = o {
                    if i == stop || o.truthy() {
                        raise(
                            ErrorKind::AttributeError,
                            "'list' object has no attribute 'has'",
                        );
                    }
                    *o = Obj::Int(i64::from(i == 2).into());
                }
            }
            range::new(&args.sympify())
        }
        "sympy.sets.fancysets.ImageSet" => {
            args.no_more_keywords();
            let Some((f, rest)) = args.pos.split_first() else {
                type_error("ImageSet.__new__() missing a required argument: 'flambda'");
            };
            let Obj::Expr(f) = f else {
                raise(ErrorKind::ValueError, "First argument must be a Lambda");
            };
            sets::image_set(f, rest.iter().map(sympify_strict).collect())
        }
        "sympy.sets.conditionset.ConditionSet" => {
            let [sym, condition, base_set] = args.bind(["sym", "condition", "base_set"], 2);
            let base_set = base_set.map_or_else(sets::universal_set, |b| sympify_strict(&b));
            let condition = match condition.expect("required") {
                // (deprecated) the conditions are equations with 0
                Obj::Set(v) if !v.is_empty() => {
                    crate::ctx::warn_deprecated();
                    let zero = |lhs: &Obj| relational::equality(&sympify_strict(lhs), &s::zero());
                    crate::logic::boolalg::and(v.iter().map(zero).collect())
                }
                o => sympify_strict(&o),
            };
            sets::conditionset::new(
                &sympify_strict(&sym.expect("required")),
                &condition,
                &base_set,
            )
        }
        "sympy.sets.contains.Contains" => {
            let [x, s, evaluate] = args.bind(["x", "s", "evaluate"], 2);
            let evaluate = given(evaluate).map(|o| o.truthy());
            if matches!(s, Some(Obj::None)) {
                type_error("expecting Set, not NoneType");
            }
            sets::contains_new(&sympified(x), &sympified(s), evaluate)
        }
        "sympy.sets.sets.ProductSet" => {
            args.no_more_keywords();
            if args.pos.iter().any(|o| matches!(o, Obj::None)) {
                type_error("Arguments to ProductSet should be of type Set");
            }
            if let [one] = args.pos.as_slice()
                && !matches!(one, Obj::Expr(e) if e.is_a(Tag::Set))
                && !matches!(one, Obj::Set(_))
            {
                // (deprecated) ProductSet(iterable)
                let Obj::Iter(_) = one else {
                    not_ported("ProductSet of one iterable");
                };
                crate::ctx::warn_deprecated();
                args.pos = super::dispatch::iterate(one);
            }
            sets::product_set(args.sympify())
        }
        "sympy.sets.powerset.PowerSet" => {
            let [arg, _evaluate] = args.bind(["arg", "evaluate"], 1);
            sets::power_set(&sympify_strict(&arg.expect("required")))
        }
        "sympy.sets.fancysets.CartesianComplexRegion" => {
            let [region] = args.bind(["sets"], 1);
            let region = basic(region, "ComplexRegion");
            if !region.is_a(Tag::Set) {
                not_ported("ComplexRegion of what is no set");
            }
            sets::cartesian_complex_region(&region)
        }
        _ => return Err(args),
    }))
}

/// The function that `imageset` maps with: a Lambda as it is, a function
/// class `f` as `Lambda((x,), f(x))`.
fn as_lambda(f: &Obj) -> Expr {
    let class = match f {
        Obj::Expr(f) if matches!(f.cls(), C::Lambda | C::IdentityFunction) => return f.clone(),
        Obj::Expr(f) if !f.is_a(Tag::Predicate) => type_error(format!(
            "expecting lambda, Lambda, or FunctionClass, not '{}'.",
            f.class_name()
        )),
        Obj::UndefFunction(_) => not_ported("imageset of an undefined function"),
        o if !o.callable() => type_error("expecting lambda, Lambda, or FunctionClass"),
        Obj::Entry(e) if e.kind == NsKind::Type => match basic_class(e) {
            Some(c) => FunctionClass::Defined(c),
            None => not_ported(format!("imageset of {}", e.target)),
        },
        Obj::Lambda(g) => return python_lambda(f, &g.parameters()),
        _ => not_ported("imageset of a Python object"),
    };
    let counts: Vec<usize> = (0..8).filter(|&n| class.head().valid_nargs(n)).collect();
    // (x is a name that f(Dummy()) does not have)
    let names: Vec<String> = match counts.as_slice() {
        [1] => vec!["x".to_string()],
        [n] => (1..=*n).map(|i| format!("x{i}")).collect(),
        // (any number of arguments: SymPy reads the signature)
        [] | [_, _, _, _, _, _, _, ..] => not_ported("imageset of a function of any arguments"),
        _ => raise(
            ErrorKind::NotImplementedError,
            "This function can take more than 1 arg but the potentially complicated set input \
             has not been analyzed at this point to know its dimensions. TODO",
        ),
    };
    let variables: Vec<Expr> = names.iter().map(|n| symbol::symbol(n)).collect();
    let value = class.call(variables.clone());
    lambda::lambda(&crate::containers::tuple(variables), &value)
}

/// `Lambda` of a Python function with these parameters.
fn python_lambda(f: &Obj, parameters: &[String]) -> Expr {
    let call = |v: Vec<Expr>| {
        let v = v.into_iter().map(Obj::Expr).collect();
        sympify_strict(&crate::parsing::eval::call(f, v, vec![]))
    };
    let value = call(
        parameters
            .iter()
            .map(|_| symbol::dummy(None, &[]))
            .collect(),
    );
    let variables: Vec<Expr> = parameters
        .iter()
        .map(|n| symbol::uniquely_named_symbol(n, &value))
        .collect();
    let body = call(variables.clone());
    lambda::lambda(&crate::containers::tuple(variables), &body)
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "_contains",
    "as_relational",
    "complement",
    "contains",
    "flatten",
    "intersect",
    "intersection",
    "is_disjoint",
    "is_proper_subset",
    "is_proper_superset",
    "is_subset",
    "is_superset",
    "isdisjoint",
    "issubset",
    "issuperset",
    "powerset",
    "symmetric_difference",
    "to_mpi",
    "union",
];

/// `e.name(*args)` for a set `e`.
pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "to_mpi" if e.is_cls(C::Interval) => {
            let [prec] = args.bind(["prec"], 0);
            let prec = match &prec {
                None => 53,
                Some(p) => super::eval::index(p)
                    .and_then(|p| p.as_i64())
                    .unwrap_or_else(|| not_ported("to_mpi with this precision")),
            };
            let mpmath = |name: &str, args: Vec<Obj>| {
                let f = super::modules::import_from("mpmath", name);
                super::eval::call(&f, args, vec![])
            };
            let end = |x: Expr| match crate::evalf::eval_evalf(&x, prec) {
                Some(v) => mpmath("mpf", vec![expr(v)]),
                None => not_ported("to_mpi of an interval with this end"),
            };
            return mpmath("mpi", vec![end(sets::start(e)), end(sets::end(e))]);
        }
        "as_relational" => {
            args.no_more_keywords();
            return expr(sets::as_relational(e, &args.sympify()));
        }
        "powerset" => {
            args.bind::<0>([], 0);
            return expr(sets::powerset(e));
        }
        "flatten" => {
            args.bind::<0>([], 0);
            return expr(sets::product_flatten(e));
        }
        _ => {}
    }
    let parameter = if name == "complement" {
        "universe"
    } else {
        "other"
    };
    let [other] = args.bind([parameter], 1);
    let other = other.expect("required");
    match name {
        "contains" => return expr(sets::contains(e, &sympify_strict(&other))),
        "_contains" => {
            let other = match other {
                Obj::Expr(other) => other,
                // (FiniteSet's compares with Eq, which sympifies; ImageSet's
                // and PowerSet's sympify)
                o if matches!(e.cls(), C::FiniteSet | C::ImageSet | C::PowerSet) => {
                    sympify_strict(&o)
                }
                _ => match e.cls() {
                    // if not isinstance(other, Expr): return S.false
                    C::EmptySet
                    | C::Rationals
                    | C::Naturals
                    | C::Naturals0
                    | C::Integers
                    | C::Interval
                    | C::Reals
                    | C::DisjointUnion => return expr(s::false_()),
                    C::UniversalSet => return expr(s::true_()),
                    _ => not_ported("_contains of a Python object"),
                },
            };
            return match sets::contains_(e, &other) {
                None => Obj::None,
                // (it returns what is_subset does)
                Some(c) if e.is_cls(C::PowerSet) => Obj::Bool(c.truthy()),
                Some(c) => expr(c),
            };
        }
        // Union, Intersection, ... sympify what they are given
        "union"
        | "intersect"
        | "intersection"
        | "complement"
        | "symmetric_difference"
        | "is_disjoint"
        | "isdisjoint" => {
            let other = set_operand(e, name, &other);
            return match name {
                "union" => expr(sets::union(vec![e.clone(), other])),
                "complement" => expr(sets::complement(&other, e)),
                "symmetric_difference" => expr(sets::symmetric_difference(e, &other)),
                "is_disjoint" | "isdisjoint" => Obj::Bool(sets::is_disjoint(e, &other)),
                _ => expr(sets::intersection(vec![e.clone(), other])),
            };
        }
        _ => {}
    }
    let Obj::Expr(other) = other else {
        raise(ErrorKind::ValueError, "Unknown argument");
    };
    fuzzy(match name {
        "is_subset" | "issubset" => sets::is_subset(e, &other),
        "is_superset" | "issuperset" => sets::is_superset(e, &other),
        "is_proper_subset" => sets::is_proper_subset(e, &other),
        _ => sets::is_proper_superset(e, &other),
    })
}

/// The other set of `e.name(o)`, or SymPy's error for what is no set.
fn set_operand(e: &Expr, name: &str, o: &Obj) -> Expr {
    let lacks = |attribute: &str| -> ! {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '{attribute}'",
                super::eval::type_name(o)
            ),
        )
    };
    // (the only one that is not sympified)
    if name == "symmetric_difference" {
        return match o {
            Obj::Expr(o) if o.is_a(Tag::Set) => o.clone(),
            _ => lacks("_symmetric_difference"),
        };
    }
    if name == "complement" {
        let universe = sympify_strict(o);
        if !universe.is_a(Tag::Set) && !e.is_cls(C::UniversalSet) {
            lacks("is_subset");
        }
        return universe;
    }
    let intersection = name != "union";
    let other = match super::eval::sympify(o) {
        Obj::Expr(other) if other.is_a(Tag::Set) => return other,
        Obj::Expr(other) => Some(other),
        Obj::List(_) if intersection => type_error("unhashable type: 'list'"),
        // ('NoneType' object has no attribute 'func', or 'sort_key')
        Obj::List(_) | Obj::None => None,
        _ => not_ported(format!("the method {name} with what is no set")),
    };
    let zero = if intersection {
        C::EmptySet
    } else {
        C::UniversalSet
    };
    if e.is_cls(zero) {
        not_ported(format!("the method {name} with what is no set"));
    }
    match other {
        None => lacks("func"),
        Some(_) => type_error("Input args to Union must be Sets"),
    }
}

/// Whether `e` is a FiniteSet, the EmptySet or a product of such sets.
fn finite_product(e: &Expr) -> bool {
    match e.cls() {
        C::FiniteSet | C::EmptySet => true,
        C::ProductSet => !e.args().is_empty() && e.args().iter().all(finite_product),
        C::CartesianComplexRegion | C::PolarComplexRegion => finite_product(e.arg(0)),
        _ => false,
    }
}

/// `e.name` for the properties of a set.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let is = |classes: &[C]| classes.contains(&e.cls());
    let arg = |i: usize| Some(expr(e.arg(i).clone()));
    match name {
        "inf" | "_inf" => return Some(expr(sets::inf(e))),
        "sup" | "_sup" => return Some(expr(sets::sup(e))),
        // (FiniteSet and EmptySet have the int 0)
        "measure" if finite_product(e) => return Some(Obj::Int(0.into())),
        "measure" => return Some(expr(sets::measure(e))),
        "boundary" => return Some(expr(sets::boundary(e))),
        "closure" => return Some(expr(sets::closure(e))),
        "interior" => return Some(expr(sets::interior(e))),
        "is_open" => return Some(fuzzy(sets::is_open(e))),
        "is_closed" => return Some(fuzzy(sets::is_closed(e))),
        "is_empty" => return Some(fuzzy(sets::is_empty(e))),
        "is_finite_set" => return Some(fuzzy(sets::is_finite_set(e))),
        "is_iterable" => return Some(fuzzy(sets::is_iterable(e))),
        _ => {}
    }
    let singleton = |c: C| Some(expr(sets::singleton(c).expect("a singleton")));
    match (name, e.cls()) {
        ("identity", C::Union) | ("zero", C::Intersection) => return singleton(C::EmptySet),
        ("zero", C::Union) | ("identity", C::Intersection) => return singleton(C::UniversalSet),
        _ => {}
    }
    if is(&[C::Interval, C::Reals]) {
        return match name {
            "start" | "left" | "_inf" => Some(expr(sets::start(e))),
            "end" | "right" | "_sup" => Some(expr(sets::end(e))),
            "left_open" | "right_open" if is(&[C::Reals]) => Some(Obj::Bool(true)),
            "left_open" => arg(2),
            "right_open" => arg(3),
            "is_left_unbounded" => Some(Obj::Bool(
                sets::start(e).is_cls(C::NegativeInfinity)
                    || sets::start(e) == crate::numbers::float_from_f64(f64::NEG_INFINITY),
            )),
            "is_right_unbounded" => Some(Obj::Bool(
                sets::end(e).is_cls(C::Infinity)
                    || sets::end(e) == crate::numbers::float_from_f64(f64::INFINITY),
            )),
            "is_Union" => Some(Obj::Bool(false)),
            _ => None,
        };
    }
    match (e.cls(), name) {
        (C::Range, "start") => arg(0),
        (C::Range, "stop") => arg(1),
        (C::Range, "step") => arg(2),
        (C::Range, "size") => Some(expr(range::size(e))),
        (C::Range, "reversed") => Some(expr(range::reversed(e))),
        (C::ProductSet, "sets") => Some(Obj::tuple(exprs(e.args().to_vec()))),
        (C::ImageSet, "lamda") => arg(0),
        (C::ImageSet, "base_sets") => Some(Obj::tuple(exprs(e.args()[1..].to_vec()))),
        (C::ImageSet, "base_set") if e.args().len() == 2 => arg(1),
        (C::ImageSet, "base_set") => {
            let product = sets::product_set(e.args()[1..].to_vec());
            Some(expr(sets::product_flatten(&product)))
        }
        (C::ImageSet, "base_pset") => Some(expr(sets::product_set(e.args()[1..].to_vec()))),
        (C::ConditionSet, "sym") => arg(0),
        (C::ConditionSet, "condition") => arg(1),
        (C::ConditionSet, "base_set") => arg(2),
        (C::ConditionSet, "bound_symbols") => {
            Some(Obj::list(exprs(sets::conditionset::bound_symbols(e))))
        }
        (C::PowerSet, "arg") => arg(0),
        (_, "is_Union") => Some(Obj::Bool(e.is_cls(C::Union))),
        (_, "is_EmptySet") => {
            crate::ctx::warn_deprecated();
            // (Set.is_EmptySet is None)
            Some(if e.is_cls(C::EmptySet) {
                Obj::Bool(true)
            } else {
                Obj::None
            })
        }
        _ => None,
    }
}

/// `a op b` for the set `e` on one side and the Python object `o` on the
/// other: `Set.__add__` and the others sympify `o`, and none of them has a
/// reflected method.
pub(super) fn mixed_binop(op: Kind, e: &Expr, o: &Obj, left: bool) -> Option<Expr> {
    if !left {
        return None;
    }
    let f = match op {
        Kind::Add => ops::add,
        Kind::Sub => ops::sub,
        Kind::Mult => ops::mul,
        Kind::BitAnd => ops::bitand,
        Kind::BitOr => ops::bitor,
        Kind::BitXor => ops::bitxor,
        Kind::Pow => ops::pow,
        _ => return None,
    };
    let o = convert(o)?;
    let wanted = if op == Kind::Pow { Tag::Expr } else { Tag::Set };
    o.is_a(wanted).then(|| f(e, &o))
}

/// `e[idx]`: only a Range has items.
pub(super) fn subscript(e: &Expr, idx: &Obj) -> Obj {
    if !e.is_cls(C::Range) {
        type_error(format!("'{}' object is not subscriptable", e.class_name()));
    }
    if let Obj::Slice(parts) = idx {
        let part = |o: &Obj| match o {
            Obj::None => None,
            o => match index(o).and_then(|i| i.as_i64()) {
                Some(i) => Some(i),
                None => not_ported("slicing a Range with these bounds"),
            },
        };
        let (start, stop, step) = &**parts;
        return expr(range::slice(e, part(start), part(stop), part(step)));
    }
    match index(idx) {
        Some(i) => expr(range::item(e, &i)),
        None => expr(match idx {
            Obj::Float(x) if *x == 0.0 || *x == -1.0 => range::item(e, &(*x as i64).into()),
            Obj::Expr(_) | Obj::Float(_) => range::item_at(e, &sympify_expr(idx)),
            // (it is compared with 0 once the Range is known to have items)
            Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::None => {
                range::item(e, &0.into());
                type_error("'<' not supported between this object and 'int'")
            }
            _ => not_ported("a Range indexed with this object"),
        }),
    }
}

/// The item `x` of `iter(e)` as Python has it: those of a ProductSet and a
/// DisjointUnion are tuples.
fn item(e: &Expr, x: Expr) -> Obj {
    let of = |i: usize, x: &Expr| item(e.arg(i), x.clone());
    match e.cls() {
        C::ProductSet => Obj::tuple(x.args().iter().enumerate().map(|(i, x)| of(i, x)).collect()),
        C::DisjointUnion => {
            let i = x.arg(1).as_int().and_then(|i| i.as_u64());
            let i = usize::try_from(i.expect("the index of a set")).expect("the index of a set");
            Obj::tuple(vec![of(i, x.arg(0)), expr(x.arg(1).clone())])
        }
        C::Complement => of(0, &x),
        // (which of the sets it is from is not known here)
        C::Union | C::Intersection | C::SymmetricDifference if has_tuples(e) => {
            not_ported(format!("iterating over a {} of products", e.class_name()))
        }
        _ => expr(x),
    }
}

/// Whether items of `iter(e)` may be Python tuples.
fn has_tuples(e: &Expr) -> bool {
    match e.cls() {
        C::ProductSet | C::DisjointUnion => true,
        C::Complement => has_tuples(e.arg(0)),
        C::Union | C::Intersection | C::SymmetricDifference => e.args().iter().any(has_tuples),
        _ => false,
    }
}

/// `iter(e)`.
pub(super) fn iterate(e: &Expr) -> impl Iterator<Item = Obj> + use<> {
    let set = e.clone();
    iter::iter(e).map(move |x| item(&set, x))
}

/// Whether [`iterate`] can take `e` item by item. (`Range(0, oo).is_iterable`
/// is false, but it has an `__iter__`.)
pub(super) fn gives_items(e: &Expr) -> bool {
    e.is_cls(C::Range) || e.is_a(crate::generated::Tag::Set) && sets::is_iterable(e) == Some(true)
}

/// `list(e)`, for a set that ends.
pub(super) fn items(e: &Expr) -> Vec<Obj> {
    fn ends(e: &Expr) -> bool {
        match e.cls() {
            _ if sets::is_finite_set(e) == Some(true) => true,
            C::ImageSet => e.args()[1..].iter().all(ends),
            C::PowerSet | C::Complement => ends(e.arg(0)),
            C::SymmetricDifference => e.args().iter().all(ends),
            _ => false,
        }
    }
    // (its generator first takes the items of this one, which has none)
    fn fails(e: &Expr) -> bool {
        match e.cls() {
            C::Complement => fails(e.arg(0)),
            C::SymmetricDifference => e.args().iter().any(fails),
            _ => sets::is_iterable(e) == Some(false),
        }
    }
    let ends = ends(e) || fails(e);
    // (`is_iterable` is false for a Range without end, which has an `iter`)
    let endless = e.is_cls(C::Range)
        && range::size(e).is_cls(C::Infinity)
        && !matches!(e.arg(0).cls(), C::Infinity | C::NegativeInfinity);
    if !ends && (endless || sets::is_iterable(e) != Some(false)) {
        not_ported(format!(
            "iterating over a {} that may not end",
            e.class_name()
        ));
    }
    // (`list` asks for the length first)
    if e.is_cls(C::Range)
        && let Some(n) = range::size(e).as_int()
    {
        crate::py::repeats(n);
    }
    iterate(e).collect()
}
