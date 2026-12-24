//! `expr.func(*args)`: rebuilding a node of the same class.

use crate::assume::fuzzy_and;
use crate::error::not_ported;
use crate::expr::{AttrValue, Data, Expr, SymbolExtra};
use crate::facts::{Fact, Kb};
use crate::generated::{ClassId as C, Tag};
use crate::parsing::Obj;
use crate::parsing::protocol::referred;
use crate::physics::units;
use crate::symbol::symbol_subclass;

/// A node with its class's default assumptions and `is_commutative` set
/// as an attribute, the way `AssocOp` and `Pow` store it (outside
/// `_assumptions`).
pub(crate) fn node_with_commutative(cls: C, args: Vec<Expr>, commutative: Option<bool>) -> Expr {
    Expr::make_with_commutative_slot(cls, args, commutative)
}

/// `AssocOp._from_args(args, is_commutative)` for Add and Mul.
pub(crate) fn assoc_from_args(
    cls: C,
    mut args: Vec<Expr>,
    is_commutative: Option<Option<bool>>,
) -> Expr {
    match args.len() {
        0 => {
            return if cls == C::Add {
                crate::numbers::s::zero()
            } else {
                crate::numbers::s::one()
            };
        }
        1 => return args.pop().expect("one arg"),
        _ => {}
    }
    let c = match is_commutative {
        Some(c) => c,
        None => fuzzy_and(args.iter().map(Expr::is_commutative)),
    };
    node_with_commutative(cls, args, c)
}

/// A node of `cls` with these args and no evaluation (`Basic.__new__`).
/// For Add and Mul this is `_from_args`.
pub fn raw(cls: C, args: Vec<Expr>) -> Expr {
    match cls {
        C::Add | C::Mul => assoc_from_args(cls, args, None),
        C::Pow => {
            let [b, e] = <[Expr; 2]>::try_from(args).expect("Pow has two args");
            crate::power::from_args(&b, &e)
        }
        C::Subs => crate::subs_node::raw(args),
        C::Tr => crate::physics::quantum::trace::raw(args),
        // a property, which no assumption changes
        C::Wavefunction => node_with_commutative(cls, args, Some(false)),
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            crate::matrices::expressions::explicit_from_args(cls, &args)
                .unwrap_or_else(|| not_ported("a matrix with these args"))
        }
        C::WildFunction => crate::functions::application::wild_function_raw(args),
        // `is_commutative` is the first arg's: set by AddWithLimits.__new__,
        // and a property of ExprCondPair.
        C::ExprCondPair
        | C::Integral
        | C::NonElementaryIntegral
        | C::IndexedIntegral
        | C::Sum
        | C::Product
            if !args.is_empty() =>
        {
            let c = args[0].is_commutative();
            node_with_commutative(cls, args, c)
        }
        // RandomSymbol.is_commutative: the symbol's
        // (a RandomMatrixSymbol has the False of its class)
        C::RandomSymbol | C::JointRandomSymbol | C::RandomIndexedSymbol if !args.is_empty() => {
            let c = args[0].is_commutative();
            node_with_commutative(cls, args, c)
        }
        // IndexedBase._set_assumptions(obj, args[0].assumptions0)
        C::IndexedBase | C::Indexed if !args.is_empty() => {
            let mut facts = match args[0].cls() {
                C::Symbol | C::Dummy | C::Wild | C::IndexedBase => {
                    args[0].assumptions_kb().items(false)
                }
                _ => Vec::new(),
            };
            if !facts.iter().any(|(f, _)| *f == Fact::Commutative) {
                facts.push((Fact::Commutative, Some(true)));
            }
            Expr::make_with_kb(cls, Data::None, args, Kb::deduced(&facts))
        }
        _ if crate::vector::owns(cls) => crate::vector::raw(cls, args),
        _ => Expr::make(cls, Data::None, args),
    }
}

/// `e.func(*args)`.
pub fn rebuild(e: &Expr, args: Vec<Expr>) -> Expr {
    if e.python().is_some() {
        return crate::parsing::pyrun::nodes::rebuild(e, args, None);
    }
    if let Some(c) = crate::parsing::pyrun::class_nodes::class(e) {
        let class = crate::parsing::pyrun::classes::object(&c);
        let args = args.into_iter().map(Obj::Expr).collect();
        return crate::parsing::eval::sympify_expr(&crate::parsing::eval::call(
            &class,
            args,
            vec![],
        ));
    }
    if e.info().area
        && !crate::parsing::areas::in_core(e)
        && let Some(v) = crate::parsing::areas::construct(e.info().path, args.clone())
    {
        return v;
    }
    match e.cls() {
        C::Add => crate::add::add(args),
        C::Mul => crate::mul::mul(args),
        C::Pow => {
            let [b, x] = <[Expr; 2]>::try_from(args).unwrap_or_else(|_| {
                crate::error::raise(crate::error::ErrorKind::TypeError, "Pow takes 2 arguments")
            });
            crate::power::pow(&b, &x)
        }
        C::Equality
        | C::Unequality
        | C::StrictLessThan
        | C::LessThan
        | C::StrictGreaterThan
        | C::GreaterThan => crate::relational::new_rel_args(e.cls(), &args, None),
        cls if crate::vector::owns(cls) => crate::vector::rebuild(e, args),
        _ if e.is_a(Tag::BooleanFunction) => {
            crate::logic::boolalg::new_boolfunc(e.cls(), args, None)
        }
        _ if e.args().is_empty()
            && args.is_empty()
            && (e.is_Atom() || !e.is_a(Tag::Application)) =>
        {
            e.clone()
        }
        _ if e.is_a(Tag::GeometryEntity) => crate::geometry::entity::class(e).rebuild(e, args),
        // Tuple.__new__: Basic.__new__ of the (sympified) args
        C::Tuple | C::TupleArg => raw(e.cls(), args),
        C::ExprCondPair => crate::functions::piecewise::expr_cond_pair_args(&args),
        C::AppliedUndef if e.undef_data().is_none() => raw(C::AppliedUndef, args),
        C::AppliedUndef => {
            let u = e
                .undef_data()
                .expect("AppliedUndef has its function")
                .clone();
            crate::functions::call_undefined(&u, args)
        }
        _ if e.is_a(Tag::Application) => crate::functions::call(e.cls(), args),
        C::Lambda => {
            let [sig, body] = <[Expr; 2]>::try_from(args).unwrap_or_else(|args| {
                crate::error::raise(
                    crate::error::ErrorKind::TypeError,
                    match args.len() {
                        0 => "Lambda.__new__() missing 2 required positional arguments: 'signature' and 'expr'".to_string(),
                        1 => "Lambda.__new__() missing 1 required positional argument: 'expr'".to_string(),
                        n => format!("Lambda.__new__() takes 3 positional arguments but {} were given", n + 1),
                    },
                )
            });
            crate::functions::lambda::lambda(&sig, &body)
        }
        C::ArraySymbol
        | C::ArrayElement
        | C::ZeroArray
        | C::OneArray
        | C::ArrayTensorProduct
        | C::ArrayAdd
        | C::PermuteDims
        | C::ArrayDiagonal
        | C::ArrayElementwiseApplyFunc
        | C::ArrayContraction
        | C::Reshape => crate::arrayexpr::construct(e.cls(), &args),
        C::Derivative => match args.split_first() {
            Some((expr, vars)) => crate::derivative::derivative(expr, vars),
            None => missing_arguments(e),
        },
        C::ArrayDerivative => match args.split_first() {
            Some((expr, vars)) => {
                let options = crate::derivative::UNEVALUATED;
                crate::derivative::same_class(e, expr, vars, options)
            }
            None => missing_arguments(e),
        },
        C::Subs => match args.as_slice() {
            [expr, variables, point] => crate::subs_node::subs_node(expr, variables, point),
            _ => missing_arguments(e),
        },
        C::Integral | C::NonElementaryIntegral | C::Sum | C::Product => match args.split_first() {
            Some((f, limits)) => crate::concrete::with_limits(e.cls(), f, limits),
            None => missing_arguments(e),
        },
        C::Limit => match args.as_slice() {
            [f, z, z0] => crate::limit::limit(f, z, z0, "+"),
            [f, z, z0, dir] => crate::limit::new(f, z, z0, dir),
            _ => missing_arguments(e),
        },
        C::Order => match args.split_first() {
            Some((f, vars)) => crate::order::order(f, vars),
            None => missing_arguments(e),
        },
        // (their assumptions are read off the label)
        C::IndexedBase => match args.as_slice() {
            [label] => crate::tensor::indexed_base(label, None, &[]),
            [label, shape] if shape.is_cls(C::Tuple) => {
                crate::tensor::indexed_base(label, Some(shape.clone()), &[])
            }
            _ => missing_arguments(e),
        },
        C::Indexed => match args.split_first() {
            Some((base, indices)) => crate::tensor::indexed(base, indices.to_vec()),
            None => missing_arguments(e),
        },
        C::Idx => match args.as_slice() {
            [label] => crate::tensor::idx(label, None),
            [label, range] => crate::tensor::idx(label, Some(range)),
            _ => missing_arguments(e),
        },
        C::TensorProduct => crate::tensor::tensor_product(args, true),
        C::AccumulationBounds => {
            let [a, b] = args.as_slice() else {
                crate::error::raise(
                    crate::error::ErrorKind::TypeError,
                    "AccumulationBounds takes 2 arguments",
                )
            };
            crate::accumbounds::new(a, b)
        }
        C::Dict => crate::containers::dict(args),
        C::Quantity | C::PhysicalConstant => units::quantities::rebuild(e.cls(), args),
        C::Dimension => units::dimensions::rebuild(args),
        C::DimensionSystem => units::dimensions::rebuild_system(args),
        C::Prefix => units::prefixes::rebuild(args),
        C::FourierSeries
        | C::FiniteFormalPowerSeries
        | C::FormalPowerSeriesProduct
        | C::FormalPowerSeriesCompose
        | C::FormalPowerSeriesInverse => raw(e.cls(), args),
        C::FormalPowerSeries => crate::series::formal::from_args(args),
        C::FiniteFourierSeries => match args.as_slice() {
            [f, limits, exprs] => crate::series::fourier::finite_fourier_series(f, limits, exprs),
            _ => missing_arguments(e),
        },
        cls if e.is_a(Tag::SeqBase) => crate::series::sequences::rebuild(cls, &args),
        C::AppliedPredicate | C::AppliedBinaryRelation => {
            crate::assumptions::new_applied(e.cls(), args)
        }
        C::AppliedPermutation if args.len() == 2 => {
            crate::combinatorics::perm::applied(&args[0], &args[1], crate::ctx::evaluate())
        }
        // Basic.__new__(cls, *args)
        C::Basic => raw(C::Basic, args),
        C::UnevaluatedExpr | C::SetExpr if args.len() == 1 => raw(e.cls(), args),
        C::Poly | C::PurePoly => {
            // Poly(expr, *gens): the domain is found anew
            let p = crate::polys::poly::Poly::with_gens(&args[0], &args[1..]);
            let pure = e.cls() == C::PurePoly;
            crate::polys::poly::Poly { pure, ..p }.expr()
        }
        C::GroebnerBasis => crate::polys::groebner::GroebnerBasis::from_args(&args).expr(),
        C::AlgebraicNumber => crate::polys::algebraicnumber::from_args(&args),
        C::ComplexRootOf => crate::polys::rootoftools::RootOf::from_args(&args),
        C::RootSum => crate::polys::rootoftools::RootSum::from_args(&args),
        cls if (C::ImmutableDenseMatrix as u16..=C::ElementwiseApplyFunction as u16)
            .contains(&(cls as u16)) =>
        {
            crate::matrices::expressions::construct(e, args)
        }
        C::SetExpr if args.len() == 1 => raw(e.cls(), args),
        cls => crate::sets::new(cls, &args)
            .or_else(|| crate::stats::rv::new(cls, &args))
            .unwrap_or_else(|| not_ported(format!("{}.func(*args)", e.class_name()))),
    }
}

/// The `TypeError` of `cls.__new__` called with another number of arguments
/// than it takes.
fn missing_arguments(e: &Expr) -> ! {
    crate::error::raise(
        crate::error::ErrorKind::TypeError,
        format!(
            "{}.__new__() takes another number of arguments",
            e.class_name()
        ),
    )
}

/// The object that `New_(n, path, args, attributes)` writes: a `Basic` that
/// its args do not rebuild.
pub(crate) fn with_state(path: &str, args: Vec<Expr>, attrs: &[(String, Obj)]) -> Expr {
    let class = path.rsplit('.').next().unwrap_or_default();
    let get = |name: &str| attrs.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let unknown = || -> ! { not_ported(format!("class {class} in an encoded expression")) };
    let assumptions = || -> Vec<(Fact, bool)> {
        let Some(Obj::Dict(d)) = get("_assumptions_orig") else {
            unknown()
        };
        d.borrow()
            .iter()
            .map(|(k, v)| match (k, v) {
                (Obj::Str(k), Obj::Bool(v)) => {
                    (Fact::from_name(k).unwrap_or_else(|| unknown()), *v)
                }
                _ => unknown(),
            })
            .collect()
    };
    let poly = |o: &Obj| match o {
        Obj::Expr(e) => crate::polys::Poly::of(e).cloned(),
        _ => None,
    };
    match (path, get("name")) {
        ("sympy.physics.quantum.grover.OracleGateFunction", _) => {
            let f = get("function").unwrap_or_else(|| unknown());
            let id = crate::parsing::pyrun::class_nodes::keep(f);
            Expr::make(C::OracleGateFunction, Data::Function(id), args)
        }
        ("sympy.polys.rootoftools.RootSum", _) => {
            let (Some(p), Some(Obj::Expr(fun)), Some(Obj::Bool(auto))) =
                (get("poly").and_then(poly), get("fun"), get("auto"))
            else {
                unknown()
            };
            crate::polys::rootoftools::RootSum {
                poly: p,
                fun: fun.clone(),
                auto: *auto,
            }
            .expr()
        }
        ("sympy.polys.rootoftools.ComplexRootOf", _) => {
            let (Some(p), Some(Obj::Int(i))) = (get("poly").and_then(poly), get("index")) else {
                unknown()
            };
            crate::polys::rootoftools::RootOf {
                poly: p,
                index: i.as_usize().unwrap_or_else(|| unknown()),
            }
            .expr()
        }
        ("sympy.core.numbers.AlgebraicNumber", _) => {
            let (Some(Obj::Dmp(rep)), Some(minpoly)) = (get("rep"), get("minpoly").and_then(poly))
            else {
                unknown()
            };
            let own = get("_own_minpoly").and_then(poly);
            let a = crate::polys::algebraicnumber::AlgebraicNumber {
                rep: (**rep).clone(),
                minpoly,
                own_minpoly: own.map_or_else(Default::default, Into::into),
            };
            crate::polys::algebraicnumber::with_args(a, args)
        }
        ("sympy.polys.polytools.GroebnerBasis", _) => {
            let opt = get("_options").and_then(crate::polys::options::Options::of);
            let (Some(Obj::Tuple(basis)), Some(opt)) = (get("_basis"), opt) else {
                unknown()
            };
            let basis: Option<Vec<_>> = basis.iter().map(poly).collect();
            crate::polys::groebner::GroebnerBasis {
                basis: basis.unwrap_or_else(|| unknown()),
                opt,
            }
            .expr()
        }
        ("sympy.physics.vector.frame.CoordinateSym", Some(Obj::Str(name))) if args.is_empty() => {
            let Some(Obj::Tuple(id)) = get("_id") else {
                unknown()
            };
            let (Obj::Inst(frame), Obj::Int(index)) = (&id[0], &id[1]) else {
                unknown()
            };
            let extra = SymbolExtra::Coordinate {
                frame: referred(frame),
                index: index.as_i64().unwrap_or_else(|| unknown()),
            };
            symbol_subclass(C::CoordinateSym, name, &assumptions(), extra)
        }
        ("sympy.physics.paulialgebra.Pauli", Some(Obj::Str(name))) if args.is_empty() => {
            let (Some(Obj::Int(i)), Some(Obj::Str(label))) = (get("i"), get("label")) else {
                unknown()
            };
            let extra = SymbolExtra::Pauli {
                i: i.as_i64().unwrap_or_else(|| unknown()),
                label: std::sync::Arc::from(&**label),
            };
            let e = symbol_subclass(C::Pauli, name, &assumptions(), extra);
            crate::physics::paulialgebra::remember(&e);
            e
        }
        // (`elements` follow from the args)
        ("sympy.core.containers.Dict", _) => {
            let Some(Obj::Dict(d)) = get("_dict") else {
                unknown()
            };
            let pair = |(k, v): &(Obj, Obj)| match (k, v) {
                (Obj::Expr(k), Obj::Expr(v)) => {
                    crate::containers::tuple(vec![k.clone(), v.clone()])
                }
                _ => unknown(),
            };
            let items = d.borrow().iter().map(pair).collect();
            crate::containers::dict_in_order(args, items)
        }
        _ => {
            let Some(cls) = crate::testing::class_by_path(path) else {
                unknown()
            };
            if !crate::generated::CLASSES[cls as usize].area {
                // `is_commutative`, a slot of these
                let e = match cls {
                    C::Add | C::Mul => assoc_from_args(cls, args, None),
                    C::Pow => raw(cls, args),
                    // `nargs` of an applied function, which its class gives
                    _ if attrs.iter().all(|(k, _)| k == "nargs")
                        && crate::generated::CLASSES[cls as usize]
                            .mro
                            .contains(&"sympy.core.function.Application") =>
                    {
                        return raw(cls, args);
                    }
                    _ => unknown(),
                };
                let plain = attrs.iter().all(|(k, v)| {
                    k == "is_commutative"
                        && matches!(v, Obj::Bool(b) if e.is_commutative() == Some(*b))
                });
                return if plain { e } else { unknown() };
            }
            let slots = attrs
                .iter()
                .map(|(k, v)| (crate::py::intern(k), AttrValue::from_obj(v)))
                .collect();
            let e = Expr::make_with_attrs(cls, args, slots);
            if cls == C::DimensionSystem {
                units::dimensions::remember_maps(&e, get);
            }
            e
        }
    }
}
