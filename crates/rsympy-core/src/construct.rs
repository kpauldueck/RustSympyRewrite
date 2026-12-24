//! `expr.func(*args)`: rebuilding a node of the same class.

use crate::assume::fuzzy_and;
use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::facts::{Fact, Kb};
use crate::generated::{ClassId as C, Tag};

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
        _ if crate::tensor::tensor::owns(cls) => crate::tensor::tensor::raw(cls, args),
        C::Subs => crate::subs_node::raw(args),
        C::Quaternion => crate::algebras::quaternion::raw(args),
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            crate::matrices::expressions::explicit_from_args(cls, &args)
                .unwrap_or_else(|| not_ported("a matrix with these args"))
        }
        C::WildFunction => crate::functions::application::wild_function_raw(args),
        // `is_commutative` is the first arg's: set by AddWithLimits.__new__,
        // and a property of ExprCondPair.
        C::ExprCondPair | C::Integral | C::Sum | C::Product if !args.is_empty() => {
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
        // those of sympy.diffgeom.rn have attributes
        _ if crate::diffgeom::is_own(cls) => Expr::make_with_attrs(cls, args, vec![]),
        _ => Expr::make(cls, Data::None, args),
    }
}

/// `e.func(*args)`.
pub fn rebuild(e: &Expr, args: Vec<Expr>) -> Expr {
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
        _ if e.is_a(Tag::CodegenAST) => crate::codegen::ast::rebuild(e, args),
        _ if e.is_a(Tag::BooleanFunction) => {
            crate::logic::boolalg::new_boolfunc(e.cls(), args, None)
        }
        _ if e.args().is_empty()
            && args.is_empty()
            && (e.is_Atom() || !e.is_a(Tag::Application)) =>
        {
            e.clone()
        }
        // Tuple.__new__: Basic.__new__ of the (sympified) args
        C::Tuple | C::TupleArg => raw(e.cls(), args),
        C::ExprCondPair => crate::functions::piecewise::expr_cond_pair_args(&args),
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
        C::Derivative | C::ArrayDerivative => match args.split_first() {
            Some((expr, vars)) => {
                crate::derivative::construct(e.cls(), expr, vars, crate::derivative::UNEVALUATED)
            }
            None => missing_arguments(e),
        },
        C::Subs => match args.as_slice() {
            [expr, variables, point] => crate::subs_node::subs_node(expr, variables, point),
            _ => missing_arguments(e),
        },
        C::Integral | C::Sum | C::Product => match args.split_first() {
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
        C::IndexedBase => match args.as_slice() {
            [label] => crate::tensor::indexed::indexed_base_with(label, Default::default()),
            [label, shape] if shape.is_cls(C::Tuple) => crate::tensor::indexed::indexed_base_with(
                label,
                crate::tensor::indexed::Options {
                    shape: Some(shape.args().to_vec()),
                    ..Default::default()
                },
            ),
            [_, _] => not_ported("IndexedBase with this shape"),
            _ => missing_arguments(e),
        },
        C::Indexed => match args.split_first() {
            Some((base, indices)) => crate::tensor::indexed::indexed(base, indices),
            None => missing_arguments(e),
        },
        C::Idx => match args.as_slice() {
            [label] => crate::tensor::indexed::idx(label, None),
            [label, range] => crate::tensor::indexed::idx(label, Some(range)),
            _ => missing_arguments(e),
        },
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
        C::Quaternion => crate::algebras::quaternion::from_args(args),
        _ if e.info().path.starts_with("sympy.diffgeom.") => {
            crate::diffgeom::rebuild(e.cls(), args)
        }
        C::ImmutableDenseNDimArray | C::ImmutableSparseNDimArray => {
            crate::tensor::array::rebuild(e.cls(), &args)
        }
        C::ArrayComprehension => crate::tensor::array::comprehension::rebuild(&args),
        C::ArraySymbol
        | C::ArrayElement
        | C::ZeroArray
        | C::OneArray
        | C::ArrayTensorProduct
        | C::ArrayAdd
        | C::PermuteDims
        | C::ArrayDiagonal
        | C::ArrayContraction
        | C::ArrayElementwiseApplyFunc
        | C::Reshape => crate::tensor::array::expressions::rebuild(e.cls(), &args),
        C::TensorProduct => {
            let args: Vec<_> = args
                .into_iter()
                .map(crate::parsing::pyobj::Obj::Expr)
                .collect();
            crate::tensor::functions::tensor_product(&args, crate::ctx::evaluate())
        }
        cls if crate::tensor::tensor::owns(cls) => crate::tensor::tensor::construct(cls, &args),
        C::AppliedPredicate | C::AppliedBinaryRelation => {
            crate::assumptions::new_applied(e.cls(), args)
        }
        C::AppliedPermutation if args.len() == 2 => {
            crate::combinatorics::perm::applied(&args[0], &args[1], crate::ctx::evaluate())
        }
        // Basic.__new__(cls, *args)
        C::Basic => raw(C::Basic, args),
        C::UnevaluatedExpr if args.len() == 1 => raw(e.cls(), args),
        C::Poly | C::PurePoly => {
            // Poly(expr, *gens): the domain is found anew
            let p = crate::polys::poly::Poly::with_gens(&args[0], &args[1..]);
            let pure = e.cls() == C::PurePoly;
            crate::polys::poly::Poly { pure, ..p }.expr()
        }
        cls if (C::ImmutableDenseMatrix as u16..=C::ElementwiseApplyFunction as u16)
            .contains(&(cls as u16)) =>
        {
            crate::matrices::expressions::construct(e, args)
        }
        cls => crate::sets::new(cls, &args)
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
