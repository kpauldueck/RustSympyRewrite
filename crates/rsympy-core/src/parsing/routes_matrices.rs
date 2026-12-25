//! The routes of `sympy.matrices.expressions`: its classes and functions by
//! name, and the attributes, methods and items of a matrix expression.
//! (Explicit matrices are [`super::matobj`]'s.)

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::kind::{self, Kind};
use crate::matrices::expressions::{
    self as mex, blockmatrix, hadamard, kronecker, others, special,
};
use crate::matrices::{Mat, MatClass, operators};
use crate::numbers::s;

use super::calls;
use super::eval::{Args, index, sympify_expr, sympify_strict, type_error};
use super::matobj;
use super::pyobj::Obj;

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn required(o: Option<Obj>) -> Expr {
    sympify_expr(&o.expect("a required argument"))
}

/// `_sympify(arg)`.
fn strict(o: Option<Obj>) -> Expr {
    sympify_strict(&o.expect("a required argument"))
}

fn exprs(args: &Args) -> Vec<Expr> {
    args.pos.iter().map(sympify_expr).collect()
}

/// A function given as a `Lambda`, or a function class to be made one.
fn function(o: &Obj, names: &[&str]) -> Expr {
    if let Obj::Expr(e) = o
        && e.is_cls(C::Lambda)
    {
        return e.clone();
    }
    if !o.callable() {
        raise(
            ErrorKind::ValueError,
            "should be compatible with SymPy function classes.",
        );
    }
    let vars: Vec<Expr> = names
        .iter()
        .map(|n| crate::symbol::dummy(Some(n), &[]))
        .collect();
    let at = vars.iter().cloned().map(Obj::Expr).collect();
    let body = sympify_expr(&super::eval::call(o, at, vec![]));
    let signature = if vars.len() == 1 {
        vars[0].clone()
    } else {
        crate::containers::tuple(vars)
    };
    crate::functions::lambda::lambda(&signature, &body)
}

/// The rows of `BlockMatrix(arg)`.
fn block_matrix(arg: &Obj) -> Expr {
    if let Some(m) = matobj::matrix(arg) {
        return blockmatrix::block_matrix(&m);
    }
    let invalid = || -> ! {
        raise(
            ErrorKind::ValueError,
            "expecting a sequence of 1 or more rows containing Matrices.",
        )
    };
    let Some(rows) = matobj::sequence(arg) else {
        invalid();
    };
    let mat = |o: &Obj| match o {
        Obj::Expr(e) => mex::is_matrix(e),
        o => matobj::is_matrix(o),
    };
    let count = rows.iter().filter(|r| mat(r)).count();
    if rows.is_empty() || count != 0 && count != rows.len() {
        invalid();
    }
    let all = |v: Vec<Obj>| -> Vec<Expr> { v.iter().map(sympify_expr).collect() };
    if count != 0 {
        return blockmatrix::from_rows(vec![all(rows)]);
    }
    let v = rows
        .iter()
        .map(|r| all(matobj::sequence(r).unwrap_or_else(|| type_error("object has no len()"))))
        .collect::<Vec<_>>();
    if v.iter().flatten().any(|e| !mex::is_matrix(e)) {
        raise(ErrorKind::AttributeError, "rows");
    }
    blockmatrix::from_rows(v)
}

/// The functions of `sympy.matrices.expressions` that rewrite one
/// expression, and other helpers. They take whatever has what they look at.
fn rule(path: &str, args: &mut Args) -> Option<Obj> {
    use blockmatrix as block;
    use mex::{matadd, matmul};
    let of_matmul = |f: fn(&Expr) -> Expr| -> Rule { Rule::MatMul(f) };
    let rule = match path {
        "blockmatrix.bc_block_plus_ident" => Rule::Any(block::bc_block_plus_ident),
        "blockmatrix.bc_dist" => Rule::Mmul(block::bc_dist),
        "blockmatrix.bc_inverse" => Rule::Wrapper(block::bc_inverse),
        "blockmatrix.bc_matadd" => Rule::Any(block::bc_matadd),
        "blockmatrix.bc_matmul" => Rule::Power(block::bc_matmul),
        "blockmatrix.bc_transpose" => Rule::Wrapper(block::bc_transpose),
        "blockmatrix.bc_unpack" => Rule::Block(block::bc_unpack),
        "blockmatrix.block_collapse" => Rule::Whatever(block::block_collapse),
        "blockmatrix.blockinverse_1x1" => Rule::Wrapper(block::blockinverse_1x1),
        "blockmatrix.blockinverse_2x2" => Rule::Wrapper(block::blockinverse_2x2),
        "blockmatrix.deblock" => Rule::Whatever(block::deblock),
        "blockmatrix.reblock_2x2" => Rule::Whatever(block::reblock_2x2),
        "kronecker.explicit_kronecker_product" => Rule::Any(kronecker::explicit_kronecker_product),
        "kronecker.extract_commutative" => Rule::Any(kronecker::extract_commutative),
        "kronecker.kronecker_mat_add" => Rule::Any(kronecker::mat_add_rule),
        "kronecker.kronecker_mat_mul" => of_matmul(kronecker::mat_mul_rule),
        "kronecker.kronecker_mat_pow" => Rule::Base(kronecker::mat_pow_rule),
        "matadd.merge_explicit" => Rule::Any(matadd::merge_explicit),
        "matmul.any_zeros" => Rule::Any(matmul::any_zeros),
        "matmul.combine_one_matrices" => of_matmul(matmul::combine_one_matrices),
        "matmul.combine_permutations" => Rule::Any(matmul::combine_permutations),
        "matmul.combine_powers" => of_matmul(matmul::combine_powers),
        "matmul.distribute_monom" => Rule::Any(matmul::distribute_monom),
        "matmul.factor_in_front" => of_matmul(matmul::factor_in_front),
        "matmul.merge_explicit" => Rule::Any(matmul::merge_explicit),
        "matmul.remove_ids" => Rule::Mmul(matmul::remove_ids),
        _ => return helper(path, args),
    };
    let [e] = args.bind(["expr"], 1);
    let o = e.expect("required");
    let (Obj::Expr(e), f) = (&o, rule.function()) else {
        // (anything but an expression is returned as it is)
        return match rule {
            Rule::Whatever(_) if !matches!(o, Obj::Matrix(_)) || path.ends_with("block") => Some(o),
            Rule::Whatever(_) if path.ends_with("2x2") => Some(o),
            _ => None,
        };
    };
    let missing = |name: &str| -> ! {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        )
    };
    match rule {
        Rule::MatMul(_) if !e.is_cls(C::MatMul) => missing("as_coeff_matrices"),
        Rule::Mmul(_) if !mex::is_matrix(e) => missing("as_coeff_mmul"),
        Rule::Power(_) if !e.is_cls(C::MatMul) && !mex::is_matpow(e) => {
            missing("as_coeff_matrices")
        }
        Rule::Block(_) if !mex::is_block(e) => missing("blockshape"),
        Rule::Wrapper(_)
            if !matches!(e.cls(), C::MatInverse | C::MatTranspose | C::MatAdjoint)
                && e.args().len() != 1 =>
        {
            missing("arg")
        }
        Rule::Base(_) if !mex::is_matpow(e) && !e.is_Pow() && !e.is_cls(C::HadamardPower) => {
            missing("base")
        }
        _ => {}
    }
    Some(expr(f(e)))
}

/// What a function that rewrites an expression looks at.
enum Rule {
    /// The class of the object: others are given back.
    Whatever(fn(&Expr) -> Expr),
    /// `expr.args`.
    Any(fn(&Expr) -> Expr),
    /// `expr.as_coeff_matrices()`.
    MatMul(fn(&Expr) -> Expr),
    /// `expr.as_coeff_mmul()`.
    Mmul(fn(&Expr) -> Expr),
    /// The same for what is no `MatPow`.
    Power(fn(&Expr) -> Expr),
    /// `expr.blockshape`.
    Block(fn(&Expr) -> Expr),
    /// `expr.arg`.
    Wrapper(fn(&Expr) -> Expr),
    /// `expr.base`.
    Base(fn(&Expr) -> Expr),
}

impl Rule {
    fn function(&self) -> fn(&Expr) -> Expr {
        match self {
            Rule::Whatever(f)
            | Rule::Any(f)
            | Rule::MatMul(f)
            | Rule::Mmul(f)
            | Rule::Power(f)
            | Rule::Block(f)
            | Rule::Wrapper(f)
            | Rule::Base(f) => *f,
        }
    }
}

/// The other functions of the same modules.
fn helper(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path {
        "_shape.validate_matadd_integer" => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                raise(ErrorKind::ValueError, "not enough values to unpack");
            }
            mex::matadd::validate(&exprs(args));
            Obj::None
        }
        "_shape.validate_matmul_integer" => {
            args.no_more_keywords();
            mex::matmul::validate(&exprs(args));
            Obj::None
        }
        "kronecker.validate" => {
            args.no_more_keywords();
            if !exprs(args).iter().all(mex::is_matrix) {
                type_error("Mix of Matrix and Scalar symbols");
            }
            Obj::None
        }
        "matadd.combine" => {
            let [count, mat] = args.bind(["cnt", "mat"], 2);
            let (count, mat) = (count.expect("required"), mat.expect("required"));
            match super::eval::py_eq(&count, &Obj::Int(1.into())) {
                true => mat,
                false => super::eval::binop(super::ast::Kind::Mult, &count, &mat),
            }
        }
        "matexpr.matrix_symbols" => {
            let [e] = args.bind(["expr"], 1);
            let found = required(e).free_symbols();
            Obj::list(found.into_iter().filter(mex::is_matrix).map(expr).collect())
        }
        "matmul.newmul" => {
            args.no_more_keywords();
            let mut v = exprs(args);
            match v.first() {
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
                Some(one) if one.is_cls(C::One) => {
                    v.remove(0);
                }
                _ => {}
            }
            expr(crate::construct::raw(C::MatMul, v))
        }
        _ if let Some(f) = path
            .rsplit('.')
            .next()
            .and_then(crate::assumptions::refine::handler) =>
        {
            let [e, assumptions] = args.bind(["expr", "assumptions"], 2);
            let (e, assumptions) = (required(e), required(assumptions));
            if e.args().is_empty() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            expr(f(&e, &assumptions).unwrap_or(e))
        }
        _ => return None,
    })
}

/// The functions and classes of `sympy.matrices.expressions`; gives the
/// arguments back if `target` is none of them.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(path) = target.strip_prefix("sympy.matrices.expressions.") else {
        return Err(args);
    };
    if let Some(v) = rule(path, &mut args) {
        return Ok(v);
    }
    let name = path.rsplit('.').next().expect("a name");
    Ok(expr(match name {
        "MatrixSymbol" => {
            let [n, r, c] = args.bind(["name", "n", "m"], 3);
            let (r, c) = (strict(r), strict(c));
            let n = match n.expect("a name") {
                Obj::Str(t) => Expr::make(C::Str, Data::Str((&*t).into()), vec![]),
                o => sympify_strict(&o),
            };
            others::matrix_symbol(&n, &r, &c)
        }
        "MatrixElement" => {
            let [n, r, c] = args.bind(["name", "n", "m"], 3);
            let (r, c) = (strict(r), strict(c));
            match n.expect("a name") {
                // (the only name whose kind it does not ask)
                Obj::Str(t) => {
                    crate::construct::raw(C::MatrixElement, vec![crate::symbol::symbol(&t), r, c])
                }
                o => mex::matrix_element(&sympify_strict(&o), &r, &c),
            }
        }
        "MatAdd" | "MatMul" | "HadamardProduct" => {
            let evaluate = args.take("evaluate").is_some_and(|v| v.truthy());
            // (deprecated)
            let check = args.take("check").filter(|v| !matches!(v, Obj::None));
            if check.is_some() {
                crate::ctx::warn_deprecated();
            }
            let check = !matches!(check, Some(Obj::Bool(false)));
            args.no_more_keywords();
            let v = exprs(&args);
            if !check && name != "HadamardProduct" {
                not_ported(format!("{name} with check=False"));
            }
            match name {
                "MatAdd" => {
                    let e = mex::mat_add(v);
                    if evaluate {
                        mex::matadd::canonicalize(&e)
                    } else {
                        e
                    }
                }
                "MatMul" => {
                    let e = mex::mat_mul(v);
                    if evaluate {
                        mex::matmul::canonicalize(&e)
                    } else {
                        e
                    }
                }
                _ => {
                    let e = hadamard::hadamard_product_checked(v, check);
                    if evaluate { e.doit(&mex::shallow()) } else { e }
                }
            }
        }
        "MatPow" => {
            let evaluate = args.take("evaluate").is_some_and(|v| v.truthy());
            let [b, x] = args.bind(["base", "exp"], 2);
            let e = mex::mat_pow(&required(b), &required(x));
            if evaluate { e.doit(&mex::shallow()) } else { e }
        }
        "OneMatrix" => {
            let [m, n, evaluate] = args.bind(["m", "n", "evaluate"], 2);
            special::one_matrix(
                vec![required(m), required(n)],
                evaluate.is_some_and(|v| v.truthy()),
            )
        }
        "BlockMatrix" => {
            let [a] = args.pos.as_slice() else {
                raise(
                    ErrorKind::ValueError,
                    "expecting a sequence of 1 or more rows containing Matrices.",
                );
            };
            block_matrix(a)
        }
        "KroneckerProduct" => {
            if args.take("check").is_some_and(|v| !v.truthy()) {
                not_ported("KroneckerProduct with check=False");
            }
            kronecker::kronecker_product_new(exprs(&args))
        }
        "FunctionMatrix" => {
            let [r, c, f] = args.bind(["rows", "cols", "lamda"], 3);
            let (r, c) = (required(r), required(c));
            mex::check_dim(&r);
            mex::check_dim(&c);
            let f = f.expect("a function");
            let f = match &f {
                // (sympify does not take a Python function)
                Obj::Lambda(_) | Obj::Str(_) => sympify_expr(&f),
                f => function(f, &["i", "j"]),
            };
            others::function_matrix(&r, &c, &f)
        }
        "ElementwiseApplyFunction" => {
            let [f, e] = args.bind(["function", "expr"], 2);
            applyfunc(&f.expect("a function"), &required(e))
        }
        "MatrixSlice" => {
            let [m, r, c] = args.bind(["parent", "rowslice", "colslice"], 3);
            let m = required(m);
            let (rows, cols) = mex::shape(&m);
            let r = slice_key(&r.expect("a key"), &rows);
            let c = slice_key(&c.expect("a key"), &cols);
            others::matrix_slice(&m, r, c)
        }
        "Transpose" | "Adjoint" | "Inverse" | "Trace" | "Determinant" | "Permanent"
        | "Identity" | "GenericIdentity" | "GenericZeroMatrix" | "ZeroMatrix" | "HadamardPower"
        | "BlockDiagMatrix" | "DiagonalMatrix" | "DiagonalOf" | "DiagMatrix" | "DotProduct"
        | "MatrixSet" | "PermutationMatrix" | "CompanionMatrix" | "DFT" | "IDFT" | "LofLU"
        | "UofLU" | "LofCholesky" | "UofCholesky" | "QofQR" | "RofQR" | "EigenVectors"
        | "EigenValues" | "UofSVD" | "SofSVD" | "VofSVD" => {
            if name == "MatrixSet" {
                let [n, m, set] = args.bind(["n", "m", "set"], 3);
                let set = match set.expect("a set") {
                    Obj::Set(v) => {
                        crate::sets::finite_set_with(v.iter().map(sympify_strict).collect(), true)
                    }
                    o => strict(Some(o)),
                };
                return Ok(expr(others::matrix_set(&strict(n), &strict(m), &set)));
            }
            if !args.kw.is_empty() {
                not_ported(format!("{name} with keywords"));
            }
            let cls = crate::testing::class_by_name(name).expect("a class");
            mex::try_construct(cls, exprs(&args))
                .unwrap_or_else(|| not_ported(format!("the class {target}")))
        }
        "Factorization" => {
            args.no_more_keywords();
            crate::construct::raw(C::Factorization, exprs(&args))
        }
        "MatrixPermute" => {
            let [mat, perm, axis] = args.bind(["mat", "perm", "axis"], 2);
            let axis = axis.unwrap_or(Obj::Int(0.into()));
            let v = vec![required(mat), required(perm), sympify_expr(&axis)];
            mex::try_construct(C::MatrixPermute, v).expect("a class")
        }
        "lu" | "qr" | "eig" | "svd" => {
            let [e] = args.bind(["expr"], 1);
            let v = mex::named::factors(name, &required(e)).expect("one of them");
            return Ok(Obj::tuple(v.into_iter().map(expr).collect()));
        }
        "transpose" | "trace" | "det" | "per" | "block_collapse" | "deblock"
        | "combine_kronecker" | "diagonalize_vector" => {
            let [e] = args.bind(["expr"], 1);
            if name == "block_collapse"
                && let Some(m @ Obj::Matrix(_)) = &e
            {
                return Ok(super::matobj::method(m, "doit", vec![], vec![]));
            }
            let e = required(e);
            match name {
                "transpose" => mex::transpose(&e),
                "trace" => mex::trace(&e),
                "det" => mex::det(&e),
                "per" => mex::doit(&others::permanent(&e)),
                "deblock" => blockmatrix::deblock(&e),
                "diagonalize_vector" => mex::doit(&others::diag_matrix(&e)),
                "combine_kronecker" => kronecker::combine_kronecker(&e),
                _ => blockmatrix::block_collapse(&e),
            }
        }
        "hadamard_product" | "kronecker_product" => {
            args.no_more_keywords();
            if let [one] = args.pos.as_slice() {
                return Ok(one.clone());
            }
            let v = exprs(&args);
            if name == "hadamard_product" {
                hadamard::hadamard_product(v)
            } else {
                kronecker::kronecker_product(v)
            }
        }
        "matrix_kronecker_product" => {
            let m: Option<Vec<Mat>> = args.pos.iter().map(matobj::matrix).collect();
            let m = m.unwrap_or_else(|| type_error("Sequence of Matrices expected"));
            if m.is_empty() {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            return Ok(matobj::wrap(kronecker::matrix_kronecker_product(&m)));
        }
        "hadamard_power" => {
            let [b, x] = args.bind(["base", "exp"], 2);
            hadamard::hadamard_power(&required(b), &required(x))
        }
        "blockcut" => {
            let [e, r, c] = args.bind(["expr", "rowsizes", "colsizes"], 3);
            let e = required(e);
            let bounds = |o: Option<Obj>| {
                let v = matobj::sequence(&o.expect("the sizes"))
                    .unwrap_or_else(|| type_error("the sizes are not iterable"));
                let mut low = s::zero();
                v.iter()
                    .map(|n| {
                        let high = crate::ops::add(&low, &sympify_expr(n));
                        [
                            Some(std::mem::replace(&mut low, high.clone())),
                            Some(high),
                            None,
                        ]
                    })
                    .collect::<Vec<others::Key>>()
            };
            let (r, c) = (bounds(r), bounds(c));
            let one =
                |r: &others::Key, c: &others::Key| others::matrix_slice(&e, r.clone(), c.clone());
            blockmatrix::from_rows(
                r.iter()
                    .map(|r| c.iter().map(|c| one(r, c)).collect())
                    .collect(),
            )
        }
        _ => return Err(args),
    }))
}

/// `ElementwiseApplyFunction(f, e)`.
fn applyfunc(f: &Obj, e: &Expr) -> Expr {
    if mex::is_matrix(e) && mex::shape(e) == (s::one(), s::one()) {
        // ret = function(expr)
        let r = super::eval::call(f, vec![Obj::Expr(e.clone())], vec![]);
        if let Obj::Expr(r) = r
            && mex::is_matrix(&r)
        {
            return r;
        }
    }
    others::elementwise(&function(f, &["d"]), e)
}

/// A key of `M[row, col]` as `MatrixSlice` takes it.
fn slice_key(o: &Obj, size: &Expr) -> others::Key {
    let part = |o: &Obj| match o {
        Obj::None => None,
        o => Some(sympify_expr(o)),
    };
    match o {
        Obj::Slice(t) => [part(&t.0), part(&t.1), part(&t.2)],
        o => match matobj::sequence(o) {
            Some(v) => match v.as_slice() {
                [a, b] => [part(a), part(b), None],
                [a, b, c] => [part(a), part(b), part(c)],
                _ => raise(ErrorKind::ValueError, "not three values to unpack"),
            },
            None => others::index_key(&sympify_expr(o), size),
        },
    }
}

/// `e[key]` of a matrix expression.
pub(crate) fn subscript(e: &Expr, key: &Obj) -> Obj {
    let slices = |k: &Obj| matches!(k, Obj::Slice(_));
    let sliced = slices(key) || matches!(key, Obj::Tuple(t) if t.iter().any(slices));
    let (rows, cols) = if e.is_cls(C::DiagonalOf) && !sliced {
        // (its shape can be (None, 1), and indexing does not look at None)
        (crate::numbers::s::zero(), crate::numbers::s::one())
    } else {
        mex::shape(e)
    };
    let all = || Obj::Slice(Rc::new((Obj::Int(0.into()), Obj::None, Obj::Int(1.into()))));
    let slice = |i: &Obj, j: &Obj| {
        expr(others::matrix_slice(
            e,
            slice_key(i, &rows),
            slice_key(j, &cols),
        ))
    };
    match key {
        Obj::Slice(_) => slice(key, &all()),
        Obj::Tuple(t) if t.len() == 2 => {
            if t.iter().any(|k| matches!(k, Obj::Slice(_))) {
                return slice(&t[0], &t[1]);
            }
            expr(mex::getitem(e, &sympify_expr(&t[0]), &sympify_expr(&t[1])))
        }
        k => {
            let n = match k {
                Obj::Bool(_) => None,
                Obj::Expr(k) if !k.is_Integer() => None,
                k => index(k),
            };
            let Some(n) = n else {
                raise(ErrorKind::IndexError, "Invalid index, wanted [i,j]");
            };
            if e.is_cls(C::DiagonalOf) {
                return expr(mex::getitem(
                    e,
                    &Expr::integer(n),
                    &crate::numbers::s::zero(),
                ));
            }
            if !cols.is_Integer() {
                raise(
                    ErrorKind::IndexError,
                    "Single indexing is only supported when the number of columns is known.",
                );
            }
            let n = Expr::integer(n);
            expr(mex::getitem(
                e,
                &crate::ops::floordiv(&n, &cols),
                &crate::ops::rem(&n, &cols),
            ))
        }
    }
}

const METHODS: [&str; 43] = [
    "_blockadd",
    "_blockmul",
    "LDUdecomposition",
    "LUdecomposition",
    "UDLdecomposition",
    "_entry",
    "adjoint",
    "applyfunc",
    "args_cnc",
    "as_coeff_Mul",
    "as_coeff_matrices",
    "as_coeff_mmul",
    "as_explicit",
    "as_mutable",
    "as_real_imag",
    "canonicalize",
    "conjugate",
    "could_extract_minus_sign",
    "det",
    "diff",
    "doit",
    "equals",
    "get_diag_blocks",
    "has",
    "has_matching_shape",
    "inv",
    "inverse",
    "is_diagonal",
    "schur",
    "structurally_equal",
    "transpose",
    "valid_index",
    "_check_dim",
    "_entry",
    "_eval_adjoint",
    "_eval_conjugate",
    "_eval_determinant",
    "_eval_inverse",
    "_eval_trace",
    "_eval_transpose",
    "_is_shape_symbolic",
    "_normalize",
    "args_cnc",
];

fn is_ours(e: &Expr) -> bool {
    operators::is_symbolic(e)
        || matches!(
            e.cls(),
            C::MatTrace
                | C::MatDeterminant
                | C::MatPermanent
                | C::MatrixElement
                | C::MatrixSet
                | C::DotProduct
        )
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

fn size(e: Expr) -> Obj {
    Obj::Expr(e)
}

/// `(e.rows, e.cols)`.
pub(crate) fn dims(e: &Expr) -> (Obj, Obj) {
    let (r, c) = mex::shape(e);
    let (a, b) = mex::int_shape(e);
    let dim = |e: Expr, int: bool| match e.as_int() {
        Some(i) if int => Obj::Int(i.clone()),
        _ => Obj::Expr(e),
    };
    (dim(r, a), dim(c, b))
}

/// `other in MatrixSet(...)`.
pub(super) fn contained(set: &Expr, other: &Obj) -> bool {
    let shape = match other {
        Obj::Expr(m) if operators::is_symbolic(m) => mex::shape(m),
        o => match super::matobj::matrix(o) {
            // (ImmutableDenseMatrix is a MatrixExpr, and `in` sympifies)
            Some(m) => (
                Expr::integer(m.rows() as i64),
                Expr::integer(m.cols() as i64),
            ),
            None => {
                sympify_strict(o);
                raise(ErrorKind::TypeError, "should be an instance of MatrixExpr")
            }
        },
    };
    let unknown = || -> ! {
        raise(ErrorKind::TypeError, "did not evaluate to a bool: None");
    };
    let own = [set.arg(0), set.arg(1)];
    if [&shape.0, &shape.1] != own {
        if own
            .into_iter()
            .chain([&shape.0, &shape.1])
            .any(|n| n.is_Symbol())
        {
            unknown();
        }
        return false;
    }
    let mut all = Some(true);
    for x in super::dispatch::iterate(other) {
        let x = crate::sets::contains(set.arg(2), &sympify_expr(&x));
        if x.is_cls(C::BooleanFalse) {
            return false;
        }
        if !x.is_cls(C::BooleanTrue) {
            all = None;
        }
    }
    all.unwrap_or_else(|| unknown())
}

/// `MatAdd.identity`, `MatMul.identity` and `Mul._kind_dispatcher`.
pub(super) fn class_attribute(target: &str, name: &str) -> Option<Obj> {
    let cls = match (target, name) {
        ("sympy.matrices.expressions.matadd.MatAdd", "identity") => C::GenericZeroMatrix,
        ("sympy.matrices.expressions.matmul.MatMul", "identity") => C::GenericIdentity,
        _ => return super::objects::kind_dispatcher(target, name),
    };
    mex::try_construct(cls, vec![]).map(expr)
}

/// `e.name`, or `None` where the ordinary rules apply.
pub(crate) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !is_ours(e) {
        return None;
    }
    if METHODS.contains(&name) && operators::is_symbolic(e)
        || matches!(name, "_normalize" | "as_explicit") && e.is_cls(C::MatTrace)
    {
        calls::check_attribute(e, name);
        return Some(Obj::Method(Rc::new((expr(e.clone()), name.to_string()))));
    }
    let arg = |i: usize| Some(expr(e.arg(i).clone()));
    let tuple = |v: Vec<Obj>| Some(Obj::tuple(v));
    let matrix = operators::is_symbolic(e);
    match (e.cls(), name) {
        (_, "T") if matrix => Some(expr(mex::transpose_method(e))),
        (_, "I") if matrix => Some(expr(mex::inverse(e))),
        (C::MatrixSet, "shape") => tuple(vec![size(e.arg(0).clone()), size(e.arg(1).clone())]),
        (C::DiagonalOf, "shape" | "rows") if mex::diagonal_length(e.arg(0)).is_none() => match name
        {
            "rows" => Some(Obj::None),
            _ => tuple(vec![Obj::None, size(s::one())]),
        },
        (_, "shape") if matrix => {
            let (r, c) = dims(e);
            tuple(vec![r, c])
        }
        (_, "rows") if matrix => Some(dims(e).0),
        (_, "cols") if matrix => Some(dims(e).1),
        (_, "is_square") if matrix => Some(fuzzy(mex::is_square(e))),
        (_, "is_Identity") if matrix => Some(fuzzy(mex::is_identity(e))),
        (_, "is_ZeroMatrix") if matrix => Some(Obj::Bool(mex::is_zero_matrix(e))),
        (_, "is_Matrix" | "is_MatrixExpr") => Some(Obj::Bool(matrix)),
        (_, "is_commutative") => Some(fuzzy(e.is_commutative())),
        (c, "arg") if mex::named::is_factorization(c) => arg(0),
        (c, "predicates") => mex::named::factor_predicate(c)
            .and_then(|p| tuple(vec![expr(crate::assumptions::predicate(p))])),
        (C::DotProduct, "is_scalar") => Some(Obj::Bool(true)),
        (_, "is_scalar") if matrix => Some(Obj::Bool(false)),
        (C::MatrixSymbol, "name") => Some(Obj::str(&mex::name(e))),
        (C::MatrixSymbol, "free_symbols") => Some(Obj::Set(Rc::new(vec![expr(e.clone())]))),
        (
            C::MatTranspose
            | C::MatAdjoint
            | C::MatInverse
            | C::MatTrace
            | C::MatDeterminant
            | C::MatPermanent
            | C::DiagonalMatrix
            | C::DiagonalOf,
            "arg",
        )
        | (C::DFT | C::IDFT, "n")
        | (C::MatPow | C::MatInverse | C::HadamardPower, "base")
        | (C::MatrixElement, "parent" | "symbol")
        | (C::MatrixSlice, "parent") => arg(0),
        (C::MatInverse, "exp") => Some(expr(s::negative_one())),
        (C::MatPow | C::HadamardPower, "exp")
        | (C::MatrixElement, "i")
        | (C::MatrixSlice, "rowslice") => arg(1),
        (C::MatrixElement, "j") | (C::MatrixSlice, "colslice") => arg(2),
        (C::MatrixElement, "indices") => tuple(e.args()[1..].iter().cloned().map(expr).collect()),
        (C::MatrixSlice, "on_diag") => Some(Obj::Bool(e.arg(1) == e.arg(2))),
        (C::DiagonalMatrix | C::DiagonalOf, "diagonal_length") => {
            Some(mex::diagonal_length(e.arg(0)).map_or(Obj::None, expr))
        }
        (C::FunctionMatrix, "lamda") | (C::MatrixSet, "set") => arg(2),
        (C::ElementwiseApplyFunction, "function") => arg(0),
        (C::ElementwiseApplyFunction, "expr") => arg(1),
        (C::BlockMatrix | C::BlockDiagMatrix, _) => {
            let int = |n: usize| Obj::Int((n as i64).into());
            let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(size).collect());
            match name {
                "blocks" => Some(matobj::wrap(blockmatrix::blocks(e))),
                "blockshape" => {
                    let (r, c) = blockmatrix::block_shape(e);
                    tuple(vec![int(r), int(c)])
                }
                "rowblocksizes" => Some(list(blockmatrix::row_sizes(e))),
                "colblocksizes" => Some(list(blockmatrix::col_sizes(e))),
                "is_structurally_symmetric" => Some(Obj::Bool(
                    blockmatrix::row_sizes(e) == blockmatrix::col_sizes(e),
                )),
                "diag" if e.is_cls(C::BlockDiagMatrix) => {
                    tuple(e.args().iter().cloned().map(expr).collect())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `e.name(...)` of a matrix expression; gives the arguments back where
/// the ordinary rules apply.
pub(crate) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !is_ours(e) || !METHODS.contains(&name) {
        return Err(args);
    }
    let matrix = operators::is_symbolic(e);
    if !matrix && !(e.is_cls(C::MatTrace) && matches!(name, "_normalize" | "as_explicit")) {
        return Err(args);
    }
    calls::check_attribute(e, name);
    let plain = |args: Args| {
        if !args.pos.is_empty() || !args.kw.is_empty() {
            not_ported(format!("the method {name} with arguments"));
        }
    };
    let other = |args: Args| match args.pos.as_slice() {
        [o] if args.kw.is_empty() => sympify_expr(o),
        _ => not_ported(format!("the method {name} with these arguments")),
    };
    let pair = |(a, b): (Expr, Expr)| Obj::tuple(vec![expr(a), expr(b)]);
    let all = |v: Vec<Expr>| v.into_iter().map(expr).collect::<Vec<_>>();
    Ok(match name {
        // Basic's and Expr's, which look at what these are made of
        "doit" | "has" | "could_extract_minus_sign" | "diff" => return Err(args),
        "structurally_equal" if mex::is_block(e) => {
            let o = other(args);
            Obj::Bool(mex::is_block(&o) && blockmatrix::structurally_equal(e, &o))
        }
        "has_matching_shape" | "structurally_equal" => {
            let o = other(args);
            // the columns of one are the rows of the other, or both are alike
            let matching = name == "has_matching_shape";
            let fits = |a: &Expr, b: &Expr| {
                let (a, b) = (mex::shape(a), mex::shape(b));
                if matching { a.1 == b.0 } else { a == b }
            };
            Obj::Bool(
                o.is_cls(C::KroneckerProduct)
                    && fits(e, &o)
                    && e.args().len() == o.args().len()
                    && e.args().iter().zip(o.args()).all(|(a, b)| fits(a, b)),
            )
        }
        "_normalize" => {
            plain(args);
            expr(others::trace_normalize(e))
        }
        "transpose" => {
            plain(args);
            expr(mex::transpose_method(e))
        }
        "adjoint" => {
            plain(args);
            expr(crate::functions::adjoint(e))
        }
        "conjugate" => {
            plain(args);
            expr(crate::functions::conjugate(e))
        }
        "inverse" | "inv" => {
            plain(args);
            expr(mex::inverse(e))
        }
        "det" => {
            plain(args);
            expr(mex::det(e))
        }
        "_eval_transpose" | "_eval_adjoint" | "_eval_conjugate" => {
            plain(args);
            match name {
                "_eval_transpose" => mex::eval_transpose(e),
                "_eval_adjoint" => mex::eval_adjoint(e),
                _ => mex::eval_conjugate(e),
            }
            .map_or(Obj::None, expr)
        }
        "as_explicit" if e.is_cls(C::MatTrace) => {
            plain(args);
            let m = mex::as_explicit(e.arg(0)).to_expr();
            expr(mex::doit(&mex::trace_node(&m)))
        }
        "as_explicit" => {
            plain(args);
            matobj::wrap(mex::as_explicit(e))
        }
        "as_mutable" => {
            plain(args);
            matobj::wrap(mex::as_explicit(e).convert(MatClass::Dense))
        }
        "as_real_imag" => {
            plain(args);
            pair(mex::as_real_imag(e))
        }
        "as_coeff_Mul" => {
            args.bind(["rational"], 0);
            pair((s::one(), e.clone()))
        }
        "as_coeff_mmul" => {
            plain(args);
            pair(mex::as_coeff_mmul(e))
        }
        "as_coeff_matrices" => {
            plain(args);
            let (c, m) = mex::as_coeff_matrices(e);
            Obj::tuple(vec![expr(c), Obj::list(all(m))])
        }
        "args_cnc" => {
            plain(args);
            let (c, nc) = e.args_cnc(true);
            Obj::list(vec![Obj::list(all(c)), Obj::list(all(nc))])
        }
        "_entry" => {
            let expand = args.take("expand").map(|v| v.truthy());
            let [i, j] = args.bind(["i", "j"], 2);
            let options = mex::EntryOptions {
                expand,
                dummies: None,
            };
            expr(mex::entry(e, &required(i), &required(j), options))
        }
        "canonicalize" => {
            plain(args);
            expr(e.clone())
        }
        "_is_shape_symbolic" => {
            plain(args);
            Obj::Bool(mex::is_shape_symbolic(e))
        }
        "valid_index" => {
            let [i, j] = args.bind(["i", "j"], 2);
            Obj::Bool(mex::valid_index(e, &required(i), &required(j)))
        }
        "equals" => {
            let [o] = args.pos.as_slice() else {
                not_ported("equals with these arguments");
            };
            if let Obj::Expr(o) = o
                && mex::is_block(e)
                && (o == e || mex::is_block(o) && blockmatrix::blocks(e) == blockmatrix::blocks(o))
            {
                return Ok(Obj::Bool(true));
            }
            return Ok(matobj::method(
                &matobj::wrap(mex::as_explicit(e)),
                "equals",
                vec![o.clone()],
                vec![],
            ));
        }
        "_blockmul" | "_blockadd" if mex::is_block(e) => {
            let other = other(args);
            expr(if name == "_blockmul" {
                blockmatrix::blockmul(e, &other)
            } else {
                blockmatrix::blockadd(e, &other)
            })
        }
        "applyfunc" => {
            let [f] = args.bind(["func"], 1);
            expr(applyfunc(&f.expect("a function"), e))
        }
        "get_diag_blocks" => {
            plain(args);
            Obj::tuple(all(e.args().to_vec()))
        }
        "schur" => {
            let [mat, generalized] = args.bind(["mat", "generalized"], 0);
            let generalized = generalized.is_some_and(|v| v.truthy());
            let mat = match mat {
                None => 0,
                Some(Obj::Str(t)) if t.len() == 1 && "ABCD".contains(&*t) => {
                    "ABCD".find(&*t).expect("one of them")
                }
                Some(_) => not_ported("schur with this mat"),
            };
            expr(blockmatrix::schur(e, mat, generalized))
        }
        "LDUdecomposition" | "UDLdecomposition" | "LUdecomposition" => {
            plain(args);
            Obj::tuple(all(blockmatrix::decomposition(e, name)))
        }
        _ => not_ported(format!("the method {name} of a matrix expression")),
    })
}

// ---------------------------------------------------------------------------
// kinds

fn kind_obj(k: Kind) -> Obj {
    k.to_obj()
}

/// `obj.kind`, and `kind.element_kind`.
pub(super) fn kind_attribute(obj: &Obj, name: &str) -> Option<Obj> {
    match (obj, name) {
        (Obj::Expr(e), "kind") => Some(kind_obj(kind::kind(e))),
        (Obj::Matrix(m), "kind") => Some(kind_obj(kind::matrix_kind(&m.borrow()))),
        (Obj::Kind(k), "element_kind") => Some(match &**k {
            Kind::Matrix(k) | Kind::Vector(k) | Kind::Set(Some(k)) => kind_obj((**k).clone()),
            Kind::Set(None) => Obj::None,
            Kind::Tuple(v) => Obj::tuple(v.iter().cloned().map(kind_obj).collect()),
            _ => raise(ErrorKind::AttributeError, "element_kind"),
        }),
        _ => None,
    }
}

/// `MatrixKind(...)`, `TupleKind(...)` and `SetKind(...)`.
pub(super) fn kind_call(target: &str, args: &Args) -> Option<Obj> {
    let name = match target {
        "sympy.matrices.kind.MatrixKind" => "MatrixKind",
        "sympy.vector.kind.VectorKind" => "VectorKind",
        "sympy.tensor.array.ndim_array.ArrayKind" => "ArrayKind",
        "sympy.core.containers.TupleKind" => "TupleKind",
        "sympy.sets.sets.SetKind" => "SetKind",
        _ => return None,
    };
    let kinds: Option<Vec<Kind>> = args.pos.iter().map(Kind::from_obj).collect();
    let kinds = match kinds {
        Some(k) if args.kw.is_empty() => k,
        _ => not_ported(format!("{name} of what is no kind")),
    };
    Some(kind_obj(match (name, kinds.as_slice()) {
        ("TupleKind", _) => Kind::Tuple(kinds),
        ("MatrixKind", []) => Kind::Matrix(Box::new(Kind::Number)),
        ("MatrixKind", [k]) => Kind::Matrix(Box::new(k.clone())),
        ("ArrayKind", []) => Kind::Array(Box::new(Kind::Number)),
        ("ArrayKind", [k]) => Kind::Array(Box::new(k.clone())),
        ("VectorKind", []) => Kind::Vector(Box::new(Kind::Number)),
        ("VectorKind", [k]) => Kind::Vector(Box::new(k.clone())),
        ("SetKind", []) => Kind::Set(None),
        ("SetKind", [k]) => Kind::Set(Some(Box::new(k.clone()))),
        _ => type_error("takes from 1 to 2 positional arguments"),
    }))
}

/// `isinstance(o, SomeKind)`.
pub(super) fn kind_isinstance(o: &Obj, target: &str) -> Option<bool> {
    let name = target.rsplit('.').next().expect("a name");
    if !name.ends_with("Kind") {
        return None;
    }
    let Some(k) = Kind::from_obj(o) else {
        return Some(false);
    };
    Some(match name {
        "Kind" => true,
        "MatrixKind" => matches!(k, Kind::Matrix(_)),
        "VectorKind" => matches!(k, Kind::Vector(_)),
        "ArrayKind" => matches!(k, Kind::Array(_)),
        "TupleKind" => matches!(k, Kind::Tuple(_)),
        "SetKind" => matches!(k, Kind::Set(_)),
        _ => not_ported(format!("isinstance with {name}")),
    })
}
