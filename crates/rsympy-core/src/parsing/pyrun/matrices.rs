//! Classes that Python code derives from the parts of `CommonMatrix`:
//! `sympy/matrices/common.py` and those (but `MatrixEigen`) of
//! `sympy/matrices/matrices.py`.
//!
//! An object of such a class keeps `mat`, `rows` and `cols`, as
//! `_MinimalMatrix` does. The methods of the parts are the ones that
//! `MatrixBase` has too (where their code differs, see `differs`), so they are run on a
//! dense matrix with the same entries, and a matrix that they make goes
//! through the class's `_new`.

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::matrices::{Mat, MatClass};
use crate::parsing::eval::{self, Args, type_error, type_name};

use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, matobj};

use super::PyObj;
use super::classes::{self, PyClass};

/// The names that a part defines: those of its properties, class methods
/// and other methods.
struct Part {
    name: &'static str,
    properties: &'static [&'static str],
    class_methods: &'static [&'static str],
    methods: &'static [&'static str],
}

#[rustfmt::skip]
static PARTS: &[Part] = &[
    Part {
        name: "_MinimalMatrix",
        properties: &["shape"],
        class_methods: &["_new"],
        methods: &["__init__", "__getitem__", "__eq__", "__len__", "__repr__"],
    },
    Part {
        name: "_CastableMatrix",
        properties: &[],
        class_methods: &[],
        methods: &["as_mutable", "as_immutable"],
    },
    Part {
        name: "MatrixShaping",
        properties: &["shape"],
        class_methods: &["hstack", "vstack"],
        methods: &[
            "col_del", "col_insert", "col_join", "col", "extract", "get_diag_blocks", "reshape",
            "row_del", "row_insert", "row_join", "diagonal", "row", "todok", "tolist", "todod",
            "vec", "vech",
        ],
    },
    Part {
        name: "MatrixSpecial",
        properties: &[],
        class_methods: &["diag", "eye", "jordan_block", "ones", "zeros", "companion", "wilkinson"],
        methods: &[],
    },
    Part {
        name: "MatrixProperties",
        properties: &[
            "free_symbols", "is_weakly_diagonally_dominant", "is_strongly_diagonally_dominant",
            "is_hermitian", "is_Identity", "is_lower_hessenberg", "is_lower", "is_square",
            "is_upper_hessenberg", "is_upper", "is_zero_matrix",
        ],
        class_methods: &[],
        methods: &[
            "atoms", "has", "is_anti_symmetric", "is_diagonal", "is_symbolic", "is_symmetric",
            "values",
        ],
    },
    Part {
        name: "MatrixOperations",
        properties: &["H", "T", "C"],
        class_methods: &[],
        methods: &[
            "adjoint", "applyfunc", "as_real_imag", "conjugate", "doit", "evalf", "expand",
            "permute", "permute_cols", "permute_rows", "refine", "replace", "rot90", "simplify",
            "subs", "trace", "transpose", "n", "xreplace", "upper_triangular",
            "lower_triangular",
        ],
    },
    Part {
        name: "MatrixArithmetic",
        properties: &[],
        class_methods: &[],
        methods: &[
            "__abs__", "__add__", "__truediv__", "__matmul__", "__mod__", "__mul__", "multiply",
            "multiply_elementwise", "__neg__", "__pow__", "pow", "__radd__", "__rmatmul__",
            "__rmul__", "rmultiply", "__rsub__", "__sub__",
        ],
    },
    // (their internal names, `_eval_...`, are not listed)
    Part {
        name: "MatrixDeterminant",
        properties: &[],
        class_methods: &[],
        methods: &[
            "adjugate", "charpoly", "cofactor", "cofactor_matrix", "det", "per", "minor",
            "minor_submatrix",
        ],
    },
    Part {
        name: "MatrixReductions",
        properties: &["is_echelon"],
        class_methods: &[],
        methods: &[
            "echelon_form", "rank", "rref_rhs", "rref", "elementary_col_op", "elementary_row_op",
        ],
    },
    Part {
        name: "MatrixSubspaces",
        properties: &[],
        class_methods: &["orthogonalize"],
        methods: &["columnspace", "nullspace", "rowspace"],
    },
    Part {
        name: "MatrixCalculus",
        properties: &[],
        class_methods: &[],
        methods: &["diff", "integrate", "jacobian", "limit"],
    },
];

/// The bases of the parts in `sympy/matrices/matrices.py`.
fn bases(name: &str) -> &'static [&'static str] {
    match name {
        // (by way of `MatrixCommon`)
        "MatrixDeterminant" | "MatrixCalculus" => &[
            "MatrixArithmetic",
            "MatrixOperations",
            "MatrixProperties",
            "MatrixSpecial",
            "MatrixShaping",
        ],
        "MatrixReductions" => &["MatrixDeterminant"],
        "MatrixSubspaces" => &["MatrixReductions"],
        _ => &[],
    }
}

fn part(name: &str) -> Option<&'static Part> {
    PARTS.iter().find(|p| p.name == name)
}

/// The part that `class` is.
fn part_of(class: &Obj) -> Option<&'static Part> {
    let Obj::Entry(e) = class else {
        return None;
    };
    let (module, name) = e.target.rsplit_once('.')?;
    let home = match bases(name) {
        [] => "sympy.matrices.common",
        _ => "sympy.matrices.matrices",
    };
    (module == home).then(|| part(name)).flatten()
}

pub(super) fn is_part(class: &Obj) -> bool {
    part_of(class).is_some()
}

enum Role {
    Property,
    ClassMethod,
    Method,
}

fn role(p: &Part, name: &str) -> Option<Role> {
    if p.properties.contains(&name) {
        return Some(Role::Property);
    }
    if p.class_methods.contains(&name) {
        return Some(Role::ClassMethod);
    }
    if p.methods.contains(&name) {
        return Some(Role::Method);
    }
    (bases(p.name).iter()).find_map(|n| role(part(n).expect("a part"), name))
}

/// Whether the part has the attribute; `None` if `class` is no part.
pub(super) fn part_has(class: &Obj, name: &str) -> Option<bool> {
    let p = part_of(class)?;
    let internal = name.starts_with('_') && !name.starts_with("__");
    let elsewhere = || PARTS.iter().any(|p| role(p, name).is_some());
    if role(p, name).is_none() && (internal || name.starts_with("is_")) && !elsewhere() {
        not_ported(format!("{}.{name}", p.name));
    }
    Some(role(p, name).is_some())
}

pub(super) fn is_mixin(c: &PyClass) -> bool {
    c.bases.iter().any(|b| match b {
        Obj::Run(p) => p.class().is_some_and(|c| is_mixin(c)),
        b => is_part(b),
    })
}

/// Whether `o` is an object of a class derived from the parts.
pub(in crate::parsing) fn is_matrix(o: &Obj) -> bool {
    classes::class_of(o).is_some_and(|c| is_mixin(&c))
}

/// `obj.name`, or `cls.name`, where a part has it.
pub(super) fn attribute(o: &Obj, base: &Obj, name: &str) -> Obj {
    let p = part_of(base).expect("a part");
    let of_class = matches!(o, Obj::Run(_));
    let method = Obj::Method(Rc::new((base.clone(), name.to_string())));
    match role(p, name).expect("the part has it") {
        Role::Property if of_class => not_ported("a property of a class"),
        Role::Property => property(o, name),
        Role::Method if of_class => not_ported(format!("{}.{name} as a function", p.name)),
        Role::ClassMethod if !of_class => {
            let c = classes::class_of(o).expect("an object of our class");
            Obj::Run(Rc::new(PyObj::Bound(method, classes::object(&c))))
        }
        _ => Obj::Run(Rc::new(PyObj::Bound(method, o.clone()))),
    }
}

fn size(o: &Obj, name: &str) -> usize {
    let Obj::Inst(i) = o else {
        unreachable!("an object of our class")
    };
    match i.find(name) {
        Some(Obj::Int(n)) => n.as_usize().unwrap_or_else(|| not_ported("a size below 0")),
        _ => not_ported("a matrix with symbolic size"),
    }
}

fn entries(o: &Obj) -> Vec<Obj> {
    let Obj::Inst(i) = o else {
        unreachable!("an object of our class")
    };
    match i.find("mat") {
        Some(Obj::Tuple(t)) => t.to_vec(),
        _ => not_ported("a matrix without its entries"),
    }
}

/// The dense matrix with the same entries.
fn dense(o: &Obj) -> Obj {
    let flat = entries(o)
        .iter()
        .map(|e| match e {
            Obj::Expr(e) => e.clone(),
            _ => not_ported("a matrix of things that are no expressions"),
        })
        .collect::<Vec<_>>();
    let (rows, cols) = (size(o, "rows"), size(o, "cols"));
    if flat.len() != rows * cols {
        not_ported("a matrix whose size does not fit its entries");
    }
    matobj::wrap(Mat::new(MatClass::Dense, rows, cols, flat))
}

/// `o` with the dense matrix in the place of one of ours; whether there
/// was one.
fn plain(o: &Obj) -> Obj {
    if is_matrix(o) { dense(o) } else { o.clone() }
}

/// `cls._new(...)` of what a method made: the matrices in it become objects
/// of the class.
fn ours(class: &Obj, v: Obj) -> Obj {
    match &v {
        v if matobj::matrix(v).is_some() => eval::call(class, vec![v.clone()], vec![]),
        Obj::List(l) => {
            let items = l.borrow().iter().map(|x| ours(class, x.clone())).collect();
            Obj::list(items)
        }
        Obj::Tuple(t) => Obj::tuple(t.iter().map(|x| ours(class, x.clone())).collect()),
        _ => v,
    }
}

fn property(o: &Obj, name: &str) -> Obj {
    if name == "shape" {
        let Obj::Inst(i) = o else {
            unreachable!("an object of our class")
        };
        return Obj::tuple(vec![i.get("rows"), i.get("cols")]);
    }
    let none = Args {
        name: name.to_string(),
        pos: vec![],
        kw: vec![],
    };
    if let Some(v) = differs(name, o, &none) {
        return v;
    }
    let class = classes::object(&classes::class_of(o).expect("an object of our class"));
    ours(&class, dispatch::attribute(&dense(o), name))
}

/// The methods of `MatrixProperties` and `MatrixOperations` that give other
/// answers than those of `MatrixBase`.
fn differs(name: &str, me: &Obj, args: &Args) -> Option<Obj> {
    let zero = |e: &Obj| dispatch::attribute(e, "is_zero").truthy();
    match name {
        // (a False for the None there)
        "is_anti_symmetric" => {
            match dispatch::method(&dense(me), name, args.pos.clone(), args.kw.clone()) {
                Obj::None => Some(Obj::Bool(false)),
                v => Some(v),
            }
        }
        // (what is not 0 as it is written)
        "is_diagonal" if args.pos.is_empty() && args.kw.is_empty() => {
            let cols = size(me, "cols");
            let off = |(i, _): &(usize, &Obj)| i / cols != i % cols;
            let m = entries(me);
            Some(Obj::Bool(
                !m.iter().enumerate().filter(off).any(|p| p.1.truthy()),
            ))
        }
        "values" if args.pos.is_empty() && args.kw.is_empty() => {
            let m = entries(me).into_iter().filter(|e| !zero(e));
            Some(Obj::list(m.collect()))
        }
        "has" if args.kw.is_empty() => {
            Some(Obj::Bool((entries(me).iter()).any(|e| {
                dispatch::method(e, "has", args.pos.clone(), vec![]).truthy()
            })))
        }
        "adjoint" | "H" | "is_hermitian"
            if (entries(me).iter()).any(|e| !dispatch::attribute(e, "is_commutative").truthy()) =>
        {
            not_ported(format!("{name} of noncommutative entries"))
        }
        _ => None,
    }
}

/// A call of the part's method `name` on `me`.
pub(super) fn call(name: &str, me: &Obj, args: Args) -> Obj {
    let class = match classes::class_of(me) {
        Some(c) => classes::object(&c),
        None => me.clone(),
    };
    let args = Args {
        name: name.to_string(),
        ..args
    };
    if !matches!(me, Obj::Run(_))
        && let Some(v) = differs(name, me, &args)
    {
        return v;
    }
    match name {
        "_new" => return eval::call(&class, args.pos, args.kw),
        "__init__" => {
            init(me, args);
            return Obj::None;
        }
        "__len__" => return Obj::Int((size(me, "rows") * size(me, "cols")).into()),
        "__getitem__" => return subscript(&class, me, &one(&args)),
        "__eq__" => return Obj::Bool(eq(me, &one(&args))),
        "__repr__" => {
            let Obj::Inst(i) = me else {
                unreachable!("an object of our class")
            };
            let show = |n: &str| super::methods::text(&i.get(n), "repr");
            let text = format!(
                "_MinimalMatrix({}, {}, {})",
                show("rows"),
                show("cols"),
                show("mat")
            );
            return Obj::str(&text);
        }
        "as_mutable" | "as_immutable" => return me.clone(),
        "row_del" | "col_del" | "simplify" => {
            // (a matrix that is mutable loses the line itself, and is
            // simplified in place)
            let left = dense(me);
            dispatch::method(&left, name, args.pos, args.kw);
            return ours(&class, left);
        }
        "diff" => not_ported("diff of a matrix of another class"),
        "orthogonalize" => not_ported("orthogonalize of matrices of another class"),
        "applyfunc" | "replace" => {
            if let Some(v) = by_entry(name, me, &class, &args) {
                return v;
            }
        }
        _ => {}
    }
    if args.kw.iter().any(|(k, _)| k == "cls") {
        // klass = kwargs.get('cls', kls): all that they do is on klass
        let mut args = args;
        let cls = args.take("cls").expect("given");
        return dispatch::method(&cls, name, args.pos, args.kw);
    }
    // of two matrices, `classof` prefers the dense one; the methods that
    // ask it are the joins and the sum
    let sum = matches!(name, "__add__" | "__radd__" | "__sub__" | "__rsub__");
    let join = matches!(name, "row_join" | "col_join" | "hstack" | "vstack");
    let is_other = |x: &Obj| matobj::matrix(x).is_some();
    let keep = (sum || join) && args.pos.iter().any(is_other);
    let special = name.starts_with("__") && !sum;
    // self._eval_matrix_mul(other) is a self._new(...)
    let product = matches!(name, "__mul__" | "__matmul__");
    if special && !product && args.pos.iter().any(is_other) {
        not_ported(format!("{name} of matrices of different classes"));
    }
    if sum && !args.pos.iter().all(|x| is_other(x) || is_matrix(x)) {
        type_error(format!(
            "cannot add {} and {}",
            type_name(me),
            type_name(&args.pos[0])
        ));
    }
    if special && args.pos.iter().any(|x| matches!(x, Obj::Dict(_))) {
        type_error(format!("unsupported operand type(s): '{}'", type_name(me)));
    }
    let pos: Vec<Obj> = args.pos.iter().map(plain).collect();
    let target = match me {
        Obj::Run(_) => matobj::class_obj(MatClass::Dense),
        me => dense(me),
    };
    let made = match operator(name) {
        Some((sign, false)) => dispatch::binary(sign, &target, &pos[0]),
        Some((sign, true)) => dispatch::binary(sign, &pos[0], &target),
        None => match name {
            "__neg__" => dispatch::unary("-", &target),
            "__abs__" => dispatch::call(
                &dispatch::object("builtins.abs", false),
                vec![target],
                vec![],
            ),
            _ => dispatch::method(&target, name, pos, args.kw),
        },
    };
    if keep { made } else { ours(&class, made) }
}

/// The single argument of a special method.
fn one(args: &Args) -> Obj {
    match args.pos.as_slice() {
        [x] => x.clone(),
        _ => type_error(format!("{}() takes exactly one argument", args.name)),
    }
}

fn operator(name: &str) -> Option<(&'static str, bool)> {
    Some(match name {
        "__add__" => ("+", false),
        "__radd__" => ("+", true),
        "__sub__" => ("-", false),
        "__rsub__" => ("-", true),
        "__mul__" => ("*", false),
        "__rmul__" => ("*", true),
        "__matmul__" => ("@", false),
        "__rmatmul__" => ("@", true),
        "__truediv__" => ("/", false),
        "__mod__" => ("%", false),
        "__pow__" => ("**", false),
        _ => return None,
    })
}

/// `self._new(rows, cols, [f(x) for x in self])`.
fn by_entry(name: &str, me: &Obj, class: &Obj, args: &Args) -> Option<Obj> {
    let f = |x: Obj| match name {
        "replace" => dispatch::method(&x, "replace", args.pos.clone(), args.kw.clone()),
        _ => eval::call(&args.pos[0], vec![x], vec![]),
    };
    if name == "applyfunc" && !matches!(args.pos.as_slice(), [Obj::Lambda(_)]) {
        return None;
    }
    if name == "replace" {
        // (map, simultaneous, exact)
        let known = args.pos.len() >= 2 && args.pos.len() <= 5;
        if !known || !args.kw.is_empty() {
            not_ported("replace with these arguments");
        }
    }
    let items = entries(me).into_iter().map(f).collect();
    let (rows, cols) = (size(me, "rows"), size(me, "cols"));
    let pos = vec![
        Obj::Int(rows.into()),
        Obj::Int(cols.into()),
        Obj::list(items),
    ];
    Some(eval::call(class, pos, vec![]))
}

/// `_MinimalMatrix.__init__`.
fn init(me: &Obj, mut args: Args) {
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let mut next = |name: &str, args: &mut Args| pos.next().or_else(|| args.take(name));
    let rows = next("rows", &mut args)
        .unwrap_or_else(|| type_error("__init__() missing 1 required positional argument: 'rows'"));
    let cols = next("cols", &mut args).unwrap_or(Obj::None);
    let mat = next("mat", &mut args).unwrap_or(Obj::None);
    let _copy = next("copy", &mut args);
    if !args.kw.is_empty() {
        type_error("__init__() got an unexpected keyword argument");
    }
    let Obj::Inst(me) = me else {
        unreachable!("an object of our class")
    };
    let whole = |o: &Obj| match o {
        Obj::Int(n) => n.as_usize().unwrap_or(0),
        Obj::None => raise(
            ErrorKind::TypeError,
            "'NoneType' object cannot be interpreted as an integer",
        ),
        _ => not_ported("a size that is no int"),
    };
    let (mut rows, mut cols, mut mat) = (rows, cols, mat);
    if let Obj::Lambda(_) = mat {
        let (r, c) = (whole(&rows), whole(&cols));
        let cell = |n: usize| {
            let at = vec![Obj::Int((n / c).into()), Obj::Int((n % c).into())];
            eval::call(&mat, at, vec![])
        };
        let items = (0..r * c).map(cell).collect();
        mat = Obj::list(items);
    }
    if matches!((&cols, &mat), (Obj::None, Obj::None)) {
        mat = rows;
        rows = Obj::None;
    }
    let items = if matobj::matrix(&mat).is_some() || is_matrix(&mat) {
        let d = matobj::matrix(&plain(&mat)).expect("a dense matrix");
        rows = Obj::Int(d.rows().into());
        cols = Obj::Int(d.cols().into());
        d.flat().into_iter().map(Obj::Expr).collect()
    } else {
        let items = match &mat {
            Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(&mat),
            _ => not_ported(format!("a matrix made from a {}", type_name(&mat))),
        };
        let row = |o: &Obj| match o {
            Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) | Obj::Dict(_) => true,
            o if matobj::matrix(o).is_some() || is_matrix(o) => true,
            Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Complex(..) => false,
            Obj::Expr(e) if eval::is_plain(e) => false,
            o => not_ported(format!("a matrix with a {} in it", type_name(o))),
        };
        if items.first().is_some_and(row) {
            // [x for l in mat for x in l]
            let inner: Option<Vec<Vec<Obj>>> = items
                .iter()
                .map(|l| row(l).then(|| dispatch::iterate(l)))
                .collect();
            cols = Obj::Int(
                inner
                    .as_ref()
                    .map_or_else(
                        || not_ported("a matrix of rows and single entries"),
                        |v| v[0].len(),
                    )
                    .into(),
            );
            rows = Obj::Int(items.len().into());
            inner.expect("checked").concat()
        } else {
            items
        }
    };
    let mat = Obj::tuple(
        items
            .iter()
            .map(|x| eval::call_global("sympify", vec![x.clone()], vec![]))
            .collect(),
    );
    me.set("mat", mat);
    if matches!(rows, Obj::None) || matches!(cols, Obj::None) {
        raise(
            ErrorKind::NotImplementedError,
            "Cannot initialize matrix with given parameters",
        );
    }
    me.set("rows", rows);
    me.set("cols", cols);
}

/// `_MinimalMatrix.__getitem__`.
fn subscript(class: &Obj, me: &Obj, key: &Obj) -> Obj {
    let flat = Obj::tuple(entries(me));
    let Obj::Tuple(t) = key else {
        return dispatch::subscript(&flat, key);
    };
    let [i, j] = t.as_slice() else {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2)",
        );
    };
    match (i, j) {
        (Obj::Int(i), Obj::Int(j)) => {
            let index = i * Int::from(size(me, "cols")) + j;
            dispatch::subscript(&flat, &Obj::Int(index))
        }
        (Obj::Int(_) | Obj::Slice(_), Obj::Int(_) | Obj::Slice(_)) => {
            ours(class, dispatch::subscript(&dense(me), key))
        }
        _ => not_ported("this index of a matrix"),
    }
}

/// `_MinimalMatrix.__eq__`.
fn eq(me: &Obj, other: &Obj) -> bool {
    if is_matrix(other) {
        let same = |n| size(me, n) == size(other, n);
        let (a, b) = (entries(me), entries(other));
        return same("rows") && same("cols") && eval::py_eq(&Obj::list(a), &Obj::list(b));
    }
    let theirs = if matobj::matrix(other).is_some() {
        other.clone()
    } else {
        match other {
            // (`classof` finds no `_class_priority`)
            Obj::Expr(e) if eval::is_plain(e) => return false,
            Obj::Int(_) | Obj::None | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) => return false,
            _ => not_ported(format!("== of a matrix and a {}", type_name(other))),
        }
    };
    let (a, b) = (
        matobj::matrix(&dense(me)).expect("dense"),
        matobj::matrix(&theirs).expect("a matrix"),
    );
    a.rows() == b.rows() && a.cols() == b.cols() && a.flat() == b.flat()
}

/// `a == b` where `a` is a matrix of SymPy and `b` one of ours: both sides
/// compare the entries.
pub(super) fn eq_reflected(a: &Obj, b: &Obj) -> Option<bool> {
    (is_matrix(b) && matobj::matrix(a).is_some()).then(|| eq(b, a))
}

/// `Matrix.hstack(*args)` or `vstack` of matrices of one of our classes:
/// `reduce(row_join, args)`.
pub(in crate::parsing) fn joined(name: &str, args: &[Obj]) -> Option<Obj> {
    let first = args.first().filter(|o| is_matrix(o))?;
    let join = match name {
        "hstack" => "row_join",
        _ => "col_join",
    };
    let next = |a: Obj, b: &Obj| {
        if !is_matrix(&a) {
            not_ported(format!("{name} of matrices of different classes"));
        }
        let args = Args {
            name: join.to_string(),
            pos: vec![b.clone()],
            kw: vec![],
        };
        call(join, &a, args)
    };
    Some(args[1..].iter().fold(first.clone(), next))
}
