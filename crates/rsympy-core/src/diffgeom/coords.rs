//! `Manifold`, `Patch`, `CoordSystem`, `CoordinateSymbol` and `Point` of
//! `sympy.diffgeom.diffgeom`.
//!
//! A SymPy `Matrix` that is only read (a transformation, a Jacobian) is a
//! `Vec` or [`Rows`] of its entries here.

use std::cell::RefCell;
use std::sync::Arc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AssumptionKey, Data, Expr, SymbolExtra};
use crate::exprtools::via::subs_list;
use crate::facts::Fact;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::ops;
use crate::py::PyDict;

/// The entries of a matrix, row by row.
pub type Rows = Vec<Vec<Expr>>;

/// `Str(name)`.
pub(crate) fn str_node(name: &str) -> Expr {
    Expr::make(C::Str, Data::Str(Arc::from(name)), vec![])
}

/// An object with no attributes, equal to the one of `sympy.diffgeom.rn` with
/// the same args, which has some.
pub(super) fn node(cls: C, args: Vec<Expr>) -> Expr {
    Expr::make_with_attrs(cls, args, vec![])
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "tuple index out of range")
}

/// `sequence[i]` for an `Integer` `i`: its place in a sequence of `len`.
pub(crate) fn place(i: &Expr, len: usize) -> usize {
    let Some(i) = i.as_int() else {
        raise(
            ErrorKind::TypeError,
            "tuple indices must be integers or slices, not Symbol",
        )
    };
    let i = i.as_i64().unwrap_or_else(|| index_error());
    let i = if i < 0 { i + len as i64 } else { i };
    match usize::try_from(i) {
        Ok(i) if i < len => i,
        _ => index_error(),
    }
}

// ---------------------------------------------------------------------------
// Manifold and Patch

/// `Manifold(name, dim)`, `name` a `Str`.
pub fn manifold(name: Expr, dim: Expr) -> Expr {
    node(C::Manifold, vec![name, dim])
}

/// `Patch(name, manifold)`, `name` a `Str`.
pub fn patch(name: Expr, manifold: Expr) -> Expr {
    node(C::Patch, vec![name, manifold])
}

/// The `Patch` of a coordinate system.
pub fn patch_of(sys: &Expr) -> &Expr {
    sys.arg(1)
}

/// The `Manifold` of a coordinate system.
pub fn manifold_of(sys: &Expr) -> &Expr {
    patch_of(sys).arg(1)
}

/// `range(obj.dim)`'s length, for the `dim` of a manifold.
pub(crate) fn dim(manifold: &Expr) -> usize {
    let Some(n) = manifold.arg(1).as_int() else {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                manifold.arg(1).class_name()
            ),
        )
    };
    usize::try_from(
        n.as_i64()
            .unwrap_or_else(|| not_ported("this many dimensions")),
    )
    .unwrap_or(0)
}

/// `range(sys.dim)`'s length.
pub fn sys_dim(sys: &Expr) -> usize {
    dim(manifold_of(sys))
}

// ---------------------------------------------------------------------------
// CoordSystem

/// `Symbol(s.name, **s._assumptions.generator)`: the generator holds what
/// `s` was made with, and its commutativity.
pub(crate) fn canonical_symbol(s: &Expr) -> Expr {
    crate::symbol::symbol_keys(s.name().expect("a Symbol"), &generator(s))
}

/// `s._assumptions.generator`.
pub(crate) fn generator(s: &Expr) -> Vec<(AssumptionKey, bool)> {
    let d = s.symbol_data().expect("a Symbol");
    let mut facts = d.assumptions_orig.clone();
    let commutative = AssumptionKey::Fact(Fact::Commutative);
    if !facts.iter().any(|(f, _)| *f == commutative) {
        facts.push((commutative, true));
    }
    facts
}

/// `CoordSystem(name, patch, symbols, relations)`: `name` and the names of
/// the systems in the relations are `Str`s. A relation is ((from, to),
/// (the variables, the expressions)). `symbols` are Symbols made anew by
/// [`canonical_symbol`]; with none, they are named after the system.
#[allow(clippy::type_complexity)]
pub fn coord_system(
    name: Expr,
    patch: Expr,
    symbols: Option<Vec<Expr>>,
    relations: Vec<((Expr, Expr), (Vec<Expr>, Vec<Expr>))>,
) -> Expr {
    let symbols = match symbols {
        None => (0..dim(patch.arg(1)))
            .map(|i| {
                let name = format!("{}_{i}", name.name().expect("a Str"));
                crate::symbol::symbol_with(&name, &[(Fact::Real, true)])
            })
            .collect(),
        Some(v) => v,
    };
    let tuple = crate::containers::tuple;
    // canonicallize the relations
    let mut rel: PyDict<Expr, Expr> = PyDict::new();
    for ((s1, s2), (variables, exprs)) in relations {
        rel.insert(
            tuple(vec![s1, s2]),
            tuple(vec![tuple(variables), tuple(exprs)]),
        );
    }
    let relations = crate::containers::dict(
        rel.iter()
            .map(|(k, v)| tuple(vec![k.clone(), v.clone()]))
            .collect(),
    );
    node(C::CoordSystem, vec![name, patch, tuple(symbols), relations])
}

/// `self.symbols`: the `CoordinateSymbol`s of a system.
pub fn symbols(sys: &Expr) -> Vec<Expr> {
    sys.arg(2)
        .args()
        .iter()
        .enumerate()
        .map(|(i, s)| coordinate_symbol(sys, i as i64, &generator(s)))
        .collect()
}

/// The name of coordinate `index` of a system.
pub(crate) fn symbol_name<'a>(sys: &'a Expr, index: &Expr) -> &'a str {
    let v = sys.arg(2).args();
    v[place(index, v.len())].name().expect("a Symbol")
}

/// `self.transformation(sys)`: a `Lambda`, as its signature and the entries
/// of its column matrix.
pub fn transformation(from: &Expr, to: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let signature = from.arg(2).args().to_vec();
    let relations = from.arg(3);
    let key =
        |a: &Expr, b: &Expr| crate::containers::tuple(vec![a.arg(0).clone(), b.arg(0).clone()]);
    let expr = if from == to {
        symbols(from)
    } else if let Some(r) = crate::containers::dict_get(relations, &key(from, to)) {
        r.arg(1).args().to_vec()
    } else if crate::containers::dict_get(relations, &key(to, from)).is_some() {
        inverse_transformation(to, from)
    } else {
        indirect_transformation(from, to)
    };
    check_signature(&signature);
    (signature, expr)
}

/// `Lambda._check_signature(sig)`.
fn check_signature(signature: &[Expr]) {
    for (i, a) in signature.iter().enumerate() {
        let fault = if !a.is_symbol() {
            "Lambda signature should be only tuples and symbols, not"
        } else if signature[..i].contains(a) {
            "Duplicate symbol"
        } else {
            continue;
        };
        let a = crate::printing::str::sstr(a);
        raise(ErrorKind::BadSignatureError, format!("{fault} {a}"));
    }
}

/// `CoordSystem._solve_inverse(sym1, sym2, exprs, sys1_name, sys2_name)`:
/// the values of `sym1`.
fn solve_inverse(sym1: &[Expr], sym2: &[Expr], exprs: &[Expr], names: [&Expr; 2]) -> Vec<Expr> {
    let equations: Vec<Expr> = sym2
        .iter()
        .zip(exprs)
        .map(|(a, b)| ops::sub(a, b))
        .collect();
    let found = crate::solver_calls::solve_list_dicts(&equations, sym1);
    let [from, to] = names.map(crate::printing::str::sstr);
    let values = match found.as_slice() {
        [] => raise(
            ErrorKind::NotImplementedError,
            format!("Cannot solve inverse relation from {from} to {to}."),
        ),
        [values] => values,
        _ => raise(
            ErrorKind::ValueError,
            format!("Obtained multiple inverse relation from {from} to {to}."),
        ),
    };
    let value = |s: &Expr| match values.iter().find(|(k, _)| k == s) {
        Some((_, v)) => v.clone(),
        None => raise(ErrorKind::KeyError, crate::printing::repr::srepr(s)),
    };
    sym1.iter().map(value).collect()
}

/// `CoordSystem._inverse_transformation(sys1, sys2)`: the relation from
/// `sys2` to `sys1`.
fn inverse_transformation(sys1: &Expr, sys2: &Expr) -> Vec<Expr> {
    let forward = transform(sys1, sys2, None);
    solve_inverse(
        &symbols(sys1),
        &symbols(sys2),
        &forward,
        [sys1.arg(0), sys2.arg(0)],
    )
}

/// `CoordSystem._indirect_transformation(sys1, sys2)`: through the systems
/// between two that no relation connects.
fn indirect_transformation(sys1: &Expr, sys2: &Expr) -> Vec<Expr> {
    let rel = sys1.arg(3);
    let path = dijkstra(sys1, sys2);
    let relation = |a: &Expr, b: &Expr| {
        crate::containers::dict_get(rel, &crate::containers::tuple(vec![a.clone(), b.clone()]))
    };
    let mut transforms = Vec::new();
    for w in path.windows(2) {
        let [s1, s2] = w else { unreachable!("two") };
        if let Some(r) = relation(s1, s2) {
            transforms.push((r.arg(0).args().to_vec(), r.arg(1).args().to_vec()));
        } else {
            let r = relation(s2, s1).expect("an edge of the graph");
            let (sym2, inv_exprs) = (r.arg(0).args(), r.arg(1).args());
            let sym1: Vec<Expr> = sym2
                .iter()
                .map(|_| crate::symbol::dummy(None, &[]))
                .collect();
            let ret = solve_inverse(sym2, &sym1, inv_exprs, [s2, s1]);
            transforms.push((sym1, ret));
        }
    }
    let mut exprs = sys1.arg(2).args().to_vec();
    for (newsyms, newexprs) in transforms {
        let pairs: Vec<(Expr, Expr)> = newsyms.into_iter().zip(exprs).collect();
        exprs = newexprs.iter().map(|e| subs_list(e, &pairs)).collect();
    }
    exprs
}

/// `CoordSystem._dijkstra(sys1, sys2)`: the names of the systems on the
/// shortest path between two. Which of several shortest paths SymPy takes
/// depends on the order of a set of names.
fn dijkstra(sys1: &Expr, sys2: &Expr) -> Vec<Expr> {
    let mut graph: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for k in crate::containers::dict_keys(sys1.arg(3)) {
        for (a, b) in [(k.arg(0), k.arg(1)), (k.arg(1), k.arg(0))] {
            let mut near = graph.get(a).cloned().unwrap_or_default();
            if !near.contains(b) {
                near.push(b.clone());
            }
            graph.insert(a.clone(), near);
        }
    }
    let (start, end) = (sys1.arg(0), sys2.arg(0));
    for s in [start, end] {
        if graph.get(s).is_none() {
            raise(ErrorKind::KeyError, crate::printing::repr::srepr(s));
        }
    }
    if start == end {
        // The path of the start is empty until a neighbour is visited: out
        // and back.
        return match graph.get(start).expect("a system").as_slice() {
            [n] => vec![start.clone(), n.clone(), start.clone()],
            _ => not_ported("CoordSystem._dijkstra with several shortest paths"),
        };
    }
    // the shortest paths to the systems at each distance
    let mut paths: Vec<Vec<Expr>> = vec![vec![start.clone()]];
    let mut seen = vec![start.clone()];
    while !paths.is_empty() {
        let mut next: Vec<Vec<Expr>> = Vec::new();
        for p in &paths {
            for n in graph.get(p.last().expect("a system")).expect("a system") {
                if !seen.contains(n) {
                    next.push(p.iter().chain([n]).cloned().collect());
                }
            }
        }
        let mut found = next.iter().filter(|p| p.last() == Some(end));
        if let Some(p) = found.next() {
            if found.next().is_some() {
                not_ported("CoordSystem._dijkstra with several shortest paths");
            }
            return p.clone();
        }
        seen.extend(next.iter().map(|p| p.last().expect("a system").clone()));
        paths = next;
    }
    raise(
        ErrorKind::KeyError,
        "Two coordinate systems are not connected.",
    )
}

/// `self.transform(sys, coordinates)`: the entries of the column matrix.
pub fn transform(from: &Expr, to: &Expr, coordinates: Option<&[Expr]>) -> Vec<Expr> {
    let coordinates = match coordinates {
        Some(c) => c.to_vec(),
        None => symbols(from),
    };
    if from == to {
        return coordinates;
    }
    // transf(*coordinates)
    let (signature, exprs) = transformation(from, to);
    let (k, n) = (signature.len(), coordinates.len());
    if k != n {
        raise(
            ErrorKind::BadArgumentsError,
            format!(
                "Lambda takes exactly {k} argument{} ({n} given)",
                if k == 1 { "" } else { "s" }
            ),
        );
    }
    let d: PyDict<Expr, Expr> = signature.into_iter().zip(coordinates).collect();
    exprs.iter().map(|e| e.xreplace(&d)).collect()
}

/// `self.jacobian(sys, coordinates)`.
pub fn jacobian(from: &Expr, to: &Expr, coordinates: Option<&[Expr]>) -> Rows {
    let transformed = transform(from, to, None);
    let variables = symbols(from);
    let result: Rows = transformed
        .iter()
        .map(|f| variables.iter().map(|x| f.diff(x)).collect())
        .collect();
    match coordinates {
        Some(c) => {
            let pairs: Vec<(Expr, Expr)> = variables.into_iter().zip(c.iter().cloned()).collect();
            subs_rows(&result, &pairs)
        }
        None => result,
    }
}

/// `matrix.subs(pairs)`.
pub(crate) fn subs_rows(m: &Rows, pairs: &[(Expr, Expr)]) -> Rows {
    m.iter()
        .map(|r| r.iter().map(|e| subs_list(e, pairs)).collect())
        .collect()
}

/// `self.base_scalars()` (also `coord_functions`).
pub fn base_scalars(sys: &Expr) -> Vec<Expr> {
    (0..sys_dim(sys))
        .map(|i| super::base_scalar_field(sys, &Expr::integer(i as i64)))
        .collect()
}

/// `self.base_vectors()`.
pub fn base_vectors(sys: &Expr) -> Vec<Expr> {
    (0..sys_dim(sys))
        .map(|i| super::base_vector_field(sys, &Expr::integer(i as i64)))
        .collect()
}

/// `self.base_oneforms()`.
pub fn base_oneforms(sys: &Expr) -> Vec<Expr> {
    base_scalars(sys).iter().map(super::differential).collect()
}

// ---------------------------------------------------------------------------
// CoordinateSymbol

/// What `Symbol.__xnew_cached_` finds a `CoordinateSymbol` by.
type Key = (Arc<str>, Vec<(AssumptionKey, bool)>);

thread_local! {
    /// The `_dummy` of each system.
    static DUMMIES: RefCell<PyDict<Expr, Expr>> = RefCell::new(PyDict::new());
    /// The last system and index each cached `CoordinateSymbol` was made
    /// for. `Symbol.__new__` caches by name and assumptions, so two systems
    /// that share a symbol share the object too, and making the second one
    /// changes the `coord_sys` and `index` of the first.
    static LATEST: RefCell<Vec<(Key, (Expr, i64))>> = const { RefCell::new(Vec::new()) };
}

/// Forgets the cached symbols, as a new process.
pub(crate) fn reset() {
    LATEST.with(|l| l.borrow_mut().clear());
    DUMMIES.with(|d| *d.borrow_mut() = PyDict::new());
}

/// `coord_sys._dummy`, the variable of all derivatives by its vectors:
/// `BaseCovarDerivativeOp.__call__` finds a derivative again by it. (Equal
/// systems made apart have the same one here.)
pub(crate) fn own_dummy(sys: &Expr) -> Expr {
    DUMMIES.with(|d| {
        let mut d = d.borrow_mut();
        if d.get(sys).is_none() {
            d.insert(sys.clone(), crate::symbol::dummy(None, &[]));
        }
        d.get(sys).expect("just made").clone()
    })
}

/// `CoordinateSymbol(coord_sys, index, **assumptions)`.
pub fn coordinate_symbol(sys: &Expr, index: i64, assumptions: &[(AssumptionKey, bool)]) -> Expr {
    let name = symbol_name(sys, &Expr::integer(index));
    let e = crate::symbol::coordinate_symbol(name, assumptions, (sys.clone(), index));
    let key = key(&e);
    LATEST.with(|l| {
        let mut l = l.borrow_mut();
        let made = (sys.clone(), index);
        match l.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => *v = made,
            None => l.push((key, made)),
        }
    });
    e
}

fn key(e: &Expr) -> Key {
    let d = e.symbol_data().expect("a CoordinateSymbol");
    (d.name.clone(), d.assumptions_orig.clone())
}

/// `self.coord_sys` and `self.index`.
pub fn system_and_index(e: &Expr) -> (Expr, i64) {
    let k = key(e);
    LATEST
        .with(|l| {
            l.borrow()
                .iter()
                .find_map(|(key, v)| (*key == k).then(|| v.clone()))
        })
        .unwrap_or_else(|| {
            let d = e.symbol_data().expect("a CoordinateSymbol");
            match d.extra.as_deref() {
                Some(SymbolExtra::System { system, index }) => (system.clone(), *index),
                _ => unreachable!("a CoordinateSymbol has one"),
            }
        })
}

/// `self._eval_rewrite(rule, args)` for a CoordSystem `rule`.
pub fn rewrite(e: &Expr, rule: &Expr) -> Expr {
    // e.rewrite(rule): the nodes below first
    if !e.args().is_empty() {
        let args = e.args().iter().map(|a| rewrite(a, rule)).collect();
        return e.func(args);
    }
    if !e.is_cls(C::CoordinateSymbol) {
        return e.clone();
    }
    let sys = system_and_index(e).0;
    let v = transform(rule, &sys, None);
    // (transform may have changed self.index)
    let i = system_and_index(e).1;
    v[place(&Expr::integer(i), v.len())].clone()
}

// ---------------------------------------------------------------------------
// Point

/// `ImmutableDenseMatrix(entries)`: a column.
pub fn column(entries: Vec<Expr>) -> Mat {
    Mat::new(MatClass::ImmutableDense, entries.len(), 1, entries)
}

/// `ImmutableDenseMatrix(rows)`.
pub fn matrix(rows: Rows) -> Mat {
    let (r, c) = (rows.len(), rows.first().map_or(0, Vec::len));
    let entries = rows.into_iter().flatten().collect();
    Mat::new(MatClass::ImmutableDense, r, c, entries)
}

/// `Point(coord_sys, coords)`.
pub fn point(sys: &Expr, coords: &Mat) -> Expr {
    let coords = coords.convert(MatClass::ImmutableDense);
    node(C::DiffgeomPoint, vec![sys.clone(), coords.to_expr()])
}

/// `self.coords(sys)`.
pub fn point_coords(p: &Expr, sys: Option<&Expr>) -> Mat {
    let coords = p.arg(1).as_mat().expect("the coordinates of a Point");
    match sys {
        Some(sys) if sys != p.arg(0) => column(transform(p.arg(0), sys, Some(&coords.flat()))),
        _ => coords.clone(),
    }
}

/// `cls(*args)`: rebuilds an object of `sympy.diffgeom`.
pub(crate) fn rebuild(cls: C, args: Vec<Expr>) -> Expr {
    use super::fields as f;
    let relations = |d: &Expr| {
        crate::containers::dict_items(d)
            .into_iter()
            .map(|(k, v)| {
                let sides = (v.arg(0).args().to_vec(), v.arg(1).args().to_vec());
                ((k.arg(0).clone(), k.arg(1).clone()), sides)
            })
            .collect()
    };
    match (cls, args.as_slice()) {
        (C::Manifold | C::Patch, [name, _]) if name.is_cls(C::Str) => node(cls, args),
        (C::CoordSystem, [name, patch, symbols, r])
            if name.is_cls(C::Str) && symbols.is_cls(C::Tuple) && r.is_cls(C::Dict) =>
        {
            let symbols = symbols.args().iter().filter(|s| s.symbol_data().is_some());
            let symbols = Some(symbols.map(canonical_symbol).collect());
            coord_system(name.clone(), patch.clone(), symbols, relations(r))
        }
        (C::DiffgeomPoint, [sys, m]) if let Some(m) = m.as_mat() => point(sys, m),
        (
            C::DiffgeomPoint | C::BaseScalarField | C::BaseVectorField | C::BaseCovarDerivativeOp,
            _,
        ) => node(cls, args),
        (C::DiffgeomCommutator, [a, b]) => f::commutator(a, b),
        (C::Differential, [a]) => f::differential(a),
        (C::DiffgeomTensorProduct, args) => f::tensor_product(args),
        (C::WedgeProduct, args) => f::wedge_product(args),
        (C::LieDerivative, [a, b]) => f::lie_derivative(a, b),
        (C::CovarDerivativeOp, [a, b]) => f::covar_derivative_op(a, b),
        _ => not_ported(format!("{cls:?}.func with these args")),
    }
}

/// The name of a manifold, a patch or a coordinate system.
pub(crate) fn name(e: &Expr) -> &str {
    e.arg(0).name().unwrap_or_default()
}

/// `hasattr(field, '_coord_sys')`.
pub(crate) fn has_coord_sys(field: &Expr) -> bool {
    matches!(
        field.cls(),
        C::BaseScalarField | C::BaseVectorField | C::DiffgeomPoint | C::BaseCovarDerivativeOp
    )
}
