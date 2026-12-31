//! `sympy.tensor.tensor`: tensors with abstract index notation.
//!
//! The attributes SymPy's constructors and `doit` set on an object
//! (`_index_structure`, `_free`, `_coeff`, ...) are its [`TensState`]. Like
//! SymPy's, they play no part in comparing objects.

use rsympy_num::HashMap;
use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::combinatorics::group::P;
use crate::combinatorics::perm::{self, Af};
use crate::combinatorics::tensor_can::{
    self, Counted, Dummies, Sym, bsgs_direct_product, canonicalize_bases, symmetric_group_sgs,
};
use crate::compare::{default_sort_key, key_lt, py_sort_by};
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch::iterate;
use crate::py::PyDict;
use crate::symbol::symbol;

/// A dict of indices to indices.
pub type Repl = PyDict<Expr, Expr>;

// ---------------------------------------------------------------------------
// _IndexStructure

/// The `free` and `dum` of an `_IndexStructure`: indices with their
/// positions, and pairs of contracted positions.
type FreeDum = (Vec<(Expr, usize)>, Vec<(usize, usize)>);

/// `_IndexStructure`: the free indices with their positions, the pairs of
/// positions (contravariant, covariant) of the dummy ones, and all indices.
#[derive(Clone, Debug, PartialEq)]
pub struct IndexStructure {
    pub free: Vec<(Expr, usize)>,
    pub dum: Vec<(usize, usize)>,
    pub index_types: Vec<Expr>,
    pub indices: Vec<Expr>,
}

/// `dummy_name_gen` of `_get_generator_for_dummy_indices`.
struct DummyNames(HashMap<Expr, i64>);

impl DummyNames {
    fn new<'a>(free: impl IntoIterator<Item = &'a Expr>) -> DummyNames {
        let mut cdt: HashMap<Expr, i64> = HashMap::default();
        // start higher than the free indices that have the name of a dummy
        for index in free {
            let typ = index_type(index);
            let mut parts = index_name(index).split('_');
            if parts.next() != Some(dummy_name(typ)) {
                continue;
            }
            let Some(n) = parts.next() else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            let Ok(n) = n.trim().parse::<i64>() else {
                raise(
                    ErrorKind::ValueError,
                    format!("invalid literal for int() with base 10: '{n}'"),
                )
            };
            let c = cdt.entry(typ.clone()).or_insert(0);
            *c = (*c).max(n + 1);
        }
        DummyNames(cdt)
    }

    fn next(&mut self, typ: &Expr) -> String {
        let n = self.0.entry(typ.clone()).or_insert(0);
        *n += 1;
        format!("{}_{}", dummy_name(typ), *n - 1)
    }
}

impl IndexStructure {
    pub fn new(
        free: Vec<(Expr, usize)>,
        mut dum: Vec<(usize, usize)>,
        index_types: Vec<Expr>,
        indices: Vec<Expr>,
    ) -> IndexStructure {
        dum.in_order_by_key(|x| x.0);
        IndexStructure {
            free,
            dum,
            index_types,
            indices,
        }
    }

    /// `self._ext_rank`.
    pub fn ext_rank(&self) -> usize {
        self.free.len() + 2 * self.dum.len()
    }

    /// `_IndexStructure.from_indices(*indices)`.
    pub fn from_indices(indices: &[Expr]) -> IndexStructure {
        let (free, mut dum) = IndexStructure::free_dum_from_indices(indices);
        let index_types = indices.iter().map(|i| index_type(i).clone()).collect();
        let indices = IndexStructure::replace_dummy_names(indices.to_vec(), &free, &mut dum);
        IndexStructure::new(free, dum, index_types, indices)
    }

    /// `_IndexStructure.from_components_free_dum(components, free, dum)`.
    pub fn from_components_free_dum(
        components: &[Expr],
        free: Vec<(Expr, usize)>,
        mut dum: Vec<(usize, usize)>,
    ) -> IndexStructure {
        let index_types: Vec<Expr> = components.iter().flat_map(head_index_types).collect();
        let mut indices: Vec<Option<Expr>> = vec![None; free.len() + 2 * dum.len()];
        let mut put = |i: usize, idx: Expr| match indices.get_mut(i) {
            Some(x) => *x = Some(idx),
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        };
        for (idx, pos) in &free {
            put(*pos, idx.clone());
        }
        let mut names = DummyNames::new(free.iter().map(|x| &x.0));
        for &(pos1, pos2) in &dum {
            let Some(typ1) = index_types.get(pos1) else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            let name = names.next(typ1);
            put(pos1, tensor_index(&name, typ1, true));
            put(pos2, tensor_index(&name, typ1, false));
        }
        let Some(indices) = indices.into_iter().collect::<Option<Vec<_>>>() else {
            not_ported("an _IndexStructure with a position that no index takes")
        };
        let indices = IndexStructure::replace_dummy_names(indices, &free, &mut dum);
        IndexStructure::new(free, dum, index_types, indices)
    }

    /// `_IndexStructure._free_dum_from_indices(*indices)`.
    pub fn free_dum_from_indices(indices: &[Expr]) -> FreeDum {
        if let [i] = indices {
            return (vec![(i.clone(), 0)], vec![]);
        }
        let mut is_free = vec![true; indices.len()];
        let mut index_dict: HashMap<(&str, &Expr), (bool, usize)> = HashMap::default();
        let mut dum = vec![];
        for (i, index) in indices.iter().enumerate() {
            let key = (index_name(index), index_type(index));
            let contr = is_up(index);
            match index_dict.get(&key) {
                // found a pair of dummy indices
                Some(&(is_contr, pos)) => {
                    if is_contr == contr {
                        let kind = if contr { "contravariant" } else { "covariant" };
                        raise(
                            ErrorKind::ValueError,
                            format!("two equal {kind} indices in slots {pos} and {i}"),
                        );
                    }
                    is_free[pos] = false;
                    is_free[i] = false;
                    dum.push(if contr { (i, pos) } else { (pos, i) });
                }
                None => {
                    index_dict.insert(key, (contr, i));
                }
            }
        }
        let mut free: Vec<(Expr, usize)> = indices
            .iter()
            .cloned()
            .zip(0..)
            .filter(|(_, i)| is_free[*i])
            .collect();
        py_sort_by(&mut free, |a, b| {
            if a.0 != b.0 {
                index_lt(&a.0, &b.0)
            } else {
                a.1 < b.1
            }
        });
        (free, dum)
    }

    /// `_IndexStructure._replace_dummy_names(indices, free, dum)`.
    fn replace_dummy_names(
        mut indices: Vec<Expr>,
        free: &[(Expr, usize)],
        dum: &mut [(usize, usize)],
    ) -> Vec<Expr> {
        dum.in_order_by_key(|x| x.0);
        if indices.len() != free.len() + 2 * dum.len() {
            raise(ErrorKind::AssertionError, "");
        }
        let mut names = DummyNames::new(free.iter().map(|x| &x.0));
        for &(ipos1, ipos2) in dum.iter() {
            let typ1 = index_type(&indices[ipos1]).clone();
            let name = names.next(&typ1);
            indices[ipos1] = tensor_index(&name, &typ1, true);
            indices[ipos2] = tensor_index(&name, &typ1, false);
        }
        indices
    }

    /// `self.get_free_indices()`: sorted by their position.
    pub fn get_free_indices(&self) -> Vec<Expr> {
        sorted_by_position(&self.free)
    }

    /// `self._get_sorted_free_indices_for_canon()`.
    fn sorted_free(&self) -> Vec<(Expr, usize)> {
        let mut v = self.free.clone();
        py_sort_by(&mut v, |a, b| index_lt(&a.0, &b.0));
        v
    }

    /// `self.indices_canon_args()`: `(g, dummies, msym)`.
    pub fn indices_canon_args(&self) -> (Af, Vec<Vec<usize>>, Vec<Sym>) {
        let n = self.ext_rank();
        let mut g = vec![usize::MAX; n];
        g.extend([n, n + 1]);
        // ordered indices: first the free indices, ordered by types, then the
        // dummy indices, ordered by types and contravariant before covariant;
        // g[position in tensor] = position in ordered indices
        for (i, (_, ipos)) in self.sorted_free().iter().enumerate() {
            g[*ipos] = i;
        }
        let mut pos = self.free.len();
        let mut dummies: Vec<Vec<usize>> = vec![];
        let mut msym = vec![];
        let mut prev: Option<&Expr> = None;
        for &(ipos1, ipos2) in &self.dum {
            g[ipos1] = pos;
            g[ipos2] = pos + 1;
            let typ = &self.index_types[ipos1];
            if prev != Some(typ) {
                dummies.push(vec![]);
                prev = Some(typ);
                msym.push(metric_symmetry_to_msym(typ));
            }
            dummies
                .last_mut()
                .expect("just pushed")
                .extend([pos, pos + 1]);
            pos += 2;
        }
        (g, dummies, msym)
    }

    /// `self.perm2tensor(g)`: the structure of the permutation `g`.
    pub fn perm2tensor(&self, g: &[usize]) -> IndexStructure {
        let sorted_free = self.sorted_free();
        let permutation = self.indices_canon_args().0;
        let rank = self.ext_rank();
        // the lexicographically sorted index types and indices
        let mut at = vec![0; rank];
        for i in 0..rank {
            at[permutation[i]] = i;
        }
        let nfree = sorted_free.len();
        let mut dum = vec![(0, 0); (rank - nfree) / 2];
        let mut free = vec![];
        let mut index_types = vec![];
        let mut indices = vec![];
        let too_far = || raise(ErrorKind::IndexError, "list index out of range");
        for i in 0..rank {
            let Some(&gi) = g.get(i) else { too_far() };
            if gi > isize::MAX as usize {
                not_ported("perm2tensor with a place counted from the end");
            }
            if gi >= rank {
                too_far();
            }
            index_types.push(self.index_types[at[gi]].clone());
            indices.push(self.indices[at[gi]].clone());
            if gi < nfree {
                let ind = sorted_free[gi].0.clone();
                if index_types[i] != *index_type(&ind) {
                    raise(ErrorKind::AssertionError, "");
                }
                free.push((ind, i));
            } else {
                let j = gi - nfree;
                if j % 2 == 1 {
                    dum[j / 2].1 = i;
                } else {
                    dum[j / 2].0 = i;
                }
            }
        }
        IndexStructure::new(free, dum, index_types, indices)
    }
}

fn sorted_by_position(free: &[(Expr, usize)]) -> Vec<Expr> {
    let mut v: Vec<_> = free.iter().collect();
    v.in_order_by_key(|x| x.1);
    v.into_iter().map(|x| x.0.clone()).collect()
}

/// `metric_symmetry_to_msym(typ.metric)`: the symmetry of the metric as
/// `canonicalize` takes it.
fn metric_symmetry_to_msym(typ: &Expr) -> Sym {
    let metric = metric(typ);
    if metric.is_py_none() {
        return None;
    }
    symmetry_to_msym(head_symmetry(&metric))
}

fn symmetry_to_msym(sym: &Expr) -> Sym {
    if *sym == fully_symmetric(2) {
        Some(0)
    } else if *sym == fully_symmetric(-2) {
        Some(1)
    } else {
        None
    }
}

/// `components_canon_args(components)`.
fn components_canon_args(components: &[Expr]) -> Vec<Counted> {
    let mut numtyp: Vec<(&Expr, usize)> = vec![];
    for t in components {
        match numtyp.last_mut() {
            Some((prev, n)) if *prev == t => *n += 1,
            _ => numtyp.push((t, 1)),
        }
    }
    numtyp
        .into_iter()
        .map(|(h, n)| {
            let sym = match head_comm(h) {
                c @ (0 | 1) => Some(c as i64),
                c => get_comm(c, c),
            };
            let (base, gens) = symmetry_bsgs(head_symmetry(h));
            (base, gens, n, sym)
        })
        .collect()
}

// ---------------------------------------------------------------------------
// _TensorManager

/// The state of `TensorManager`: how tensors of the commutation groups
/// commute.
struct Manager {
    comm: Vec<HashMap<usize, Sym>>,
    /// `_comm_symbols2i`; `_comm_i2symbol` is its inverse.
    symbols: Vec<Expr>,
}

impl Manager {
    fn new() -> Manager {
        let mut comm = vec![HashMap::default(); 3];
        for i in 0..3 {
            comm[0].insert(i, Some(0));
            comm[i].insert(0, Some(0));
        }
        comm[1].insert(1, Some(1));
        comm[2].insert(1, None);
        comm[1].insert(2, None);
        Manager {
            comm,
            symbols: (0..3).map(Expr::integer).collect(),
        }
    }

    fn symbol2i(&mut self, i: &Expr) -> usize {
        if let Some(n) = self.symbols.iter().position(|x| x == i) {
            return n;
        }
        let n = self.comm.len();
        self.comm.push(HashMap::from_iter([(0, Some(0))]));
        self.comm[0].insert(n, Some(0));
        self.symbols.push(i.clone());
        n
    }
}

thread_local! {
    static MANAGER: RefCell<Manager> = RefCell::new(Manager::new());
}

/// `TensorManager.clear()`.
pub fn manager_clear() {
    MANAGER.set(Manager::new());
}

/// `TensorManager.comm_symbols2i(i)`.
pub fn comm_symbols2i(i: &Expr) -> usize {
    MANAGER.with_borrow_mut(|m| m.symbol2i(i))
}

/// `TensorManager._comm_symbols2i`, in order: the item at `n` has number `n`.
pub fn manager_symbols() -> Vec<Expr> {
    MANAGER.with_borrow(|m| m.symbols.clone())
}

/// `TensorManager.comm`, each row in the order of the keys.
pub fn manager_comm() -> Vec<Vec<(usize, Sym)>> {
    let row = |r: &HashMap<usize, Sym>| {
        let mut v: Vec<(usize, Sym)> = r.iter().map(|(k, c)| (*k, *c)).collect();
        v.in_order_by_key(|x| x.0);
        v
    };
    MANAGER.with_borrow(|m| m.comm.iter().map(row).collect())
}

/// `TensorManager.comm_i2symbol(i)`.
pub fn comm_i2symbol(i: usize) -> Expr {
    MANAGER.with_borrow(|m| match m.symbols.get(i) {
        Some(x) => x.clone(),
        None => raise(ErrorKind::KeyError, i.to_string()),
    })
}

/// `TensorManager.set_comm(i, j, c)`.
pub fn set_comm(i: &Expr, j: &Expr, c: Sym) {
    if !matches!(c, None | Some(0 | 1)) {
        raise(
            ErrorKind::ValueError,
            "`c` can assume only the values 0, 1 or None",
        );
    }
    MANAGER.with_borrow_mut(|m| {
        let (ni, nj) = (m.symbol2i(i), m.symbol2i(j));
        m.comm[ni].insert(nj, c);
        m.comm[nj].insert(ni, c);
    });
}

/// `TensorManager.get_comm(i, j)`.
pub fn get_comm(i: usize, j: usize) -> Sym {
    MANAGER.with_borrow(|m| {
        let Some(row) = m.comm.get(i) else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        *row.get(&j)
            .unwrap_or(&if i == 0 || j == 0 { Some(0) } else { None })
    })
}

// ---------------------------------------------------------------------------
// the state of objects

/// What SymPy keeps on an object besides its `args`.
#[derive(Debug)]
pub enum TensState {
    /// `TensorIndexType._autogenerated`: how many indices got a made-up
    /// name.
    IndexType(AtomicUsize),
    /// A `Tensor` or `WildTensor`.
    Tensor {
        structure: IndexStructure,
        is_canon_bp: bool,
    },
    TensMul(TensMulState),
    /// `TensorElement._free_indices`.
    Element(Vec<Expr>),
    PartialDerivative {
        indices: Vec<Expr>,
        free: Vec<(Expr, usize)>,
        dum: Vec<(usize, usize)>,
    },
}

#[derive(Clone, Debug)]
pub struct TensMulState {
    pub indices: Vec<Expr>,
    pub free: Vec<(Expr, usize)>,
    pub dum: Vec<(usize, usize)>,
    pub structure: IndexStructure,
    pub coeff: Expr,
    pub is_canon_bp: bool,
}

// (none of it is in `_hashable_content`)
impl PartialEq for TensState {
    fn eq(&self, _: &TensState) -> bool {
        true
    }
}
impl Eq for TensState {}
impl std::hash::Hash for TensState {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

pub(crate) fn node(cls: C, args: Vec<Expr>, state: TensState) -> Expr {
    Expr::make(cls, Data::Tens(Arc::new(state)), args)
}

fn state(e: &Expr) -> Option<&TensState> {
    match e.data() {
        Data::Tens(s) => Some(s),
        _ => None,
    }
}

pub(crate) fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

/// `t._index_structure`.
pub(crate) fn structure(t: &Expr) -> &IndexStructure {
    try_structure(t).unwrap_or_else(|| no_attribute(t, "_index_structure"))
}

fn try_structure(t: &Expr) -> Option<&IndexStructure> {
    match state(t)? {
        TensState::Tensor { structure, .. } => Some(structure),
        TensState::TensMul(m) => Some(&m.structure),
        _ => None,
    }
}

fn mul_state(t: &Expr) -> &TensMulState {
    match state(t) {
        Some(TensState::TensMul(m)) => m,
        _ => no_attribute(t, "_indices"),
    }
}

/// `isinstance(e, TensExpr)`.
pub fn is_tens_expr(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Tensor
            | C::WildTensor
            | C::TensMul
            | C::TensAdd
            | C::TensorElement
            | C::PartialDerivative
    )
}

/// `isinstance(e, Tensor)`.
pub fn is_tensor(e: &Expr) -> bool {
    matches!(e.cls(), C::Tensor | C::WildTensor)
}

/// `isinstance(e, TensorIndex)`.
pub fn is_index(e: &Expr) -> bool {
    matches!(e.cls(), C::TensorIndex | C::WildTensorIndex)
}

/// `isinstance(e, TensorHead)`.
pub fn is_head(e: &Expr) -> bool {
    matches!(e.cls(), C::TensorHead | C::WildTensorHead)
}

// ---------------------------------------------------------------------------
// TensorIndexType

/// The arguments of `TensorIndexType(...)` that have defaults.
#[derive(Default)]
pub struct IndexTypeOptions {
    pub dummy_name: Option<Expr>,
    pub dim: Option<Expr>,
    pub eps_dim: Option<Expr>,
    pub metric_symmetry: Option<Expr>,
    pub metric_name: Option<Expr>,
}

/// `TensorIndexType(name, ...)`; names are Symbols already.
pub fn tensor_index_type(name: &Expr, o: IndexTypeOptions) -> Expr {
    let dummy_name = o
        .dummy_name
        .unwrap_or_else(|| match name.to_string().chars().next() {
            Some(c) => symbol(&c.to_string()),
            None => raise(ErrorKind::IndexError, "string index out of range"),
        });
    let dim = o.dim.unwrap_or_else(|| {
        let Some(n) = dummy_name.name() else {
            no_attribute(&dummy_name, "name")
        };
        symbol(&format!("dim_{n}"))
    });
    let args = vec![
        name.clone(),
        dummy_name,
        dim.clone(),
        o.eps_dim.unwrap_or(dim),
        o.metric_symmetry.unwrap_or_else(s::one),
        o.metric_name.unwrap_or_else(|| symbol("metric")),
    ];
    index_type_node(args)
}

pub(crate) fn index_type_node(args: Vec<Expr>) -> Expr {
    node(
        C::TensorIndexType,
        args,
        TensState::IndexType(AtomicUsize::new(0)),
    )
}

fn name_of(e: &Expr) -> &str {
    e.arg(0)
        .name()
        .unwrap_or_else(|| no_attribute(e.arg(0), "name"))
}

/// `typ.name`.
pub fn type_name(typ: &Expr) -> &str {
    name_of(typ)
}

/// `typ.dummy_name`.
pub fn dummy_name(typ: &Expr) -> &str {
    typ.arg(1)
        .name()
        .unwrap_or_else(|| no_attribute(typ.arg(1), "name"))
}

/// `typ.dim`.
pub fn dim(typ: &Expr) -> &Expr {
    typ.arg(2)
}

/// `typ.metric`.
pub fn metric(typ: &Expr) -> Expr {
    if typ.arg(4).is_py_none() {
        return Expr::py_none();
    }
    let symmetry = match typ.arg(4).as_int().and_then(|i| i.as_i64()) {
        Some(0) => no_symmetry(2),
        Some(1) => fully_symmetric(2),
        Some(-1) => fully_symmetric(-2),
        _ => raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'symmetry'",
        ),
    };
    tensor_head(
        typ.arg(5),
        &[typ.clone(), typ.clone()],
        Some(&symmetry),
        None,
    )
}

/// `typ.delta`.
pub fn delta(typ: &Expr) -> Expr {
    tensor_head(
        &symbol("KD"),
        &[typ.clone(), typ.clone()],
        Some(&fully_symmetric(2)),
        None,
    )
}

/// `typ.epsilon`.
pub fn epsilon(typ: &Expr) -> Option<Expr> {
    let n = typ.arg(3).as_int()?;
    let Some(n) = n.as_i64().filter(|n| n.abs() < 1000) else {
        not_ported("TensorIndexType.epsilon in this many dimensions")
    };
    let types = vec![typ.clone(); n.max(0) as usize];
    Some(tensor_head(
        &symbol("Eps"),
        &types,
        Some(&fully_symmetric(-n)),
        None,
    ))
}

fn type_lt(a: &Expr, b: &Expr) -> bool {
    type_name(a) < type_name(b)
}

// ---------------------------------------------------------------------------
// TensorIndex

/// `TensorIndex(name, tensor_index_type, is_up)`.
pub fn tensor_index(name: &str, typ: &Expr, up: bool) -> Expr {
    tensor_index_sym(&symbol(name), typ, up)
}

/// `TensorIndex(name, tensor_index_type, is_up)` for a Symbol.
pub fn tensor_index_sym(name: &Expr, typ: &Expr, up: bool) -> Expr {
    Expr::make(
        C::TensorIndex,
        Data::None,
        vec![name.clone(), typ.clone(), boolean(up)],
    )
}

/// The object that Python keeps with these `args` and attributes, after
/// methods that change them.
pub(crate) fn from_attributes(class: &str, args: Vec<Expr>, attrs: &[(String, Obj)]) -> Expr {
    match class {
        "TensorIndexType" => index_type_node(args),
        "TensAdd" => Expr::make(C::TensAdd, Data::None, args),
        "TensMul" => {
            let get = |name: &str| attribute(attrs, name);
            let Obj::Inst(s) = get("_index_structure") else {
                not_ported("a TensMul without its indices");
            };
            let Obj::Expr(coeff) = get("_coeff") else {
                not_ported("a TensMul without its coefficient");
            };
            let own = s.attributes();
            let state = TensMulState {
                indices: expressions(&get("_indices")),
                free: free_of(&get("_free")),
                dum: dum_of(&get("_dum")),
                structure: IndexStructure {
                    free: free_of(&attribute(&own, "free")),
                    dum: dum_of(&attribute(&own, "dum")),
                    index_types: expressions(&attribute(&own, "index_types")),
                    indices: expressions(&attribute(&own, "indices")),
                },
                coeff,
                is_canon_bp: matches!(get("_is_canon_bp"), Obj::Bool(true)),
            };
            node(C::TensMul, args, TensState::TensMul(state))
        }
        _ => not_ported(format!("the attributes of a {class}")),
    }
}

/// Sets how many made-up names a `TensorIndexType` gave.
pub(crate) fn set_autogenerated(typ: &Expr, attrs: &[(String, Obj)]) {
    if let (Some(TensState::IndexType(n)), Obj::List(l)) =
        (state(typ), attribute(attrs, "_autogenerated"))
    {
        n.store(l.borrow().len(), Ordering::Relaxed);
    }
}

fn attribute(attrs: &[(String, Obj)], name: &str) -> Obj {
    match attrs.iter().find(|(k, _)| k == name) {
        Some((_, v)) => v.clone(),
        None => not_ported(format!("a tensor without {name}")),
    }
}

fn expressions(o: &Obj) -> Vec<Expr> {
    let one = |o: Obj| match o {
        Obj::Expr(e) => e,
        o => not_ported(format!("{o:?} among the indices of a tensor")),
    };
    iterate(o).into_iter().map(one).collect()
}

fn position(o: &Obj) -> usize {
    match o {
        Obj::Int(i) => i.as_usize(),
        _ => None,
    }
    .unwrap_or_else(|| not_ported(format!("{o:?} as the position of an index")))
}

/// `[(index, position), ...]`
fn free_of(o: &Obj) -> Vec<(Expr, usize)> {
    let one = |o: Obj| match &iterate(&o)[..] {
        [Obj::Expr(i), p] => (i.clone(), position(p)),
        _ => not_ported(format!("{o:?} as a free index")),
    };
    iterate(o).into_iter().map(one).collect()
}

/// `[(position, position), ...]`
fn dum_of(o: &Obj) -> Vec<(usize, usize)> {
    let one = |o: Obj| match &iterate(&o)[..] {
        [a, b] => (position(a), position(b)),
        _ => not_ported(format!("{o:?} as a pair of dummy indices")),
    };
    iterate(o).into_iter().map(one).collect()
}

/// `WildTensorIndex(name, tensor_index_type, is_up, ignore_updown)`.
pub fn wild_tensor_index(name: &Expr, typ: &Expr, up: bool, ignore_updown: bool) -> Expr {
    Expr::make(
        C::WildTensorIndex,
        Data::None,
        vec![
            name.clone(),
            typ.clone(),
            boolean(up),
            boolean(ignore_updown),
        ],
    )
}

/// The name an index gets for `name=True`.
pub fn autogenerated_name(typ: &Expr) -> Expr {
    let Some(TensState::IndexType(n)) = state(typ) else {
        no_attribute(typ, "_autogenerated")
    };
    symbol(&format!("_i{}", n.fetch_add(1, Ordering::Relaxed)))
}

/// `index.name`.
pub fn index_name(i: &Expr) -> &str {
    if !is_index(i) {
        no_attribute(i, "name");
    }
    name_of(i)
}

/// `index.tensor_index_type`.
pub fn index_type(i: &Expr) -> &Expr {
    if !is_index(i) {
        no_attribute(i, "tensor_index_type");
    }
    i.arg(1)
}

/// `index.is_up`, as a condition.
pub fn is_up(i: &Expr) -> bool {
    if !is_index(i) {
        no_attribute(i, "is_up");
    }
    i.arg(2).truthy()
}

/// `index.ignore_updown`.
pub fn ignore_updown(i: &Expr) -> bool {
    i.arg(3).truthy()
}

/// `-index`.
pub fn neg_index(i: &Expr) -> Expr {
    let name = symbol(index_name(i));
    match i.cls() {
        C::WildTensorIndex => wild_tensor_index(&name, i.arg(1), !is_up(i), ignore_updown(i)),
        _ => tensor_index_sym(&name, i.arg(1), !is_up(i)),
    }
}

/// `a < b` for indices.
fn index_lt(a: &Expr, b: &Expr) -> bool {
    let (ta, tb) = (index_type(a), index_type(b));
    if ta != tb {
        type_lt(ta, tb)
    } else {
        index_name(a) < index_name(b)
    }
}

// ---------------------------------------------------------------------------
// TensorSymmetry

/// A base and strong generating set.
pub type Bsgs = (Vec<usize>, Vec<P>);

/// The identity of `n` elements, as a generator.
fn unit(n: usize) -> P {
    Rc::new(perm::identity(n))
}

/// `p._array_form`.
pub(crate) fn array_form(p: &Expr) -> &[usize] {
    match p.permutation() {
        Some(p) => p,
        None => not_ported(format!("a {} as a Permutation", p.class_name())),
    }
}

/// `Permutation(array_form)`.
pub(crate) fn permutation(p: Af) -> Expr {
    perm::permutation(p)
}

/// `TensorSymmetry(base, generators)`.
pub fn tensor_symmetry((base, gens): &Bsgs) -> Expr {
    let base = base.iter().map(|&i| Expr::integer(i as i64)).collect();
    let gens = gens.iter().map(|g| permutation(g.to_vec())).collect();
    tensor_symmetry_args(tuple(base), tuple(gens))
}

pub(crate) fn tensor_symmetry_args(base: Expr, gens: Expr) -> Expr {
    Expr::make(C::TensorSymmetry, Data::None, vec![base, gens])
}

/// `(symmetry.base, symmetry.generators)`.
pub fn symmetry_bsgs(sym: &Expr) -> Bsgs {
    let base = sym
        .arg(0)
        .args()
        .iter()
        .map(|i| match i.as_int().and_then(|i| i.as_u64()) {
            Some(i) => i as usize,
            None => not_ported("a TensorSymmetry with this base"),
        })
        .collect();
    let gens = sym
        .arg(1)
        .args()
        .iter()
        .map(|p| Rc::new(array_form(p).to_vec()))
        .collect();
    (base, gens)
}

/// `symmetry.rank`.
pub fn symmetry_rank(sym: &Expr) -> i64 {
    match sym.arg(1).args().first() {
        Some(p) => array_form(p).len() as i64 - 2,
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `TensorType(index_types, symmetry)`.
pub fn tensor_type(types: Vec<Expr>, symmetry: Expr) -> Expr {
    let args = vec![tuple(types), symmetry];
    Expr::make(C::TensorType, Data::None, args)
}

/// `TensorType.types`: the index types without repetitions.
pub fn type_types(e: &Expr) -> Vec<Expr> {
    let mut types: Vec<Expr> = vec![];
    for t in e.arg(0).args() {
        if !types.contains(t) {
            types.push(t.clone());
        }
    }
    types.in_order_by(|a, b| type_name(a).cmp(type_name(b)));
    types
}

/// `TensorSymmetry.fully_symmetric(rank)`.
pub fn fully_symmetric(rank: i64) -> Expr {
    tensor_symmetry(&if rank == 0 {
        (vec![], vec![unit(2)])
    } else {
        symmetric_group_sgs(rank.unsigned_abs() as usize, rank < 0)
    })
}

/// `TensorSymmetry.direct_product(*args)`.
pub fn direct_product(args: &[i64]) -> Expr {
    let (mut base, mut sgs) = (vec![], vec![unit(2)]);
    for &arg in args {
        if arg != 0 {
            let (b2, g2) = symmetric_group_sgs(arg.unsigned_abs() as usize, arg < 0);
            (base, sgs) = bsgs_direct_product(&base, &sgs, &b2, &g2, true);
        }
    }
    tensor_symmetry(&(base, sgs))
}

/// `TensorSymmetry.riemann()`.
pub fn riemann_symmetry() -> Expr {
    tensor_symmetry(&tensor_can::riemann_bsgs())
}

/// `TensorSymmetry.no_symmetry(rank)`.
pub fn no_symmetry(rank: usize) -> Expr {
    tensor_symmetry(&(vec![], vec![unit(rank + 2)]))
}

// ---------------------------------------------------------------------------
// TensorHead

fn check_symmetry(index_types: &[Expr], symmetry: Option<&Expr>) -> Expr {
    match symmetry {
        None => no_symmetry(index_types.len()),
        Some(s) if symmetry_rank(s) == index_types.len() as i64 => s.clone(),
        Some(_) => raise(ErrorKind::AssertionError, ""),
    }
}

/// `TensorHead(name, index_types, symmetry, comm)`; `name` is a Symbol.
pub fn tensor_head(
    name: &Expr,
    index_types: &[Expr],
    symmetry: Option<&Expr>,
    comm: Option<&Expr>,
) -> Expr {
    if !name.is_Symbol() {
        raise(ErrorKind::ValueError, "invalid name");
    }
    let symmetry = check_symmetry(index_types, symmetry);
    Expr::make(
        C::TensorHead,
        Data::None,
        vec![
            name.clone(),
            tuple(index_types.to_vec()),
            symmetry,
            comm.cloned().unwrap_or_else(s::zero),
        ],
    )
}

/// `WildTensorHead(name, index_types, symmetry, comm, unordered_indices)`.
pub fn wild_tensor_head(
    name: &Expr,
    index_types: &[Expr],
    symmetry: Option<&Expr>,
    comm: Option<&Expr>,
    unordered_indices: bool,
) -> Expr {
    if !name.is_Symbol() {
        raise(ErrorKind::ValueError, "invalid name");
    }
    let symmetry = check_symmetry(index_types, symmetry);
    if symmetry != no_symmetry(index_types.len()) {
        raise(
            ErrorKind::NotImplementedError,
            "Wild matching based on symmetry is not implemented.",
        );
    }
    Expr::make(
        C::WildTensorHead,
        Data::None,
        vec![
            name.clone(),
            tuple(index_types.to_vec()),
            symmetry,
            comm.cloned().unwrap_or_else(s::zero),
            boolean(unordered_indices),
        ],
    )
}

/// `head.name`.
pub fn head_name(h: &Expr) -> &str {
    name_of(h)
}

/// `head.index_types`.
pub fn head_index_types(h: &Expr) -> Vec<Expr> {
    h.arg(1).args().to_vec()
}

/// `head.symmetry`.
pub fn head_symmetry(h: &Expr) -> &Expr {
    h.arg(2)
}

/// `head.comm`.
pub fn head_comm(h: &Expr) -> usize {
    comm_symbols2i(h.arg(3))
}

/// `head.commutes_with(other)`.
pub fn head_commutes_with(h: &Expr, other: &Expr) -> Sym {
    get_comm(head_comm(h), head_comm(other))
}

/// `a < b` for lists, with `==` and `<` of the items.
fn list_lt<T: PartialEq>(a: &[T], b: &[T], lt: impl Fn(&T, &T) -> bool) -> bool {
    match a.iter().zip(b).find(|(x, y)| x != y) {
        Some((x, y)) => lt(x, y),
        None => a.len() < b.len(),
    }
}

fn head_lt(a: &Expr, b: &Expr) -> bool {
    let (na, nb) = (head_name(a), head_name(b));
    if na != nb {
        return na < nb;
    }
    list_lt(a.arg(1).args(), b.arg(1).args(), type_lt)
}

/// `a < b` and `b < a` for two index types, indices or heads.
pub(crate) fn less(a: &Expr, b: &Expr) -> Option<(bool, bool)> {
    let lt: fn(&Expr, &Expr) -> bool = if is_index(a) && is_index(b) {
        index_lt
    } else if is_head(a) && is_head(b) {
        head_lt
    } else if a.is_cls(C::TensorIndexType) && b.is_cls(C::TensorIndexType) {
        type_lt
    } else {
        return None;
    };
    Some((lt(a, b), lt(b, a)))
}

/// `head(*indices)`, for indices that are TensorIndex objects or Symbols
/// (up) or their negatives (down).
pub fn call_head(h: &Expr, indices: &[Expr]) -> Expr {
    match h.cls() {
        C::WildTensorHead => tensor_doit(&wild_tensor(h, indices.to_vec(), false)),
        _ => tensor_doit(&tensor(h, indices.to_vec(), false)),
    }
}

// ---------------------------------------------------------------------------
// functions of any object

/// `get_free_indices(t)`.
pub fn get_free_indices(t: &Expr) -> Vec<Expr> {
    match state(t) {
        Some(TensState::Tensor { structure, .. }) => structure.get_free_indices(),
        Some(TensState::TensMul(m)) => m.structure.get_free_indices(),
        Some(TensState::Element(free)) => free.clone(),
        Some(TensState::PartialDerivative { free, .. }) => sorted_by_position(free),
        // the free indices of the first addend
        _ if t.is_cls(C::TensAdd) => get_free_indices(first_arg(t)),
        _ if is_tens_expr(t) => no_attribute(t, "_free_indices"),
        _ => vec![],
    }
}

fn first_arg(t: &Expr) -> &Expr {
    t.args()
        .first()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `get_indices(t)`.
pub fn get_indices(t: &Expr) -> Vec<Expr> {
    match t.cls() {
        C::Tensor | C::WildTensor => t.arg(1).args().to_vec(),
        C::TensMul => mul_state(t).indices.clone(),
        C::TensAdd => {
            let mut indices: Vec<Expr> = vec![];
            for arg in t.args() {
                let new: Vec<Expr> = get_indices(arg)
                    .into_iter()
                    .filter(|i| !indices.contains(i))
                    .collect();
                indices.extend(new);
            }
            indices
        }
        C::TensorElement => get_free_indices(t),
        C::PartialDerivative => match state(t) {
            Some(TensState::PartialDerivative { indices, .. }) => indices.clone(),
            _ => no_attribute(t, "_indices"),
        },
        _ => vec![],
    }
}

/// `get_dummy_indices(t)`.
pub fn get_dummy_indices(t: &Expr) -> Vec<Expr> {
    let free = get_free_indices(t);
    let mut v = get_indices(t);
    v.retain(|i| !free.contains(i));
    v
}

/// `t.coeff`.
pub fn coeff(t: &Expr) -> Expr {
    match state(t) {
        Some(TensState::TensMul(m)) => m.coeff.clone(),
        _ => s::one(),
    }
}

/// `t.nocoeff`.
pub fn nocoeff(t: &Expr) -> Expr {
    if !t.is_cls(C::TensMul) {
        return t.clone();
    }
    let mut args = t.args().to_vec();
    args.push(ops::div(&s::one(), &coeff(t)));
    mul_doit(&tens_mul(args, false))
}

/// `t.rank`.
pub fn rank(t: &Expr) -> usize {
    match state(t) {
        Some(TensState::Tensor { structure, .. }) => {
            // len(set(free_indices))
            let mut v = structure.get_free_indices();
            v.dedup();
            v.len()
        }
        Some(TensState::TensMul(m)) => m.free.len(),
        _ if t.is_cls(C::TensAdd) => {
            let a = first_arg(t);
            if is_tens_expr(a) { rank(a) } else { 0 }
        }
        _ => no_attribute(t, "rank"),
    }
}

/// `t.ext_rank`.
pub fn ext_rank(t: &Expr) -> usize {
    match try_structure(t) {
        Some(x) => x.ext_rank(),
        None => no_attribute(t, "ext_rank"),
    }
}

/// `t.free`.
pub fn free(t: &Expr) -> Vec<(Expr, usize)> {
    match state(t) {
        Some(TensState::Tensor { structure, .. }) => structure.free.clone(),
        Some(TensState::TensMul(m)) => m.free.clone(),
        Some(TensState::Element(v)) => v.iter().cloned().zip(0..).collect(),
        _ => no_attribute(t, "free"),
    }
}

/// `t.dum`.
pub fn dum(t: &Expr) -> Vec<(usize, usize)> {
    match state(t) {
        Some(TensState::Tensor { structure, .. }) => structure.dum.clone(),
        Some(TensState::TensMul(m)) => m.dum.clone(),
        Some(TensState::Element(_)) => vec![],
        _ => no_attribute(t, "dum"),
    }
}

/// `t.free_args`.
pub fn free_args(t: &Expr) -> Vec<Expr> {
    if t.is_cls(C::TensAdd) {
        let a = first_arg(t);
        return if is_tens_expr(a) {
            free_args(a)
        } else {
            vec![]
        };
    }
    if !matches!(t.cls(), C::Tensor | C::WildTensor | C::TensMul) {
        no_attribute(t, "free_args");
    }
    let mut v: Vec<Expr> = free(t).into_iter().map(|x| x.0).collect();
    py_sort_by(&mut v, index_lt);
    v
}

/// `t.components`, or `None` where that raises `AttributeError`.
pub(crate) fn try_components(t: &Expr) -> Option<Vec<Expr>> {
    match t.cls() {
        C::Tensor | C::WildTensor => Some(vec![t.arg(0).clone()]),
        C::TensMul => {
            let mut v = vec![];
            for a in t.args() {
                if is_tens_expr(a) && !a.is_cls(C::TensAdd) {
                    v.extend(try_components(a)?);
                }
            }
            Some(v)
        }
        _ => None,
    }
}

/// `t.components`.
pub fn components(t: &Expr) -> Vec<Expr> {
    try_components(t).unwrap_or_else(|| no_attribute(t, "components"))
}

/// `t.is_canon_bp` (`_is_canon_bp` of a TensMul).
pub fn is_canon_bp(t: &Expr) -> bool {
    match state(t) {
        Some(TensState::Tensor { is_canon_bp, .. }) => *is_canon_bp,
        Some(TensState::TensMul(m)) => m.is_canon_bp,
        _ => no_attribute(t, "is_canon_bp"),
    }
}

/// `t.doit(deep=deep)`.
pub fn doit(t: &Expr, hints: &Hints) -> Expr {
    match t.cls() {
        C::Tensor | C::WildTensor => tensor_doit(t),
        C::TensMul if !crate::derivative::is_deep(hints) => mul_doit(t),
        C::TensMul => mul_doit_deep(t, hints),
        C::TensAdd if !crate::derivative::is_deep(hints) => add_doit(t),
        C::TensAdd => add_doit_args(t.args().iter().map(|a| a.doit(hints)).collect()),
        C::PartialDerivative => super::toperators::doit(t),
        _ => t.clone(),
    }
}

/// `t._replace_indices(repl)`.
pub fn replace_indices(t: &Expr, repl: &Repl) -> Expr {
    match t.cls() {
        // `self.xreplace(repl)`, which rebuilds a tensor that has any of the
        // indices, also when they stay the same
        C::Tensor | C::WildTensor => {
            let old = t.arg(1).args();
            if !old.iter().any(|i| repl.contains_key(i)) {
                return t.clone();
            }
            let new = old
                .iter()
                .map(|i| repl.get(i).unwrap_or(i).clone())
                .collect();
            rebuild_tensor(t, new, false)
        }
        C::TensMul | C::TensAdd => {
            let args = t.args().iter().map(|a| replace_indices(a, repl)).collect();
            if t.is_cls(C::TensMul) {
                tens_mul(args, false)
            } else {
                tens_add(args)
            }
        }
        C::PartialDerivative => super::toperators::replace_indices_of(t, repl),
        C::TensorElement => t.xreplace(repl),
        _ => t.clone(),
    }
}

/// `canon_bp(p)`.
pub fn canon_bp(p: &Expr) -> Expr {
    match p.cls() {
        C::Tensor | C::WildTensor => {
            if is_canon_bp(p) {
                return p.clone();
            }
            let expr = expand(p);
            canonical(&expr, &[expr.arg(0).clone()])
        }
        C::TensMul => {
            if is_canon_bp(p) {
                return p.clone();
            }
            let expr = expand(p);
            if expr.is_cls(C::TensAdd) {
                return canon_bp(&expr);
            }
            if components(&expr).is_empty() {
                return expr;
            }
            // make sure self.coeff is populated correctly
            let expr = doit(&expr, &shallow());
            let t = sorted_components(&expr);
            canonical(&t, &components(&t))
        }
        C::TensAdd => {
            let expr = expand(p);
            if expr.is_cls(C::TensAdd) {
                add_doit(&tens_add(expr.args().iter().map(canon_bp).collect()))
            } else {
                canon_bp(&expr)
            }
        }
        _ if is_tens_expr(p) => no_attribute(p, "canon_bp"),
        _ => p.clone(),
    }
}

fn canonical(t: &Expr, components: &[Expr]) -> Expr {
    let (g, dummies, msym) = structure(t).indices_canon_args();
    let v = components_canon_args(components);
    // (the bases are Tuples)
    match canonicalize_bases(&g, &Dummies::Many(dummies, msym), &v, true) {
        None => s::zero(),
        Some(can) => perm2tensor(t, &can, true),
    }
}

/// `perm2tensor(t, g, is_canon_bp)`.
pub fn perm2tensor(t: &Expr, g: &[usize], is_canon_bp: bool) -> Expr {
    if !is_tens_expr(t) {
        return t.clone();
    }
    if !matches!(t.cls(), C::Tensor | C::WildTensor | C::TensMul) {
        raise(ErrorKind::NotImplementedError, "");
    }
    let nim = structure(t).perm2tensor(g);
    let res = set_indices(t, &nim.indices, is_canon_bp);
    let Some(last) = g.last() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    if *last != g.len() - 1 {
        ops::neg(&res)
    } else {
        res
    }
}

/// `t._set_indices(*indices, is_canon_bp=is_canon_bp)`.
fn set_indices(t: &Expr, indices: &[Expr], is_canon_bp: bool) -> Expr {
    if !matches!(t.cls(), C::Tensor | C::WildTensor | C::TensMul) {
        no_attribute(t, "_set_indices");
    }
    if indices.len() != ext_rank(t) {
        raise(ErrorKind::ValueError, "indices length mismatch");
    }
    if is_tensor(t) {
        return tensor_doit(&rebuild_tensor(t, indices.to_vec(), is_canon_bp));
    }
    let mut pos = 0;
    let args = t
        .args()
        .iter()
        .map(|arg| {
            if !is_tens_expr(arg) {
                return arg.clone();
            }
            if !is_tensor(arg) {
                raise(ErrorKind::AssertionError, "");
            }
            let n = ext_rank(arg);
            pos += n;
            set_indices(arg, &indices[pos - n..pos], false)
        })
        .collect();
    mul_doit(&tens_mul(args, is_canon_bp))
}

/// `expr.expand()`.
pub fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// `contract_metric(t, g)`.
pub fn contract_metric(t: &Expr, g: &Expr) -> Expr {
    match t.cls() {
        C::Tensor | C::WildTensor => tensor_contract_metric(t, g),
        C::TensMul => mul_contract_metric(t, g),
        C::TensAdd => {
            let args = t.args().iter().map(|x| contract_metric(x, g)).collect();
            canon_bp(&add_doit(&tens_add(args)))
        }
        _ if is_tens_expr(t) => no_attribute(t, "contract_metric"),
        _ => t.clone(),
    }
}

/// `t.contract_delta(delta)`: the same as `contract_metric` in each class.
pub fn contract_delta(t: &Expr, delta: &Expr) -> Expr {
    if is_tens_expr(t) && !matches!(t.cls(), C::Tensor | C::WildTensor | C::TensMul | C::TensAdd) {
        no_attribute(t, "contract_delta");
    }
    contract_metric(t, delta)
}

/// `substitute_indices(t, *index_tuples)`.
pub fn substitute_indices(t: &Expr, index_tuples: &[(Expr, Expr)]) -> Expr {
    match t.cls() {
        C::Tensor | C::WildTensor => {
            let indices: Vec<Expr> = t
                .arg(1)
                .args()
                .iter()
                .map(|index| {
                    let hit = index_tuples.iter().find(|(old, _)| {
                        index_name(index) == index_name(old) && index_type(index) == index_type(old)
                    });
                    match hit {
                        Some((old, new)) if index.arg(2) == old.arg(2) => new.clone(),
                        Some((_, new)) => ops::neg(new),
                        None => index.clone(),
                    }
                })
                .collect();
            call_head(t.arg(0), &indices)
        }
        C::TensMul | C::TensAdd => {
            let args = t
                .args()
                .iter()
                .map(|a| substitute_indices(a, index_tuples))
                .collect();
            if t.is_cls(C::TensMul) {
                mul_doit(&tens_mul(args, false))
            } else {
                add_doit(&tens_add(args))
            }
        }
        _ if is_tens_expr(t) => no_attribute(t, "substitute_indices"),
        _ => t.clone(),
    }
}

/// `t(*indices)`.
pub fn call(t: &Expr, indices: &[Expr]) -> Expr {
    if !matches!(t.cls(), C::Tensor | C::WildTensor | C::TensMul | C::TensAdd) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not callable", t.class_name()),
        );
    }
    let free_args = free_args(t);
    if !indices
        .iter()
        .map(index_type)
        .eq(free_args.iter().map(index_type))
    {
        raise(ErrorKind::ValueError, "incompatible types");
    }
    if indices == free_args {
        return t.clone();
    }
    let pairs: Vec<(Expr, Expr)> = free_args.into_iter().zip(indices.iter().cloned()).collect();
    if t.is_cls(C::TensAdd) {
        let a = t
            .args()
            .iter()
            .map(|x| {
                if !is_tens_expr(x) {
                    no_attribute(x, "substitute_indices");
                }
                x.func(substitute_indices(x, &pairs).args().to_vec())
            })
            .collect();
        return add_doit(&tens_add(a));
    }
    let t = substitute_indices(t, &pairs);
    // the object is rebuilt so that contracted indices are recognized as
    // dummies
    let mut up: Vec<Expr> = vec![];
    for i in indices {
        let i = if is_up(i) { i.clone() } else { neg_index(i) };
        if !up.contains(&i) {
            up.push(i);
        }
    }
    if up.len() != indices.len() {
        t.func(t.args().to_vec())
    } else {
        t
    }
}

/// `t.equals(other)`.
pub fn equals(t: &Expr, other: &Expr) -> bool {
    let is_zero = |c: &Expr| *c == s::zero();
    match t.cls() {
        C::Tensor | C::WildTensor => {
            if is_zero(other) {
                return is_zero(&coeff(t));
            }
            if !is_tens_expr(other) {
                // assert not self.components
                raise(ErrorKind::AssertionError, "");
            }
            let compar = |t: &Expr| {
                let t = canon_bp(t);
                if !is_tens_expr(&t) {
                    // (`S.Zero` has a `coeff`, a method, and no components)
                    no_attribute(&t, "components");
                }
                let comps = components(&t);
                let mut free = free(&t);
                py_sort_by(&mut free, |a, b| {
                    if a.0 != b.0 {
                        index_lt(&a.0, &b.0)
                    } else {
                        a.1 < b.1
                    }
                });
                let mut dum = dum(&t);
                dum.in_order();
                (coeff(&t), comps, free, dum)
            };
            compar(t) == compar(other)
        }
        C::TensMul => {
            if is_zero(other) {
                return is_zero(&coeff(t));
            }
            if !is_tens_expr(other) {
                if !components(t).is_empty() {
                    raise(ErrorKind::AssertionError, "");
                }
                return coeff(t) == *other;
            }
            canon_bp(t) == canon_bp(other)
        }
        C::TensAdd => {
            // `x.coeff == 0`: of a term that is no tensor that is a method
            let all_zero = |v: &[Expr]| v.iter().all(|x| is_tens_expr(x) && is_zero(&coeff(x)));
            if other.is_cls(C::TensMul) && is_zero(&coeff(other)) {
                return all_zero(t.args());
            }
            if is_tens_expr(other) && rank(t) != rank(other) {
                return false;
            }
            if other.is_cls(C::TensAdd) {
                let within = |a: &Expr, b: &Expr| a.args().iter().all(|x| b.args().contains(x));
                return within(t, other) && within(other, t);
            }
            let d = ops::sub(t, other);
            if !is_tens_expr(&d) {
                is_zero(&d)
            } else if d.is_cls(C::TensMul) {
                is_zero(&coeff(&d))
            } else {
                all_zero(d.args())
            }
        }
        _ => not_ported(format!("{}.equals", t.class_name())),
    }
}

// ---------------------------------------------------------------------------
// Tensor

/// `Tensor._parse_indices(tensor_head, indices)`.
fn parse_indices(head: &Expr, mut indices: Vec<Expr>) -> Vec<Expr> {
    let type_at = |i: usize| match head.arg(1).args().get(i) {
        Some(t) => t,
        None => raise(ErrorKind::IndexError, "list index out of range"),
    };
    for (i, index) in indices.iter_mut().enumerate() {
        if is_index(index) {
            continue;
        }
        if index.is_Symbol() {
            *index = tensor_index_sym(index, type_at(i), true);
        } else if index.is_Mul() {
            let (c, e) = index.as_coeff_Mul(false);
            if c != s::negative_one() || !e.is_Symbol() {
                raise(
                    ErrorKind::ValueError,
                    format!("index not understood: {index}"),
                );
            }
            *index = tensor_index_sym(&e, type_at(i), false);
        } else {
            raise(
                ErrorKind::TypeError,
                format!("wrong type for index: {index}"),
            );
        }
    }
    indices
}

/// `Tensor(tensor_head, indices, is_canon_bp=is_canon_bp)`.
pub fn tensor(head: &Expr, indices: Vec<Expr>, is_canon_bp: bool) -> Expr {
    if !is_head(head) {
        not_ported("a Tensor whose head is no TensorHead");
    }
    let indices = parse_indices(head, indices);
    tensor_node(C::Tensor, head, indices, is_canon_bp)
}

fn tensor_node(cls: C, head: &Expr, indices: Vec<Expr>, is_canon_bp: bool) -> Expr {
    let structure = IndexStructure::from_indices(&indices);
    if head.arg(1).args().len() != indices.len() {
        raise(ErrorKind::ValueError, "wrong number of indices");
    }
    node(
        cls,
        vec![head.clone(), tuple(indices)],
        TensState::Tensor {
            structure,
            is_canon_bp,
        },
    )
}

/// `WildTensor(tensor_head, indices, is_canon_bp=is_canon_bp)`.
pub fn wild_tensor(head: &Expr, indices: Vec<Expr>, is_canon_bp: bool) -> Expr {
    match head.cls() {
        C::TensorHead => return tensor(head, indices, is_canon_bp),
        C::WildTensExpr => return super::wild::call_wild_tens_expr(head, &indices),
        C::WildTensorHead => {}
        _ => not_ported("a WildTensor whose head is no WildTensorHead"),
    }
    let indices = parse_indices(head, indices);
    let index_types: Vec<Expr> = indices.iter().map(|i| index_type(i).clone()).collect();
    let head = wild_tensor_head(
        &symbol(head_name(head)),
        &index_types,
        None,
        Some(&Expr::integer(head_comm(head) as i64)),
        head.arg(4).truthy(),
    );
    tensor_node(C::WildTensor, &head, indices, is_canon_bp)
}

/// `t.func(t.args[0], indices, is_canon_bp=is_canon_bp)` of a tensor.
fn rebuild_tensor(t: &Expr, indices: Vec<Expr>, is_canon_bp: bool) -> Expr {
    match t.cls() {
        C::WildTensor => wild_tensor(t.arg(0), indices, is_canon_bp),
        _ => tensor(t.arg(0), indices, is_canon_bp),
    }
}

/// `Tensor.doit()`.
fn tensor_doit(t: &Expr) -> Expr {
    if !is_tensor(t) {
        return t.doit(&Hints::default());
    }
    let mut v = contract_indices(vec![t.clone()], true).args;
    v.pop().expect("one arg")
}

/// `Tensor.contract_metric(g)`.
fn tensor_contract_metric(t: &Expr, g: &Expr) -> Expr {
    // if there are free components, do not perform anything
    if t.arg(0) != g || !structure(t).free.is_empty() {
        return t.clone();
    }
    let antisym = metric_antisym(g);
    let typ = &g.arg(1).args()[0];
    let sign = dim(typ).clone();
    let (dp0, dp1) = structure(t).dum[0];
    if antisym == Some(1) && dp0 < dp1 {
        // g(i, -i) = -D with antisymmetric metric
        ops::neg(&sign)
    } else {
        sign
    }
}

fn metric_antisym(g: &Expr) -> Sym {
    let sym = head_symmetry(g);
    match symmetry_to_msym(sym) {
        None if *sym != no_symmetry(2) => raise(ErrorKind::NotImplementedError, ""),
        m => m,
    }
}

// ---------------------------------------------------------------------------
// TensMul

/// What `TensMul._tensMul_contract_indices` gives.
pub(crate) struct Contracted {
    pub args: Vec<Expr>,
    pub indices: Vec<Expr>,
    pub free: Vec<(Expr, usize)>,
    pub dum: Vec<(usize, usize)>,
}

/// `(index, pos1 up, pos1 down, pos2 up, pos2 down)`: `pos1` is a position
/// in the args, `pos2` one in all the indices.
type DummyData = (Expr, usize, usize, usize, usize);

/// `TensMul._indices_to_free_dum(args_indices)`: `(indices, free,
/// dummy_data)`.
pub(crate) fn indices_to_free_dum(
    args_indices: &[Vec<Expr>],
) -> (Vec<Expr>, Vec<(Expr, usize)>, Vec<DummyData>) {
    // index -> pos1, pos2
    let mut free: PyDict<Expr, (usize, usize)> = PyDict::new();
    let mut dummy_data: Vec<DummyData> = vec![];
    let mut indices = vec![];
    for (pos1, arg_indices) in args_indices.iter().enumerate() {
        for index in arg_indices {
            let pos2 = indices.len();
            if !is_index(index) {
                raise(ErrorKind::TypeError, "expected TensorIndex");
            }
            let minus = neg_index(index);
            if let Some((other1, other2)) = free.remove(&minus) {
                dummy_data.push(if is_up(index) {
                    (index.clone(), pos1, other1, pos2, other2)
                } else {
                    (minus, other1, pos1, other2, pos2)
                });
            } else if free.contains_key(index) {
                raise(ErrorKind::ValueError, format!("Repeated index: {index}"));
            } else {
                free.insert(index.clone(), (pos1, pos2));
            }
            indices.push(index.clone());
        }
    }
    dummy_data.in_order_by_key(|x| x.3);
    let free = free.iter().map(|(i, p)| (i.clone(), p.1)).collect();
    (indices, free, dummy_data)
}

pub(crate) fn dummy_data_to_dum(d: &[DummyData]) -> Vec<(usize, usize)> {
    d.iter().map(|x| (x.3, x.4)).collect()
}

/// `TensMul._tensMul_contract_indices(args, replace_indices)`.
pub(crate) fn contract_indices(mut args: Vec<Expr>, replace: bool) -> Contracted {
    let args_indices: Vec<Vec<Expr>> = args.iter().map(get_indices).collect();
    let (mut indices, mut free, mut dummy_data) = indices_to_free_dum(&args_indices);
    if replace && !dummy_data.is_empty() {
        let mut replacements: Vec<Repl> = args.iter().map(|_| PyDict::new()).collect();
        let mut cdt: HashMap<Expr, usize> = HashMap::default();
        for (old, pos1cov, pos1contra, ..) in &dummy_data {
            let typ = index_type(old);
            let n = cdt.entry(typ.clone()).or_insert(0);
            let name = loop {
                let name = format!("{}_{}", dummy_name(typ), *n);
                *n += 1;
                if !free.iter().any(|(i, _)| index_name(i) == name) {
                    break name;
                }
            };
            let mut new = vec![symbol(&name)];
            new.extend_from_slice(&old.args()[1..]);
            let dummy = Expr::make(old.cls(), Data::None, new);
            replacements[*pos1cov].insert(old.clone(), dummy.clone());
            replacements[*pos1contra].insert(neg_index(old), neg_index(&dummy));
        }
        for (arg, repl) in args.iter_mut().zip(&replacements) {
            if is_tens_expr(arg) {
                *arg = replace_indices(arg, repl);
            }
        }
        // the order of the indices may have changed
        let args_indices: Vec<Vec<Expr>> = args.iter().map(get_indices).collect();
        (indices, free, dummy_data) = indices_to_free_dum(&args_indices);
    }
    Contracted {
        dum: dummy_data_to_dum(&dummy_data),
        args,
        indices,
        free,
    }
}

/// `TensMul._dedupe_indices(new, exclude)`: `new` with other names for the
/// dummy indices that are in `exclude`, or `None` if there are none.
pub(crate) fn dedupe_indices(new: &Expr, exclude: &[Expr]) -> Option<Expr> {
    let dums = get_dummy_indices(new);
    // (a set in SymPy, whose order hangs on the hash seed)
    let conflicts: Vec<&Expr> = dums.iter().filter(|d| exclude.contains(d)).collect();
    if conflicts.is_empty() {
        return None;
    }
    let free = get_free_indices(new);
    let mut names = DummyNames::new(exclude.iter().chain(&dums).chain(&free));
    let mut repl: Repl = PyDict::new();
    for d in conflicts {
        if repl.contains_key(d) {
            continue;
        }
        let mut args = vec![symbol(&names.next(index_type(d)))];
        args.extend_from_slice(&d.args()[1..]);
        let new_d = Expr::make(d.cls(), Data::None, args);
        repl.insert(neg_index(d), neg_index(&new_d));
        repl.insert(d.clone(), new_d);
    }
    Some(replace_indices(new, &repl))
}

/// `TensMul(*args, is_canon_bp=is_canon_bp)`.
pub fn tens_mul(args: Vec<Expr>, is_canon_bp: bool) -> Expr {
    tens_mul_with(args, is_canon_bp, s::one())
}

/// [`tens_mul`] with the `_coeff` that `doit` found.
pub(crate) fn tens_mul_with(args: Vec<Expr>, is_canon_bp: bool, coeff: Expr) -> Expr {
    // rename the dummy indices of an arg that conflict with free indices
    let free: Vec<Expr> = args.iter().flat_map(get_free_indices).collect();
    let mut newargs: Vec<Expr> = vec![];
    for arg in args {
        let conflict = is_tens_expr(&arg)
            && !free.is_empty()
            && get_dummy_indices(&arg).iter().any(|d| free.contains(d));
        if conflict {
            let mut exclude = free.clone();
            exclude.extend(newargs.iter().flat_map(get_dummy_indices));
            newargs.push(dedupe_indices(&arg, &exclude).expect("there is a conflict"));
        } else {
            newargs.push(arg);
        }
    }
    // flatten
    let mut flat = vec![];
    for arg in newargs {
        if arg.is_cls(C::TensMul) || arg.is_Mul() {
            flat.extend_from_slice(arg.args());
        } else {
            flat.push(arg);
        }
    }
    let c = contract_indices(flat, false);
    let index_types = c.indices.iter().map(|i| index_type(i).clone()).collect();
    let structure = IndexStructure::new(
        c.free.clone(),
        c.dum.clone(),
        index_types,
        c.indices.clone(),
    );
    let state = TensMulState {
        indices: c.indices,
        free: c.free,
        dum: structure.dum.clone(),
        structure,
        coeff,
        is_canon_bp,
    };
    node(C::TensMul, c.args, TensState::TensMul(state))
}

/// `TensMul(*args).doit(deep=False)`.
pub fn mul_of(args: Vec<Expr>) -> Expr {
    mul_doit(&tens_mul(args, false))
}

/// `t.doit(deep=False)` of a TensMul.
fn mul_doit(t: &Expr) -> Expr {
    mul_doit_args(t.args().to_vec(), mul_state(t).is_canon_bp)
}

fn mul_doit_deep(t: &Expr, hints: &Hints) -> Expr {
    // args.doit(), without conflicts between their dummy indices:
    // `_dedupe_indices_in_rule`
    let mut rule: PyDict<Expr, Expr> = PyDict::new();
    for a in t.args() {
        rule.insert(a.clone(), a.doit(hints));
    }
    let mut exclude = get_indices(t);
    let mut newrule: PyDict<Expr, Expr> = PyDict::new();
    for (old, new) in rule.iter() {
        let renamed = if old == new {
            None
        } else {
            dedupe_indices(new, &exclude)
        };
        newrule.insert(
            old.clone(),
            match renamed {
                None => new.clone(),
                Some(r) => {
                    exclude.extend(get_indices(&r));
                    r
                }
            },
        );
    }
    let args = t
        .args()
        .iter()
        .map(|a| newrule.get(a).expect("each arg is there").clone())
        .collect();
    mul_doit_args(args, mul_state(t).is_canon_bp)
}

fn mul_doit_args(args: Vec<Expr>, is_canon_bp: bool) -> Expr {
    let one = s::one();
    let mut coeff = one.clone();
    let mut tensors = vec![];
    for arg in args {
        if is_tens_expr(&arg) {
            tensors.push(arg);
        } else if arg != one {
            coeff = ops::mul(&coeff, &arg);
        }
    }
    if tensors.is_empty() {
        return coeff;
    }
    if coeff != one {
        tensors.insert(0, coeff.clone());
    }
    if coeff == s::zero() {
        return s::zero();
    }
    if tensors.len() == 1 {
        return tensors.pop().expect("one arg");
    }
    let c = contract_indices(tensors, true);
    let index_types = c.indices.iter().map(|i| index_type(i).clone()).collect();
    let structure = IndexStructure::new(c.free, c.dum, index_types, c.indices);
    let obj = tens_mul(c.args, false);
    let state = TensMulState {
        structure,
        coeff,
        is_canon_bp,
        ..mul_state(&obj).clone()
    };
    node(C::TensMul, obj.args().to_vec(), TensState::TensMul(state))
}

/// `TensMul.from_data(coeff, components, free, dum)`.
pub fn from_data(
    coeff: &Expr,
    components: &[Expr],
    free: Vec<(Expr, usize)>,
    dum: Vec<(usize, usize)>,
) -> Expr {
    let indices = IndexStructure::from_components_free_dum(components, free, dum).indices;
    let mut args = vec![coeff.clone()];
    let mut pos = 0;
    for c in components {
        let end = (pos + c.arg(1).args().len()).min(indices.len());
        args.push(tensor(c, indices[pos.min(end)..end].to_vec(), false));
        pos = end;
    }
    mul_of(args)
}

/// `t.split()`.
pub fn split(t: &Expr) -> Vec<Expr> {
    match t.cls() {
        C::Tensor | C::WildTensor => vec![t.clone()],
        C::TensMul => {
            if t.args().is_empty() {
                return vec![t.clone()];
            }
            let mut out = vec![];
            let mut res = s::one();
            for arg in t.args() {
                res = ops::mul(&res, arg);
                if is_tensor(arg) {
                    out.push(std::mem::replace(&mut res, s::one()));
                }
            }
            out
        }
        _ => no_attribute(t, "split"),
    }
}

/// `TensMul._eval_expand_mul()`.
pub fn eval_expand_mul(t: &Expr) -> Expr {
    let mut products: Vec<Vec<Expr>> = vec![vec![]];
    for arg in t.args() {
        let terms = if arg.is_Add() || arg.is_cls(C::TensAdd) {
            arg.args()
        } else {
            std::slice::from_ref(arg)
        };
        products = products
            .into_iter()
            .flat_map(|p| {
                terms.iter().map(move |x| {
                    let mut p = p.clone();
                    p.push(x.clone());
                    p
                })
            })
            .collect();
    }
    tens_add(products.into_iter().map(mul_of).collect())
}

/// `t._get_args_for_traditional_printer()`: whether there is a minus sign,
/// and the factors.
pub fn args_for_printer(t: &Expr) -> (bool, Vec<Expr>) {
    let mut args = t.args().to_vec();
    if !coeff(t).could_extract_minus_sign() {
        return (false, args);
    }
    // expressions like "-A(a)"
    if args[0] == s::negative_one() {
        args.remove(0);
    } else {
        args[0] = ops::neg(&args[0]);
    }
    (true, args)
}

/// `t.commutes_with(other)` as `_sort_args_for_sorted_components` uses it.
fn commutes_with(a: &Expr, b: &Expr) -> Sym {
    if !is_tensor(a) {
        no_attribute(a, "commutes_with");
    }
    if is_tensor(b) {
        head_commutes_with(a.arg(0), b.arg(0))
    } else {
        // the class NotImplementedError, which is neither 0 nor 1
        None
    }
}

/// `t.sorted_components()`.
pub fn sorted_components(t: &Expr) -> Expr {
    if !t.is_cls(C::TensMul) {
        return t.clone();
    }
    let mut cv: Vec<Expr> = t
        .args()
        .iter()
        .filter(|a| is_tens_expr(a))
        .cloned()
        .collect();
    let mut negative = false;
    // sorted(set(index_types), key=name)
    let types = |t: &Expr| {
        let mut v: Vec<Expr> = vec![];
        for x in t.arg(0).arg(1).args() {
            if !v.contains(x) {
                v.push(x.clone());
            }
        }
        v.in_order_by(|a, b| type_name(a).cmp(type_name(b)));
        v
    };
    let n = cv.len().saturating_sub(1);
    for i in 0..n {
        for j in (i + 1..=n).rev() {
            let c = commutes_with(&cv[j - 1], &cv[j]);
            if c.is_none() {
                continue;
            }
            let (typ1, typ2) = (types(&cv[j - 1]), types(&cv[j]));
            // (typ1, name1) > (typ2, name2)
            let greater = if typ1 != typ2 {
                list_lt(&typ2, &typ1, type_lt)
            } else {
                head_name(cv[j - 1].arg(0)) > head_name(cv[j].arg(0))
            };
            if greater {
                cv.swap(j - 1, j);
                negative ^= c == Some(1);
            }
        }
    }
    let coeff = if negative {
        ops::neg(&coeff(t))
    } else {
        coeff(t)
    };
    if coeff != s::one() {
        cv.insert(0, coeff);
    }
    mul_of(cv)
}

/// `TensMul.contract_metric(g)`.
fn mul_contract_metric(t: &Expr, g: &Expr) -> Expr {
    let expr = doit(&expand(t), &shallow());
    if *t != expr {
        return contract_metric(&canon_bp(&expr), g);
    }
    // the arg that each index is in
    let mut pos_map = vec![];
    for (i, arg) in t.args().iter().enumerate() {
        if !is_tens_expr(arg) {
            continue;
        }
        if !is_tensor(arg) {
            raise(ErrorKind::AssertionError, "");
        }
        pos_map.extend(std::iter::repeat_n(i, ext_rank(arg)));
    }
    let mut args = t.args().to_vec();
    let antisym = metric_antisym(g) == Some(1);
    let gpos: Vec<usize> = (0..args.len())
        .filter(|&i| is_tensor(&args[i]) && args[i].arg(0) == g)
        .collect();
    if gpos.is_empty() {
        return t.clone();
    }
    // the sign after the contraction of an antisymmetric metric
    let mut sign = s::one();
    let mut negative = false;
    let mut dum = mul_state(t).dum.clone();
    let mut free = mul_state(t).free.clone();
    let mut elim = vec![false; args.len()];
    for gposx in gpos {
        if elim[gposx] {
            continue;
        }
        let free1: Vec<(Expr, usize)> = free
            .iter()
            .filter(|x| pos_map[x.1] == gposx)
            .cloned()
            .collect();
        let dum1: Vec<(usize, usize)> = dum
            .iter()
            .filter(|x| pos_map[x.0] == gposx || pos_map[x.1] == gposx)
            .copied()
            .collect();
        match dum1[..] {
            [] => continue,
            [dum10, dum11] => {
                // the other ends of the two indices of the metric
                let p0 = if pos_map[dum10.1] == gposx {
                    negative ^= antisym && dum10.1 == 1;
                    dum10.0
                } else {
                    negative ^= antisym && dum10.0 == 0;
                    dum10.1
                };
                let p1 = if pos_map[dum11.1] == gposx {
                    negative ^= antisym;
                    dum11.0
                } else {
                    dum11.1
                };
                dum.push((p0, p1));
            }
            [(dp0, dp1)] => {
                if pos_map[dp0] == pos_map[dp1] {
                    // g(i, -i)
                    sign = ops::mul(&sign, dim(&g.arg(1).args()[0]));
                    negative ^= antisym && dp0 < dp1;
                } else {
                    // g(i0, i1)*p(-i1)
                    let p1 = if pos_map[dp0] == gposx {
                        negative ^= antisym && dp0 == 0;
                        dp1
                    } else {
                        dp0
                    };
                    let Some((ind, _)) = free1.first() else {
                        raise(ErrorKind::IndexError, "list index out of range")
                    };
                    free.push((ind.clone(), p1));
                }
            }
            _ => {}
        }
        elim[gposx] = true;
        args[gposx] = s::one();
        dum.retain(|x| !dum1.contains(x));
        free.retain(|x| !free1.contains(x));
    }
    if negative {
        sign = ops::neg(&sign);
    }
    // shift positions
    let mut shift = 0;
    let shifts: Vec<usize> = elim
        .iter()
        .map(|&e| {
            shift += if e { 2 } else { 0 };
            if e { 0 } else { shift }
        })
        .collect();
    let free = free
        .into_iter()
        .filter(|(_, p)| !elim[pos_map[*p]])
        .map(|(ind, p)| (ind, p - shifts[pos_map[p]]))
        .collect();
    let dum = dum
        .into_iter()
        .filter(|(p0, p1)| !elim[pos_map[*p0]] && !elim[pos_map[*p1]])
        .map(|(p0, p1)| (p0 - shifts[pos_map[p0]], p1 - shifts[pos_map[p1]]))
        .collect();
    let res = ops::mul(&sign, &tens_mul(args, false));
    let res = res.doit(&shallow());
    if !is_tens_expr(&res) {
        return res;
    }
    let im = IndexStructure::from_components_free_dum(&components(&res), free, dum);
    set_indices(&res, &im.indices, false)
}

/// `tensor_mul(*a)`.
pub fn tensor_mul(a: &[Expr]) -> Expr {
    match a.split_first() {
        None => from_data(&s::one(), &[], vec![], vec![]),
        Some((t, rest)) => rest.iter().fold(t.clone(), |t, x| ops::mul(&t, x)),
    }
}

// ---------------------------------------------------------------------------
// TensAdd

/// `TensAdd(*args)`.
pub fn tens_add(args: Vec<Expr>) -> Expr {
    let mut a = vec![];
    for x in args {
        if x == s::zero() || !x.truthy() {
            continue;
        }
        if x.is_Add() || x.is_cls(C::TensAdd) {
            a.extend_from_slice(x.args());
        } else {
            a.push(x);
        }
    }
    // (`coeff` of an object that is no tensor is a method)
    a.retain(|x| !is_tens_expr(x) || coeff(x) != s::zero());
    let mut keyed: Vec<_> = a
        .into_iter()
        .map(|x| (default_sort_key(&x, None), x))
        .collect();
    py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
    let mut args: Vec<Expr> = keyed.into_iter().map(|x| x.1).collect();
    match args.len() {
        0 => s::zero(),
        1 => args.pop().expect("one arg"),
        _ => Expr::make(C::TensAdd, Data::None, args),
    }
}

/// `TensAdd(*args).doit(deep=False)`.
pub fn add_of(args: Vec<Expr>) -> Expr {
    tens_add(args).doit(&shallow())
}

/// `t.doit(deep=False)` of what `TensAdd(...)` gave.
fn add_doit(t: &Expr) -> Expr {
    if t.is_cls(C::TensAdd) {
        add_doit_args(t.args().to_vec())
    } else {
        t.doit(&shallow())
    }
}

fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

fn add_doit_args(mut args: Vec<Expr>) -> Expr {
    let zero = s::zero();
    args.retain(|a| *a != zero);
    match args.len() {
        0 => return zero,
        1 => return args.pop().expect("one arg"),
        _ => {}
    }
    // _tensAdd_check: all addends must have the same indices
    let free: Vec<Vec<Expr>> = args.iter().map(get_free_indices).collect();
    if !free[1..].iter().all(|x| same_set(x, &free[0])) {
        raise(
            ErrorKind::ValueError,
            "all tensors must have the same indices",
        );
    }
    // _tensAdd_collect_terms: terms that differ by their coefficients
    let mut terms: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut scalars = zero.clone();
    for arg in &args {
        if is_tens_expr(arg) {
            terms
                .setdefault_with(nocoeff(arg), Vec::new)
                .push(coeff(arg));
        } else {
            if !free[0].is_empty() {
                raise(ErrorKind::ValueError, "wrong valence");
            }
            scalars = ops::add(&scalars, arg);
        }
    }
    let mut args = if scalars.is_Add() {
        scalars.args().to_vec()
    } else if scalars != zero {
        vec![scalars]
    } else {
        vec![]
    };
    for (t, coeff) in terms.iter() {
        let c = crate::add::add(coeff.clone());
        if c != zero {
            args.push(mul_of(vec![c, t.clone()]));
        }
    }
    // collect canonicalized terms
    type Key = (Vec<Expr>, Vec<(Expr, usize)>, Vec<(usize, usize)>);
    let mut keyed: Vec<(Key, Expr)> = args
        .into_iter()
        .map(|t| {
            let key = match (try_structure(&t), try_components(&t)) {
                (Some(x), Some(c)) => (c, x.free.clone(), x.dum.clone()),
                _ => Key::default(),
            };
            (key, t)
        })
        .collect();
    py_sort_by(&mut keyed, |(a, _), (b, _)| {
        if a.0 != b.0 {
            list_lt(&a.0, &b.0, head_lt)
        } else if a.1 != b.1 {
            list_lt(&a.1, &b.1, |x, y| {
                if x.0 != y.0 {
                    index_lt(&x.0, &y.0)
                } else {
                    x.1 < y.1
                }
            })
        } else {
            a.2 < b.2
        }
    });
    let mut args: Vec<Expr> = keyed.into_iter().map(|x| x.1).collect();
    match args.len() {
        0 => zero,
        1 => args.pop().expect("one arg"),
        _ => tens_add(args),
    }
}

/// `str(t)` of a TensAdd, given that of its terms.
pub fn join_terms(terms: &[String]) -> String {
    terms.join(" + ").replace("+ -", "- ")
}

// ---------------------------------------------------------------------------
// TensExpr's operators

/// `-t`.
pub fn neg(t: &Expr) -> Expr {
    if t.is_cls(C::TensMul) {
        mul_doit(&tens_mul(
            vec![s::negative_one(), t.clone()],
            mul_state(t).is_canon_bp,
        ))
    } else {
        mul_of(vec![t.clone(), s::negative_one()])
    }
}

/// `a / b` where one of them is a tensor.
pub fn div(a: &Expr, b: &Expr) -> Expr {
    if is_tens_expr(b) {
        raise(ErrorKind::ValueError, "cannot divide by a tensor");
    }
    mul_of(vec![a.clone(), ops::div(&s::one(), b)])
}

// ---------------------------------------------------------------------------
// Bianchi identity and lines

/// `riemann_cyclic_replace(t_r)`.
pub fn riemann_cyclic_replace(t_r: &Expr) -> Expr {
    let free = sorted_by_position(&free(t_r));
    let [m, n, p, q] = &free[..] else {
        raise(
            ErrorKind::ValueError,
            "a tensor with another number of free indices than 4",
        )
    };
    let third = Expr::rational(1, 3);
    let pair = |a: &Expr, b: &Expr| (a.clone(), b.clone());
    let t0 = ops::mul(t_r, &Expr::rational(2, 3));
    let t1 = substitute_indices(t_r, &[pair(m, m), pair(n, q), pair(p, n), pair(q, p)]);
    let t1 = ops::mul(&ops::neg(&t1), &third);
    let t2 = substitute_indices(t_r, &[pair(m, m), pair(n, p), pair(p, n), pair(q, q)]);
    let t2 = ops::mul(&t2, &third);
    ops::add(&ops::add(&t0, &t1), &t2)
}

/// `riemann_cyclic(t2)`.
pub fn riemann_cyclic(t2: &Expr) -> Expr {
    let t2 = expand(t2);
    let args = if matches!(t2.cls(), C::TensMul | C::Tensor | C::WildTensor) {
        std::slice::from_ref(&t2)
    } else {
        t2.args()
    };
    let a3 = args
        .iter()
        .map(|x| {
            let v: Vec<Expr> = split(x).iter().map(riemann_cyclic_replace).collect();
            tensor_mul(&v)
        })
        .collect();
    canon_bp(&add_of(a3))
}

/// `get_lines(ex, index_type)`: `(lines, traces, rest)`, positions in
/// `ex.args`.
pub fn get_lines(ex: &Expr, typ: &Expr) -> (Vec<Vec<usize>>, Vec<Vec<usize>>, Vec<usize>) {
    let arguments = ex.args();
    let mut dt: PyDict<Expr, Vec<usize>> = PyDict::new();
    for c in arguments {
        if !is_tens_expr(c) || dt.contains_key(c) {
            continue;
        }
        // (types are compared with `is`; two equal ones that are different
        // objects are rare enough)
        let types = index_types(c);
        let a: Vec<usize> = (0..types.len()).filter(|&i| types[i] == *typ).collect();
        if a.len() > 2 {
            raise(
                ErrorKind::ValueError,
                format!("at most two indices of type {} allowed", type_name(typ)),
            );
        }
        if a.len() == 2 {
            dt.insert(c.clone(), a);
        }
    }
    let mut lines: Vec<Vec<usize>> = vec![];
    let mut traces: Vec<Vec<usize>> = vec![];
    let mut traces1: Vec<Vec<usize>> = vec![];
    for (p0, p1, c0, c1) in dum_in_args(ex) {
        let Some(ta0) = dt.get(&arguments[c0]) else {
            continue;
        };
        if c0 == c1 {
            traces.push(vec![c0]);
            continue;
        }
        let ta1 = dt
            .get(&arguments[c1])
            .unwrap_or_else(|| raise(ErrorKind::KeyError, arguments[c1].to_string()));
        let Some(i0) = ta0.iter().position(|x| *x == p0) else {
            continue;
        };
        let Some(i1) = ta1.iter().position(|x| *x == p1) else {
            raise(ErrorKind::ValueError, format!("{p1} is not in list"))
        };
        if i0 == i1 {
            raise(ErrorKind::NotImplementedError, "");
        }
        let (b0, b1) = if p0 == ta0[1] { (c0, c1) } else { (c1, c0) };
        // (`lines1` shares its lists with `lines`)
        let mut new = true;
        for line in &mut lines {
            if line.last() == Some(&b0) {
                if line[0] == b1 {
                    let least = line.iter().min().expect("not empty");
                    let n = line.iter().position(|x| x == least).expect("is there");
                    traces1.push(line.clone());
                    traces.push([&line[n..], &line[..n]].concat());
                } else {
                    line.push(b1);
                }
                new = false;
                break;
            } else if line[0] == b1 {
                line.insert(0, b0);
                new = false;
                break;
            }
        }
        if new {
            lines.push(vec![b0, b1]);
        }
        lines.retain(|x| !traces1.contains(x));
        join_lines(&mut lines);
    }
    let rest = (0..arguments.len())
        .filter(|x| !lines.iter().chain(&traces).any(|l| l.contains(x)))
        .collect();
    (lines, traces, rest)
}

/// `_join_lines(a)` of `get_lines`.
fn join_lines(a: &mut Vec<Vec<usize>>) {
    let mut i = 0;
    while i < a.len() {
        let mut hit = true;
        while hit {
            hit = false;
            // (`continue` goes on with the next j, past the item that took
            // the place of the one that is gone)
            let mut j = i + 1;
            while j < a.len() {
                let (start, end) = (a[i][0], a[i][a[i].len() - 1]);
                let (first, last) = (a[j][0], a[j][a[j].len() - 1]);
                if first == end {
                    let x = a.remove(j);
                    a[i].extend_from_slice(&x[1..]);
                    hit = true;
                } else if first == start {
                    // reversed(...) + list
                    raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for +: 'list_reverseiterator' and 'list'",
                    );
                } else if last == end {
                    let x = a.remove(j);
                    a[i].extend(x[..x.len() - 1].iter().rev());
                    hit = true;
                } else if last == start {
                    let mut x = a.remove(j);
                    x.pop();
                    x.extend_from_slice(&a[i]);
                    a[i] = x;
                    hit = true;
                }
                j += 1;
            }
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// more attributes

/// `t.index_types`.
pub fn index_types(t: &Expr) -> Vec<Expr> {
    match state(t) {
        Some(TensState::Tensor { .. }) => head_index_types(t.arg(0)),
        Some(TensState::TensMul(m)) => m.structure.index_types.clone(),
        _ => no_attribute(t, "index_types"),
    }
}

/// `(self._get_position_offset_for_indices(), self._get_indices_to_args_pos())`.
fn arg_positions(t: &Expr) -> Vec<(usize, usize)> {
    let mut v = vec![];
    for (i, arg) in t.args().iter().enumerate() {
        if is_tens_expr(arg) {
            let start = v.len();
            v.extend(std::iter::repeat_n((start, i), ext_rank(arg)));
        }
    }
    v
}

/// `t.dum_in_args`.
pub fn dum_in_args(t: &Expr) -> Vec<(usize, usize, usize, usize)> {
    if is_tensor(t) {
        return dum(t).into_iter().map(|(a, b)| (a, b, 0, 0)).collect();
    }
    if !t.is_cls(C::TensMul) {
        no_attribute(t, "dum_in_args");
    }
    let pos = arg_positions(t);
    dum(t)
        .into_iter()
        .map(|(a, b)| (a - pos[a].0, b - pos[b].0, pos[a].1, pos[b].1))
        .collect()
}

/// `t.free_in_args`.
pub fn free_in_args(t: &Expr) -> Vec<(Expr, usize, usize)> {
    if is_tensor(t) {
        return free(t).into_iter().map(|(i, p)| (i, p, 0)).collect();
    }
    if !t.is_cls(C::TensMul) {
        no_attribute(t, "free_in_args");
    }
    let pos = arg_positions(t);
    free(t)
        .into_iter()
        .map(|(i, p)| (i, p - pos[p].0, pos[p].1))
        .collect()
}

/// Which indices `iterate_indices` gives.
#[derive(Clone, Copy, PartialEq)]
pub enum Which {
    All,
    Free,
    Dummy,
}

/// `t._iterate_indices`, `t._iterate_free_indices` and
/// `t._iterate_dummy_indices`: the indices with their place in the tree.
pub fn iterate_indices(t: &Expr, which: Which) -> Vec<(Expr, Vec<usize>)> {
    // _get_free_indices_set, _get_dummy_indices_set
    fn set(t: &Expr, which: Which, out: &mut Vec<Expr>) {
        match state(t) {
            Some(TensState::Tensor { .. } | TensState::TensMul(_)) => out.extend(match which {
                Which::Dummy => get_dummy_indices(t),
                _ => get_free_indices(t),
            }),
            _ => {
                for a in t.args().iter().filter(|a| is_tens_expr(a)) {
                    set(a, which, out);
                }
            }
        }
    }
    fn walk(e: &Expr, pos: &mut Vec<usize>, out: &mut Vec<(Expr, Vec<usize>)>) {
        if is_index(e) {
            out.push((e.clone(), pos.clone()));
        } else if e.is_cls(C::Tuple) || is_tens_expr(e) {
            for (p, a) in e.args().iter().enumerate() {
                pos.push(p);
                walk(a, pos, out);
                pos.pop();
            }
        }
    }
    let mut out = vec![];
    walk(t, &mut vec![], &mut out);
    if which != Which::All {
        let mut indices = vec![];
        set(t, which, &mut indices);
        out.retain(|x| indices.contains(&x.0));
    }
    out
}

/// `get_coeff(t)`.
pub fn get_coeff(t: &Expr) -> Expr {
    match t.cls() {
        C::Tensor | C::WildTensor => s::one(),
        C::TensMul => coeff(t),
        _ if is_tens_expr(t) => raise(
            ErrorKind::ValueError,
            "no coefficient associated to this tensor expression",
        ),
        _ => t.clone(),
    }
}

/// `tensorsymmetry(*args)` for lists of numbers.
pub fn tensorsymmetry(args: &[Vec<i64>]) -> Expr {
    let tableau = |a: &[i64]| -> Bsgs {
        match a {
            [n] => symmetric_group_sgs((*n).max(0) as usize, true),
            _ if a.iter().all(|x| *x == 1) => symmetric_group_sgs(a.len(), false),
            [2, 2] => tensor_can::riemann_bsgs(),
            _ => raise(ErrorKind::NotImplementedError, ""),
        }
    };
    let Some((first, rest)) = args.split_first() else {
        return tensor_symmetry(&(vec![], vec![unit(2)]));
    };
    let (mut base, mut sgs) = tableau(first);
    for a in rest {
        let (b2, g2) = tableau(a);
        (base, sgs) = bsgs_direct_product(&base, &sgs, &b2, &g2, true);
    }
    tensor_symmetry(&(base, sgs))
}

// ---------------------------------------------------------------------------
// TensorElement

/// `TensorElement(expr, index_map)`.
pub fn tensor_element(e: &Expr, index_map: &[(Expr, Expr)]) -> Expr {
    if !is_tensor(e) {
        if !is_tens_expr(e) {
            raise(
                ErrorKind::TypeError,
                format!("{e} is not a tensor expression"),
            );
        }
        return e.func(
            e.args()
                .iter()
                .map(|a| tensor_element(a, index_map))
                .collect(),
        );
    }
    let free = get_free_indices(e);
    let mut map: Repl = PyDict::new();
    for (index, value) in index_map {
        // (the last index with that name)
        let index = free
            .iter()
            .rev()
            .find(|i| i.arg(0) == index)
            .unwrap_or(index);
        map.insert(index.clone(), value.clone());
    }
    let items: Vec<Expr> = map
        .iter()
        .filter(|(i, _)| free.contains(i))
        .map(|(i, v)| tuple(vec![i.clone(), v.clone()]))
        .collect();
    if items.is_empty() {
        return e.clone();
    }
    let rest = free
        .iter()
        .filter(|i| !map.contains_key(i))
        .cloned()
        .collect();
    node(
        C::TensorElement,
        vec![e.clone(), crate::containers::dict(items)],
        TensState::Element(rest),
    )
}

// ---------------------------------------------------------------------------
// rewriting as Indexed

/// `t._check_add_Sum(expr, index_symbols)`.
fn check_add_sum(t: &Expr, e: Expr, symbols: &[Expr]) -> Expr {
    let indices = get_indices(t);
    let limits: Vec<Expr> = dum(t)
        .into_iter()
        .map(|(i, _)| {
            let last = ops::sub(dim(index_type(&indices[i])), &s::one());
            tuple(vec![symbols[i].clone(), s::zero(), last])
        })
        .collect();
    if limits.is_empty() {
        e
    } else {
        crate::concrete::with_limits(C::Sum, &e, &limits)
    }
}

fn index_symbols(t: &Expr) -> Vec<Expr> {
    get_indices(t).iter().map(|i| i.arg(0).clone()).collect()
}

/// `Tensor._eval_rewrite_as_Indexed(tens, indices)`.
pub fn tensor_rewrite_indexed(t: &Expr, args: &[Expr], _: &Hints) -> Option<Expr> {
    let symbols = index_symbols(t);
    let expr = crate::tensor::indexed::indexed(args[0].arg(0), &symbols);
    Some(check_add_sum(t, expr, &symbols))
}

/// `TensMul._eval_rewrite_as_Indexed(*args)`.
pub fn mul_rewrite_indexed(t: &Expr, args: &[Expr], _: &Hints) -> Option<Expr> {
    let args = args
        .iter()
        .map(|a| if a.is_cls(C::Sum) { a.arg(0) } else { a }.clone())
        .collect();
    Some(check_add_sum(t, crate::mul::mul(args), &index_symbols(t)))
}

/// `TensAdd._eval_rewrite_as_Indexed(*args)`.
pub fn add_rewrite_indexed(_: &Expr, args: &[Expr], _: &Hints) -> Option<Expr> {
    Some(crate::add::add(args.to_vec()))
}

// ---------------------------------------------------------------------------
// what the core asks

fn shallow() -> Hints {
    Hints::flags(&[("deep", false)])
}

fn boolean(b: bool) -> Expr {
    if b { s::true_() } else { s::false_() }
}

/// `TensMul._eval_expand_mul(**hints)`.
pub fn eval_expand_mul_hints(t: &Expr, _: &Hints) -> Expr {
    eval_expand_mul(t)
}

/// `TensMul._eval_subs(old, new)`: if `new` is an index that is a dummy in
/// `t`, the dummies get other names.
pub fn eval_subs(t: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    if !is_index(new) {
        return None;
    }
    let renamed = dedupe_indices(t, std::slice::from_ref(new))?;
    Some(crate::basic::_subs(&renamed, old, new).doit(&shallow()))
}

/// The operators of `TensExpr` (its `_op_priority` is above that of the
/// others), `TensorHead` and `_WildTensExpr`: `a <op> b`.
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Option<Expr> {
    if a.is_cls(C::TensorHead) || a.is_cls(C::WildTensorHead) {
        if op == "pow" {
            // (`data` is never there)
            crate::ctx::warn_deprecated();
            raise(ErrorKind::ValueError, "No power on abstract tensors.");
        }
        return None;
    }
    if a.is_cls(C::WildTensExpr) || b.is_cls(C::WildTensExpr) {
        return Some(match op {
            "add" => super::wild::add_wild_tens_expr(a, b),
            "sub" if a.is_cls(C::WildTensExpr) => super::wild::add_wild_tens_expr(a, &ops::neg(b)),
            _ => not_ported("this operator of a _WildTensExpr"),
        });
    }
    let (ta, tb) = (is_tens_expr(a), is_tens_expr(b));
    if !ta && !tb || !a.is_a(crate::generated::Tag::Expr) || !b.is_a(crate::generated::Tag::Expr) {
        return None;
    }
    Some(match op {
        "add" => add_of(vec![a.clone(), b.clone()]),
        "sub" => add_of(vec![a.clone(), ops::neg(b)]),
        "mul" => mul_of(vec![a.clone(), b.clone()]),
        "truediv" => div(a, b),
        "pow" if tb => raise(ErrorKind::NotImplementedError, ""),
        "pow" => {
            crate::ctx::warn_deprecated();
            raise(ErrorKind::ValueError, "No power without ndarray data.")
        }
        _ => return None,
    })
}

/// `-a` for the classes here that have it.
pub(crate) fn unary_minus(a: &Expr) -> Option<Expr> {
    Some(match a.cls() {
        C::WildTensExpr => super::wild::neg_wild_tens_expr(a),
        _ if is_index(a) => neg_index(a),
        _ if is_tens_expr(a) => neg(a),
        _ => return None,
    })
}

/// Whether [`construct`] makes the objects of `cls`.
pub(crate) fn owns(cls: C) -> bool {
    matches!(
        cls,
        C::TensorIndexType
            | C::TensorIndex
            | C::WildTensorIndex
            | C::TensorSymmetry
            | C::TensorType
            | C::TensorHead
            | C::WildTensorHead
            | C::Tensor
            | C::WildTensor
            | C::TensMul
            | C::TensAdd
            | C::TensorElement
            | C::WildTensExpr
            | C::PartialDerivative
    )
}

/// `cls(*args)` as `oracle/suite/codec.py` reads an object back: if that
/// gives another class or raises, the object is `Basic.__new__(cls, *args)`.
pub(crate) fn raw(cls: C, args: Vec<Expr>) -> Expr {
    match crate::error::catch(|| construct(cls, &args)) {
        Ok(e) if e.is_cls(cls) && e.args() == args => e,
        Err(e) if e.kind == ErrorKind::NotPortedYet => crate::error::reraise(e),
        _ => Expr::make(cls, Data::None, args),
    }
}

/// `cls(*args)`.
pub(crate) fn construct(cls: C, args: &[Expr]) -> Expr {
    let count = |min: usize, max: usize| {
        if args.len() < min || args.len() > max {
            raise(
                ErrorKind::TypeError,
                "__new__() takes another number of arguments",
            );
        }
    };
    let get = |i: usize| args.get(i);
    // a Tuple of index types, or what else has items
    let types = |i: usize| -> &[Expr] {
        match args.get(i) {
            None => &[],
            Some(t) if t.is_cls(C::Tuple) => t.args(),
            Some(_) => not_ported("a TensorHead with other index_types than a Tuple"),
        }
    };
    match cls {
        C::TensorIndexType => {
            count(1, 6);
            let given = |i: usize| args.get(i).filter(|e| !e.is_py_none()).cloned();
            tensor_index_type(
                &args[0],
                IndexTypeOptions {
                    dummy_name: given(1),
                    dim: given(2),
                    eps_dim: given(3),
                    metric_symmetry: get(4).cloned(),
                    metric_name: get(5).cloned(),
                },
            )
        }
        C::TensorIndex | C::WildTensorIndex => {
            count(2, if cls == C::TensorIndex { 3 } else { 4 });
            if !args[0].is_Symbol() {
                raise(ErrorKind::ValueError, "invalid name");
            }
            let mut v = args.to_vec();
            if v.len() == 2 {
                v.push(s::true_());
            }
            if v.len() == 3 && cls == C::WildTensorIndex {
                v.push(s::false_());
            }
            Expr::make(cls, Data::None, v)
        }
        C::TensorSymmetry => match args {
            [b, g] if b.is_cls(C::Tuple) && g.is_cls(C::Tuple) => {
                tensor_symmetry_args(b.clone(), g.clone())
            }
            [t] if t.is_cls(C::Tuple) && t.args().len() == 2 => construct(cls, t.args()),
            [_] | [_, _] => not_ported("TensorSymmetry of these objects"),
            _ => raise(
                ErrorKind::TypeError,
                "bsgs required, either two separate parameters or one tuple",
            ),
        },
        C::TensorType => {
            count(2, 2);
            tensor_type(types(1).to_vec(), args[1].clone())
        }
        C::TensorHead => {
            count(2, 4);
            tensor_head(&args[0], types(1), get(2), get(3))
        }
        C::WildTensorHead => {
            count(1, 5);
            wild_tensor_head(
                &args[0],
                types(1),
                get(2),
                get(3),
                get(4).is_some_and(Expr::truthy),
            )
        }
        C::Tensor | C::WildTensor => {
            count(2, 2);
            if !args[1].is_cls(C::Tuple) {
                not_ported("a Tensor with other indices than a Tuple");
            }
            let indices = args[1].args().to_vec();
            if cls == C::Tensor {
                tensor(&args[0], indices, false)
            } else {
                wild_tensor(&args[0], indices, false)
            }
        }
        C::TensMul => tens_mul(args.to_vec(), false),
        C::TensAdd => tens_add(args.to_vec()),
        C::TensorElement => {
            count(2, 2);
            if !args[1].is_cls(C::Dict) {
                not_ported("a TensorElement with another index_map than a dict");
            }
            tensor_element(&args[0], &crate::containers::dict_items(&args[1]))
        }
        C::WildTensExpr => {
            count(1, 1);
            super::wild::wild_tens_expr(&args[0])
        }
        C::PartialDerivative => super::toperators::from_args(args),
        _ => unreachable!("not a class of sympy.tensor.tensor"),
    }
}
