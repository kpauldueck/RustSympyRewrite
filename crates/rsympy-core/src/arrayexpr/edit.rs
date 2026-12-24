//! `_EditArrayContraction`: the args of a contraction or a diagonal with a
//! number for each of their axes, which can be changed one by one.

use std::collections::BTreeMap;

use super::*;

/// `_ArgE`. `None` for the element marks one that is to go.
#[derive(Clone, Debug)]
pub(super) struct Arg {
    pub element: Option<Expr>,
    /// For every axis: `None` for a free one, the number of a contraction,
    /// or -1 minus the number of a diagonal.
    pub indices: Vec<Option<i64>>,
    /// Tells it from others that look the same.
    pub id: usize,
}

impl Arg {
    pub fn element(&self) -> &Expr {
        self.element.as_ref().expect("not removed yet")
    }

    pub fn has(&self, index: Option<i64>) -> bool {
        self.indices.contains(&index)
    }

    pub fn free_axes(&self) -> usize {
        self.indices.iter().filter(|i| i.is_none()).count()
    }
}

/// `_EditArrayContraction`.
pub(super) struct Editor {
    pub args: Vec<Arg>,
    pub contractions: usize,
    pub track: Option<Vec<Vec<i64>>>,
    next_id: usize,
}

impl Editor {
    pub fn new(base: &Expr) -> Editor {
        let (expr, contractions, diagonals) = match base.cls() {
            C::ArrayContraction => (base.arg(0), index_groups(base), vec![]),
            C::ArrayDiagonal => {
                let inner = base.arg(0);
                let diagonals = index_groups(base);
                if inner.is_cls(C::ArrayContraction) {
                    let groups = index_groups(inner);
                    let down = contraction_down(&groups);
                    let diagonals = moved(&diagonals, &down);
                    (inner.arg(0), groups, diagonals)
                } else {
                    (inner, vec![], diagonals)
                }
            }
            C::ArrayTensorProduct => (base, vec![], vec![]),
            _ => raise(ErrorKind::NotImplementedError, ""),
        };
        let mut e = Editor {
            args: vec![],
            contractions: contractions.len(),
            track: None,
            next_id: 0,
        };
        let elements = match expr.cls() {
            C::ArrayTensorProduct => expr.args().to_vec(),
            _ => vec![expr.clone()],
        };
        for x in elements {
            let arg = e.arg(x, None);
            e.args.push(arg);
        }
        let mapping = axes_of(&get_subranks(base));
        let mut put = |groups: Groups, name: fn(i64) -> i64| {
            for (i, g) in groups.into_iter().enumerate() {
                for j in g {
                    let place = mapping.get(j).and_then(|(arg, rel)| {
                        let arg: &mut Arg = e.args.get_mut(*arg)?;
                        arg.indices.get_mut(*rel)
                    });
                    match place {
                        Some(p) => *p = Some(name(i as i64)),
                        None => raise(ErrorKind::IndexError, "list index out of range"),
                    }
                }
            }
        };
        put(contractions, |i| i);
        put(diagonals, |i| -1 - i);
        e
    }

    /// `_ArgE(element, indices)`.
    pub fn arg(&mut self, element: Expr, indices: Option<Vec<Option<i64>>>) -> Arg {
        self.next_id += 1;
        Arg {
            indices: indices.unwrap_or_else(|| vec![None; get_rank(&element)]),
            element: Some(element),
            id: self.next_id,
        }
    }

    pub fn place(&self, id: usize) -> usize {
        let place = self.args.iter().position(|a| a.id == id);
        place.unwrap_or_else(|| value_error("the argument is not in list"))
    }

    pub fn insert_after(&mut self, id: usize, new: Arg) {
        let at = self.place(id);
        self.args.insert(at + 1, new);
    }

    pub fn remove(&mut self, id: usize) {
        let at = self.place(id);
        self.args.remove(at);
    }

    /// Drops the args without an element.
    pub fn sweep(&mut self) {
        self.args.retain(|a| a.element.is_some());
    }

    pub fn new_contraction_index(&mut self) -> i64 {
        self.contractions += 1;
        self.contractions as i64 - 1
    }

    pub fn refresh_indices(&mut self) {
        let used = self.args.iter().flat_map(|a| a.indices.iter().flatten());
        let mut new: BTreeMap<i64, i64> = used.map(|i| (*i, 0)).collect();
        for (i, v) in new.values_mut().enumerate() {
            *v = i as i64;
        }
        self.contractions = new.len();
        for i in self.args.iter_mut().flat_map(|a| &mut a.indices) {
            *i = i.map(|i| new[&i]);
        }
    }

    fn merge_scalars(&mut self) {
        let (scalars, args): (Vec<Arg>, Vec<Arg>) = std::mem::take(&mut self.args)
            .into_iter()
            .partition(|a| a.indices.is_empty());
        self.args = args;
        let scalars: Vec<Expr> = scalars.iter().map(|a| a.element().clone()).collect();
        let scalar = product_of(scalars);
        match self.args.first_mut() {
            None => {
                let arg = self.arg(scalar, None);
                self.args.push(arg);
            }
            Some(a) => {
                let element = to_matrix::a2m_tensor_product(vec![scalar, a.element().clone()]);
                a.element = Some(element);
            }
        }
    }

    /// `to_array_contraction()`.
    pub fn into_array_contraction(mut self) -> Expr {
        let mut counter = 0;
        let mut diagonals: Vec<(i64, Vec<usize>)> = Vec::new();
        let count = |i: Option<i64>| -> usize {
            let all = self.args.iter().flat_map(|a| &a.indices);
            all.filter(|j| **j == i).count()
        };
        let free = count(None) as i64;
        // the axes of the diagonals go to the end
        let mut first: Vec<i64> = Vec::new();
        let mut last: Vec<i64> = Vec::new();
        let mut done = HashSet::new();
        let mut free_counter = 0;
        for a in &self.args {
            let mut own = 0;
            for i in &a.indices {
                let Some(i) = *i else {
                    first.push(free_counter);
                    own += 1;
                    free_counter += 1;
                    continue;
                };
                if i >= 0 {
                    continue;
                }
                match diagonals.iter_mut().find(|(k, _)| *k == i) {
                    Some((_, v)) => v.push(counter + own),
                    None => diagonals.push((i, vec![counter + own])),
                }
                if done.insert(i) {
                    let place = free - 1 - i;
                    if count(Some(i)) == 1 {
                        first.push(place);
                    } else {
                        last.push(place);
                    }
                }
                own += 1;
            }
            counter += own;
        }
        for i in self.args.iter_mut().flat_map(|a| &mut a.indices) {
            *i = i.filter(|i| *i >= 0);
        }
        first.extend(last);
        let permutation = invert(&first);
        let diagonals = diagonals.into_iter().map(|(_, v)| v);
        let diagonals: Groups = diagonals.filter(|v| v.len() > 1).collect();
        self.merge_scalars();
        self.refresh_indices();
        let groups = self.contraction_groups();
        let args = self.args.iter().map(|a| a.element().clone()).collect();
        let mut e = contraction(&tensor_product(args), groups);
        e = diagonal(&e, diagonals);
        if let Some(track) = &self.track {
            e = permute_dims(&e, invert(&track.concat()));
        }
        permute_dims(&e, permutation)
    }

    /// `get_contraction_indices()`.
    fn contraction_groups(&self) -> Groups {
        let mut out: Groups = vec![vec![]; self.contractions];
        let all = self.args.iter().flat_map(|a| &a.indices);
        for (at, i) in all.enumerate() {
            if let Some(i) = i {
                out[*i as usize].push(at);
            }
        }
        out
    }

    /// `get_mapping_for_index(ind)`: the arg (its id) and the place in it.
    pub fn mapping_for_index(&self, ind: i64) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for a in &self.args {
            for (j, i) in a.indices.iter().enumerate() {
                if *i == Some(ind) {
                    out.push((a.id, j));
                }
            }
        }
        out
    }

    pub fn count_args_with_index(&self, i: Option<i64>) -> usize {
        self.args.iter().filter(|a| a.has(i)).count()
    }

    pub fn number_of_diagonal_indices(&self) -> usize {
        let all = self.args.iter().flat_map(|a| a.indices.iter().flatten());
        all.filter(|i| **i < 0).collect::<HashSet<_>>().len()
    }

    pub fn track_permutation_start(&mut self) {
        let mut track = Vec::new();
        let mut diagonals = Vec::new();
        let mut counter = 0;
        let mut counter2 = -1;
        for a in &self.args {
            let mut own = Vec::new();
            for i in &a.indices {
                match i {
                    None => {
                        own.push(counter);
                        counter += 1;
                    }
                    Some(i) if *i < 0 => {
                        diagonals.push(counter2);
                        counter2 -= 1;
                    }
                    _ => {}
                }
            }
            track.push(own);
        }
        track.push(diagonals.iter().map(|i| counter - 1 - i).collect());
        self.track = Some(track);
    }

    /// `track_permutation_merge(destination, from_element)`.
    pub fn track_permutation_merge(&mut self, to: usize, from: usize) {
        let (to, from) = (self.place(to), self.place(from));
        let track = self.track.as_mut().expect("started");
        let moved = track[from].clone();
        track[to].extend(moved);
        track.remove(from);
    }

    /// `get_absolute_free_range(arg)`.
    pub fn absolute_free_range(&self, id: usize) -> std::ops::Range<usize> {
        let at = self.place(id);
        let start = self.args[..at].iter().map(Arg::free_axes).sum();
        start..start + self.args[at].free_axes()
    }

    /// `get_absolute_range(arg)[0]`.
    pub fn absolute_start(&self, id: usize) -> usize {
        let at = self.place(id);
        self.args[..at].iter().map(|a| a.indices.len()).sum()
    }
}

/// `_af_invert` of a list that has to be a permutation.
pub(super) fn invert(p: &[i64]) -> Vec<usize> {
    let mut out = vec![usize::MAX; p.len()];
    for (i, k) in p.iter().enumerate() {
        // (Python takes negative places from the end)
        let k = if *k < 0 { k + p.len() as i64 } else { *k };
        match usize::try_from(k).ok().and_then(|k| out.get_mut(k)) {
            Some(place) => *place = i,
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        }
    }
    if out.contains(&usize::MAX) {
        not_ported("the axes of an array expression that make no permutation");
    }
    out
}

/// `Mul.fromiter(scalars)`.
pub(super) fn product_of(v: Vec<Expr>) -> Expr {
    if let [one] = v.as_slice() {
        return one.clone();
    }
    if v.iter().any(is_codegen) {
        not_ported("a product of array expressions as numbers");
    }
    crate::mul::mul(v)
}

/// `split_multiple_contractions()`: contractions of more than two axes, as
/// those of vectors are, become products with diagonal matrices.
pub(super) fn split_multiple_contractions(e: &Expr) -> Expr {
    if !e.is_cls(C::ArrayContraction) {
        attribute_error(e, "split_multiple_contractions");
    }
    let mut editor = Editor::new(e);
    let groups = index_groups(e);
    let mut one_array_after = Vec::new();
    for (indl, links) in groups.iter().enumerate() {
        if links.len() <= 2 {
            continue;
        }
        let one_long = is_one(&known_shape(e.arg(0))[links[0]]);
        let mut not_vectors: Vec<(usize, usize)> = Vec::new();
        let mut vectors: Vec<(usize, usize)> = Vec::new();
        for (id, rel) in editor.mapping_for_index(indl as i64) {
            let mat = editor.args[editor.place(id)].element();
            let shape = known_shape(mat);
            let other = editor.absolute_start(id) as i64 + 1 - rel as i64;
            let elsewhere = || {
                let groups = groups.iter().enumerate();
                groups
                    .filter(|(i, _)| *i != indl)
                    .any(|(_, g)| g.iter().any(|j| *j as i64 == other))
            };
            if !shape.iter().any(is_one) || one_long && !is_1x1(&shape) || elsewhere() {
                not_vectors.push((id, rel));
            } else {
                vectors.push((id, rel));
            }
        }
        // three matrices on one axis cannot be split
        if not_vectors.len() > 2 {
            continue;
        }
        for (id, _) in &vectors {
            let at = editor.place(*id);
            let d = mex::others::diag_matrix(editor.args[at].element());
            editor.args[at].element = Some(mex::doit(&d));
        }
        let mut line: Vec<(usize, usize)> = not_vectors.iter().take(1).copied().collect();
        line.append(&mut vectors);
        line.extend(not_vectors.iter().skip(1));
        let (id, rel) = line[0];
        let mut new_index = editor.args[editor.place(id)].indices[rel];
        for (id, rel) in &line[1..line.len() - 1] {
            let at = editor.place(*id);
            editor.args[at].indices[*rel] = new_index;
            new_index = Some(editor.new_contraction_index());
            let indices = &mut editor.args[at].indices;
            let Some(free) = indices.iter().position(Option::is_none) else {
                value_error("None is not in list");
            };
            if free as i64 != 1 - *rel as i64 {
                raise(ErrorKind::AssertionError, "");
            }
            indices[free] = new_index;
            one_array_after.push(*id);
        }
        let (id, rel) = line[line.len() - 1];
        let at = editor.place(id);
        editor.args[at].indices[rel] = new_index;
    }
    for id in one_array_after {
        let one = editor.arg(one_array(vec![s::one()]), Some(vec![None]));
        editor.insert_after(id, one);
    }
    editor.into_array_contraction()
}
