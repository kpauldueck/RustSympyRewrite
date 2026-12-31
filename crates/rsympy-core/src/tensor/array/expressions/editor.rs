//! `_EditArrayContraction`: a contraction, diagonal or product taken apart
//! into its factors ([`ArgE`]) and the names of their axes, to be changed
//! and put together again.

use super::*;

/// An axis of a factor: `None` for a free one, the number of the contraction
/// it is in, or `-1 - i` for the diagonal number `i`.
pub type Index = Option<i64>;

/// `_ArgE`. SymPy compares these by identity, here by `id`.
#[derive(Clone, Debug)]
pub struct ArgE {
    pub id: usize,
    /// `None` once it is marked for removal.
    pub element: Option<Expr>,
    pub indices: Vec<Index>,
}

impl ArgE {
    pub fn element(&self) -> &Expr {
        self.element.as_ref().expect("not removed")
    }

    /// `isinstance(self.element, cls)`.
    pub fn is(&self, cls: C) -> bool {
        self.element.as_ref().is_some_and(|e| e.is_cls(cls))
    }

    pub fn is_matrix(&self) -> bool {
        self.element.as_ref().is_some_and(mat::is_matrix)
    }

    /// `isinstance(self.element, Identity)`.
    pub fn is_identity(&self) -> bool {
        self.is(C::Identity) || self.is(C::GenericIdentity)
    }

    pub fn free(&self) -> usize {
        self.indices.iter().filter(|i| i.is_none()).count()
    }
}

/// `_EditArrayContraction`.
#[derive(Clone, Debug)]
pub struct Editor {
    pub args: Vec<ArgE>,
    /// `number_of_contraction_indices`.
    pub contractions: i64,
    /// `_track_permutation`.
    pub track: Option<Vec<Vec<i64>>>,
    next_id: usize,
}

/// The names of the axes of `e` that no contraction touches.
fn free_indices(e: &Expr) -> Vec<Index> {
    vec![None; get_rank(e).max(0) as usize]
}

impl Editor {
    /// `_EditArrayContraction(base_array)`.
    pub fn new(base: &Expr) -> Editor {
        let (expr, contracted, diagonals) = match base.cls() {
            C::ArrayContraction => (base.arg(0), groups(base), vec![]),
            C::ArrayDiagonal => {
                let x = base.arg(0);
                if x.is_cls(C::ArrayContraction) {
                    let contracted = groups(x);
                    let down = push_down(&contracted, &groups(base));
                    (x.arg(0), contracted, down)
                } else {
                    (x, vec![], groups(base))
                }
            }
            C::ArrayTensorProduct => (base, vec![], vec![]),
            _ => raise(ErrorKind::NotImplementedError, ""),
        };
        let args = if expr.is_cls(C::ArrayTensorProduct) {
            expr.args().to_vec()
        } else {
            vec![expr.clone()]
        };
        let mut out = Editor {
            args: Vec::new(),
            contractions: contracted.len() as i64,
            track: None,
            next_id: 0,
        };
        for a in args {
            let indices = free_indices(&a);
            let a = out.arg(a, indices);
            out.args.push(a);
        }
        let m = mapping(&subranks(base));
        let named = contracted
            .iter()
            .enumerate()
            .map(|(i, g)| (i as i64, g))
            .chain(
                // Trick: add diagonalized indices as negative indices into
                // the editor object:
                diagonals
                    .iter()
                    .enumerate()
                    .map(|(i, g)| (-1 - i as i64, g)),
            );
        for (name, g) in named {
            for j in g {
                let (a, k) = mapped(&m, *j);
                match out.args.get_mut(a).and_then(|a| a.indices.get_mut(k)) {
                    Some(slot) => *slot = Some(name),
                    None => raise(ErrorKind::IndexError, "list index out of range"),
                }
            }
        }
        out
    }

    /// The editor with these factors, whose `id`s are the caller's.
    pub fn from_parts(args: Vec<ArgE>, contractions: i64, track: Option<Vec<Vec<i64>>>) -> Editor {
        Editor {
            args,
            contractions,
            track,
            next_id: usize::MAX / 2,
        }
    }

    /// `_ArgE(element, indices)`.
    pub fn arg(&mut self, element: Expr, indices: Vec<Index>) -> ArgE {
        self.next_id += 1;
        ArgE {
            id: self.next_id,
            element: Some(element),
            indices,
        }
    }

    /// `_ArgE(element)`.
    pub fn free_arg(&mut self, element: Expr) -> ArgE {
        let indices = free_indices(&element);
        self.arg(element, indices)
    }

    pub fn position(&self, id: usize) -> usize {
        self.args
            .iter()
            .position(|a| a.id == id)
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "list.index(x): x not in list"))
    }

    pub fn get(&mut self, id: usize) -> &mut ArgE {
        let i = self.position(id);
        &mut self.args[i]
    }

    pub fn insert_after(&mut self, id: usize, new: ArgE) {
        let i = self.position(id);
        self.args.insert(i + 1, new);
    }

    pub fn remove(&mut self, id: usize) {
        let i = self.position(id);
        self.args.remove(i);
    }

    /// Drops the factors marked for removal.
    pub fn drop_removed(&mut self) {
        self.args.retain(|a| a.element.is_some());
    }

    /// `get_new_contraction_index()`.
    pub fn new_index(&mut self) -> i64 {
        self.contractions += 1;
        self.contractions - 1
    }

    /// `refresh_indices()`: numbers the contractions anew.
    pub fn refresh_indices(&mut self) {
        let mut used: Vec<i64> = self
            .args
            .iter()
            .flat_map(|a| a.indices.iter().flatten().copied())
            .collect();
        used.sort_unstable();
        used.dedup();
        self.contractions = used.len() as i64;
        for i in self.args.iter_mut().flat_map(|a| &mut a.indices) {
            *i = i.map(|i| used.binary_search(&i).expect("used") as i64);
        }
    }

    /// `merge_scalars()`.
    fn merge_scalars(&mut self) {
        let scalars = self
            .args
            .iter()
            .filter(|a| a.indices.is_empty())
            .map(|a| a.element().clone())
            .collect();
        self.args.retain(|a| !a.indices.is_empty());
        let scalar = crate::mul::mul(scalars);
        if self.args.is_empty() {
            let a = self.free_arg(scalar);
            self.args.push(a);
        } else {
            let e = self.args[0].element().clone();
            self.args[0].element = Some(to_matrix::product(vec![scalar, e]));
        }
    }

    /// `to_array_contraction()`, for an editor that is not used again.
    pub fn to_array_contraction(mut self) -> Expr {
        self.rebuild()
    }

    /// `to_array_contraction()`, which changes the editor.
    pub fn rebuild(&mut self) -> Expr {
        // Count the ranks of the arguments:
        let mut counter = 0;
        // Create a collector for the new diagonal indices:
        let mut diagonals: Vec<(i64, Vec<i64>)> = Vec::new();
        let all: Vec<Index> = self.args.iter().flat_map(|a| a.indices.clone()).collect();
        let count = |i: Index| all.iter().filter(|j| **j == i).count() as i64;
        let free = count(None);

        // Construct the inverse permutation:
        let mut inverse1 = Vec::new();
        let mut inverse2 = Vec::new();
        // Keep track of which diagonal indices have already been processed:
        let mut done = Vec::new();
        // Counter for the diagonal indices:
        let mut counter4 = 0;
        for a in &mut self.args {
            // If some diagonalization axes have been removed, they should be
            // permuted in order to keep the permutation.
            let mut counter2 = 0;
            for i in &a.indices {
                let Some(i) = *i else {
                    inverse1.push(counter4);
                    counter2 += 1;
                    counter4 += 1;
                    continue;
                };
                if i >= 0 {
                    continue;
                }
                // Reconstruct the diagonal indices:
                let axis = counter + counter2;
                match diagonals.iter_mut().find(|(k, _)| *k == -1 - i) {
                    Some((_, v)) => v.push(axis),
                    None => diagonals.push((-1 - i, vec![axis])),
                }
                if !done.contains(&i) {
                    let to = if count(Some(i)) == 1 {
                        &mut inverse1
                    } else {
                        &mut inverse2
                    };
                    to.push(free - 1 - i);
                    done.push(i);
                }
                counter2 += 1;
            }
            // Remove negative indices to restore a proper editor object:
            for i in &mut a.indices {
                *i = i.filter(|i| *i >= 0);
            }
            counter += a.free() as i64;
        }
        inverse1.extend(inverse2);
        let permutation = af_invert(&inverse1);

        // Get the diagonal indices after the detection of HadamardProduct in
        // the expression:
        let diagonals: Groups = diagonals
            .into_iter()
            .map(|(_, v)| v)
            .filter(|v| v.len() > 1)
            .collect();

        self.merge_scalars();
        self.refresh_indices();
        let args = self.args.iter().map(|a| a.element().clone()).collect();
        let contracted = self.contraction_indices();
        let mut e = contraction(&tensor_product(args), &contracted);
        e = diagonal(&e, &diagonals);
        if let Some(track) = &self.track {
            e = permute_dims(&e, &af_invert(&track.concat()));
        }
        permute_dims(&e, &permutation)
    }

    /// `get_contraction_indices()`.
    pub fn contraction_indices(&self) -> Groups {
        let groups = self.relative_positions();
        let starts: Vec<usize> = (0..self.args.len())
            .map(|i| self.args[..i].iter().map(|a| a.indices.len()).sum())
            .collect();
        groups
            .iter()
            .map(|g| g.iter().map(|(a, rel)| (starts[*a] + rel) as i64).collect())
            .collect()
    }

    /// `get_contraction_indices_to_ind_rel_pos()`: `(factor, axis of it)`.
    pub fn relative_positions(&self) -> Vec<Vec<(usize, usize)>> {
        let n = self.contractions.max(0);
        let mut out = vec![vec![]; n as usize];
        for (a, arg) in self.args.iter().enumerate() {
            for (rel, i) in arg.indices.iter().enumerate() {
                let Some(i) = *i else { continue };
                if i >= n || i < -n {
                    raise(ErrorKind::IndexError, "list index out of range");
                }
                out[i.rem_euclid(n) as usize].push((a, rel));
            }
        }
        out
    }

    /// `get_mapping_for_index(ind)`: `(factor, axis of it)`.
    pub fn mapping_for_index(&self, ind: i64) -> Vec<(usize, usize)> {
        if ind >= self.contractions {
            raise(
                ErrorKind::ValueError,
                "index value exceeding the index range",
            );
        }
        let mut out = Vec::new();
        for (i, a) in self.args.iter().enumerate() {
            for (j, k) in a.indices.iter().enumerate() {
                if *k == Some(ind) {
                    out.push((i, j));
                }
            }
        }
        out
    }

    /// `count_args_with_index(index)`.
    pub fn count_with(&self, i: Index) -> usize {
        self.args.iter().filter(|a| a.indices.contains(&i)).count()
    }

    /// `number_of_diagonal_indices`.
    pub fn diagonal_count(&self) -> i64 {
        let mut v: Vec<i64> = self
            .args
            .iter()
            .flat_map(|a| a.indices.iter().flatten().copied())
            .filter(|i| *i < 0)
            .collect();
        v.sort_unstable();
        v.dedup();
        v.len() as i64
    }

    /// `track_permutation_start()`.
    pub fn track_start(&mut self) {
        let mut permutation: Vec<Vec<i64>> = Vec::new();
        let mut diagonal = 0;
        let mut counter = 0;
        for a in &self.args {
            let mut p = Vec::new();
            for i in &a.indices {
                match i {
                    Some(i) if *i < 0 => diagonal += 1,
                    Some(_) => {}
                    None => {
                        p.push(counter);
                        counter += 1;
                    }
                }
            }
            permutation.push(p);
        }
        permutation.push((counter..counter + diagonal).collect());
        self.track = Some(permutation);
    }

    /// `track_permutation_merge(destination, from_element)`.
    pub fn track_merge(&mut self, destination: usize, from: usize) {
        let (d, f) = (self.position(destination), self.position(from));
        let track = self.track.as_mut().expect("started");
        let more = track[f].clone();
        track[d].extend(more);
        track.remove(f);
    }

    /// `get_absolute_free_range(arg)`.
    pub fn absolute_free_range(&self, id: usize) -> std::ops::Range<i64> {
        let i = self.position(id);
        let start = self.args[..i].iter().map(ArgE::free).sum::<usize>() as i64;
        start..start + self.args[i].free() as i64
    }

    /// `get_absolute_range(arg)`.
    pub fn absolute_range(&self, id: usize) -> std::ops::Range<i64> {
        let i = self.position(id);
        let start = self.args[..i]
            .iter()
            .map(|a| a.indices.len())
            .sum::<usize>() as i64;
        start..start + self.args[i].indices.len() as i64
    }
}

/// `e.split_multiple_contractions()`: contractions of more than two axes as
/// ones of two, where that makes a matrix multiplication line:
/// `A_ij b_j0 C_jk` is `A*DiagMatrix(b)*C`.
pub fn split_multiple_contractions(e: &Expr) -> Expr {
    if !e.is_cls(C::ArrayContraction) {
        attribute_error(e, "split_multiple_contractions");
    }
    let mut editor = Editor::new(e);
    let contracted = groups(e);
    let mut insert: Vec<usize> = Vec::new();
    for (indl, links) in contracted.iter().enumerate() {
        if links.len() <= 2 {
            continue;
        }
        let positions = editor.mapping_for_index(indl as i64);
        // Also consider the case of diagonal matrices being contracted:
        let Some(all) = shape(e.arg(0)) else {
            raise(
                ErrorKind::TypeError,
                "'NoneType' object is not subscriptable",
            )
        };
        let dimension = at(&all, links[0]);
        let mut not_vectors: Vec<(usize, usize)> = Vec::new();
        let mut vectors: Vec<(usize, usize)> = Vec::new();
        for (a, rel) in positions {
            let id = editor.args[a].id;
            let sh = known(shape(editor.args[a].element()));
            let other = editor.absolute_range(id).start + 1 - rel as i64;
            let elsewhere = contracted
                .iter()
                .enumerate()
                .any(|(li, l)| li != indl && l.contains(&other));
            let unit = sh.len() == 2 && sh.iter().all(is_one);
            if !sh.iter().any(is_one) || is_one(&dimension) && !unit || elsewhere {
                not_vectors.push((id, rel));
            } else {
                vectors.push((id, rel));
            }
        }
        if not_vectors.len() > 2 {
            // If more than two arguments in the multiple contraction are
            // non-vectors and non-diagonal matrices, we cannot find a way
            // to split this contraction into a matrix multiplication line:
            continue;
        }
        for (id, _) in &vectors {
            let v = editor.get(*id);
            // diagonalize_vector
            v.element = Some(mat::doit(&mat::others::diag_matrix(v.element())));
        }
        let split = not_vectors.len().min(1);
        let line: Vec<(usize, usize)> =
            [&not_vectors[..split], &vectors, &not_vectors[split..]].concat();
        let (first, rel) = line[0];
        let mut index = editor.get(first).indices[rel];
        for (id, rel) in &line[1..line.len().max(2) - 1] {
            editor.get(*id).indices[*rel] = index;
            index = Some(editor.new_index());
            let v = editor.get(*id);
            let Some(free) = v.indices.iter().position(Option::is_none) else {
                raise(ErrorKind::ValueError, "None is not in list");
            };
            if free as i64 != 1 - *rel as i64 {
                raise(ErrorKind::AssertionError, "");
            }
            v.indices[free] = index;
            insert.push(*id);
        }
        let (last, rel) = line[line.len() - 1];
        editor.get(last).indices[rel] = index;
    }
    for id in insert {
        let one = editor.arg(one_array(vec![s::one()]), vec![None]);
        editor.insert_after(id, one);
    }
    editor.to_array_contraction()
}
