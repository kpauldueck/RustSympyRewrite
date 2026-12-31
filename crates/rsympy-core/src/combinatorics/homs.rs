//! `combinatorics.homomorphisms`, and the methods of `PermutationGroup`
//! that go through homomorphisms: presentations and Sylow subgroups.

use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, catch_kind, not_ported, raise};

use super::coset::{CosetTable, Options};
use super::fp::{self, FpGroup, FpSubgroup, Order};
use super::free::{self, Dict, Free, FreeGroup, W};
use super::group::{self as gr, Group, P, Transversal};
use super::named;
use super::perm as pm;
use super::pyset::PySet;

/// A group that a homomorphism goes from or to.
#[derive(Clone)]
pub enum Gp {
    Perm(Group),
    /// With `generators`.
    Free(Free, Vec<W>),
    Fp(FpGroup),
}

/// An element of one.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum El {
    P(P),
    W(W),
}

/// A kernel or an image.
#[derive(Clone)]
pub enum Sub {
    Perm(Group),
    Fp(Rc<FpSubgroup>),
}

/// A `GroupHomomorphism`.
#[derive(Clone)]
pub struct Hom {
    pub domain: Gp,
    pub codomain: Gp,
    pub data: Rc<HomData>,
}

/// What it holds apart from its groups.
pub struct HomData {
    pub images: Dict<El, El>,
    pub inverses: RefCell<Option<Dict<El, El>>>,
    pub kernel: RefCell<Option<Sub>>,
    pub image: RefCell<Option<Sub>>,
}

fn value_error(m: &str) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn key_error() -> ! {
    raise(ErrorKind::KeyError, "an element without an image")
}

impl El {
    pub fn is_identity(&self) -> bool {
        match self {
            El::P(p) => pm::is_identity(p),
            El::W(w) => w.is_identity(),
        }
    }

    pub fn mul(&self, other: &El) -> El {
        match (self, other) {
            (El::P(a), El::P(b)) => El::P(Rc::new(pm::mul(a, b))),
            (El::W(a), El::W(b)) => El::W(free::mul(a, b)),
            _ => not_ported("a product of a permutation and a word"),
        }
    }

    pub fn pow(&self, n: i64) -> El {
        match self {
            El::P(p) => El::P(Rc::new(pm::pow(p, &Int::from(n)))),
            El::W(w) => El::W(free::pow(w, n)),
        }
    }

    pub fn inv(&self) -> El {
        match self {
            El::P(p) => El::P(gr::inv(p)),
            El::W(w) => El::W(free::inv(w)),
        }
    }

    pub fn p(&self) -> P {
        match self {
            El::P(p) => p.clone(),
            El::W(_) => not_ported("a word where a permutation is due"),
        }
    }

    pub fn w(&self) -> W {
        match self {
            El::W(w) => w.clone(),
            El::P(_) => not_ported("a permutation where a word is due"),
        }
    }
}

impl Gp {
    pub fn of_free(free: &Free) -> Gp {
        Gp::Free(free.clone(), fp::generators(free))
    }

    /// The free group that the elements are of.
    pub fn free(&self) -> Free {
        match self {
            Gp::Perm(_) => not_ported("the free group of a PermutationGroup"),
            Gp::Free(f, _) => f.clone(),
            Gp::Fp(g) => g.free.clone(),
        }
    }

    pub fn generators(&self) -> Vec<El> {
        match self {
            Gp::Perm(g) => g.gens.iter().cloned().map(El::P).collect(),
            Gp::Free(_, gens) => gens.iter().cloned().map(El::W).collect(),
            Gp::Fp(g) => g.generators.iter().cloned().map(El::W).collect(),
        }
    }

    pub fn relators(&self) -> Vec<W> {
        match self {
            Gp::Fp(g) => g.relators.to_vec(),
            _ => vec![],
        }
    }

    pub fn identity(&self) -> El {
        match self {
            Gp::Perm(g) => El::P(g.identity()),
            _ => El::W(free::identity()),
        }
    }

    /// `g in group`, for an element of this kind.
    pub fn contains(&self, g: &El) -> bool {
        match (self, g) {
            (Gp::Perm(group), El::P(p)) => group.contains(p, true),
            (Gp::Perm(_), El::W(_)) => raise(
                ErrorKind::TypeError,
                "A PermutationGroup contains only Permutations as elements",
            ),
            (_, El::P(_)) => false,
            // (whoever read the word looked at its group)
            _ => true,
        }
    }

    pub fn order(&self) -> Order {
        match self {
            Gp::Perm(g) => Order::Int(g.order()),
            Gp::Free(f, _) => fp::free_order(f),
            Gp::Fp(g) => g.order(),
        }
    }

    fn random(&self) -> El {
        match self {
            Gp::Perm(g) => El::P(g.random()),
            Gp::Fp(g) => El::W(g.random()),
            Gp::Free(..) => raise(
                ErrorKind::AttributeError,
                "'FreeGroup' object has no attribute 'random'",
            ),
        }
    }
}

impl Sub {
    pub fn order(&self) -> Order {
        match self {
            Sub::Perm(g) => Order::Int(g.order()),
            Sub::Fp(g) => g.order(),
        }
    }

    fn contains(&self, g: &El) -> bool {
        match (self, g) {
            (Sub::Perm(group), El::P(p)) => group.contains(p, true),
            (Sub::Fp(group), El::W(w)) => group.contains(w),
            _ => not_ported("a subgroup of another kind"),
        }
    }

    pub fn perm(&self) -> Group {
        match self {
            Sub::Perm(g) => g.clone(),
            Sub::Fp(_) => not_ported("an FpSubgroup where a PermutationGroup is due"),
        }
    }
}

impl Hom {
    pub fn new(domain: &Gp, codomain: &Gp, images: Dict<El, El>) -> Hom {
        Hom {
            domain: domain.clone(),
            codomain: codomain.clone(),
            data: Rc::new(HomData {
                images,
                inverses: RefCell::new(None),
                kernel: RefCell::new(None),
                image: RefCell::new(None),
            }),
        }
    }

    /// `_invs()`.
    fn find_inverses(&self) -> Dict<El, El> {
        let image = self.image();
        let mut inverses: Dict<El, El> = Dict::default();
        for (k, v) in self.data.images.iter() {
            if !inverses.has(v) && !v.is_identity() {
                inverses.set(v.clone(), k.clone());
            }
        }
        let gens: Vec<El> = match &image {
            Sub::Perm(g) => g.strong_gens().into_iter().map(El::P).collect(),
            Sub::Fp(g) => g.generators.iter().cloned().map(El::W).collect(),
        };
        for g in gens {
            if inverses.has(&g) || g.is_identity() {
                continue;
            }
            let parts: Vec<El> = match (&image, &g) {
                (Sub::Perm(i), El::P(p)) => match i.bsgs().words.get(p) {
                    Some(w) => w.iter().rev().cloned().map(El::P).collect(),
                    None => key_error(),
                },
                (_, El::W(w)) => letters(w),
                _ => not_ported("an image of another kind"),
            };
            let w = self.pull_back(&inverses, &parts);
            inverses.set(g, w);
        }
        inverses
    }

    fn pull_back(&self, inverses: &Dict<El, El>, parts: &[El]) -> El {
        let mut w = self.domain.identity();
        for s in parts {
            let x = match inverses.get(s) {
                Some(x) => x.clone(),
                None => inverses.get(&s.inv()).unwrap_or_else(|| key_error()).inv(),
            };
            w = w.mul(&x);
        }
        w
    }

    /// `invert(g)`.
    pub fn invert(&self, g: &El) -> El {
        let g = match (&self.codomain, g) {
            (Gp::Fp(c), El::W(w)) => El::W(c.reduce(w)),
            _ => g.clone(),
        };
        if self.data.inverses.borrow().is_none() {
            let v = self.find_inverses();
            *self.data.inverses.borrow_mut() = Some(v);
        }
        let parts: Vec<El> = match (self.image(), &g) {
            (Sub::Perm(i), El::P(p)) => {
                let mut v = i.generator_product(p, false);
                v.reverse();
                v.into_iter().map(El::P).collect()
            }
            (Sub::Fp(_), El::W(w)) => letters(w),
            _ => not_ported("an element of another group"),
        };
        let parts: Vec<El> = parts.into_iter().filter(|s| !s.is_identity()).collect();
        let inverses = self.data.inverses.borrow();
        self.pull_back(inverses.as_ref().expect("found"), &parts)
    }

    pub fn kernel(&self) -> Sub {
        if let Some(k) = &*self.data.kernel.borrow() {
            return k.clone();
        }
        let k = self.find_kernel();
        *self.data.kernel.borrow_mut() = Some(k.clone());
        k
    }

    fn find_kernel(&self) -> Sub {
        let order = self.domain.order();
        if order.is_infinite() {
            raise(
                ErrorKind::NotImplementedError,
                "Kernel computation is not implemented for infinite groups",
            );
        }
        let order = order.int();
        let mut gens: Vec<El> = Vec::new();
        let subgroup = |gens: &[El]| match &self.domain {
            Gp::Perm(_) => Sub::Perm(Group::new(gens.iter().map(El::p).collect())),
            g => {
                let gens: Vec<W> = gens.iter().map(El::w).collect();
                Sub::Fp(Rc::new(FpSubgroup::new(g, &gens, true)))
            }
        };
        let mut k = match &self.domain {
            Gp::Perm(g) => Sub::Perm(Group::new(vec![g.identity()])),
            _ => subgroup(&[]),
        };
        let i = self.image().order().int();
        while &k.order().int() * &i != order {
            let r = self.domain.random();
            let x = r.mul(&self.invert(&self.apply(&r)).inv());
            if !k.contains(&x) {
                gens.push(x);
                k = subgroup(&gens);
            }
        }
        k
    }

    pub fn image(&self) -> Sub {
        if let Some(i) = &*self.data.image.borrow() {
            return i.clone();
        }
        // (in the order of a set)
        let mut seen: Dict<El, ()> = Dict::default();
        for v in self.data.images.values() {
            seen.set(v.clone(), ());
        }
        let i = match &self.codomain {
            Gp::Perm(g) => {
                let gens: Vec<P> = seen.keys().map(El::p).collect();
                if !gens.iter().all(|p| g.contains(p, true)) {
                    value_error("The group does not contain the supplied generators");
                }
                Sub::Perm(Group::new(gens))
            }
            g => {
                let gens: Vec<W> = seen.keys().map(El::w).collect();
                Sub::Fp(Rc::new(FpSubgroup::new(g, &gens, false)))
            }
        };
        *self.data.image.borrow_mut() = Some(i.clone());
        i
    }

    /// `self(elem)`.
    pub fn apply(&self, g: &El) -> El {
        if !self.domain.contains(g) {
            value_error("The supplied element does not belong to the domain");
        }
        if g.is_identity() {
            return self.codomain.identity();
        }
        let images = &self.data.images;
        let mut value = self.codomain.identity();
        match (&self.domain, g) {
            (Gp::Perm(d), El::P(p)) => {
                for g in d.generator_product(p, true) {
                    let g = El::P(g);
                    let x = match images.get(&g) {
                        Some(x) => x.clone(),
                        None => images.get(&g.inv()).unwrap_or_else(|| key_error()).inv(),
                    };
                    value = x.mul(&value);
                }
            }
            (_, El::W(w)) => {
                for &(g, e) in &w.0 {
                    let g = El::W(free::letter(2 * g));
                    let x = images.get(&g).unwrap_or_else(|| key_error());
                    value = value.mul(&x.pow(e));
                }
            }
            _ => not_ported("an element of another group"),
        }
        value
    }

    pub fn is_injective(&self) -> bool {
        self.kernel().order().is(&Int::ONE)
    }

    pub fn is_surjective(&self) -> Option<bool> {
        let (i, c) = (self.image().order(), self.codomain.order());
        if i.is_infinite() && c.is_infinite() {
            return None;
        }
        Some(i.same(&c))
    }

    pub fn is_isomorphism(&self) -> Option<bool> {
        if !self.is_injective() {
            return Some(false);
        }
        self.is_surjective()
    }

    pub fn is_trivial(&self) -> bool {
        self.image().order().is(&Int::ONE)
    }

    /// `compose(other)`.
    pub fn compose(&self, other: &Hom) -> Hom {
        let Sub::Perm(image) = other.image() else {
            raise(
                ErrorKind::AttributeError,
                "'FpSubgroup' object has no attribute 'is_subgroup'",
            );
        };
        if !matches!(&self.domain, Gp::Perm(d) if image.is_subgroup(d, true)) {
            value_error("The image of `other` must be a subgroup of the domain of `self`");
        }
        let images = (other.data.images.keys())
            .map(|g| (g.clone(), self.apply(&other.apply(g))))
            .collect();
        Hom::new(&other.domain, &self.codomain, images)
    }

    /// `restrict_to(H)`.
    pub fn restrict_to(&self, h: &Group) -> Hom {
        if !matches!(&self.domain, Gp::Perm(d) if h.is_subgroup(d, true)) {
            value_error("Given H is not a subgroup of the domain");
        }
        let images = (h.gens.iter())
            .map(|g| (El::P(g.clone()), self.apply(&El::P(g.clone()))))
            .collect();
        Hom::new(&Gp::Perm(h.clone()), &self.codomain, images)
    }

    /// `invert_subgroup(H)`.
    pub fn invert_subgroup(&self, h: &Group) -> Group {
        let Sub::Perm(image) = self.image() else {
            not_ported("invert_subgroup of an FpSubgroup");
        };
        if !h.is_subgroup(&image, true) {
            value_error("Given H is not a subgroup of the image");
        }
        let mut gens: Vec<P> = Vec::new();
        let mut p = Group::new(vec![image.identity()]);
        for x in &h.gens {
            let x = self.invert(&El::P(x.clone())).p();
            if !p.contains(&x, true) {
                gens.push(x.clone());
                p = Group::new(gens.clone());
            }
            let kernel = match self.kernel() {
                Sub::Perm(k) => k,
                Sub::Fp(_) => not_ported("invert_subgroup into an FpGroup"),
            };
            for k in &kernel.gens {
                let kx = gr::mul(k, &x);
                if !p.contains(&kx, true) {
                    gens.push(kx);
                    p = Group::new(gens.clone());
                }
            }
        }
        p
    }
}

fn letters(w: &W) -> Vec<El> {
    (w.letters().into_iter())
        .map(|c| El::W(free::letter(c)))
        .collect()
}

/// `homomorphism(domain, codomain, gens, images, check)`.
pub fn homomorphism(
    domain: &Gp,
    codomain: &Gp,
    gens: Vec<El>,
    images: Vec<El>,
    check: bool,
) -> Hom {
    let generators = domain.generators();
    if !gens.iter().all(|g| generators.contains(g)) {
        value_error("The supplied generators must be a subset of the domain's generators");
    }
    if !images.iter().all(|g| codomain.contains(g)) {
        value_error("The images must be elements of the codomain");
    }
    if !images.is_empty() && images.len() != gens.len() {
        value_error("The number of images must be equal to the number of generators");
    }
    let (mut gens, mut images) = (gens, images);
    images.resize_with(images.len().max(generators.len()), || codomain.identity());
    let more: Vec<El> = (generators.iter())
        .filter(|g| !gens.contains(g))
        .cloned()
        .collect();
    gens.extend(more);
    let images: Dict<El, El> = gens.into_iter().zip(images).collect();
    if check && !check_homomorphism(domain, codomain, &images) {
        value_error("The given images do not define a homomorphism");
    }
    Hom::new(domain, codomain, images)
}

/// `_check_homomorphism(domain, codomain, images)`.
pub fn check_homomorphism(domain: &Gp, codomain: &Gp, images: &Dict<El, El>) -> bool {
    let rels = match domain {
        Gp::Perm(g) => presentation(g).relators(),
        g => g.relators(),
    };
    let generators = domain.generators();
    let image = |r: &W| {
        let mut w = codomain.identity();
        for &(g, e) in &r.0 {
            let g = generators.get(g).unwrap_or_else(|| key_error());
            let x = images.get(g).unwrap_or_else(|| key_error());
            w = w.mul(&x.pow(e));
        }
        w
    };
    rels.iter().all(|r| match codomain {
        Gp::Fp(c) => {
            let w = image(r).w();
            let one = free::identity();
            c.equals(&w, &one).unwrap_or_else(|| {
                c.with_rewriting(|r| r.make_confluent(false));
                c.equals(&w, &one).unwrap_or_else(|| {
                    raise(
                        ErrorKind::RuntimeError,
                        "Can't determine if the images define a homomorphism.",
                    )
                })
            })
        }
        _ => image(r).is_identity(),
    })
}

/// `orbit_homomorphism(group, omega)`.
pub fn orbit_homomorphism(group: &Group, omega: &[usize]) -> Hom {
    let codomain = named::symmetric_group(omega.len());
    let place = |x: usize| {
        (omega.iter().position(|&o| o == x)).unwrap_or_else(|| value_error("is not in list"))
    };
    let images = (group.gens.iter())
        .map(|g| {
            let a = omega.iter().map(|&o| place(g[o])).collect();
            (El::P(g.clone()), El::P(Rc::new(a)))
        })
        .collect();
    group.compute_bsgs(omega);
    let h = Hom::new(&Gp::Perm(group.clone()), &Gp::Perm(codomain), images);
    let stabilizers = group.basic_stabilizers();
    let kernel = match stabilizers.get(omega.len()) {
        Some(k) => k.clone(),
        None => Group::new(vec![group.identity()]),
    };
    *h.data.kernel.borrow_mut() = Some(Sub::Perm(kernel));
    h
}

/// `block_homomorphism(group, blocks)`.
pub fn block_homomorphism(group: &Group, blocks: &[usize]) -> Hom {
    let n = blocks.len();
    let p: Vec<usize> = (0..n).filter(|&i| blocks[i] == i).collect();
    let b: Vec<usize> = (blocks.iter())
        .map(|k| {
            (p.iter().position(|x| x == k)).unwrap_or_else(|| {
                raise(
                    ErrorKind::TypeError,
                    "the first point of a block is not in it",
                )
            })
        })
        .collect();
    let codomain = named::symmetric_group(p.len());
    let images = (group.gens.iter())
        .map(|g| {
            let a = p.iter().map(|&x| b[g[x]]).collect();
            (El::P(g.clone()), El::P(Rc::new(a)))
        })
        .collect();
    Hom::new(&Gp::Perm(group.clone()), &Gp::Perm(codomain), images)
}

/// `simplify_presentation(group)`.
pub fn simplified(g: &FpGroup) -> Gp {
    let (free, gens, rels) = fp::simplify_presentation(&g.free, &g.generators, &g.relators, false);
    if gens.is_empty() {
        return Gp::Fp(FpGroup::new(&FreeGroup::named(&[]), vec![]));
    }
    Gp::Fp(FpGroup::with(&free, gens, rels))
}

fn is_abelian(g: &Gp) -> bool {
    match g {
        Gp::Perm(g) => g.is_abelian(),
        Gp::Fp(g) => g.to_perm_group().0.is_abelian(),
        Gp::Free(f, _) => f.rank() < 2,
    }
}

/// `group_isomorphism(G, H, isomorphism)`: whether there is one, and the
/// one that was found if `isomorphism`.
pub fn group_isomorphism(g: &Gp, h: &Gp, isomorphism: bool) -> (bool, Option<Hom>) {
    if !matches!(g, Gp::Perm(_) | Gp::Fp(_)) || !matches!(h, Gp::Perm(_) | Gp::Fp(_)) {
        raise(
            ErrorKind::TypeError,
            "The group must be a PermutationGroup or an FpGroup",
        );
    }
    let (mut g, mut h) = (g.clone(), h.clone());
    if let (Gp::Fp(a), Gp::Fp(b)) = (&g, &h) {
        let (a, b) = (simplified(a), simplified(b));
        // (the relators are not compared: `sort()` returns None)
        if a.free() == b.free() && a.generators() == b.generators() {
            if !isomorphism {
                return (true, None);
            }
            let t = homomorphism(&a, &b, a.generators(), b.generators(), true);
            return (true, Some(t));
        }
        (g, h) = (a, b);
    }
    let infinite = || -> ! {
        raise(
            ErrorKind::NotImplementedError,
            "Isomorphism methods are not implemented for infinite groups.",
        )
    };
    let (g_order, h_order) = (g.order(), h.order());
    if g_order.is_infinite() {
        infinite();
    }
    let (target, back) = match &h {
        Gp::Fp(h) => {
            if h_order.is_infinite() {
                infinite();
            }
            let (p, t) = h.to_perm_group();
            (p, Some(t))
        }
        Gp::Perm(h) => (h.clone(), None),
        Gp::Free(..) => unreachable!("checked above"),
    };
    if !g_order.same(&h_order) || is_abelian(&g) != is_abelian(&h) {
        return (false, None);
    }
    if !isomorphism {
        let n = g_order.int();
        let fs = gr::factors(&n);
        // igcd(n, totient(n)) == 1
        if fs.iter().all(|f| f.1 == 1) && named::is_nilpotent_number(&fs) {
            return (true, None);
        }
    }
    let gens = g.generators();
    let to = Gp::Perm(target.clone());
    let elements = &target.gens;
    // itertools.permutations(_H, len(gens))
    let mut found = None;
    let mut pick: Vec<usize> = Vec::new();
    choose(elements.len(), gens.len(), &mut pick, &mut |pick| {
        let images: Vec<El> = pick.iter().map(|&i| El::P(elements[i].clone())).collect();
        let map: Dict<El, El> = gens.iter().cloned().zip(images.iter().cloned()).collect();
        if !check_homomorphism(&g, &to, &map) {
            return false;
        }
        let images = match &back {
            Some(t) => images.iter().map(|x| t.invert(x)).collect(),
            None => images,
        };
        let t = homomorphism(&g, &h, g.generators(), images, false);
        if t.is_isomorphism() == Some(true) {
            found = Some(t);
            return true;
        }
        false
    });
    match found {
        Some(t) => (true, isomorphism.then_some(t)),
        None => (false, None),
    }
}

/// Calls `f` with the arrangements of `k` of `n` things until it is true.
fn choose(n: usize, k: usize, pick: &mut Vec<usize>, f: &mut dyn FnMut(&[usize]) -> bool) -> bool {
    if pick.len() == k {
        return f(pick);
    }
    for i in 0..n {
        if !pick.contains(&i) {
            pick.push(i);
            let done = choose(n, k, pick, f);
            pick.pop();
            if done {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// presentations of permutation groups

/// `group.presentation()`: an `FpGroup`, or the free group on nothing.
pub fn presentation(g: &Group) -> Gp {
    if let Some(p) = g.presentation.get() {
        return p.clone();
    }
    let gens = &g.gens;
    let len = gens.len();
    if len == 1 {
        let order = pm::order(&gens[0]);
        if order == 1 {
            return Gp::of_free(&FreeGroup::named(&[]));
        }
        let f = FreeGroup::named(&["x".to_string()]);
        let order = order
            .as_i64()
            .unwrap_or_else(|| not_ported("so large an exponent"));
        return Gp::Fp(FpGroup::new(&f, vec![free::pow(&free::letter(0), order)]));
    }
    let half = if g.order() > Int::from(20) {
        gens[..len.div_ceil(2)].to_vec()
    } else {
        vec![]
    };
    let h = Group::new(half);
    let h_p = presentation(&h);
    let len_h = h_p.generators().len();
    let Some(c) = g.coset_table(&h) else {
        raise(
            ErrorKind::TypeError,
            "object of type 'NoneType' has no len()",
        );
    };
    let n = c.len();
    let f = fp::x_group(len);
    let f_gens = fp::generators(&f);
    let images = f_gens[..len_h].iter().cloned().map(El::W).collect();
    let r = homomorphism(
        &h_p,
        &Gp::Free(f.clone(), f_gens.clone()),
        h_p.generators(),
        images,
        false,
    );
    let rels: Vec<W> = (h_p.relators().iter())
        .map(|w| r.apply(&El::W(w.clone())).w())
        .collect();
    let mut g_p = FpGroup::with(&f, f_gens, rels);
    let whole = Gp::Perm(g.clone());
    let images: Vec<El> = gens.iter().cloned().map(El::P).collect();
    let t = homomorphism(
        &Gp::Fp(g_p.clone()),
        &whole,
        Gp::Fp(g_p.clone()).generators(),
        images,
        true,
    );
    let mut c_p = CosetTable::new(&f, &g_p.relators, &[], None);
    c_p.table = vec![vec![None; 2 * len]; n];
    let mut transversal: Vec<Option<W>> = vec![None; n];
    transversal[0] = Some(free::identity());
    for i in 0..2 * len_h {
        c_p.table[0][i] = Some(0);
    }
    let at = |t: &[Option<W>], i: usize| -> W {
        match &t[i] {
            Some(w) => w.clone(),
            None => raise(ErrorKind::TypeError, "'NoneType' has no product"),
        }
    };
    let mut gamma = 1;
    'fill: for (alpha, row) in c.iter().enumerate() {
        for (x, &beta) in row.iter().enumerate() {
            if beta == gamma {
                transversal[beta] = Some(free::mul(&at(&transversal, alpha), &free::letter(x)));
                c_p.table[alpha][x] = Some(beta);
                c_p.table[beta][x ^ 1] = Some(alpha);
                gamma += 1;
                if gamma == n {
                    break 'fill;
                }
            }
        }
    }
    c_p.p = (0..n).collect();
    let (mut beta, mut x) = (0, 0);
    while !c_p.is_complete() {
        while c_p.table[beta][x] == Some(c[beta][x]) {
            x = (x + 1) % (2 * len);
            if x == 0 {
                beta = (beta + 1) % n;
            }
        }
        let end = free::inv(&at(&transversal, c[beta][x]));
        let new_rel = free::product(&[&at(&transversal, beta), &free::letter(x), &end]);
        let perm = t.apply(&El::W(new_rel.clone())).p();
        let mut next = free::identity();
        for s in h.generator_product(&perm, true) {
            next = free::mul(&next, &free::inv(&t.invert(&El::P(s)).w()));
        }
        let new_rel = free::mul(&new_rel, &next);
        let mut rels = vec![new_rel.clone()];
        rels.extend(g_p.relators.iter().cloned());
        g_p = FpGroup::with(&f, g_p.generators.clone(), free::distinct(rels));
        if let Err(e) = c_p.scan(0, &new_rel.letters(), None, true) {
            e.raise();
        }
        c_p = g_p.coset_enumeration(
            &[],
            false,
            &Options {
                max_cosets: Some(n),
                draft: Some(&c_p),
                incomplete: true,
                modified: false,
            },
        );
    }
    let p = simplified(&g_p);
    let _ = g.presentation.set(p.clone());
    p
}

/// `strong_presentation()`.
pub fn strong_presentation(g: &Group) -> Gp {
    let strong = g.strong_gens();
    let mut stabs = g.basic_stabilizers();
    let mut base = g.base();
    let f = fp::x_group(strong.len());
    let f_gens = fp::generators(&f);
    let whole = Gp::Perm(g.clone());
    let phi = homomorphism(
        &Gp::Free(f.clone(), f_gens.clone()),
        &whole,
        f_gens.iter().cloned().map(El::W).collect(),
        strong.iter().cloned().map(El::P).collect(),
        true,
    );
    let back = |p: &P| phi.invert(&El::P(p.clone())).w();
    let mut h = Group::new(vec![g.identity()]);
    let mut rels: Vec<W> = Vec::new();
    let mut gens: Vec<P> = Vec::new();
    let mut new_rels: Option<Vec<W>> = None;
    if stabs.is_empty() {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'rels' where it is not associated with a value",
        );
    }
    while let Some(next) = stabs.pop() {
        let alpha = base
            .pop()
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "pop from empty list"));
        let mut k = h;
        h = next;
        let mut new_gens: Vec<P> = (h.gens.iter())
            .filter(|g| !k.contains(g, true))
            .cloned()
            .collect();
        let pop = |v: &mut Vec<P>| {
            v.pop()
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "pop from empty list"))
        };
        if k.order() == Int::ONE {
            let z = pop(&mut new_gens);
            let order = pm::order(&z).as_i64().expect("small");
            let last = f_gens.last().expect("a generator");
            rels = vec![free::pow(last, order)];
            gens = vec![z];
            k = Group::new(gens.clone());
        }
        while !new_gens.is_empty() {
            let z = pop(&mut new_gens);
            gens.insert(0, z.clone());
            let k_s = Group::new(gens.clone());
            let orbit = k_s.orbit(alpha);
            let orbit_k = k.orbit(alpha);
            if orbit_k.same(&orbit) {
                let (mut rel, perm) = if k.contains(&z, true) {
                    (back(&z), z.clone())
                } else {
                    let t = k
                        .orbit_rep(alpha, z[alpha], None)
                        .unwrap_or_else(|| not_ported("a point that is in no orbit"));
                    let ti = gr::inv(&t);
                    (
                        free::mul(&back(&z), &free::inv(&back(&t))),
                        gr::mul(&z, &ti),
                    )
                };
                for g in k.generator_product(&perm, true) {
                    rel = free::mul(&rel, &free::inv(&back(&g)));
                }
                new_rels = Some(vec![rel]);
            } else if orbit_k.len() == 1 {
                new_rels = Some(relators(verify(&k_s, &k, &phi, &z, alpha)));
            } else if let Some(block) = block_verify(&k_s, &k, alpha) {
                let t = block_homomorphism(&k_s, &block);
                let Gp::Perm(codomain) = &t.codomain else {
                    unreachable!("a permutation group");
                };
                let (m, d) = (codomain.degree, k_s.degree);
                let mut p = pm::identity(0);
                for i in 0..m {
                    p = pm::mul(&p, &pm::from_cycles(&[vec![i, i + d]], None));
                }
                let p = Rc::new(p);
                let mut images: Dict<P, P> = (t.data.images.iter())
                    .map(|(g, i)| {
                        let v = [&p, &i.p(), &p].iter().fold(g.p(), |a, b| gr::mul(&a, b));
                        (g.p(), v)
                    })
                    .collect();
                let rest = strong.len().saturating_sub(k_s.gens.len());
                for g in &strong[..rest] {
                    images.set(g.clone(), g.clone());
                }
                let act = Group::new(images.values().cloned().collect());
                let images = (images.iter())
                    .map(|(a, b)| (El::P(a.clone()), El::P(b.clone())))
                    .collect();
                let f = Hom::new(&whole, &Gp::Perm(act.clone()), images);
                let image = |g: &P| f.apply(&El::P(g.clone())).p();
                let k_act = Group::new(k.gens.iter().map(image).collect());
                let z = image(&z);
                new_rels = Some(relators(verify(&act, &k_act, &f.compose(&phi), &z, d)));
            }
            let Some(new) = &new_rels else {
                raise(
                    ErrorKind::UnboundLocalError,
                    "cannot access local variable 'new_rels'",
                );
            };
            for n in new {
                if !rels.contains(n) {
                    rels.push(n.clone());
                }
            }
            k = k_s;
        }
    }
    simplified(&FpGroup::with(&f, f_gens, rels))
}

/// `H._block_verify(L, alpha)`: the blocks, or `None` where it finds an
/// element that is missing.
fn block_verify(h: &Group, l: &Group, alpha: usize) -> Option<Vec<usize>> {
    let mut delta = h.orbit(alpha).to_vec();
    delta.sort_unstable();
    let place = |x: usize| {
        (delta.iter().position(|&d| d == x)).unwrap_or_else(|| value_error("is not in list"))
    };
    let n = delta.len();
    let mut p: Vec<Option<usize>> = vec![None; n];
    let mut blocks: Vec<usize> = vec![usize::MAX; n];
    let t = Transversal::new(l.degree, &l.gens, alpha);
    let mut b: Vec<Vec<usize>> = vec![t.points.clone()];
    for &a in &t.points {
        p[place(a)] = Some(0);
        blocks[place(a)] = alpha;
    }
    let mut rho = 0;
    while rho < b.len() {
        let beta = b[rho][0];
        for g in &h.gens {
            let d = g[beta];
            match p[place(d)] {
                None => {
                    let sigma = b.len();
                    p[place(d)] = Some(sigma);
                    blocks[place(d)] = d;
                    let mut new = vec![d];
                    for gamma in b[rho][1..].iter().map(|&x| g[x]) {
                        if p[place(gamma)].is_some() {
                            return None;
                        }
                        p[place(gamma)] = Some(sigma);
                        blocks[place(gamma)] = d;
                        new.push(gamma);
                    }
                    b.push(new);
                }
                Some(sigma) => {
                    if !b[rho][1..].iter().all(|&x| b[sigma].contains(&g[x])) {
                        return None;
                    }
                }
            }
        }
        rho += 1;
    }
    if blocks.contains(&usize::MAX) {
        not_ported("points outside every block");
    }
    Some(blocks)
}

fn relators(verified: Result<Vec<W>, P>) -> Vec<W> {
    verified.unwrap_or_else(|_| not_ported("a presentation whose verification fails"))
}

/// `H._verify(K, phi, z, alpha)`: the relators, or a permutation that shows
/// that `K` is not the stabilizer.
pub fn verify(h: &Group, k: &Group, phi: &Hom, z: &P, alpha: usize) -> Result<Vec<W>, P> {
    let back = |p: &P| phi.invert(&El::P(p.clone())).w();
    let orbit = h.orbit(alpha);
    let zi = gr::inv(z);
    let beta = zi[alpha];
    let k_beta = k.stabilizer(beta);
    let mut gammas = vec![alpha, beta];
    let orbits: PySet<Vec<usize>> = orbit.iter().map(|&o| k_beta.orbit(o).to_vec()).collect();
    for rep in orbits.to_vec().iter().map(|o| o[0]) {
        if !gammas.contains(&rep) {
            gammas.push(rep);
        }
    }
    let mut betas = vec![alpha, beta];
    let mut transversal: Dict<usize, W> = Dict::default();
    transversal.set(alpha, back(&h.identity()));
    transversal.set(beta, back(&zi));
    let at = |t: &Dict<usize, W>, x: usize| match t.get(&x) {
        Some(w) => w.clone(),
        None => raise(ErrorKind::KeyError, x.to_string()),
    };
    let extend = |t: &mut Dict<usize, W>, from: usize| {
        for (s, g) in Transversal::new(k.degree, &k.gens, from).items() {
            if !t.has(&s) {
                let w = free::mul(&at(t, from), &back(g));
                t.set(s, w);
            }
        }
    };
    extend(&mut transversal, beta);
    let mut union = k.orbit(alpha).union(&k.orbit(beta));
    while union.len() < orbit.len() {
        let mut more = false;
        for &gamma in &gammas {
            let r = z[gamma];
            if union.contains(&gamma) && !union.contains(&r) {
                betas.push(r);
                let w = free::mul(&at(&transversal, gamma), &back(z));
                transversal.set(r, w);
                extend(&mut transversal, r);
                union = union.union(&k.orbit(r));
                more = true;
                break;
            }
        }
        if !more {
            not_ported("a verification that does not end");
        }
    }
    let mut rels: Vec<W> = Vec::new();
    // closes the path with what it is in K
    let close = |rel: W, rels: &mut Vec<W>| -> Result<(), P> {
        let perm = phi.apply(&El::W(rel.clone())).p();
        let mut rel = rel;
        let gens = catch_kind(ErrorKind::ValueError, || k.generator_product(&perm, true));
        for g in gens.ok_or(perm)? {
            rel = free::mul(&rel, &free::inv(&back(&g)));
        }
        if !rels.contains(&rel) {
            rels.push(rel);
        }
        Ok(())
    };
    for &b in &betas {
        for y in &k.stabilizer(b).gens {
            let mut rel = at(&transversal, b);
            for g in k.generator_product(y, true).iter().rev() {
                rel = free::mul(&rel, &back(g));
            }
            rel = free::mul(&rel, &free::inv(&at(&transversal, b)));
            close(rel, &mut rels)?;
        }
    }
    for &gamma in &gammas {
        let end = free::inv(&at(&transversal, z[gamma]));
        close(
            free::product(&[&at(&transversal, gamma), &back(z), &end]),
            &mut rels,
        )?;
    }
    Ok(rels)
}

// ---------------------------------------------------------------------------
// Sylow subgroups

/// Whether the order is a power of `p`, as floats tell it, and the power.
fn is_p_group(g: &Group, p: usize) -> (bool, u32) {
    let order = g.order();
    if !order
        .py_mod(&Int::from(p as i64))
        .expect("a prime")
        .is_zero()
    {
        return (false, 0);
    }
    // (m = m/p: a float from the first division on)
    let m = order
        .floor_div(&Int::from(p as i64))
        .expect("a prime")
        .to_f64();
    let (mut m, mut n) = match m {
        Some(m) => (m, 1),
        None => raise(
            ErrorKind::OverflowError,
            "integer division result too large for a float",
        ),
    };
    #[allow(clippy::float_cmp)]
    while m != 1.0 && m % p as f64 == 0.0 {
        m /= p as f64;
        n += 1;
    }
    #[allow(clippy::float_cmp)]
    (m == 1.0, n)
}

/// `_p_elements_group(p)`.
pub fn p_elements_group(g: &Group, p: usize) -> Group {
    let order = |g: &P| pm::order(g).as_i64().expect("small");
    let down = |g: &P, order: i64| gr::power(g, &Int::from(order / p as i64));
    let mut gens = g.gens.clone();
    gens.in_order_by_key(|g| std::cmp::Reverse(order(g)));
    let mut gens_p: Vec<P> = gens.iter().map(|g| down(g, order(g))).collect();
    let mut out: Vec<P> = Vec::new();
    for i in 0..gens.len() {
        let mut x = gens[i].clone();
        let x_order = order(&x);
        let x_p = down(&x, x_order);
        let group = if i > 0 {
            Group::new(gens_p[..i].to_vec())
        } else {
            Group::new(vec![g.identity()])
        };
        if !group.contains(&x_p, true) {
            out.push(x_p);
            continue;
        }
        for s in group.generator_product(&x_p, true) {
            x = gr::mul(&x, &gr::inv(&s));
        }
        gens.remove(i);
        gens_p.remove(i);
        // (gens[-1] for i = 0; the order is a fraction for the identity)
        let len = gens.len() as i64;
        let mut j = i as i64 - 1;
        while j < len {
            let k = if j < 0 { j + len } else { j };
            let Some(y) = usize::try_from(k).ok().and_then(|k| gens.get(k)) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            if order(y) * p as i64 >= x_order {
                j += 1;
            } else {
                break;
            }
        }
        let at = (if j < 0 { (j + len).max(0) } else { j }) as usize;
        gens.insert(at, x.clone());
        gens_p.insert(at, x);
    }
    Group::new(out)
}

/// `_sylow_alt_sym(p)`.
fn sylow_alt_sym(g: &Group, p: usize) -> Vec<P> {
    let n = g.degree;
    let identity = Rc::new(pm::identity(n));
    let swap = Rc::new(vec![1, 0]);
    let alt = p == 2 && g.gens.iter().all(|g| pm::parity(g) == 0);
    let mut coeffs = Vec::new();
    let mut m = n;
    while m > 0 {
        coeffs.push(m % p);
        m /= p;
    }
    let mut gens: Vec<P> = Vec::new();
    let mut power = coeffs.len() - 1;
    for i in 1..=power {
        if i == 1 && alt {
            continue;
        }
        let q = p.pow(i as u32);
        let cycle: P = Rc::new((0..q).map(|j| (j + q / p) % q).collect());
        gens.push(gr::mul(&identity, &cycle));
        if alt {
            let v = gr::mul(&gr::mul(&swap, &cycle), &swap);
            gens.push(gr::mul(&v, &cycle));
        }
    }
    let mut start = 0;
    while power > 0 {
        let q = p.pow(power as u32);
        for _ in 0..coeffs[power] {
            let mut shift = pm::identity(0);
            if start > 0 {
                for i in 0..q {
                    let two = pm::from_cycles(&[vec![i, start + i]], Some(shift.len()));
                    shift = pm::mul(&shift, &two);
                }
                let shift = Rc::new(shift);
                let mut j = power;
                if alt {
                    let v = gr::mul(&gr::mul(&swap, &shift), &swap);
                    gens.push(gr::mul(&v, &shift));
                    j = 2 * (power - 1);
                }
                for i in 0..j.min(gens.len()) {
                    if alt && i % 2 == 1 {
                        continue;
                    }
                    let x = gr::mul(&gr::mul(&shift, &gens[i]), &shift);
                    gens.push(x);
                }
            }
            start += q;
        }
        power -= 1;
    }
    gens
}

/// `sylow_subgroup(p)`, for a prime.
pub fn sylow_subgroup(g: &Group, p: usize) -> Group {
    let prime = Int::from(p as i64);
    let divides = |n: &Int| n.py_mod(&prime).expect("a prime").is_zero();
    let reduce = |mu: &Hom, nu: &Hom| {
        let q = sylow_subgroup(&mu.image().perm(), p);
        let q = mu.invert_subgroup(&q);
        let nu = nu.restrict_to(&q);
        let r = sylow_subgroup(&nu.image().perm(), p);
        nu.invert_subgroup(&r)
    };
    let order = g.order();
    if !divides(&order) {
        return Group::new(vec![g.identity()]);
    }
    let (p_group, n) = is_p_group(g, p);
    if p_group {
        return g.clone();
    }
    if g.is_alt_sym(0.05) {
        return Group::new(sylow_alt_sym(g, p));
    }
    let mut orbits = g.orbits();
    if let Some(o) = orbits.iter().find(|o| o.len() % p != 0 && o.len() != 1) {
        let last = *o.to_vec().last().expect("an orbit");
        return sylow_subgroup(&g.stabilizer(last), p);
    }
    if !g.is_transitive() {
        orbits.in_order_by_key(PySet::len);
        let omega1 = orbits.pop().expect("an orbit");
        let mut omega2 = orbits[0].copy();
        for o in &orbits[1..] {
            omega2.update(o);
        }
        let mu = orbit_homomorphism(g, &omega1.to_vec());
        let nu = orbit_homomorphism(g, &omega2.to_vec());
        return reduce(&mu, &nu);
    }
    let blocks = g
        .minimal_blocks(true)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "object of type 'bool' has no len()"));
    if blocks.len() > 1 {
        let mu = block_homomorphism(g, &blocks[0]);
        let nu = block_homomorphism(g, &blocks[1]);
        return reduce(&mu, &nu);
    }
    if let [block] = &blocks[..]
        && block.iter().any(|&e| e != 0)
    {
        let mu = block_homomorphism(g, block);
        let image = mu.image().perm();
        if !is_p_group(&image, p).0 {
            let s = sylow_subgroup(&image, p);
            return sylow_subgroup(&mu.invert_subgroup(&s), p);
        }
    }
    let mut x = g.random();
    while !divides(&pm::order(&x)) {
        x = g.random();
    }
    let x = gr::power(&x, &pm::order(&x).floor_div(&prime).expect("a prime"));
    if !divides(&order.floor_div(&prime).expect("a prime")) {
        return Group::new(vec![x]);
    }
    let mut c = g.centralizer(&Group::new(vec![x]));
    let full = prime.pow(n as u64);
    while !c.order().py_mod(&full).expect("not zero").is_zero() {
        let s = sylow_subgroup(&c, p);
        let ps = p_elements_group(&s.center(), p);
        loop {
            let h = ps.random();
            c = g.centralizer(&Group::new(vec![h]));
            // (C_h.order() % p * s_order: the remainder comes first)
            if divides(&c.order()) {
                break;
            }
        }
    }
    sylow_subgroup(&c, p)
}
