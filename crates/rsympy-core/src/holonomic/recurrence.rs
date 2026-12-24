//! `sympy/holonomic/recurrence.py`: `RecurrenceOperators`,
//! `RecurrenceOperatorAlgebra`, `RecurrenceOperator` and
//! `HolonomicSequence`.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::instance::Instance;
use crate::polys::DMP;

use super::operators::{
    add_lists, as_dmp, dmp_obj, equals_element, instance, new_list, operator_str, plus, power,
    same_list, set_gen_symbol, times,
};
use super::py::{self, List, num, sstr, sym};
use super::ring::{Dmf, Ring};

pub(crate) const ALGEBRA: &str = "sympy.holonomic.recurrence.RecurrenceOperatorAlgebra";
pub(crate) const OPERATOR: &str = "sympy.holonomic.recurrence.RecurrenceOperator";
pub(crate) const SEQUENCE: &str = "sympy.holonomic.recurrence.HolonomicSequence";

/// A `RecurrenceOperatorAlgebra`.
#[derive(Clone)]
pub(crate) struct RecurrenceAlgebra(pub Rc<Instance>);

/// A `RecurrenceOperator`.
#[derive(Clone)]
pub(crate) struct RecurrenceOperator(pub Rc<Instance>);

/// A `HolonomicSequence`.
#[derive(Clone)]
pub(crate) struct Sequence(pub Rc<Instance>);

impl RecurrenceAlgebra {
    pub fn new(base: &Ring, generator: &Obj) -> RecurrenceAlgebra {
        let i = Instance::new(ALGEBRA, Obj::None, vec![("base", base.obj())]);
        let a = RecurrenceAlgebra(i.clone());
        let d = RecurrenceOperator::new(new_list(vec![base.zero(), base.one()]), &a);
        i.set("shift_operator", Obj::Inst(d.0));
        set_gen_symbol(&i, generator, "Sn");
        a
    }

    pub fn of(o: &Obj) -> Option<RecurrenceAlgebra> {
        instance(o, ALGEBRA).map(RecurrenceAlgebra)
    }

    pub fn base(&self) -> Ring {
        let b = self.0.get("base");
        Ring::of(&b).unwrap_or_else(|| not_ported(format!("operators over the ring {b:?}")))
    }

    pub fn eq(&self, other: &RecurrenceAlgebra) -> bool {
        self.base().same(&other.base())
            && py::eq(&self.0.get("gen_symbol"), &other.0.get("gen_symbol"))
    }

    pub fn str(&self) -> String {
        format!(
            "Univariate Recurrence Operator Algebra in intermediate {} over the base ring {}",
            sstr(&self.0.get("gen_symbol")),
            self.base().str()
        )
    }
}

impl RecurrenceOperator {
    /// `RecurrenceOperator(list_of_poly, parent)`: the operator keeps the
    /// list, and what is no ring element in it is converted in place.
    pub fn new(list: List, parent: &RecurrenceAlgebra) -> RecurrenceOperator {
        let base = parent.base();
        let n = list.borrow().len();
        for k in 0..n {
            let j = list.borrow()[k].clone();
            let new = element(&base, &j);
            list.borrow_mut()[k] = new;
        }
        RecurrenceOperator(Instance::new(
            OPERATOR,
            Obj::None,
            vec![
                ("parent", Obj::Inst(parent.0.clone())),
                ("listofpoly", Obj::List(list)),
                ("order", num(n as i64 - 1)),
            ],
        ))
    }

    fn from_vec(v: Vec<Obj>, parent: &RecurrenceAlgebra) -> RecurrenceOperator {
        RecurrenceOperator::new(new_list(v), parent)
    }

    pub fn of(o: &Obj) -> Option<RecurrenceOperator> {
        instance(o, OPERATOR).map(RecurrenceOperator)
    }

    pub fn obj(&self) -> Obj {
        Obj::Inst(self.0.clone())
    }

    pub fn parent(&self) -> RecurrenceAlgebra {
        RecurrenceAlgebra::of(&self.0.get("parent")).expect("an algebra")
    }

    pub fn order(&self) -> usize {
        py::int(&self.0.get("order")) as usize
    }

    pub fn list(&self) -> Vec<Obj> {
        match self.0.get("listofpoly") {
            Obj::List(l) => l.borrow().clone(),
            _ => unreachable!("listofpoly is a list"),
        }
    }

    pub fn polys(&self) -> Vec<Rc<DMP>> {
        self.list().iter().map(as_dmp).collect()
    }

    /// `[K.new(j.to_list()) for j in self.listofpoly]`.
    pub fn fractions(&self, base: &Ring) -> Vec<Dmf> {
        let polys = self.polys();
        polys.iter().map(|p| base.frac(p.rep.clone())).collect()
    }

    /// `self * other`.
    pub fn mul(&self, other: &Obj) -> RecurrenceOperator {
        let parent = self.parent();
        let base = parent.base();
        let n = &base.gens[0];
        let next = ops::add(n, &s::one());
        let mut list = match RecurrenceOperator::of(other) {
            Some(o) => o.list(),
            None => vec![element(&base, other)],
        };
        let of_self = self.list();
        let scaled = |b: &Obj, l: &[Obj]| -> Vec<Obj> { l.iter().map(|i| times(i, b)).collect() };
        let mut sol = scaled(&of_self[0], &list);
        for b in &of_self[1..] {
            // Sn*list
            let mut shifted = vec![base.zero()];
            shifted.extend(list.iter().map(|i| {
                let e = base.to_sympy(&as_dmp(i)).subs(n, &next);
                dmp_obj(base.from_sympy(&e))
            }));
            list = shifted;
            sol = add_lists(&sol, &scaled(b, &list), plus);
        }
        RecurrenceOperator::from_vec(sol, &parent)
    }

    /// `other * self` for an `other` that is no operator.
    pub fn rmul(&self, other: &Obj) -> RecurrenceOperator {
        let parent = self.parent();
        let other = element(&parent.base(), other);
        let sol = self.list().iter().map(|j| times(&other, j)).collect();
        RecurrenceOperator::from_vec(sol, &parent)
    }

    pub fn add(&self, other: &Obj) -> RecurrenceOperator {
        let parent = self.parent();
        let mut l = self.list();
        let sol = match RecurrenceOperator::of(other) {
            Some(o) => add_lists(&l, &o.list(), plus),
            None => {
                l[0] = plus(&l[0], &element(&parent.base(), other));
                l
            }
        };
        RecurrenceOperator::from_vec(sol, &parent)
    }

    pub fn sub(&self, other: &Obj) -> RecurrenceOperator {
        self.add(&match RecurrenceOperator::of(other) {
            Some(o) => o.rmul(&num(-1)).obj(),
            None => py::mul(&num(-1), other),
        })
    }

    pub fn rsub(&self, other: &Obj) -> RecurrenceOperator {
        self.rmul(&num(-1)).add(other)
    }

    pub fn pow(&self, n: &Obj) -> RecurrenceOperator {
        if py::eq(n, &num(1)) {
            return self.clone();
        }
        let parent = self.parent();
        let base = parent.base();
        let result = RecurrenceOperator::from_vec(vec![base.one()], &parent);
        if py::eq(n, &num(0)) {
            return result;
        }
        let Obj::Int(_) = n else {
            not_ported("an operator to a power that is no int");
        };
        let n = py::int(n);
        // if self is `Sn`
        let shift = RecurrenceOperator::of(&parent.0.get("shift_operator")).expect("an operator");
        if same_list(&self.list(), &shift.list()) {
            let mut sol = vec![base.zero(); n.max(0) as usize];
            sol.push(base.one());
            return RecurrenceOperator::from_vec(sol, &parent);
        }
        power(self.clone(), n, result, |a, b| a.mul(&b.obj()))
    }

    pub fn str(&self) -> String {
        operator_str(&self.list(), &self.parent().base(), "Sn")
    }

    pub fn eq(&self, other: &Obj) -> bool {
        let l = self.list();
        match RecurrenceOperator::of(other) {
            Some(o) => same_list(&l, &o.list()) && self.parent().eq(&o.parent()),
            None => equals_element(&l, other, &self.parent().base()),
        }
    }
}

/// `base.from_sympy(o)`, but for an element of the ring.
fn element(base: &Ring, o: &Obj) -> Obj {
    match o {
        Obj::Dmp(_) => o.clone(),
        Obj::Int(_) | Obj::Expr(_) => dmp_obj(base.from_sympy(&sym(o))),
        o => not_ported(format!("the coefficient {o:?} of a recurrence operator")),
    }
}

impl Sequence {
    /// `HolonomicSequence(recurrence, u0)`.
    pub fn new(recurrence: &RecurrenceOperator, u0: Obj) -> Sequence {
        let u0 = match u0 {
            Obj::List(_) => u0,
            u0 => Obj::list(vec![u0]),
        };
        let have = py::len(&u0) != 0;
        let n: Expr = recurrence.parent().base().gens[0].clone();
        Sequence(Instance::new(
            SEQUENCE,
            Obj::None,
            vec![
                ("recurrence", recurrence.obj()),
                ("u0", u0),
                ("_have_init_cond", Obj::Bool(have)),
                ("n", Obj::Expr(n)),
            ],
        ))
    }

    pub fn of(o: &Obj) -> Option<Sequence> {
        instance(o, SEQUENCE).map(Sequence)
    }

    pub fn obj(&self) -> Obj {
        Obj::Inst(self.0.clone())
    }

    pub fn recurrence(&self) -> RecurrenceOperator {
        let r = self.0.get("recurrence");
        RecurrenceOperator::of(&r).unwrap_or_else(|| not_ported(format!("the recurrence {r:?}")))
    }

    pub fn u0(&self) -> List {
        match self.0.get("u0") {
            Obj::List(l) => l,
            _ => unreachable!("u0 is a list"),
        }
    }

    pub fn n(&self) -> Expr {
        sym(&self.0.get("n"))
    }

    fn have_init_cond(&self) -> bool {
        self.0.get("_have_init_cond").truthy()
    }

    pub fn str(&self) -> String {
        let (r, n) = (self.recurrence().str(), sstr(&self.0.get("n")));
        let mut out = format!("HolonomicSequence({r}, {n})");
        if self.have_init_cond() {
            for (i, u) in self.u0().borrow().iter().enumerate() {
                out += &format!(", u({i}) = {}", sstr(u));
            }
        }
        out
    }

    pub fn eq(&self, other: &Obj) -> bool {
        let Some(other) = Sequence::of(other) else {
            raise(ErrorKind::AttributeError, "no attribute 'recurrence'");
        };
        if !self.recurrence().eq(&other.recurrence().obj()) || self.n() != other.n() {
            return false;
        }
        if self.have_init_cond() && other.have_init_cond() {
            return py::eq(&Obj::List(self.u0()), &Obj::List(other.u0()));
        }
        true
    }
}
