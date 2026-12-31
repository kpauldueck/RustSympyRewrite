//! `sympy.polys.domains.mpelements.MPContext`, and the context of mpmath
//! (`mpmath.ctx_mp.MPContext`) that a `RealField` or `ComplexField` keeps.
//!
//! SymPy's `MPContext` makes numbers of one class, `RealElement`, that takes
//! its precision from the last context made with `real=True`. Without one,
//! every number of such a context raises AttributeError.

use std::cell::Cell;
use std::rc::Rc;

use rsympy_poly::Dom;

use crate::error::{ErrorKind, not_ported, raise};

use super::ast::Kind;
use super::eval::{self, Args};
use super::ext::PyObject;
use super::polyobj::{self, call_domain};
use super::pyobj::Obj;
use super::routes_poly::int;

pub(crate) const MP_CONTEXT: &str = "sympy.polys.domains.mpelements.MPContext";
const MPMATH_CONTEXT: &str = "mpmath.ctx_mp.MPContext";

thread_local! {
    /// The precision of the last SymPy `MPContext` made with `real=True`.
    static REAL: Cell<Option<i64>> = const { Cell::new(None) };
}

/// Forgets the contexts made with `real=True`.
pub(crate) fn reset() {
    REAL.set(None);
}

pub(super) struct MpContext {
    prec: i64,
    /// SymPy's own context, not mpmath's.
    sympy: bool,
}

impl MpContext {
    /// The context of `RealField(prec)`.
    pub(super) fn obj(prec: i64) -> Obj {
        Obj::Py(Rc::new(MpContext { prec, sympy: false }))
    }

    /// `MPContext(prec=53, dps=None, tol=None, real=False)`.
    pub(super) fn construct(args: &Args) -> Obj {
        let names = ["prec", "dps", "tol", "real"];
        let given = |i: usize| {
            (args.pos.get(i))
                .or_else(|| args.kw.iter().find(|(k, _)| k == names[i]).map(|(_, v)| v))
        };
        if args.pos.len() > 4 || args.kw.iter().any(|(k, _)| !names.contains(&k.as_str())) {
            eval::type_error("MPContext takes prec, dps, tol and real");
        }
        if given(2).is_some_and(|t| !matches!(t, Obj::None)) {
            not_ported("MPContext with a tolerance");
        }
        let number = |o: &Obj| match o {
            Obj::Int(n) => n.as_i64().filter(|n| *n > 0),
            _ => None,
        };
        let prec = match (given(0), given(1)) {
            (_, Some(d)) if !matches!(d, Obj::None) => match number(d) {
                Some(d) => rsympy_mpf::dps_to_prec(d),
                None => not_ported("MPContext with these digits"),
            },
            (Some(p), _) => {
                number(p).unwrap_or_else(|| not_ported("MPContext with this precision"))
            }
            (None, _) => 53,
        };
        if given(3).is_some_and(|r| r.truthy()) {
            REAL.set(Some(prec));
        }
        Obj::Py(Rc::new(MpContext { prec, sympy: true }))
    }

    /// The precision of the numbers that the context makes.
    fn number_prec(&self) -> i64 {
        if !self.sympy {
            return self.prec;
        }
        match REAL.get() {
            Some(p) => p,
            None => raise(
                ErrorKind::AttributeError,
                "type object 'RealElement' has no attribute 'context'",
            ),
        }
    }

    /// `ctx.mpf(x)`.
    fn mpf(&self, x: &Obj) -> Obj {
        if self.sympy {
            // (a RealElement, whose parent and printing are not an mpf's)
            self.number_prec();
            not_ported("the numbers of a SymPy MPContext");
        }
        call_domain(&Dom::RR(self.number_prec()), std::slice::from_ref(x))
    }

    /// mpmath's `ctx.almosteq(s, t, rel_eps=None, abs_eps=None)`, with
    /// `2**(4 - prec)` for both if neither is given. (SymPy's context would
    /// take its tolerance, but its numbers are not ported.)
    fn almosteq(&self, s: &Obj, t: &Obj, rel: Option<&Obj>, abs: Option<&Obj>) -> Obj {
        let t = self.mpf(t);
        let tol = || eval::binop(Kind::Pow, &self.mpf(&int(2)), &int(4 - self.prec));
        let (rel, abs) = match (rel, abs) {
            (None, None) => (tol(), tol()),
            (Some(r), None) => (self.mpf(r), self.mpf(r)),
            (None, Some(a)) => (self.mpf(a), self.mpf(a)),
            (Some(r), Some(a)) => (self.mpf(r), self.mpf(a)),
        };
        let le = |a: &Obj, b: &Obj| eval::compare_op(Kind::LtE, a, b).truthy();
        let diff = polyobj::abs(&eval::binop(Kind::Sub, s, &t));
        if le(&diff, &abs) {
            return Obj::Bool(true);
        }
        let (abss, abst) = (polyobj::abs(s), polyobj::abs(&t));
        let larger = if eval::compare_op(Kind::Lt, &abss, &abst).truthy() {
            abst
        } else {
            abss
        };
        Obj::Bool(le(&eval::binop(Kind::Div, &diff, &larger), &rel))
    }
}

impl PyObject for MpContext {
    fn class(&self) -> &'static str {
        if self.sympy {
            MP_CONTEXT
        } else {
            MPMATH_CONTEXT
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of an MPContext")
    }

    fn eq(&self, other: &Obj) -> bool {
        // (no __eq__: the same object only)
        let _ = other;
        not_ported("comparing MPContexts")
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match name {
            "prec" => int(self.prec),
            "dps" => int(rsympy_mpf::prec_to_dps(self.prec)),
            "tolerance" if self.sympy => not_ported("the tolerance of a SymPy MPContext"),
            _ => return None,
        })
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        fn arg<'a>(args: &'a Args, i: usize, key: &str) -> Option<&'a Obj> {
            (args.pos.get(i)).or_else(|| args.kw.iter().find(|(k, _)| k == key).map(|(_, v)| v))
        }
        match name {
            "mpf" | "convert" if args.pos.len() == 1 && args.kw.is_empty() => {
                self.mpf(&args.pos[0])
            }
            "make_tol" if self.sympy => not_ported("the tolerance of a SymPy MPContext"),
            "almosteq" if args.pos.len() >= 2 => {
                fn none(o: Option<&Obj>) -> Option<&Obj> {
                    o.filter(|o| !matches!(o, Obj::None))
                }
                let s = self.mpf(&args.pos[0]);
                self.almosteq(
                    &s,
                    &args.pos[1],
                    none(arg(&args, 2, "rel_eps")),
                    none(arg(&args, 3, "abs_eps")),
                )
            }
            _ => not_ported(format!("the method {name} of an MPContext")),
        }
    }
}
