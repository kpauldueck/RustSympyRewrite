//! `sympy.printing.pretty.pretty.PrettyPrinter`: expressions drawn over
//! several lines of ASCII or Unicode text.
//!
//! [`PrettyPrinter::print`] is `Printer._print`: the `_print_<Class>` method
//! `Printer._print` picks for each class is recorded in
//! `generated_pretty.rs`.

use std::cell::Cell;
use std::rc::Rc;

use rsympy_num::Int;

use super::conventions::requires_partial;
use super::latex::{arg, unpack};
use super::precedence::{PREC_MUL, precedence};
use super::pretty_symbology::{Symbology, center_pad, greek_unicode, is_subscriptable_in_unicode};
use super::str::{FullPrec, StrSettings, sstr, sstr_with};
use super::stringpict::{ADD, ATOM, FUNC, MUL, NEG, OPEN, POW, Pict, row};
use super::{Obj, items, lt_zero, neg, py_int_str, sorted_keys, sorted_objs, str_of};
use crate::categories::baseclasses as categories;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_pretty::{PRETTY_PRINT, ROOT};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::eval::type_error;
use crate::parsing::objects::stringpict;
use crate::parsing::printers::{self, Custom, PrinterObj};

/// `PrettyPrinter._default_settings`, with values as given to
/// `pretty(expr, **settings)`.
#[derive(Clone, Debug)]
pub struct PrettySettings {
    /// `order`: as [`super::str::StrSettings::order`].
    pub order: Option<String>,
    pub full_prec: FullPrec,
    /// `use_unicode`; `None` is Unicode, what `pretty_try_use_unicode` finds
    /// for an output in UTF-8.
    pub use_unicode: Option<bool>,
    pub wrap_line: bool,
    /// The width to wrap lines at (default: 80).
    pub num_columns: Option<i64>,
    pub use_unicode_sqrt_char: bool,
    pub root_notation: bool,
    pub mat_symbol_style: String,
    /// `"i"` or `"j"`.
    pub imaginary_unit: String,
    pub perm_cyclic: bool,
}

impl Default for PrettySettings {
    fn default() -> Self {
        PrettySettings {
            order: None,
            full_prec: FullPrec::Auto,
            use_unicode: None,
            wrap_line: true,
            num_columns: None,
            use_unicode_sqrt_char: true,
            root_notation: true,
            mat_symbol_style: "plain".to_string(),
            imaginary_unit: "i".to_string(),
            perm_cyclic: true,
        }
    }
}

impl PrettySettings {
    /// The settings as a printer object has them.
    fn pairs(&self) -> Vec<(String, crate::parsing::Obj)> {
        use crate::parsing::Obj as Py;
        let text = |x: &str| Py::str(x);
        let all = [
            ("order", self.order.as_deref().map_or(Py::None, text)),
            ("full_prec", self.full_prec.object()),
            ("use_unicode", self.use_unicode.map_or(Py::None, Py::Bool)),
            ("wrap_line", Py::Bool(self.wrap_line)),
            (
                "num_columns",
                self.num_columns.map_or(Py::None, |n| Py::Int(n.into())),
            ),
            (
                "use_unicode_sqrt_char",
                Py::Bool(self.use_unicode_sqrt_char),
            ),
            ("root_notation", Py::Bool(self.root_notation)),
            ("mat_symbol_style", text(&self.mat_symbol_style)),
            ("imaginary_unit", text(&self.imaginary_unit)),
            ("perm_cyclic", Py::Bool(self.perm_cyclic)),
        ];
        all.map(|(k, v)| (k.to_string(), v)).to_vec()
    }
}

/// A `PrettyPrinter(settings)`.
pub struct PrettyPrinter {
    pub settings: PrettySettings,
    pub(crate) sym: Symbology,
    /// `_print_level`: how deep `_print` calls are nested.
    print_level: Cell<usize>,
    /// Whether this is a `VectorPrettyPrinter` (see
    /// [`crate::physics::vector::printing`]).
    vector: bool,
    /// The class that Python code derives from this one: its methods come
    /// first.
    pub(crate) custom: Option<Custom>,
}

/// An item of a sequence `_print_seq` prints.
pub(crate) enum Item<'a> {
    E(&'a Expr),
    P(Pict),
}

impl<'a> From<&'a Expr> for Item<'a> {
    fn from(e: &'a Expr) -> Self {
        Item::E(e)
    }
}

impl From<Pict> for Item<'_> {
    fn from(p: Pict) -> Self {
        Item::P(p)
    }
}

impl From<&str> for Item<'_> {
    fn from(s: &str) -> Self {
        Item::P(Pict::from(s))
    }
}

/// Which items `_print_seq` parenthesizes.
pub(crate) type Paren = fn(&Expr) -> bool;

/// `is_ProductSet` and its like are attributes of sets only.
fn set_flag(e: &Expr) -> bool {
    if !crate::sets::is_set(e) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'is_ProductSet'",
                e.class_name()
            ),
        );
    }
    true
}

/// How `_print_seq` joins its items.
pub(crate) struct Seq<'a> {
    pub(crate) left: &'a str,
    pub(crate) right: &'a str,
    pub(crate) delimiter: &'a str,
    pub(crate) parenthesize: Paren,
    pub(crate) ifascii_nougly: bool,
}

/// `_print_seq`'s defaults.
pub(crate) const SEQ: Seq<'static> = Seq {
    left: "",
    right: "",
    delimiter: ", ",
    parenthesize: |_| false,
    ifascii_nougly: true,
};

/// `_print_seq(seq, left, right)`.
fn between(left: &'static str, right: &'static str) -> Seq<'static> {
    Seq { left, right, ..SEQ }
}

/// `_print_seq(seq, delimiter=delimiter)`.
fn separated(delimiter: &'static str) -> Seq<'static> {
    Seq { delimiter, ..SEQ }
}

fn exprs(v: &[Expr]) -> Vec<Item<'_>> {
    v.iter().map(Item::from).collect()
}

#[allow(non_snake_case)]
impl PrettyPrinter {
    /// `PrettyPrinter(settings)`.
    pub fn new(settings: PrettySettings) -> PrettyPrinter {
        if !matches!(settings.imaginary_unit.as_str(), "i" | "j") {
            raise(
                ErrorKind::ValueError,
                "'imaginary_unit' must be either 'i' or 'j'",
            );
        }
        let sym = Symbology {
            unicode: settings.use_unicode != Some(false),
        };
        PrettyPrinter {
            settings,
            sym,
            print_level: Cell::new(0),
            vector: false,
            custom: None,
        }
    }

    /// `VectorPrettyPrinter(settings)`.
    pub(crate) fn vector(settings: PrettySettings) -> PrettyPrinter {
        PrettyPrinter {
            vector: true,
            ..PrettyPrinter::new(settings)
        }
    }

    /// `self._print_level = level`.
    pub(crate) fn set_print_level(&self, level: usize) {
        self.print_level.set(level);
    }

    /// `self` as Python code gets it.
    fn object(&self) -> Rc<PrinterObj> {
        let p = match &self.custom {
            Some(c) => c.0.clone(),
            None => PrinterObj::with_settings(
                match self.vector {
                    false => "sympy.printing.pretty.pretty.PrettyPrinter",
                    true => "sympy.physics.vector.printing.VectorPrettyPrinter",
                },
                self.settings.pairs(),
            ),
        };
        p.level.set(self.print_level.get());
        p
    }

    /// What the class that Python code derives prints for `o`, if it has a
    /// method of its own for it.
    fn custom_pict(&self, o: &Obj) -> Option<Pict> {
        let c = self.custom.as_ref()?;
        let print = || c.print(o, self.print_level.get(), None);
        let v = stringpict::with_unicode(self.unicode(), print)?;
        Some(stringpict::picture(&v))
    }

    /// `self._print_<Class>(e)`: without counting a level, or asking the
    /// methods of a derived class.
    pub(crate) fn bare(&self, e: &Expr) -> Pict {
        self.own_method(e)
    }

    /// `self.doprint(expr)`.
    pub fn doprint(&self, o: &Obj) -> String {
        if let Obj::Other(o) = o
            && crate::physics::vector::dyadic::is_dyadic(o)
        {
            // (its `_pretty` gives an object that only has a `render`)
            return crate::physics::vector::dyadic::render(o, self);
        }
        self.print_obj(o)
            .render(self.sym, self.settings.wrap_line, self.settings.num_columns)
    }

    pub(crate) fn unicode(&self) -> bool {
        self.sym.unicode
    }

    /// `self.emptyPrinter(expr)`: `str(expr)`, with the class's own `__str__`.
    fn empty(&self, e: &Expr) -> Pict {
        Pict::from(
            crate::parsing::areas::text(e, "__str__")
                .unwrap_or_else(|| crate::tensor::printing::py_str(e)),
        )
    }

    /// `self._print(expr)`.
    pub fn print(&self, e: &Expr) -> Pict {
        self.nested(|| self.dispatch(e))
    }

    /// `self._print(pretty_symbol(name))`.
    fn symbol_named(&self, name: &str) -> Pict {
        Pict::from(self.sym.pretty_symbol(name, false))
    }

    /// `_print_Morphism`.
    #[allow(non_snake_case)]
    fn print_Morphism(&self, m: &Expr) -> Pict {
        let (domain, codomain) = (categories::domain(m), categories::codomain(m));
        let p = row![
            self.print(&domain),
            self.sym.xsym("-->"),
            self.print(&codomain)
        ];
        // `prettyForm(string)`: its baseline is 0
        Pict::from(p.text())
    }

    /// `_print_NamedMorphism`.
    #[allow(non_snake_case)]
    fn print_NamedMorphism(&self, m: &Expr, name: &str) -> Pict {
        Pict::from(row![self.symbol_named(name), ":", self.print_Morphism(m)].text())
    }

    fn nested(&self, f: impl FnOnce() -> Pict) -> Pict {
        self.print_level.set(self.print_level.get() + 1);
        let p = f();
        self.print_level.set(self.print_level.get() - 1);
        p
    }

    /// `self._print(obj)` for any Python object.
    pub fn print_obj(&self, o: &Obj) -> Pict {
        let all = |v: Vec<&Obj>| v.into_iter().map(|x| self.print_obj(x).into()).collect();
        if !matches!(o, Obj::Expr(_))
            && self.custom.is_some()
            && let Some(p) = {
                self.print_level.set(self.print_level.get() + 1);
                let p = self.custom_pict(o);
                self.print_level.set(self.print_level.get() - 1);
                p
            }
        {
            return p;
        }
        match o {
            Obj::Expr(e) => self.print(e),
            Obj::List(v) => {
                self.nested(|| self.print_seq(all(v.iter().collect()), &between("[", "]")))
            }
            Obj::Tuple(v) => {
                self.nested(|| self.print_tuple(v.iter().map(|x| self.print_obj(x)).collect()))
            }
            Obj::Dict(d) => self.nested(|| self.print_dict(d)),
            Obj::Set(v) if v.is_empty() => Pict::from("set()"),
            Obj::Set(v) => self.nested(|| {
                self.print_seq(all(sorted_objs(v)), &SEQ)
                    .brackets(self.sym, "{", "}", true)
            }),
            // `_print_frozenset`
            Obj::FrozenSet(v) if v.is_empty() => Pict::from("frozenset()"),
            Obj::FrozenSet(v) => self.nested(|| {
                let items = self.print_seq(all(sorted_objs(v)), &SEQ);
                let set = items.brackets(self.sym, "{", "}", true);
                row!["frozenset", set.brackets(self.sym, "(", ")", true)]
            }),
            Obj::Other(crate::parsing::Obj::Run(c)) => {
                let name = c.class().expect("a class").name.clone();
                if !printers::is_function_class(c.class().expect("a class")) {
                    // emptyPrinter
                    if let Some(text) =
                        crate::parsing::pyrun::classes::class_text(c.class().expect("a class"))
                    {
                        return Pict::from(text);
                    }
                    not_ported(format!("PrettyPrinter for the class {name}"));
                }
                // _print_FunctionClass
                Pict::from(self.sym.pretty_symbol(&name, false))
            }
            // (_print_Fraction does what _print_Rational does)
            Obj::Other(o) if let Some(e) = printers::standard_fraction(o) => self.print(&e),
            Obj::Other(o) if let Some(c) = printers::python_class(o) => {
                self.nested(|| self.print_python(o, &c))
            }
            Obj::Other(o) if let Some(set) = super::others::context_set(o) => self.print_obj(&set),
            Obj::Other(o) => self.nested(|| self.print_other(o)),
            Obj::Matrix(m) => self.nested(|| self.print_mat(m, "[", "]")),
            // _print_FunctionClass
            Obj::UndefFunction(u) => Pict::from(self.sym.pretty_symbol(&u.name, false)),
            Obj::Class(c) => {
                let special = match c {
                    C::KroneckerDelta | C::DiracDelta => Some(("delta", "delta")),
                    C::Gamma => Some(("Gamma", "Gamma")),
                    C::Lowergamma => Some(("gamma", "gamma")),
                    _ => match o.py_str().as_str() {
                        "lerchphi" => Some(("Phi", "lerchphi")),
                        "beta" => Some(("Beta", "B")),
                        "Chi" => return Pict::from("Chi"),
                        _ => None,
                    },
                };
                Pict::from(match special {
                    Some((greek, _)) if self.unicode() => greek_unicode(greek).to_string(),
                    Some((_, ascii)) => ascii.to_string(),
                    None => self.sym.pretty_symbol(&o.py_str(), false),
                })
            }
            Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Str(_) => {
                Pict::from(o.py_str())
            }
        }
    }

    /// An object of a class that Python code defines.
    fn print_python(&self, o: &crate::parsing::Obj, c: &printers::PyClass) -> Pict {
        let p = self.object();
        let own = || printers::own_method(&p, o, None);
        if let Some(v) = stringpict::with_unicode(self.unicode(), own) {
            return stringpict::picture(&v);
        }
        match printers::method_name(&p, o).as_deref() {
            Some("_print_Function") => {
                let args = printers::args_of(o);
                let args = args
                    .iter()
                    .map(|a| self.print_obj(&super::obj_from_py(a)).into());
                let args = self.print_seq(args.collect(), &SEQ).parens(self.sym);
                let func = self.name_pict(&c.name);
                self.application(func, args)
            }
            // emptyPrinter
            None => Pict::from(crate::physics::py::str(o)),
            Some("_print_dict" | "_print_list" | "_print_tuple")
                if let Some(v) = crate::parsing::pyrun::values::value(o) =>
            {
                self.print_obj(&super::obj_from_py(&v))
            }
            Some(m) => not_ported(format!("PrettyPrinter.{m} for a {}", c.name)),
        }
    }

    /// The method `Printer._print` finds for `e`'s class.
    fn dispatch(&self, e: &Expr) -> Pict {
        if let Some(p) = self.custom_pict(&Obj::Expr(e.clone())) {
            return p;
        }
        if e.python().is_some()
            && let Some(o) = crate::parsing::pyrun::nodes::object(e)
            && let Some(v) = stringpict::with_unicode(self.unicode(), || {
                printers::own_method(&self.object(), &o, None)
            })
        {
            return stringpict::picture(&v);
        }
        if e.has_hooks()
            && let Some(p) = crate::parsing::areas::pretty(self, e)
        {
            return p;
        }
        if self.vector
            && let Some(p) = crate::physics::vector::printing::pretty(self, e)
        {
            return p;
        }
        self.own_method(e)
    }

    /// `self._print_<Class>(e)`.
    fn own_method(&self, e: &Expr) -> Pict {
        if e.python().is_some() && e.is_a(Tag::Function) {
            // (Printer._print ignores `_print_gamma` for a class derived from
            // gamma with another name)
            return self.print_Function(e);
        }
        let sym = self.sym;
        match PRETTY_PRINT[e.cls() as usize] {
            "_print_Object" => self.symbol_named(e.name().expect("an Object")),
            "_print_NamedMorphism" => self.print_NamedMorphism(e, categories::name(e)),
            "_print_IdentityMorphism" => self.print_NamedMorphism(e, "id"),
            "_print_CompositeMorphism" => {
                let components = categories::components(e).iter().rev();
                let names: Vec<String> = components
                    .map(|m| sym.pretty_symbol(categories::name(m), false))
                    .collect();
                let names = names.join(sym.xsym(".")) + ":";
                Pict::from(row![names, self.print_Morphism(e)].text())
            }
            "_print_Manifold" | "_print_Patch" | "_print_CoordSystem" => {
                self.symbol_named(e.arg(0).name().expect("a Str"))
            }
            "_print_Category" => self.symbol_named(e.arg(0).name().expect("a Str")),
            "_print_Diagram" => {
                let (premises, conclusions) = (categories::premises(e), categories::conclusions(e));
                if premises.args().is_empty() {
                    return self.print(&s::empty_set());
                }
                // `[0]` of a picture is its first line
                let first = |p: Pict| p.text().lines().next().unwrap_or("").to_string();
                let p = self.print(premises);
                if conclusions.args().is_empty() {
                    return Pict::from(first(p));
                }
                let arrow = format!(" {} ", sym.xsym("==>"));
                let conclusions = first(self.print(conclusions));
                Pict::from(row![p, arrow, conclusions].text())
            }
            "_print_RandomSymbol" => Pict::from(sym.pretty_symbol(&super::str_of(e.arg(0)), false)),
            "_print_Symbol" => Pict::from(sym.pretty_symbol(e.name().expect("a Symbol"), false)),
            "_print_Float" => {
                // we will use StrPrinter's Float printer, but we need to
                // handle the full_prec ourselves, according to the
                // self._print_level
                let full_prec = match self.settings.full_prec {
                    FullPrec::Auto if self.print_level.get() == 1 => FullPrec::True,
                    FullPrec::Auto => FullPrec::False,
                    p => p,
                };
                Pict::from(sstr_with(
                    e,
                    StrSettings {
                        full_prec,
                        ..StrSettings::default()
                    },
                ))
            }
            "emptyPrinter" | "_print_GeometryEntity" => self.empty(e),
            "_print_Atom"
            | "_print_Infinity"
            | "_print_NegativeInfinity"
            | "_print_EmptySet"
            | "_print_Naturals"
            | "_print_Naturals0"
            | "_print_Integers"
            | "_print_Rationals"
            | "_print_Complexes"
            | "_print_EmptySequence" => self.print_Atom(e),
            "_print_Reals" => {
                if self.unicode() {
                    self.print_Atom(e)
                } else {
                    self.print_seq(vec!["-oo".into(), "oo".into()], &between("(", ")"))
                }
            }
            "_print_UniversalSet" => Pict::from(sym.atom_or("Universe", "UniversalSet")),
            "_print_GoldenRatio" => self.print_constant("phi", "GoldenRatio"),
            "_print_EulerGamma" => self.print_constant("gamma", "EulerGamma"),
            "_print_Catalan" => self.name_pict("G"),
            "_print_Tr" => row!["Tr(", self.print(e.arg(0)), ")"],
            "_print_Str" => Pict::from(e.name().expect("a Str")),
            "_print_Rational" => self.print_Rational(e),
            "_print_Exp1" => Pict::from(sym.atom_or("Exp1", "e")),
            "_print_ExpBase" => {
                Pict::from(sym.atom_or("Exp1", "e")).pow(sym, &self.print(arg(e, 0)))
            }
            "_print_Add" => self.print_Add(e, None),
            "_print_Mul" => self.print_Mul(e),
            "_print_Pow" => self.print_Pow(e),
            "_print_UnevaluatedExpr" => self.print(arg(e, 0)),
            "_print_Mod" => {
                let mut p = self.print(arg(e, 0));
                if p.binding > MUL {
                    p = p.parens(sym);
                }
                p.right(" mod ").right(self.print(arg(e, 1))).bind(OPEN)
            }

            // functions
            "_print_Function" => self.print_Function(e),
            "_print_atan2" => self
                .print_seq(exprs(e.args()), &SEQ)
                .parens(sym)
                .left("atan2"),
            "_print_subfactorial" => self.factorial_arg(e).left("!"),
            "_print_factorial" => self.factorial_arg(e).right("!"),
            "_print_factorial2" => self.factorial_arg(e).right("!!"),
            "_print_binomial" => {
                let [n, k] = unpack(e);
                let (n, k) = (self.print(n), self.print(k));
                let bar = " ".repeat(n.width().max(k.width()));
                let p = k.above(bar).above(n).parens(sym);
                let baseline = (p.baseline + 1).div_euclid(2);
                p.base(baseline)
            }
            "_print_conjugate" => {
                let p = self.print(arg(e, 0));
                p.above(sym.hobj("_", p.width()))
            }
            "_print_Abs" => self.print(arg(e, 0)).brackets(sym, "|", "|", false),
            m @ ("_print_floor" | "_print_ceiling") => {
                if !self.unicode() {
                    return self.print_Function(e);
                }
                let (left, right) = if m == "_print_floor" {
                    ("lfloor", "rfloor")
                } else {
                    ("lceil", "rceil")
                };
                self.print(arg(e, 0)).brackets(sym, left, right, false)
            }
            "_print_Heaviside" => {
                let name = self.greek_or("theta", "Heaviside");
                if arg(e, 1).is_cls(C::Half) {
                    self.print(arg(e, 0)).parens(sym).left(name)
                } else {
                    self.print_named(e, name)
                }
            }
            "_print_LambertW" => self.print_named(e, "W"),
            "_print_gamma" | "_print_uppergamma" => {
                self.print_named(e, self.greek_or("Gamma", "Gamma"))
            }
            "_print_lowergamma" => self.print_named(e, self.greek_or("gamma", "lowergamma")),
            "_print_DiracDelta" => {
                if !self.unicode() {
                    return self.print_Function(e);
                }
                let delta = greek_unicode("delta");
                let x = self.print(arg(e, 0));
                if e.args().len() == 2 {
                    let b = self.print(e.arg(1)).parens(sym);
                    return Pict::from(delta)
                        .pow(sym, &b)
                        .right(" ")
                        .right(x.parens(sym));
                }
                x.parens(sym).left(delta)
            }
            "_print_KroneckerDelta" => {
                let b = self
                    .print(arg(e, 0))
                    .right(",")
                    .right(self.print(arg(e, 1)));
                let a = Pict::from(if self.unicode() {
                    sym.pretty_symbol("delta", false)
                } else {
                    "d".to_string()
                });
                let top = b.left(" ".repeat(a.width()));
                let bot = a.right(" ".repeat(b.width()));
                bot.below(top).bind(POW)
            }
            "_print_euler" => self.print_number_function(e, "E"),
            "_print_catalan" => self.print_number_function(e, "C"),
            "_print_bernoulli" | "_print_bell" => self.print_number_function(e, "B"),
            "_print_lucas" => self.print_number_function(e, "L"),
            "_print_fibonacci" => self.print_number_function(e, "F"),
            "_print_tribonacci" => self.print_number_function(e, "T"),
            "_print_stieltjes" => {
                self.print_number_function(e, self.greek_or("gamma", "stieltjes"))
            }
            "_print_primenu" => self
                .print(arg(e, 0))
                .parens(sym)
                .left(self.greek_or("nu", "nu")),
            "_print_primeomega" => self
                .print(arg(e, 0))
                .parens(sym)
                .left(self.greek_or("Omega", "Omega")),
            "_print_Piecewise" => self.print_Piecewise(e),
            "_print_Lambda" => {
                use crate::functions::lambda;
                let sig = lambda::signature(e);
                let v = items(&sig, 0);
                let arrow = if self.unicode() {
                    format!(" {} ", sym.atom_or("ArrowFromBar", ""))
                } else {
                    " -> ".to_string()
                };
                let var = if v.len() == 1 && v[0].is_symbol() {
                    self.print(&v[0])
                } else {
                    self.print(&sig)
                };
                row![var, arrow, self.print(&lambda::expr(e))].bind(8)
            }

            // special functions
            "_print_mathieuc" => self.print_named(e, "C"),
            "_print_mathieus" => self.print_named(e, "S"),
            "_print_mathieucprime" => self.print_named(e, "C'"),
            "_print_mathieusprime" => self.print_named(e, "S'"),
            "_print_fresnels" => self.print_named(e, "S"),
            "_print_fresnelc" => self.print_named(e, "C"),
            "_print_airyai" => self.print_named(e, "Ai"),
            "_print_airybi" => self.print_named(e, "Bi"),
            "_print_airyaiprime" => self.print_named(e, "Ai'"),
            "_print_airybiprime" => self.print_named(e, "Bi'"),
            "_print_lerchphi" => self.print_named(e, self.greek_or("Phi", "lerchphi")),
            "_print_dirichlet_eta" => self.print_named(e, self.greek_or("eta", "dirichlet_eta")),
            "_print_beta" => self.print_named(e, self.greek_or("Beta", "B")),
            "_print_betainc" => self.print_named(e, "B'"),
            "_print_betainc_regularized" => self.print_named(e, "I"),
            "_print_polylog" => self.print_subscripted(e, "Li_"),
            "_print_expint" => self.print_subscripted(e, "E_"),
            "_print_Chi" => {
                // This needs a special case since otherwise it comes out as
                // greek letter chi...
                let args = self.print_seq(exprs(e.args()), &SEQ).parens(sym);
                self.application(Pict::from("Chi"), args)
            }
            "_print_elliptic_e" => {
                let p = self.print(arg(e, 0));
                let p = match e.args().get(1) {
                    None => p,
                    Some(x) => self.vseparator(p, self.print(x), &PLAIN),
                };
                p.parens(sym).left("E")
            }
            "_print_elliptic_k" => self.print(arg(e, 0)).parens(sym).left("K"),
            "_print_elliptic_f" => self
                .vseparator(self.print(arg(e, 0)), self.print(arg(e, 1)), &PLAIN)
                .parens(sym)
                .left("F"),
            "_print_elliptic_pi" => {
                let (p0, p1) = (self.print(arg(e, 0)), self.print(arg(e, 1)));
                let p = match e.args().get(2) {
                    None => self.vseparator(p0, p1, &PLAIN),
                    Some(x) => self
                        .vseparator(p1, self.print(x), &PLAIN)
                        .left("; ")
                        .left(p0),
                };
                p.parens(sym).left(self.greek_or("Pi", "Pi"))
            }
            "_print_SeqFormula" | "_print_SeqPer" | "_print_SeqAdd" | "_print_SeqMul" => {
                self.print_SeqFormula(e)
            }
            "_print_SingularityFunction" => {
                let [x, a, n] = unpack(e);
                let n = self.print(n);
                let shift = self.print(&ops::sub(x, a));
                if self.unicode() {
                    return Pict::from("<").right(shift).right(">").pow(sym, &n);
                }
                // `_print_seq` over a prettyForm: over its lines
                let lines = shift.picture.iter().map(|l| Item::from(l.as_str()));
                let how = Seq {
                    delimiter: " ",
                    ..between("<", ">")
                };
                self.print_seq(lines.collect(), &how).pow(sym, &n)
            }
            "_print_FourierSeries" => {
                if let Some(a0) = super::fourier_constant(e) {
                    return self.print(&a0);
                }
                let sum = crate::series::fourier::truncate(e, Some(3));
                let dots = Pict::from(sym.atom_or("Dots", "..."));
                Pict::add(sym, vec![self.print_Add(&sum, None), dots])
            }
            "_print_FormalPowerSeries" => self.print_Add(&crate::series::formal::infinite(e), None),

            // statistics
            "_print_Covariance" => self.print_named(e, "Cov"),
            "_print_Variance" => self.print_named(e, "Var"),
            "_print_Probability" => self.print_named(e, "P"),
            "_print_Expectation" => {
                self.with_keywords();
                let args = self.print_seq(exprs(e.args()), &SEQ);
                let args = args.brackets(sym, "[", "]", false);
                self.application(Pict::from("E"), args)
            }
            "_print_RandomDomain" => match crate::stats::rv::has_as_boolean(e) {
                true => {
                    let set = self.print(&crate::stats::rv::as_boolean(e));
                    Pict::from("Domain: ").right(set)
                }
                false => {
                    let symbols = self.print(&crate::stats::rv::symbols(e));
                    let set = self.print(&crate::stats::rv::domain_set(e));
                    Pict::from("Domain: ")
                        .right(symbols)
                        .right(" in ")
                        .right(set)
                }
            },
            "_print_hyper" => self.print_hyper(e),
            "_print_meijerg" => self.print_meijerg(e),

            // logic
            "_print_Relational" => {
                let op = format!(" {} ", sym.xsym(crate::relational::rel_op(e)));
                row![self.print(arg(e, 0)), op, self.print(arg(e, 1))].bind(OPEN)
            }
            "_print_AssignmentBase" => {
                let op = crate::codegen::ast::op(e);
                let op = format!(" {} ", sym.xsym(&op));
                row![self.print(arg(e, 0)), op, self.print(arg(e, 1))]
            }
            "_print_Not" => self.print_Not(e),
            "_print_And" => self.print_LogOp(e, "And"),
            "_print_Or" => self.print_LogOp(e, "Or"),
            "_print_Xor" => self.print_LogOp(e, "Xor"),
            "_print_Nand" => self.print_LogOp(e, "Nand"),
            "_print_Nor" => self.print_LogOp(e, "Nor"),
            "_print_Equivalent" => self.print_LogOp(e, "Equiv"),
            "_print_Implies" => {
                if self.unicode() {
                    self.print_Boolean(e, sym.atom_or("Arrow", ""), false)
                } else {
                    self.print_Function(e)
                }
            }
            "_print_ITE" => self.print(&e.rewrite("Piecewise")),

            // calculus
            "_print_Derivative" => self.print_Derivative(e),
            "_print_Integral" => self.print_Integral(e),
            "_print_Sum" => self.print_Sum(e),
            "_print_Product" => self.print_Product(e),
            "_print_Limit" => self.print_Limit(e),
            "_print_Order" => self.print_Order(e),
            "_print_Subs" => self.print_Subs(e),
            "_print_GroebnerBasis" => self.print_GroebnerBasis(e),
            "_print_AlgebraicNumber" => {
                let a = crate::polys::algebraicnumber::number(e).expect("an AlgebraicNumber");
                self.print(&a.printed())
            }
            "_print_ComplexRootOf" | "_print_RootSum" => {
                let mut args = vec![Item::P(self.print_Add(arg(e, 0), Some("lex")))];
                let root = e.is_cls(C::ComplexRootOf);
                if root || !crate::functions::lambda::is_identity_function(arg(e, 1)) {
                    args.push(Item::P(self.print(arg(e, 1))));
                }
                let name = if root { "CRootOf" } else { "RootSum" };
                self.print_seq(args, &SEQ).parens(sym).left(name)
            }

            // sets
            "_print_SetExpr" => {
                let set = self.print(arg(e, 0)).parens(sym);
                self.name_pict("SetExpr").right(set)
            }
            "_print_ElementwiseApplyFunction" => {
                let func = arg(e, 0);
                if !func.is_cls(C::Lambda) {
                    not_ported("PrettyPrinter._print_ElementwiseApplyFunction of a class");
                }
                let circ = sym.atom_or("Modifier Letter Low Ring", ".");
                let func = row![self.print(func).parens(sym), circ];
                let args = Seq {
                    delimiter: "",
                    ..SEQ
                };
                let args = self.print_seq(vec![arg(e, 1).into()], &args).parens(sym);
                self.application(func, args)
            }
            "_print_Tuple" => self.print_tuple(e.args().iter().map(|x| self.print(x)).collect()),
            "_print_Dict" => match super::dict_obj(e) {
                Obj::Dict(d) => self.print_dict(&d),
                _ => unreachable!("dict_obj makes a dict"),
            },
            "_print_FiniteSet" => {
                let mut v = e.args().to_vec();
                crate::compare::sorted_default(&mut v);
                self.print_seq(exprs(&v), &between("{", "}"))
            }
            "_print_Range" => self.print_Range(e),
            "_print_Interval" => self.print_Interval(e),
            "_print_AccumulationBounds" => self.print_seq(
                exprs(e.args().get(..2).unwrap_or(e.args())),
                &between("<", ">"),
            ),
            "_print_ProductSet" => match e.args() {
                // not has_variety(p.sets)
                [first, rest @ ..] if rest.iter().all(|x| x == first) => {
                    let n = Pict::from((rest.len() + 1).to_string());
                    self.print(first).pow(sym, &n)
                }
                v => self.print_set_op(v, sym.atom_or("Multiplication", "x"), |s| {
                    matches!(s.cls(), C::Union | C::Intersection | C::ProductSet)
                }),
            },
            "_print_Intersection" => {
                self.print_set_op(e.args(), sym.atom_or("Intersection", "n"), |s| {
                    set_flag(s) && matches!(s.cls(), C::ProductSet | C::Union | C::Complement)
                })
            }
            "_print_Union" => self.print_set_op(e.args(), sym.atom_or("Union", "U"), |s| {
                set_flag(s) && matches!(s.cls(), C::ProductSet | C::Intersection | C::Complement)
            }),
            "_print_Complement" => self.print_set_op(e.args(), "\\", |s| {
                set_flag(s) && matches!(s.cls(), C::ProductSet | C::Intersection | C::Union)
            }),
            "adjoint._pretty" => {
                let dagger = if self.unicode() { "\u{2020}" } else { "+" };
                self.print(e.arg(0)).pow(sym, &Pict::from(dagger))
            }
            "_print_SymmetricDifference" => {
                if !self.unicode() {
                    raise(
                        ErrorKind::NotImplementedError,
                        "ASCII pretty printing of SymmetricDifference is not implemented",
                    );
                }
                self.print_set_op(e.args(), sym.atom_or("SymmetricDifference", ""), |_| false)
            }
            "_print_ImageSet" => self.print_ImageSet(e),
            "_print_ConditionSet" => self.print_ConditionSet(e),
            "_print_ComplexRegion" => self.print_ComplexRegion(e),
            "_print_Contains" => {
                let [var, set] = unpack(e);
                if self.unicode() {
                    let el = format!(" {} ", sym.atom_or("ElementOf", ""));
                    row![self.print(var), el, self.print(set)].bind(8)
                } else {
                    Pict::from(sstr(e))
                }
            }
            "_print_Permutation" => {
                let a = e.permutation().expect("a Permutation");
                if !crate::ctx::perm_cyclic(self.settings.perm_cyclic) {
                    let column = |(u, l): (usize, &usize)| {
                        let column = Pict::from(u.to_string()).below(Pict::from(l.to_string()));
                        if u == 0 { column } else { column.left(" ") }
                    };
                    let row = |row: Pict, c: Pict| row.right(c);
                    let columns = a.iter().enumerate().map(column);
                    return columns.reduce(row).unwrap_or(Pict::from("")).parens(sym);
                }
                // self._print_Cycle(Cycle(expr)): nothing is left of an identity
                match crate::combinatorics::perm::cyclic_form(a).is_empty() {
                    true => Pict::from("").parens(sym),
                    false => self.pretty_cycle(a),
                }
            }
            "_print_TensorIndex"
            | "_print_Tensor"
            | "_print_TensorElement"
            | "_print_TensMul"
            | "_print_TensAdd"
            | "_print_PartialDerivative" => crate::tensor::printing::pretty(self, sym, e),
            "_print_BaseScalarField" => {
                let name = crate::diffgeom::symbol_name(e.arg(0), e.arg(1));
                Pict::from(sym.pretty_symbol(name, false))
            }
            "_print_BaseVectorField" => {
                let name = crate::diffgeom::symbol_name(e.arg(0), e.arg(1));
                Pict::from(sym.pretty_symbol(&format!("\u{2202}_{name}"), false))
            }
            "_print_Differential" => {
                let d = if self.unicode() { "\u{2146}" } else { "d" };
                let field = e.arg(0);
                if crate::diffgeom::has_coord_sys(field) {
                    let name = crate::diffgeom::symbol_name(field.arg(0), field.arg(1));
                    Pict::from(format!("{d} {}", sym.pretty_symbol(name, false)))
                } else {
                    self.print(field).parens(sym).left(d)
                }
            }
            m => self
                .matrix_method(m, e)
                .or_else(|| (m == "_print_NDimArray").then(|| self.print_array(e)))
                .or_else(|| crate::vector::pretty::pretty(self, m, e))
                .unwrap_or_else(|| not_ported(format!("PrettyPrinter.{m}"))),
        }
    }

    // ----- helpers -----

    /// `greek_unicode[greek] if self._use_unicode else ascii`.
    fn greek_or(&self, greek: &str, ascii: &'static str) -> &'static str {
        if self.unicode() {
            greek_unicode(greek)
        } else {
            ascii
        }
    }

    /// `_print_SeqFormula`, which prints every kind of sequence.
    fn print_SeqFormula(&self, e: &Expr) -> Pict {
        use crate::series::sequences as seq;
        let (start, stop) = (seq::start(e), seq::stop(e));
        if !start.free_symbols().is_empty() || !stop.free_symbols().is_empty() {
            raise(
                ErrorKind::NotImplementedError,
                "Pretty printing of sequences with symbolic bound not implemented",
            );
        }
        let four = Expr::integer(4);
        let dots = || Item::from(self.sym.atom_or("Dots", "..."));
        let term = |i: i64| seq::coeff(e, &ops::sub(&stop, &Expr::integer(i)));
        let from_left = start.is_cls(C::NegativeInfinity);
        let endless = !from_left
            && (stop.is_cls(C::Infinity) || crate::relational::gt(&seq::length(e), &four).truthy());
        let terms = if from_left {
            vec![term(3), term(2), term(1), seq::coeff(e, &stop)]
        } else if endless {
            seq::slice(e, None, Some(&four), None)
        } else {
            seq::terms(e)
        };
        let mut printset: Vec<Item<'_>> = terms.iter().map(Item::from).collect();
        if from_left {
            printset.insert(0, dots());
        } else if endless {
            printset.push(dots());
        }
        self.print_seq(printset, &between("[", "]"))
    }

    /// `self._print_seq(seq, left, right, delimiter, parenthesize,
    /// ifascii_nougly)`.
    pub(crate) fn print_seq(&self, seq: Vec<Item<'_>>, how: &Seq<'_>) -> Pict {
        let mut pforms: Vec<Pict> = Vec::new();
        for item in seq {
            let pform = match item {
                Item::P(p) => p,
                Item::E(e) => {
                    let p = self.print(e);
                    if (how.parenthesize)(e) {
                        p.parens(self.sym)
                    } else {
                        p
                    }
                }
            };
            if !pforms.is_empty() {
                pforms.push(Pict::from(how.delimiter));
            }
            pforms.push(pform);
        }
        let s = if pforms.is_empty() {
            Pict::from("")
        } else {
            Pict::next(pforms)
        };
        s.brackets(self.sym, how.left, how.right, how.ifascii_nougly)
    }

    /// `self._print_tuple(t)`, given its printed items.
    fn print_tuple(&self, mut t: Vec<Pict>) -> Pict {
        if t.len() == 1 {
            row![t.remove(0), ","].brackets(self.sym, "(", ")", true)
        } else {
            self.print_seq(t.into_iter().map(Item::P).collect(), &between("(", ")"))
        }
    }

    /// `self._print_dict(d)`.
    fn print_dict(&self, d: &[(Obj, Obj)]) -> Pict {
        let v = sorted_keys(d)
            .into_iter()
            .map(|(k, v)| row![self.print_obj(k), ": ", self.print_obj(v)].into())
            .collect();
        self.print_seq(v, &between("{", "}"))
    }

    /// `self._hprint_vseparator(p1, p2, left, right, delimiter,
    /// ifascii_nougly)`.
    fn vseparator(&self, p1: Pict, p2: Pict, how: &Seq<'_>) -> Pict {
        if how.ifascii_nougly && !self.unicode() {
            return self.print_seq(vec![p1.into(), "|".into(), p2.into()], how);
        }
        let how = Seq {
            ifascii_nougly: true,
            ..*how
        };
        let tmp = self.print_seq(vec![p1.clone().into(), p2.clone().into()], &how);
        let sep = Pict::new(self.sym.vobj("|", tmp.picture.len()), tmp.baseline);
        self.print_seq(vec![p1.into(), sep.into(), p2.into()], &how)
    }

    /// The end of `_helper_print_function`: a function and its arguments,
    /// kept so that they can be reassembled e.g. when powered.
    fn application(&self, func: Pict, args: Pict) -> Pict {
        let mut p = row![&func, &args].bind(FUNC);
        p.func = Some(Box::new((func, args)));
        p
    }

    /// `self._helper_print_function(func, args, func_name=func_name)`.
    fn print_application(&self, name: &str, args: &[Expr]) -> Pict {
        let func = match name {
            // A function without a name is printed itself
            "" => Pict::from("").parens(self.sym),
            name => self.name_pict(name),
        };
        let args = self.print_seq(exprs(args), &SEQ).parens(self.sym);
        self.application(func, args)
    }

    /// `self._print_Function(e)`.
    fn print_Function(&self, e: &Expr) -> Pict {
        self.print_application(e.class_name(), e.args())
    }

    /// The `_print_Function` of `VectorPrettyPrinter` takes no keywords.
    fn with_keywords(&self) {
        if self.vector {
            type_error("VectorPrettyPrinter._print_Function() got an unexpected keyword argument");
        }
    }

    /// `self._print_Function(e, func_name=name)`.
    fn print_named(&self, e: &Expr, name: &str) -> Pict {
        self.with_keywords();
        self.print_application(name, e.args())
    }

    /// `_print_polylog` and `_print_expint`: the first argument as a
    /// subscript of the name, if there are characters for it.
    fn print_subscripted(&self, e: &Expr, name: &str) -> Pict {
        let subscript = self.print(arg(e, 0));
        if self.unicode() && is_subscriptable_in_unicode(&subscript.picture) {
            let name = format!("{name}{}", subscript.text());
            if self.vector {
                let f = crate::functions::undefined_function(&name, &[]);
                let f = crate::functions::call_undefined(&f, vec![arg(e, 1).clone()]);
                return self.print(&f);
            }
            return self.print_application(&name, std::slice::from_ref(arg(e, 1)));
        }
        self.print_Function(e)
    }

    /// `self._print_number_function(e, name)`.
    fn print_number_function(&self, e: &Expr, name: &str) -> Pict {
        // Print name_arg[0] for one argument or name_arg[0](arg[1])
        // for more than one argument
        let a = self.print(arg(e, 0));
        let sub = Pict::from(" ".repeat(a.width())).below(a);
        let p = Pict::from(name).right(sub);
        if e.args().len() == 1 {
            return p;
        }
        let [_, x] = unpack(e);
        let args = self.print_seq(vec![x.into()], &SEQ).parens(self.sym);
        self.application(p, args)
    }

    /// The argument of `_print_factorial` and its like, with parentheses if
    /// needed.
    fn factorial_arg(&self, e: &Expr) -> Pict {
        let x = arg(e, 0);
        let p = self.print(x);
        if (x.is_Integer() && x.is_nonnegative() == Some(true)) || x.is_Symbol() {
            p
        } else {
            p.parens(self.sym)
        }
    }

    fn print_set_op(&self, v: &[Expr], op: &str, parenthesize: Paren) -> Pict {
        self.print_seq(
            exprs(v),
            &Seq {
                delimiter: &format!(" {op} "),
                parenthesize,
                ..SEQ
            },
        )
    }

    // ----- atoms -----

    /// `_print_Atom`.
    fn print_Atom(&self, e: &Expr) -> Pict {
        let name = e.class_name();
        if name == "ImaginaryUnit" && self.unicode() && self.settings.imaginary_unit == "j" {
            return Pict::from("\u{2149}");
        }
        match self.sym.atom(name) {
            Some(a) => Pict::from(a),
            None => self.empty(e),
        }
    }

    fn print_constant(&self, greek: &str, name: &str) -> Pict {
        if self.unicode() {
            return Pict::from(self.sym.pretty_symbol(greek, false));
        }
        self.name_pict(name)
    }

    /// `self._print(Symbol(name))`.
    pub(super) fn name_pict(&self, name: &str) -> Pict {
        match self.custom {
            Some(_) => self.print(&crate::symbol::symbol(name)),
            None => Pict::from(self.sym.pretty_symbol(name, false)),
        }
    }

    /// `_print_Rational`.
    fn print_Rational(&self, e: &Expr) -> Pict {
        let (p, q) = (e.p(), e.q());
        let ten = Int::from(10);
        let sign = if p.is_negative() { NEG } else { ATOM };
        let num = || Pict::from(py_int_str(&p)).bind(sign);
        if q.is_one() {
            num()
        } else if p.abs() >= ten && q.abs() >= ten {
            // If more than one digit in numer and denom, print larger fraction
            num().div(self.sym, &Pict::from(py_int_str(&q)))
        } else {
            self.empty(e)
        }
    }

    // ----- arithmetic -----

    /// `_print_Add(expr, order)`.
    pub(super) fn print_Add(&self, e: &Expr, order: Option<&str>) -> Pict {
        let sym = self.sym;
        let terms = super::as_ordered_terms(self.settings.order.as_deref(), e, order);
        // Prepends a minus sign to a pretty form.
        let pretty_negative = |p: Pict, index: usize| -> Pict {
            let minus = match index {
                0 if p.height() > 1 => "- ",
                0 => "-",
                _ => " - ",
            };
            let p = if p.binding > NEG || p.binding == ADD {
                p.parens(sym)
            } else {
                p
            };
            // Lower the binding to NEG, even if it was higher. Otherwise, it
            // will print as a + ( - (b)), instead of a - (b).
            row![minus, p].bind(NEG)
        };

        let mut pforms: Vec<Option<Pict>> = Vec::new();
        let mut indices = Vec::new();
        for (i, term) in terms.iter().enumerate() {
            if term.is_Mul() && term.could_extract_minus_sign() {
                let (coeff, mut other) = crate::mul::as_coeff_mul(term, false);
                if !py_eq(&coeff, &s::negative_one()) {
                    other.insert(0, neg(&coeff));
                }
                let negterm = crate::mul::mul_with(other, false);
                pforms.push(Some(pretty_negative(self.print(&negterm), i)));
            } else if term.is_Rational() && !term.q().is_one() {
                pforms.push(None);
                indices.push(i);
            } else if term.is_Number() && lt_zero(term) {
                pforms.push(Some(pretty_negative(self.print(&neg(term)), i)));
            } else if term.is_Relational() {
                pforms.push(Some(self.print(term).parens(sym)));
            } else {
                pforms.push(Some(self.print(term)));
            }
        }

        let large = pforms.iter().flatten().any(|p| p.height() > 1);
        for i in indices {
            let mut term = terms[i].clone();
            let negative = lt_zero(&term);
            if negative {
                term = neg(&term);
            }
            let mut p = if large {
                Pict::from(py_int_str(&term.p())).div(sym, &Pict::from(py_int_str(&term.q())))
            } else {
                self.print(&term)
            };
            if negative {
                p = pretty_negative(p, i);
            }
            pforms[i] = Some(p);
        }
        Pict::add(sym, pforms.into_iter().flatten().collect())
    }

    /// `_print_Mul`.
    fn print_Mul(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        // Check for unevaluated Mul. In this case we need to make sure the
        // identities are visible, multiple Rational factors are not combined
        // etc so we display in a straight-forward form that fully preserves
        // all args and their order.
        let args = e.args();
        let print_all = |v: &[Expr]| -> Vec<Pict> { v.iter().map(|x| self.print(x)).collect() };
        if args[0].is_cls(C::One) || args[1..].iter().any(|a| a.is_a(Tag::Number)) {
            let mut strargs = print_all(args);
            // XXX: This is a hack to work around the fact that
            // prettyForm.__mul__ absorbs a leading -1 in the args. Probably
            // it would be better to fix this in prettyForm.__mul__ instead.
            let negone = strargs[0].text() == "-1";
            if negone {
                strargs[0] = Pict::from("1");
            }
            let obj = Pict::mul(sym, strargs);
            if negone {
                return Pict::new(format!("-{}", obj.s()), obj.baseline).bind(obj.binding);
            }
            return obj;
        }

        let mut a: Vec<Expr> = Vec::new(); // items in the numerator
        let mut b: Vec<Expr> = Vec::new(); // items that are in the denominator (if any)
        let args = if !matches!(self.settings.order.as_deref(), Some("old" | "none")) {
            crate::compare::as_ordered_factors(e, None)
        } else {
            args.to_vec()
        };
        // If quantities are present append them at the back
        let is_quantity = |x: &Expr| matches!(x.cls(), C::Quantity | C::PhysicalConstant);
        let (quantities, mut args): (Vec<Expr>, Vec<Expr>) = args
            .into_iter()
            .partition(|x| is_quantity(x) || x.is_Pow() && is_quantity(x.arg(0)));
        args.extend(quantities);

        // Gather terms for numerator/denominator
        for item in args {
            if item.is_commutative() == Some(true)
                && item.is_Pow()
                && item.arg(1).is_Rational()
                && item.arg(1).is_negative() == Some(true)
            {
                b.push(crate::power::pow_with(
                    item.arg(0),
                    &neg(item.arg(1)),
                    item.arg(1).is_cls(C::NegativeOne),
                ));
            } else if item.is_Rational() && !item.is_cls(C::Infinity) {
                if !item.p().is_one() {
                    a.push(Expr::integer(item.p()));
                }
                if !item.q().is_one() {
                    b.push(Expr::integer(item.q()));
                }
            } else {
                a.push(item);
            }
        }

        // Convert to pretty forms. Parentheses are added by `__mul__`.
        let mut a = print_all(&a);
        let b = print_all(&b);

        // Construct a pretty form
        if b.is_empty() {
            return Pict::mul(sym, a);
        }
        if a.is_empty() {
            a.push(self.print(&s::one()));
        }
        Pict::mul(sym, a).div(sym, &Pict::mul(sym, b))
    }

    /// `self._print_nth_root(base, root)`: x**(1/n).
    fn print_nth_root(&self, base: &Expr, root: &Expr) -> Pict {
        let sym = self.sym;
        let bpretty = self.print(base);
        let two = py_eq(root, &Expr::integer(2));

        // In very simple cases, use a single-char root sign
        if self.settings.use_unicode_sqrt_char
            && self.unicode()
            && two
            && bpretty.height() == 1
            && (bpretty.width() == 1 || (base.is_Integer() && base.is_nonnegative() == Some(true)))
        {
            return bpretty.left(ROOT[0]);
        }

        // Construct root sign, start with the \/ shape
        let zz = sym.xobj1("/");
        let mut rootsign = format!("{}{zz}", sym.xobj1("\\"));
        // Constructing the number to put on root
        let rpretty = self.print(root);
        // roots look bad if they are not a single line
        if rpretty.height() != 1 {
            let inverse = ops::div(&s::one(), root);
            return self.print(base).pow(sym, &self.print(&inverse));
        }
        // If power is half, no number should appear on top of root sign
        let exp = if two {
            String::new()
        } else {
            format!("{:<2}", rpretty.text())
        };
        let n = exp.chars().count();
        if n > 2 {
            rootsign.insert_str(0, &" ".repeat(n - 2));
        }
        // Stack the exponent
        let rootsign = Pict::new(format!("{exp}\n{rootsign}"), 0);
        // Diagonal: length is one less than height of base
        let linelength = bpretty.picture.len() - 1;
        let diagonal: Vec<String> = (0..linelength)
            .map(|i| format!("{}{zz}{}", " ".repeat(linelength - i - 1), " ".repeat(i)))
            .collect();
        // Put baseline just below lowest line: next to exp
        let diagonal = Pict::new(diagonal.join("\n"), linelength as i64 - 1);
        // Make the root symbol. Det the baseline to match contents to fix
        // the height but if the height of bpretty is one, the rootsign must
        // be one higher
        let rootsign = rootsign.right(diagonal).base(bpretty.baseline.max(1));
        // build result
        bpretty
            .above(sym.hobj("_", 2 + bpretty.width()))
            .left(rootsign)
    }

    /// `_print_Pow`.
    fn print_Pow(&self, power: &Expr) -> Pict {
        let sym = self.sym;
        let (b, e) = power.as_base_exp();
        if power.is_commutative() == Some(true) {
            if e.is_cls(C::NegativeOne) {
                return Pict::from("1").div(sym, &self.print(&b));
            }
            let (n, d) = crate::exprtools::fraction(&e, false);
            if n.is_cls(C::One)
                && d.is_Atom()
                && !e.is_Integer()
                && (e.is_Rational() || d.is_Symbol())
                && self.settings.root_notation
            {
                return self.print_nth_root(&b, &d);
            }
            if e.is_Rational() && lt_zero(&e) {
                let inverse = crate::power::pow_with(&b, &neg(&e), false);
                return Pict::from("1").div(sym, &self.print(&inverse));
            }
        }
        let mut base = self.print(&b);
        if b.is_Relational() {
            base = base.parens(sym);
        }
        base.pow(sym, &self.print(&e))
    }

    // ----- tables -----

    /// `_print_Piecewise`.
    fn print_Piecewise(&self, e: &Expr) -> Pict {
        let rows: Vec<Vec<Pict>> = e
            .args()
            .iter()
            .map(|ec| {
                let [expr, cond] = unpack(ec);
                let expr = self.print(expr);
                let cond = if cond.is_cls(C::BooleanTrue) {
                    Pict::from("otherwise")
                } else {
                    Pict::from("for ").right(self.print(cond))
                };
                vec![expr, cond]
            })
            .collect();
        if rows.is_empty() {
            raise(ErrorKind::ValueError, "max() iterable argument is empty");
        }
        let d = self.grid(&rows).brackets(self.sym, "{", "", false);
        let baseline = d.height() / 2;
        d.base(baseline).bind(OPEN)
    }

    /// The cells of a table: columns two spaces apart, with an empty line
    /// between the rows.
    pub(super) fn grid(&self, rows: &[Vec<Pict>]) -> Pict {
        let columns = rows.iter().map(Vec::len).max().unwrap_or(0);
        let maxw: Vec<usize> = (0..columns)
            .map(|j| rows.iter().map(|r| r[j].width()).max().unwrap_or(0))
            .collect();
        let mut d: Option<Pict> = None;
        for r in rows {
            let mut d_row: Option<Pict> = None;
            for (p, w) in r.iter().zip(&maxw) {
                let (left, right) = center_pad(p.width(), *w);
                let p = p.right(" ".repeat(right)).left(" ".repeat(left));
                d_row = Some(match d_row {
                    None => p,
                    Some(d) => d.right("  ").right(p),
                });
            }
            let d_row = d_row.unwrap_or_else(|| Pict::from(""));
            d = Some(match d {
                None => d_row,
                Some(d) => d.below(" ").below(d_row),
            });
        }
        d.unwrap_or_else(|| Pict::from(""))
    }

    /// `self._hprint_vec(v)`.
    fn hprint_vec(&self, v: &[Expr]) -> Pict {
        let mut d: Option<Pict> = None;
        for a in v {
            let p = self.print(a);
            d = Some(match d {
                None => p,
                Some(d) => d.right(", ").right(p),
            });
        }
        d.unwrap_or_else(|| Pict::from(" "))
    }

    /// The parameters and the argument of `_print_hyper` and
    /// `_print_meijerg`, between parentheses.
    fn hyper_body(&self, d: Pict, argument: &Expr) -> Pict {
        let p = self.print(argument);
        let baseline = p.height() / 2;
        // insert horizontal separator
        let p = p.base(baseline).left(" ");
        // make sure that the argument `z' is centred vertically
        let baseline = d.height() / 2;
        let d = d.base(baseline).right(" ");
        // insert separating `|`, add parens
        self.vseparator(d, p, &PLAIN).parens(self.sym)
    }

    /// The letter F or G next to `d`: its picture, `above`, and the numbers
    /// `annotated` gives.
    fn hyper_letter(&self, letter: &str, d: &Pict) -> (Pict, i64, i64, i64) {
        let above = d.height() / 2 - 1;
        let below = d.height() - above - 1;
        let (sz, t, b, add, img) = self.sym.annotated(letter);
        let blank = |n: i64| "\n".repeat(usize::try_from(n).unwrap_or(0));
        let f = Pict::new(
            format!("{}{img}{}", blank(above - t), blank(below - b)),
            above + sz,
        );
        (f, above, sz, add)
    }

    /// `_print_hyper`.
    fn print_hyper(&self, e: &Expr) -> Pict {
        let [ap, bq, argument] = unpack(e);
        let (ap, bq) = (items(ap, 0), items(bq, 0));
        let d = self.hprint_vec(ap).below(" ").below(self.hprint_vec(bq));
        let d = self.hyper_body(d, argument);
        let (f, above, sz, _) = self.hyper_letter("F", &d);
        let add = (sz + 1) / 2;
        let f = f
            .left(ap.len().to_string())
            .right(bq.len().to_string())
            .base(above + add);
        row![f, " ", d]
    }

    /// `_print_meijerg`.
    fn print_meijerg(&self, e: &Expr) -> Pict {
        let [a, b, argument] = unpack(e);
        let ([an, aother], [bm, bother]) = (unpack(a), unpack(b));
        let parts = [[an, aother], [bm, bother]].map(|r| r.map(|v| items(v, 0)));
        let mut vp = parts.map(|r| r.map(|v| self.hprint_vec(v)));
        for i in 0..2 {
            let maxw = vp[0][i].width().max(vp[1][i].width());
            for r in &mut vp {
                let (left, right) = center_pad(r[i].width(), maxw);
                r[i] = r[i].left(" ".repeat(left)).right(" ".repeat(right));
            }
        }
        let [d1, d2] = vp.map(|[l, r]| row![l, "  ", r]);
        let d = self.hyper_body(d1.below(" ").below(d2), argument);

        // create the G symbol
        let (f, above, _, add) = self.hyper_letter("G", &d);
        let [[n, a], [m, b]] = parts.map(|r| r.map(<[Expr]>::len));
        let adjust = |p1: usize, p2: usize| -> (Pict, Pict) {
            let (p1, p2) = (p1.to_string(), p2.to_string());
            let w = p1.len().max(p2.len());
            (format!("{p1:>w$}").into(), format!("{p2:>w$}").into())
        };
        let (pp, pm) = adjust(n + a, m);
        let (pq, pn) = adjust(m + b, n);
        let mut pu = row![pm, ", ", pn];
        let pl = row![pp, ", ", pq];
        let ht = f.baseline - above - 2;
        if ht > 0 {
            pu = pu.below("\n".repeat(usize::try_from(ht).expect("positive")));
        }
        let p = pu.below(pl);
        let f = f.base(above).right(p).base(above + add);
        row![f, " ", d]
    }

    // ----- logic -----

    /// `_print_Not`.
    fn print_Not(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        if !self.unicode() {
            return self.print_Function(e);
        }
        let x = arg(e, 0);
        match x.cls() {
            C::Equivalent => return self.print_Boolean(x, sym.atom_or("NotEquiv", ""), true),
            C::Implies => return self.print_Boolean(x, sym.atom_or("NotArrow", ""), false),
            _ => {}
        }
        self.boolean_arg(x).left(sym.atom_or("Not", ""))
    }

    fn boolean_arg(&self, x: &Expr) -> Pict {
        let p = self.print(x);
        if x.is_Boolean() && !x.is_cls(C::Not) {
            p.parens(self.sym)
        } else {
            p
        }
    }

    /// `self.__print_Boolean(e, char, sort)`.
    fn print_Boolean(&self, e: &Expr, char: &str, sort: bool) -> Pict {
        let mut args = e.args().to_vec();
        if sort {
            crate::compare::sorted_default(&mut args);
        }
        let Some((first, rest)) = args.split_first() else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        let mut p = self.boolean_arg(first);
        for x in rest {
            let x = self.boolean_arg(x);
            p = p.right(format!(" {char} ")).right(x);
        }
        p
    }

    /// `_print_And` and its like.
    fn print_LogOp(&self, e: &Expr, atom: &str) -> Pict {
        if self.unicode() {
            return self.print_Boolean(e, self.sym.atom_or(atom, ""), true);
        }
        // self._print_Function(e, sort=True)
        self.with_keywords();
        let mut args = e.args().to_vec();
        crate::compare::sorted_default(&mut args);
        self.print_application(e.class_name(), &args)
    }

    // ----- calculus -----

    /// `_print_Derivative`.
    fn print_Derivative(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let expr = arg(e, 0);
        let d = if requires_partial(expr) && self.unicode() {
            "\u{2202}"
        } else {
            "d"
        };
        let more_than_one = |n: &Expr| ops::gt(n, &s::one());
        let mut x: Option<Pict> = None;
        let mut count = s::zero();
        for (v, num) in crate::derivative::variable_count(e).iter().rev() {
            let mut ds = self.print(v).left(d);
            count = ops::add(&count, num);
            if !num.is_Integer() || more_than_one(num).truthy() {
                ds = ds.pow(sym, &Pict::from(str_of(num)));
            }
            x = Some(match x {
                None => ds,
                Some(x) => x.right(" ").right(ds),
            });
        }
        let f = self.print(expr).parens(sym).bind(FUNC);
        let mut p = Pict::from(d);
        if !more_than_one(&count).is_cls(C::BooleanFalse) {
            p = p.pow(sym, &Pict::from(str_of(&count)));
        }
        let Some(x) = x else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'width'",
            )
        };
        let baseline = p.baseline + 1;
        let p = p.over(sym, &x).base(baseline);
        row![p, f].bind(MUL)
    }

    /// `_print_Integral`.
    fn print_Integral(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let f = arg(e, 0);
        let limits: Vec<&[Expr]> = e.args()[1..].iter().map(|l| items(l, 1)).collect();

        // Add parentheses if arg involves addition of terms and create a
        // pretty form for the argument
        let mut a = self.print(f);
        if f.is_Add() {
            a = a.parens(sym);
        }

        // dx dy dz ...
        for x in &limits {
            let mut p = self.print(&x[0]);
            if p.width() > 1 {
                p = p.parens(sym);
            }
            a = row![a, " d", p];
        }

        // \int \int \int ...
        let mut signs: Option<Pict> = None;
        for lim in &limits {
            // Create bar based on the height of the argument
            let h = a.height();
            let ascii_mode = !self.unicode();
            let hh = h + if ascii_mode { 4 } else { 2 };
            // Construct the pretty form with the integral sign and the
            // argument
            let mut p = Pict::new(
                sym.vobj("int", usize::try_from(hh).expect("positive")),
                a.baseline + (hh - h) / 2, // covering the whole argument
            );
            if lim.len() > 1 {
                // Create pretty forms for endpoints, if definite integral.
                // Do not print empty endpoints.
                let (mut pa, mut pb) = match lim {
                    [_, b] => (Pict::from(""), self.print(b)),
                    [_, a, b] => (self.print(a), self.print(b)),
                    _ => not_ported("an Integral with a limit of more than three items"),
                };
                if ascii_mode {
                    // Add spacing so that endpoint can more easily be
                    // identified with the correct integral sign
                    pb = pb.left(" ".repeat(3usize.saturating_sub(pb.width()).max(1)));
                    pa = pa.right(" ".repeat(4usize.saturating_sub(pa.width()).max(1)));
                }
                p = p.above(pb).below(pa);
            }
            if !ascii_mode {
                p = p.right(" ");
            }
            signs = Some(match signs {
                None => p,
                Some(s) => s.left(p),
            });
        }
        match signs {
            Some(s) => a.left(s).bind(MUL),
            None => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'baseline'",
            ),
        }
    }

    /// `self.__print_SumProduct_Limits(lim)`: `(lower, upper)`.
    fn sum_limits(&self, lim: &Expr) -> (Pict, Pict) {
        let lim = items(lim, 3);
        let upper = self.print(&lim[2]);
        let op = format!(" {} ", self.sym.xsym("=="));
        let lower = row![self.print(&lim[0]), op, self.print(&lim[1])];
        (lower, upper)
    }

    /// `_print_Product`.
    fn print_Product(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let mut func = self.print(arg(e, 0));
        let (horizontal, corner) = if self.unicode() {
            // use unicode corners
            (sym.xobj1("-"), sym.xobj1("UpTack"))
        } else {
            (sym.xobj1("_"), sym.xobj1("_"))
        };
        let vertical = sym.xobj1("|");
        let func_height = func.picture.len();
        let mut max_upper = 0;
        let mut sign_height = 0;
        for (i, lim) in e.args()[1..].iter().enumerate() {
            let (lower, upper) = self.sum_limits(lim);
            let width = (func_height + 2) * 5 / 3 - 2;
            let line = format!(
                "{horizontal}{corner}{}{corner}{horizontal}",
                horizontal.repeat(width - 2)
            );
            let mut lines = vec![Pict::from(line)];
            for _ in 0..=func_height {
                let line = format!(" {vertical}{}{vertical} ", " ".repeat(width - 2));
                lines.push(Pict::from(line));
            }
            let sign = Pict::stack(lines);
            max_upper = max_upper.max(upper.height());
            if i == 0 {
                sign_height = sign.height();
                func.baseline = 0;
            }
            let sign = sign.above(upper).below(lower);
            let padding = vec![Pict::from(" "); sign.picture.len() - 1];
            func = sign.right(Pict::stack(padding)).right(func);
        }
        func.base(max_upper + sign_height / 2).bind(MUL)
    }

    /// `_print_Sum`.
    fn print_Sum(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let ascii_mode = !self.unicode();
        // asum(hrequired, lower, upper, use_ascii): the sign of a sum
        let asum = |hrequired: usize| -> (usize, usize, Vec<String>, usize) {
            let h = hrequired.max(2);
            let d = h / 2;
            let w = d + 1;
            let more = hrequired % 2;
            let sp = |n: usize| " ".repeat(n);
            let mut lines = Vec::new();
            if ascii_mode {
                lines.push(format!("{} ", "_".repeat(w)));
                lines.push(format!("\\{}`", sp(w - 1)));
                for i in 1..d {
                    lines.push(format!("{}\\{}", sp(i), sp(w - i)));
                }
                if more == 1 {
                    lines.push(format!("{}){}", sp(d), sp(w - d)));
                }
                for i in (1..d).rev() {
                    lines.push(format!("{}/{}", sp(i), sp(w - i)));
                }
                lines.push(format!("/{},", "_".repeat(w - 1)));
                return (d, h + more, lines, more);
            }
            let (w, d) = (w + more, d + more);
            let vsum: Vec<char> = sym.vobj("sum", 4).chars().collect();
            lines.push("_".repeat(w));
            for i in 0..d {
                lines.push(format!("{}{}{}", sp(i), vsum[2], sp(w - i - 1)));
            }
            for i in (0..d).rev() {
                lines.push(format!("{}{}{}", sp(i), vsum[4], sp(w - i - 1)));
            }
            lines.push(vsum[8].to_string().repeat(w));
            (d, h + 2 * more, lines, more)
        };

        let f = arg(e, 0);
        let mut func = self.print(f);
        if f.is_Add() {
            // add parens
            func = func.parens(sym);
        }
        let hh = func.picture.len() + 2;

        // \sum \sum \sum ...
        let mut max_upper = 0;
        let mut sign_height = 0;
        let mut adjustment = 0;
        for (i, lim) in e.args()[1..].iter().enumerate() {
            let (lower, upper) = self.sum_limits(lim);
            max_upper = max_upper.max(upper.height());
            // Create sum sign based on the height of the argument
            let (d, h, lines, more) = asum(hh);
            adjustment = more;
            let sign = Pict::stack(lines.into_iter().map(Pict::from).collect());
            if i == 0 {
                sign_height = sign.height();
                // change F baseline so it centers on the sign
                func.baseline -= d as i64 - (func.height() / 2 - func.baseline);
            }
            let sign = sign.above(upper).below(lower);
            // put padding to the right
            let pad = Pict::stack(vec![Pict::from(" "); h]);
            // put the present prettyF to the right
            func = sign.right(pad).right(func);
        }
        // adjust baseline of ascii mode sigma with an odd height so that it
        // is exactly through the center
        let ascii_adjustment = i64::from(ascii_mode && adjustment == 0);
        func.base(max_upper + sign_height / 2 + ascii_adjustment)
            .bind(MUL)
    }

    /// `_print_Limit`.
    fn print_Limit(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let [expr, z, z0, dir] = unpack(e);
        let mut p = self.print(expr);
        if precedence(expr) <= PREC_MUL {
            p = p.parens(sym);
        }
        let arrow = if self.unicode() {
            format!("{}{}", sym.xobj1("-"), sym.atom_or("Arrow", ""))
        } else {
            "->".to_string()
        };
        let mut lim = self.print(z).right(arrow).right(self.print(z0));
        let dir_str = str_of(dir);
        let dir = if dir_str == "+-" || matches!(z0.cls(), C::Infinity | C::NegativeInfinity) {
            Pict::from("")
        } else if self.unicode() {
            Pict::from(if dir_str == "+" {
                sym.atom_or("SuperscriptPlus", "")
            } else {
                sym.atom_or("SuperscriptMinus", "")
            })
        } else {
            self.print(dir)
        };
        lim = lim.right(dir);
        Pict::from("lim").below(lim).right(p).bind(MUL)
    }

    /// `_print_Order`.
    fn print_Order(&self, e: &Expr) -> Pict {
        let mut p = self.print(arg(e, 0));
        let vp: Vec<&[Expr]> = e.args()[1..].iter().map(|x| items(x, 2)).collect();
        let column = |i: usize| -> Pict {
            match vp.as_slice() {
                [x] => self.print(&x[i]),
                v => {
                    self.nested(|| self.print_tuple(v.iter().map(|x| self.print(&x[i])).collect()))
                }
            }
        };
        if vp.iter().any(|x| x[1] != s::zero()) || vp.len() > 1 {
            let arrow = if self.unicode() {
                format!(" {} ", self.sym.atom_or("Arrow", ""))
            } else {
                " -> ".to_string()
            };
            p = p.right("; ").right(column(0)).right(arrow).right(column(1));
        }
        p.parens(self.sym).left("O")
    }

    /// `_print_Subs`.
    fn print_Subs(&self, e: &Expr) -> Pict {
        let sym = self.sym;
        let [expr, variables, point] = unpack(e);
        let p = self.print(expr).parens(sym);
        let h = p.picture.len().max(2);
        let rvert = Pict::new(sym.vobj("|", h), p.baseline);
        let mut p = p.right(rvert);
        let b = p.baseline;
        p.baseline = p.height() - 1;
        let eqs = items(variables, 0)
            .iter()
            .zip(items(point, 0))
            .map(|(v, x)| {
                self.print_seq(
                    vec![v.into(), sym.xsym("==").into(), x.into()],
                    &separated(""),
                )
                .into()
            })
            .collect();
        p.right(self.print_seq(eqs, &SEQ)).base(b)
    }

    // ----- sets -----

    /// `_print_Range`.
    fn print_Range(&self, e: &Expr) -> Pict {
        use crate::sets::range;
        let [start, stop, step] = unpack(e);
        let infinite = |x: &Expr| x.is_infinite() == Some(true);
        let dots = || Item::from(self.sym.atom_or("Dots", "..."));
        let p = |x: &Expr| Item::P(self.print(x));
        let two = || {
            let it = range::first(e, 2);
            if it.len() < 2 {
                raise(ErrorKind::ValueError, "StopIteration");
            }
            [p(&it[0]), p(&it[1])]
        };
        let printset: Vec<Item<'_>> = if infinite(start) && infinite(stop) {
            if step.is_positive() == Some(true) {
                vec![dots(), "-1".into(), "0".into(), "1".into(), dots()]
            } else {
                vec![dots(), "1".into(), "0".into(), "-1".into(), dots()]
            }
        } else if infinite(start) {
            let last = range::last(e);
            vec![dots(), p(&ops::sub(&last, step)), p(&last)]
        } else if infinite(stop) {
            let [a, b] = two();
            vec![a, b, dots()]
        } else if index_sized(range::len(e)) > Int::from(4) {
            let [a, b] = two();
            vec![a, b, dots(), p(&range::last(e))]
        } else {
            range::first(e, 4).iter().map(p).collect()
        };
        self.print_seq(printset, &between("{", "}"))
    }

    /// `_print_Interval`.
    fn print_Interval(&self, e: &Expr) -> Pict {
        let [start, end, left_open, right_open] = unpack(e);
        if start == end {
            return self.print_seq(vec![start.into()], &between("{", "}"));
        }
        self.print_seq(
            vec![start.into(), end.into()],
            &Seq {
                left: if left_open.truthy() { "(" } else { "[" },
                right: if right_open.truthy() { ")" } else { "]" },
                ..SEQ
            },
        )
    }

    /// `_print_ImageSet`.
    fn print_ImageSet(&self, e: &Expr) -> Pict {
        use crate::functions::lambda;
        let inn = self.sym.atom_or("SmallElementOf", "in");
        let lamda = arg(e, 0);
        let sets = &e.args()[1..];
        let sig = lambda::signature(lamda);
        let sig = items(&sig, 0);
        let expr = self.print(&lambda::expr(lamda));
        let seq = |v: Vec<Item<'_>>, delimiter: &str| self.print_seq(v, &Seq { delimiter, ..SEQ });
        let vars = if let [x] = sig {
            let set = sets
                .first()
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
            seq(vec![x.into(), inn.into(), set.into()], " ")
        } else {
            let mut v: Vec<Item<'_>> = Vec::new();
            for (var, set) in sig.iter().zip(sets) {
                if !v.is_empty() {
                    v.push(", ".into());
                }
                v.extend([var.into(), " ".into(), inn.into(), " ".into(), set.into()]);
            }
            seq(v, "")
        };
        self.vseparator(expr, vars, &SET)
    }

    /// `_print_ConditionSet`.
    fn print_ConditionSet(&self, e: &Expr) -> Pict {
        let [sym, condition, base_set] = unpack(e);
        let inn = self.sym.atom_or("SmallElementOf", "in");
        let and = self.sym.atom_or("And", "and");
        let variables = self.print_seq(vec![sym.into()], &SEQ);
        let mut cond = self.print(condition);
        if !condition.is_a(Tag::Expr) && self.unicode() {
            cond = cond.parens(self.sym);
        }
        if base_set.is_cls(C::UniversalSet) {
            return self.vseparator(variables, cond, &SET);
        }
        let base = self.print(base_set);
        let c = self.print_seq(
            vec![
                (&variables).into(),
                inn.into(),
                base.into(),
                and.into(),
                cond.into(),
            ],
            &separated(" "),
        );
        self.vseparator(variables, c, &SET)
    }

    /// `_print_ComplexRegion`.
    fn print_ComplexRegion(&self, e: &Expr) -> Pict {
        let inn = self.sym.atom_or("SmallElementOf", "in");
        // expr = x + I*y for Dummies x and y, or r*(cos(theta) + I*sin(theta))
        let polar = e.is_cls(C::PolarComplexRegion);
        let names = if polar { ["r", "theta"] } else { ["x", "y"] };
        let [x, y] = names.map(|n| crate::symbol::dummy(Some(n), &[]));
        let i = s::imaginary_unit();
        let expr = if polar {
            use crate::functions::{cos, sin};
            ops::mul(&x, &ops::add(&cos(&y), &ops::mul(&i, &sin(&y))))
        } else {
            ops::add(&x, &ops::mul(&i, &y))
        };
        let variables = self.print_seq(vec![(&x).into(), (&y).into()], &SEQ);
        let expr = self.print(&expr);
        let sets = self.print(arg(e, 0));
        let c = self.print_seq(
            vec![variables.into(), inn.into(), sets.into()],
            &separated(" "),
        );
        self.vseparator(expr, c, &SET)
    }
}

impl From<&Pict> for Item<'_> {
    fn from(p: &Pict) -> Self {
        Item::P(p.clone())
    }
}

/// `_hprint_vseparator`'s defaults.
const PLAIN: Seq<'static> = Seq {
    delimiter: "",
    ifascii_nougly: false,
    ..SEQ
};

/// How sets print a condition on their elements.
const SET: Seq<'static> = Seq {
    left: "{",
    right: "}",
    delimiter: " ",
    ..SEQ
};

/// `pretty(expr, **settings)`.
pub fn pretty(o: &Obj, settings: PrettySettings) -> String {
    PrettyPrinter::new(settings).doprint(o)
}

/// `len()` of what has `n` items.
fn index_sized(n: Int) -> Int {
    if n.as_i64().is_none() {
        raise(
            ErrorKind::OverflowError,
            "cannot fit 'int' into an index-sized integer",
        );
    }
    n
}
