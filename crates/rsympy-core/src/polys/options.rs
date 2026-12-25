//! `sympy.polys.polyoptions`: the keyword arguments of the polynomial
//! functions, checked and brought into order.

use rsympy_num::Int;
use rsympy_poly::{Dom, Order};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::eval::py_eq;
use crate::parsing::{Obj, sympify_obj};
use crate::sympify::sympify_str;

use super::domains;

/// `opt.extension`.
#[derive(Clone, Debug, PartialEq)]
pub enum Extension {
    True,
    Of(Vec<Expr>),
}

/// `Options`: what was given (`None`: not in the dict).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Options {
    pub gens: Vec<Expr>,
    pub expand: Option<bool>,
    pub wrt: Option<Vec<String>>,
    pub sort: Option<Vec<String>>,
    pub order: Option<Order>,
    pub field: Option<bool>,
    pub greedy: Option<bool>,
    pub composite: Option<bool>,
    pub domain: Option<Dom>,
    pub gaussian: Option<bool>,
    pub extension: Option<Extension>,
    pub modulus: Option<Int>,
    pub symmetric: Option<bool>,
    pub strict: Option<bool>,
    pub auto: Option<bool>,
    pub frac: Option<bool>,
    pub formal: Option<bool>,
    pub polys: Option<bool>,
    pub include: Option<bool>,
    pub all: Option<bool>,
    pub series: Option<bool>,
    pub method: Option<String>,
    /// `opt['fraction']`, which `_generic_factor` adds.
    pub fraction: Option<bool>,
    pub keys: Keys,
}

/// The keys of the `Options`, a dict, in the order they were set. Two dicts
/// are equal whatever their order.
#[derive(Clone, Debug, Default)]
pub struct Keys(Vec<String>);

impl PartialEq for Keys {
    fn eq(&self, _: &Keys) -> bool {
        true
    }
}

/// Keyword arguments in the order they were given.
pub type Keywords = Vec<(String, Obj)>;

pub(crate) const FLAGS: [&str; 10] = [
    "auto", "frac", "formal", "polys", "include", "all", "gen", "series", "symbols", "method",
];
const OPTIONS: [&str; 15] = [
    "expand",
    "gens",
    "wrt",
    "sort",
    "order",
    "field",
    "greedy",
    "composite",
    "domain",
    "split",
    "gaussian",
    "extension",
    "modulus",
    "symmetric",
    "strict",
];

pub(crate) fn option_error(what: impl Into<String>) -> ! {
    raise(ErrorKind::OptionError, what)
}

/// `"{what} %s" % v`, where Python takes a tuple for the values to put in.
pub(crate) fn formatted(what: &str, v: &Obj) -> String {
    if let Obj::Tuple(t) = v
        && t.len() != 1
    {
        raise(
            ErrorKind::TypeError,
            "the wrong number of arguments for format string",
        );
    }
    format!("{what} {v:?}")
}

/// `allowed_flags(args, flags)`.
pub fn allowed_flags(args: &Keywords, flags: &[&str]) {
    for (k, _) in args {
        let k = k.as_str();
        if FLAGS.contains(&k) {
            if !flags.contains(&k) {
                raise(
                    ErrorKind::FlagError,
                    format!("'{k}' flag is not allowed in this context"),
                );
            }
        } else if !OPTIONS.contains(&k) {
            option_error(format!("'{k}' is not a valid option"));
        }
    }
}

/// The options that exclude `option`'s being given (`cls.excludes`).
pub(crate) fn excludes(option: &str) -> &'static [&'static str] {
    match option {
        "field" => &["domain", "split", "gaussian"],
        "greedy" | "composite" => &[
            "domain",
            "split",
            "gaussian",
            "extension",
            "modulus",
            "symmetric",
        ],
        "domain" => &["field", "greedy", "split", "gaussian", "extension"],
        "split" => &[
            "field",
            "greedy",
            "domain",
            "gaussian",
            "extension",
            "modulus",
            "symmetric",
        ],
        "gaussian" => &[
            "field",
            "greedy",
            "domain",
            "split",
            "extension",
            "modulus",
            "symmetric",
        ],
        "extension" => &[
            "greedy",
            "domain",
            "split",
            "gaussian",
            "modulus",
            "symmetric",
        ],
        "modulus" => &["greedy", "split", "domain", "gaussian", "extension"],
        "symmetric" => &["greedy", "domain", "split", "gaussian", "extension"],
        _ => &[],
    }
}

fn boolean(option: &str, v: &Obj) -> bool {
    match v {
        Obj::Bool(b) => *b,
        Obj::Int(i) if i.is_zero() => false,
        Obj::Int(i) if i.is_one() => true,
        Obj::Expr(e) if e.is_Integer() && (e.p().is_zero() || e.p().is_one()) => e.p().is_one(),
        v if [true, false].iter().any(|b| py_eq(v, &Obj::Bool(*b))) => v.truthy(),
        v => option_error(format!(
            "'{option}' must have a boolean value assigned, got {v:?}"
        )),
    }
}

/// The items of a Python sequence or SymPy Tuple.
fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Obj::Expr).collect(),
        _ => return None,
    })
}

/// `Gens.preprocess(gens)`.
fn gens(given: &[Obj]) -> Vec<Expr> {
    let items = match given {
        [one] => sequence(one).unwrap_or_else(|| given.to_vec()),
        v => v.to_vec(),
    };
    if matches!(items.as_slice(), [Obj::None]) {
        return vec![];
    }
    let mut out: Vec<Expr> = Vec::with_capacity(items.len());
    let mut dup = false;
    for g in &items {
        let g = match g {
            Obj::Expr(g) => g.clone(),
            // has_dups first; then the attribute is_commutative is missing
            Obj::Int(_) | Obj::Str(_) | Obj::None | Obj::Bool(_) => raise(
                ErrorKind::AttributeError,
                "object has no attribute 'is_commutative'",
            ),
            g => not_ported(format!("the generator {g:?}")),
        };
        dup |= out.contains(&g);
        out.push(g);
    }
    check_gens(&out, dup);
    out
}

fn check_gens(v: &[Expr], dup: bool) {
    if dup {
        raise(ErrorKind::GeneratorsError, "duplicated generators");
    }
    if v.iter().any(|g| g.is_commutative() == Some(false)) {
        raise(ErrorKind::GeneratorsError, "non-commutative generators");
    }
}

fn str_of(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        Obj::Expr(e) => e.to_string(),
        o => not_ported(format!("str of {o:?}")),
    }
}

/// `Wrt.preprocess(wrt)`.
pub(crate) fn wrt(v: &Obj) -> Vec<String> {
    match v {
        Obj::Str(t) => {
            let t = t.trim();
            if t.ends_with(',') {
                option_error("Bad input: missing parameter.");
            }
            if t.is_empty() {
                return vec![];
            }
            // re.split(r"\s*,\s*|\s+")
            let mut out = vec![String::new()];
            let c: Vec<char> = t.chars().collect();
            let mut i = 0;
            while i < c.len() {
                let mut j = i;
                while j < c.len() && c[j].is_whitespace() {
                    j += 1;
                }
                if j < c.len() && c[j] == ',' {
                    j += 1;
                    while j < c.len() && c[j].is_whitespace() {
                        j += 1;
                    }
                }
                if j > i {
                    out.push(String::new());
                    i = j;
                } else {
                    out.last_mut().expect("one").push(c[i]);
                    i += 1;
                }
            }
            out
        }
        Obj::Expr(e) => vec![e.to_string()],
        v => match sequence(v) {
            Some(v) => v.iter().map(str_of).collect(),
            None => option_error("invalid argument for 'wrt' option"),
        },
    }
}

/// `monomial_key(order)`.
pub fn monomial_key(v: &Obj) -> Order {
    match v {
        Obj::Order(o) => o.clone(),
        Obj::Str(t) => Order::from_name(t),
        Obj::Expr(e) if e.is_Symbol() => Order::from_name(&e.to_string()),
        Obj::None => Order::Lex,
        v => crate::parsing::order_option(v),
    }
}

/// `Domain.preprocess(domain)`.
pub fn domain(v: &Obj) -> Dom {
    let text = match v {
        Obj::Domain(d) => return d.clone(),
        Obj::Ring(r) => return Dom::Poly(r.clone()),
        Obj::Field(r) => return Dom::Frac(r.clone()),
        Obj::Str(t) => t.to_string(),
        Obj::Inst(i) if i.class.path().starts_with("sympy.polys.domains.") => {
            not_ported(format!("the domain {}", i.class.path()))
        }
        v => option_error(formatted("expected a valid domain specification, got", v)),
    };
    let bad =
        || -> ! { option_error(format!("expected a valid domain specification, got {text}")) };
    match text.as_str() {
        "Z" | "ZZ" => return Dom::ZZ,
        "Q" | "QQ" => return Dom::QQ,
        "ZZ_I" => return Dom::ZZI,
        "QQ_I" => return Dom::QQI,
        "EX" => return domains::ex_domain(),
        "R" | "RR" => return Dom::RR(53),
        "C" | "CC" => return Dom::CC(53),
        _ => {}
    }
    let digits = |t: &str| -> Option<i64> {
        (!t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()))
            .then(|| t.parse().unwrap_or_else(|_| not_ported("such a precision")))
    };
    for (p, complex) in [("RR_", false), ("R_", false), ("CC_", true), ("C_", true)] {
        if let Some(n) = text.strip_prefix(p).and_then(digits) {
            return if complex { Dom::CC(n) } else { Dom::RR(n) };
        }
    }
    if let Some(n) = ["FF(", "GF("]
        .iter()
        .find_map(|p| text.strip_prefix(p))
        .and_then(|t| t.strip_suffix(')'))
        && !n.is_empty()
        && n.bytes().all(|b| b.is_ascii_digit())
    {
        return finite_field(n.parse().expect("digits"), true);
    }
    let list = |t: &str| -> Vec<Expr> {
        t.split(',')
            .map(|g| sympify_str(g, crate::ctx::evaluate()))
            .collect()
    };
    let part = |open: char, close: char| {
        text.strip_suffix(close)
            .and_then(|t| t.split_once(open))
            .filter(|(_, g)| !g.is_empty())
    };
    if let Some((k, g)) = part('[', ']') {
        let k = match k {
            "Z" | "ZZ" => Dom::ZZ,
            "Q" | "QQ" => Dom::QQ,
            "ZZ_I" => Dom::ZZI,
            "QQ_I" => Dom::QQI,
            "R" | "RR" => Dom::RR(53),
            "C" | "CC" => Dom::CC(53),
            _ => bad(),
        };
        return domains::poly_ring(&k, &list(g));
    }
    if let Some((k, g)) = part('(', ')') {
        let k = match k {
            "Z" | "ZZ" => Dom::ZZ,
            "Q" | "QQ" => Dom::QQ,
            _ => bad(),
        };
        return domains::frac_field(&k, &list(g));
    }
    if let Some(("Q" | "QQ", g)) = part('<', '>') {
        return domains::algebraic_field(&list(g));
    }
    bad()
}

/// `FF(modulus, symmetric)`.
pub fn finite_field(modulus: Int, symmetric: bool) -> Dom {
    if !modulus.is_positive() {
        raise(
            ErrorKind::ValueError,
            format!("modulus must be a positive integer, got {modulus}"),
        );
    }
    Dom::gf(modulus, symmetric)
}

/// `Modulus.preprocess(modulus)`.
pub fn modulus(v: &Obj) -> Int {
    match sympify_obj(v) {
        Obj::Expr(e) if e.is_Integer() && e.p().is_positive() => e.p(),
        Obj::Tuple(_) | Obj::List(_) if matches!(v, Obj::Str(_)) => raise(
            ErrorKind::AttributeError,
            "a sequence has no attribute 'is_Integer'",
        ),
        v => option_error(format!("'modulus' must a positive integer, got {v:?}")),
    }
}

/// `Extension.preprocess(extension)`.
fn extension(v: &Obj) -> Extension {
    if py_eq(v, &Obj::Int(Int::ONE)) {
        return Extension::True;
    }
    if py_eq(v, &Obj::Int(Int::ZERO)) {
        option_error("'False' is an invalid argument for 'extension'");
    }
    let items = match v {
        Obj::Set(s) => s.to_vec(),
        Obj::Str(t) if t.is_empty() => vec![],
        Obj::Str(_) => not_ported("an extension by the characters of a string"),
        v => sequence(v).unwrap_or_else(|| vec![v.clone()]),
    };
    let mut out: Vec<Expr> = Vec::new();
    for o in &items {
        let Obj::Expr(e) = sympify_obj(o) else {
            not_ported(format!("the extension {o:?}"))
        };
        if !out.contains(&e) {
            out.push(e);
        }
    }
    Extension::Of(out)
}

/// A value in the dict that an `Options` is.
#[derive(Clone)]
pub(crate) enum Value<'a> {
    Flag(bool),
    Gens(&'a [Expr]),
    Domain(&'a Dom),
    Names(Vec<String>),
    Order(&'a Order),
    Int(&'a Int),
    Str(&'a str),
    Extension(&'a Extension),
}

impl Options {
    /// The `Options` that is this dict.
    pub fn from_items(items: &[(String, Obj)]) -> Options {
        let mut opt = Options::default();
        let mut given = Vec::new();
        for (k, v) in items {
            opt.set(k, v, &mut given);
            opt.key(k);
        }
        opt
    }

    /// Options with these generators (which the caller knows to be good).
    pub fn with_gens(gens: &[Expr]) -> Options {
        Options {
            gens: gens.to_vec(),
            ..Options::default()
        }
    }

    /// A Python `Options` object.
    pub fn of(o: &Obj) -> Option<Options> {
        if let Obj::Options(o) = o {
            return Some((**o).clone());
        }
        let items = crate::parsing::options_items(o)?;
        let mut opt = Options::default();
        for (k, v) in &items {
            opt.set(k, v, &mut vec![]);
        }
        Some(opt)
    }

    /// `build_options(gens, args)`.
    pub fn build(gens: &[Obj], args: &Keywords) -> Options {
        Options::build_with(gens, args, None)
    }

    /// `build_options(gens, args)` with `args['defaults'] = {'extension': True}`
    /// and the like.
    pub fn build_with(
        gens_given: &[Obj],
        args: &Keywords,
        defaults: Option<(&str, Obj)>,
    ) -> Options {
        if let ([], [(k, o)]) = (gens_given, args.as_slice())
            && k == "opt"
            && let Some(opt) = Options::of(o)
        {
            return opt;
        }
        let mut args = args.clone();
        if !gens_given.is_empty() {
            if args.iter().any(|(k, v)| k == "gens" && v.truthy()) {
                option_error("both '*gens' and keyword argument 'gens' supplied");
            }
            args.retain(|(k, _)| k != "gens");
            args.push(("gens".into(), Obj::tuple(gens_given.to_vec())));
        }
        let mut opt = Options::default();
        let mut given: Vec<String> = Vec::new();
        for (k, v) in &args {
            opt.set(k, v, &mut given);
        }
        if let Some((k, v)) = defaults
            && !given.iter().any(|g| g == k || excludes(g).contains(&k))
        {
            opt.set(k, &v, &mut given);
        }
        for k in &given {
            opt.key(k);
        }
        let has = |k: &str| given.iter().any(|g| g == k);
        for g in &given {
            if g == "symmetric" && !has("modulus") {
                option_error("'symmetric' option is only allowed together with 'modulus'");
            }
            if let Some(x) = excludes(g).iter().find(|x| has(x)) {
                option_error(format!("'{g}' option is not allowed together with '{x}'"));
            }
        }
        opt.postprocess(has("split"));
        opt
    }

    /// The options themselves, as code in this crate gives them: only what
    /// follows from them is worked out.
    pub fn done(mut self) -> Options {
        self.postprocess(false);
        self
    }

    /// The `postprocess` of each option, in `Options.__order__`.
    fn postprocess(&mut self, split: bool) {
        if let Some(Extension::Of(e)) = &self.extension {
            if e.is_empty() {
                // (preprocess made None of it)
                raise(
                    ErrorKind::TypeError,
                    "algebraic_field() argument after * must be an iterable",
                );
            }
            self.domain = Some(domains::algebraic_field(e));
            self.key("domain");
        }
        if self.gaussian == Some(true) {
            self.domain = Some(Dom::QQI);
            self.key("domain");
        }
        if let Some(d) = &self.domain {
            if d.is_composite() && domains::symbols(d).iter().any(|g| self.gens.contains(g)) {
                raise(
                    ErrorKind::GeneratorsError,
                    "ground domain and generators interfere together",
                );
            }
            if self.gens.is_empty() && d.is_ex() {
                raise(
                    ErrorKind::GeneratorsError,
                    "you have to provide generators because EX domain was requested",
                );
            }
        }
        if (self.domain.is_some() || self.field.is_some()) && self.auto.is_none() {
            self.auto = Some(false);
            self.key("auto");
        }
        if let Some(m) = &self.modulus {
            self.domain = Some(finite_field(m.clone(), self.symmetric.unwrap_or(true)));
            self.key("domain");
        }
        if split {
            raise(
                ErrorKind::NotImplementedError,
                "'split' option is not implemented yet",
            );
        }
    }

    fn key(&mut self, k: &str) {
        if !self.keys.0.iter().any(|x| x == k) {
            self.keys.0.push(k.to_string());
        }
    }

    /// `opt.items()`, for what `Options(...)` and `parallel_poly_from_expr`
    /// make. (These set `gens`, `domain` and `polys` in that order, where
    /// the options do not have them.)
    pub(crate) fn items(&self) -> Vec<(&str, Value<'_>)> {
        let flag = |b: Option<bool>| b.map(Value::Flag);
        let names = |v: &'_ Option<Vec<String>>| v.clone().map(Value::Names);
        let all = [
            ("gens", None),
            ("domain", self.domain.as_ref().map(Value::Domain)),
            ("polys", flag(self.polys)),
            ("expand", flag(self.expand)),
            ("wrt", names(&self.wrt)),
            ("sort", names(&self.sort)),
            ("order", self.order.as_ref().map(Value::Order)),
            ("modulus", self.modulus.as_ref().map(Value::Int)),
            ("field", flag(self.field)),
            ("greedy", flag(self.greedy)),
            ("composite", flag(self.composite)),
            ("gaussian", flag(self.gaussian)),
            ("symmetric", flag(self.symmetric)),
            ("strict", flag(self.strict)),
            ("auto", flag(self.auto)),
            ("frac", flag(self.frac)),
            ("formal", flag(self.formal)),
            ("include", flag(self.include)),
            ("all", flag(self.all)),
            ("series", flag(self.series)),
            ("fraction", flag(self.fraction)),
            ("method", self.method.as_deref().map(Value::Str)),
            ("extension", self.extension.as_ref().map(Value::Extension)),
        ];
        let value = |k: &str| {
            if k == "gens" {
                return Value::Gens(&self.gens);
            }
            let found = all.iter().find(|(name, _)| *name == k);
            found
                .and_then(|(_, v)| v.clone())
                .unwrap_or_else(|| not_ported(format!("the option '{k}' in the dict")))
        };
        let mut out: Vec<(&str, Value)> = self.keys.0.iter().map(|k| (&**k, value(k))).collect();
        for (i, (k, v)) in all.iter().enumerate() {
            let has = if i == 0 {
                !self.gens.is_empty()
            } else {
                v.is_some()
            };
            if has && !out.iter().any(|(name, _)| name == k) {
                if i > 2 {
                    not_ported(format!("where the option '{k}' was added"));
                }
                out.push((k, value(k)));
            }
        }
        out
    }

    fn set(&mut self, k: &str, v: &Obj, given: &mut Vec<String>) {
        if !FLAGS.contains(&k) && !OPTIONS.contains(&k) {
            option_error(format!("'{k}' is not a valid option"));
        }
        if matches!(v, Obj::None) {
            return;
        }
        let flag = || Some(boolean(k, v));
        match k {
            "expand" => self.expand = flag(),
            "gens" => {
                self.gens = match v {
                    // (a Tuple too is one generator)
                    Obj::Expr(e) => {
                        check_gens(std::slice::from_ref(e), false);
                        vec![e.clone()]
                    }
                    v => match sequence(v) {
                        Some(v) => gens(&v),
                        None => not_ported(format!("gens={v:?}")),
                    },
                };
            }
            "wrt" => self.wrt = Some(wrt(v)),
            "sort" => {
                self.sort = Some(match v {
                    Obj::Str(t) => t.split('>').map(|g| g.trim().to_string()).collect(),
                    v => match sequence(v) {
                        Some(v) => v.iter().map(str_of).collect(),
                        None => option_error("invalid argument for 'sort' option"),
                    },
                });
            }
            "order" => self.order = Some(monomial_key(v)),
            "field" => self.field = flag(),
            "greedy" => self.greedy = flag(),
            "composite" => self.composite = flag(),
            "domain" => self.domain = Some(domain(v)),
            "split" => {
                boolean(k, v);
            }
            "gaussian" => self.gaussian = flag(),
            "extension" => self.extension = Some(extension(v)),
            "modulus" => self.modulus = Some(modulus(v)),
            "symmetric" => self.symmetric = flag(),
            "strict" => self.strict = flag(),
            "auto" => self.auto = flag(),
            "frac" => self.frac = flag(),
            "formal" => self.formal = flag(),
            "polys" => self.polys = flag(),
            "include" => self.include = flag(),
            "all" => self.all = flag(),
            "series" => self.series = flag(),
            "method" => match v {
                Obj::Str(t) => self.method = Some(t.to_lowercase()),
                v => option_error(formatted("expected a string, got", v)),
            },
            "gen" | "symbols" => not_ported(format!("the option '{k}'")),
            _ => unreachable!("checked above"),
        }
        given.push(k.to_string());
    }

    pub fn expand(&self) -> bool {
        self.expand.unwrap_or(true)
    }

    pub fn auto(&self) -> bool {
        self.auto.unwrap_or(true)
    }

    pub fn polys(&self) -> bool {
        self.polys.unwrap_or(false)
    }

    pub fn order(&self) -> Order {
        self.order.clone().unwrap_or(Order::Lex)
    }

    /// `opt.clone({'gens': gens})`.
    pub fn clone_with_gens(&self, gens: Vec<Expr>) -> Options {
        Options {
            gens,
            ..self.clone()
        }
    }

    /// `opt.domain`, once it is known.
    pub fn dom(&self) -> &Dom {
        self.domain.as_ref().expect("a domain")
    }
}
