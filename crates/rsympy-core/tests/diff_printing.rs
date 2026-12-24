//! Differential tests against SymPy: replays `oracle/diff/core_printing.json`
//! (the str, repr and LaTeX printers and their helpers; see
//! `oracle/gen_diff_printing.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::logic::boolalg::as_boolean;
use rsympy_core::printing::Obj;
use rsympy_core::printing::conventions::{requires_partial, split_super_sub};
use rsympy_core::printing::latex::{self, LatexSettings};
use rsympy_core::printing::precedence::{precedence, precedence_traditional};
use rsympy_core::printing::repr::{ReprSettings, srepr, srepr_obj};
use rsympy_core::printing::str::{FullPrec, StrSettings, sstr, sstr_obj, sstrrepr};
use rsympy_core::{Expr, testing};

fn obj(v: &Value) -> Obj {
    let all = |v: &[Value]| v.iter().map(obj).collect();
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::None => Obj::None,
        Value::Bool(b) => Obj::Bool(*b),
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(f) => Obj::Float(f.parse().expect("a float")),
        Value::Str(s) => Obj::Str(s.clone()),
        Value::Tuple(v) => Obj::Tuple(all(v)),
        Value::List(v) => Obj::List(all(v)),
        Value::Dict(v) => Obj::Dict(v.iter().map(|(k, x)| (obj(k), obj(x))).collect()),
        Value::Error(e) => panic!("{e} as an argument"),
    }
}

/// The printed object: `kind` says when it is a set or a class.
fn printed(v: &Vector) -> Obj {
    match v.params["kind"].as_str() {
        None => obj(&v.args[0]),
        Some("set") => match obj(&v.args[0]) {
            Obj::Tuple(items) => Obj::Set(items),
            other => panic!("{other:?} as a set"),
        },
        Some("undef") => {
            let applied = testing::parse(&format!("Function({:?})()", v.str(0)));
            Obj::UndefFunction(applied.undef_data().expect("f()").clone())
        }
        Some("class") => Obj::Class(testing::class_by_name(v.str(0)).expect("a modelled class")),
        Some(kind) => panic!("kind {kind}"),
    }
}

/// The settings dict, item by item.
fn settings(v: &Vector) -> Vec<(&str, &Value)> {
    let Value::Dict(d) = &v.args[1] else {
        panic!("settings are a dict")
    };
    d.iter()
        .map(|(k, x)| match k {
            Value::Str(k) => (k.as_str(), x),
            k => panic!("{k:?} as a setting"),
        })
        .collect()
}

fn full_prec(v: &Value) -> FullPrec {
    match v {
        Value::Bool(true) => FullPrec::True,
        Value::Bool(false) => FullPrec::False,
        Value::Str(s) if s == "auto" => FullPrec::Auto,
        v => panic!("full_prec={v:?}"),
    }
}

fn opt_str(v: &Value) -> Option<String> {
    match v {
        Value::None => None,
        Value::Str(s) => Some(s.clone()),
        v => panic!("{v:?} is not a str"),
    }
}

fn opt_int(v: &Value) -> Option<i64> {
    match v {
        Value::None => None,
        Value::Int(i) => i.as_i64(),
        v => panic!("{v:?} is not an int"),
    }
}

fn truth(v: &Value) -> bool {
    match v {
        Value::Bool(b) => *b,
        v => panic!("{v:?} is not a bool"),
    }
}

fn str_settings(v: &Vector) -> StrSettings {
    let mut s = StrSettings::default();
    for (k, x) in settings(v) {
        match k {
            "order" => s.order = opt_str(x),
            "full_prec" => s.full_prec = full_prec(x),
            "sympy_integers" => s.sympy_integers = truth(x),
            "abbrev" => s.abbrev = truth(x),
            "perm_cyclic" => s.perm_cyclic = truth(x),
            "min" => s.min = opt_int(x),
            "max" => s.max = opt_int(x),
            "dps" => s.dps = opt_int(x),
            k => panic!("StrPrinter setting {k}"),
        }
    }
    s
}

fn repr_settings(v: &Vector) -> ReprSettings {
    let mut s = ReprSettings::default();
    for (k, x) in settings(v) {
        match k {
            "order" => s.order = opt_str(x),
            "perm_cyclic" => s.perm_cyclic = truth(x),
            k => panic!("ReprPrinter setting {k}"),
        }
    }
    s
}

fn latex_settings(v: &Vector) -> LatexSettings {
    let mut s = LatexSettings::default();
    let text = |x: &Value| opt_str(x).expect("a str");
    for (k, x) in settings(v) {
        match k {
            "full_prec" => s.full_prec = full_prec(x),
            "fold_frac_powers" => s.fold_frac_powers = truth(x),
            "fold_func_brackets" => s.fold_func_brackets = truth(x),
            "fold_short_frac" => {
                s.fold_short_frac = match x {
                    Value::None => None,
                    x => Some(truth(x)),
                }
            }
            "inv_trig_style" => s.inv_trig_style = text(x),
            "itex" => s.itex = truth(x),
            "ln_notation" => s.ln_notation = truth(x),
            "long_frac_ratio" => {
                s.long_frac_ratio = match x {
                    Value::None => None,
                    Value::Float(f) => Some(f.parse().expect("a float")),
                    x => opt_int(x).map(|i| i as f64),
                }
            }
            "mat_delim" => s.mat_delim = text(x),
            "mat_str" => s.mat_str = opt_str(x),
            "mode" => s.mode = text(x),
            "mul_symbol" => s.mul_symbol = opt_str(x),
            "order" => s.order = opt_str(x),
            "symbol_names" => {
                let Value::Dict(d) = x else {
                    panic!("symbol_names={x:?}")
                };
                for (k, x) in d {
                    let Value::Expr(k) = k else {
                        panic!("symbol_names of {k:?}")
                    };
                    s.symbol_names.insert(k.clone(), text(x));
                }
            }
            "root_notation" => s.root_notation = truth(x),
            "mat_symbol_style" => s.mat_symbol_style = text(x),
            "imaginary_unit" => s.imaginary_unit = opt_str(x),
            "gothic_re_im" => s.gothic_re_im = truth(x),
            "decimal_separator" => s.decimal_separator = text(x),
            "perm_cyclic" => s.perm_cyclic = truth(x),
            "parenthesize_super" => s.parenthesize_super = truth(x),
            "min" => s.min = opt_int(x),
            "max" => s.max = opt_int(x),
            "diff_operator" => s.diff_operator = opt_str(x),
            "adjoint_style" => s.adjoint_style = text(x),
            "disable_split_super_sub" => s.disable_split_super_sub = truth(x),
            k => panic!("LatexPrinter setting {k}"),
        }
    }
    s
}

/// One entry of a `report` vector: the text, or `!TypeError`.
fn entry(f: impl FnOnce() -> Value) -> Value {
    match catch(f) {
        Ok(v) => v,
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => Value::Str(format!("!{}", e.kind.python_name())),
    }
}

fn replay(v: &Vector) -> Value {
    let strs = |v: Vec<String>| Value::List(v.into_iter().map(Value::Str).collect());
    let level = |f: fn(&Expr) -> i32, e: &Expr| Value::Int(i64::from(f(e)).into());
    match v.op.as_str() {
        "sstr" => Value::Str(sstr_obj(&printed(v), str_settings(v))),
        "sstrrepr" => Value::Str(sstrrepr(&printed(v), str_settings(v))),
        "srepr" => Value::Str(srepr_obj(&printed(v), repr_settings(v))),
        "latex" => Value::Str(latex::latex_obj(&printed(v), latex_settings(v))),
        "report" => {
            let e = v.expr(0);
            Value::Tuple(vec![
                entry(|| Value::Str(sstr(&e))),
                entry(|| Value::Str(latex::latex(&e))),
                entry(|| Value::Str(srepr(&e))),
                entry(|| level(precedence, &e)),
                entry(|| level(precedence_traditional, &e)),
            ])
        }
        "translate" => Value::Str(latex::translate(v.str(0))),
        "latex_escape" => Value::Str(latex::latex_escape(v.str(0))),
        "split_super_sub" => {
            let (name, supers, subs) = split_super_sub(v.str(0));
            Value::Tuple(vec![Value::Str(name), strs(supers), strs(subs)])
        }
        "requires_partial" => Value::Bool(requires_partial(&v.expr(0))),
        "precedence" => level(precedence, &v.expr(0)),
        "precedence_traditional" => level(precedence_traditional, &v.expr(0)),
        "multiline_latex" => {
            let (terms, env, dots) = match &v.args[2..] {
                [] => (1, "align*", false),
                [t] => (opt_int(t).expect("an int"), "align*", false),
                [t, Value::Str(e)] => (opt_int(t).expect("an int"), e.as_str(), false),
                [t, Value::Str(e), d] => (opt_int(t).expect("an int"), e.as_str(), truth(d)),
                other => panic!("multiline_latex(.., {other:?})"),
            };
            Value::Str(latex::multiline_latex(
                &rsympy_core::printing::Obj::Expr(v.expr(0)),
                &v.expr(1),
                terms,
                env,
                dots,
            ))
        }
        "as_Boolean" => Value::Expr(as_boolean(&v.expr(0))),
        _ => v.unknown_op(),
    }
}

#[test]
fn printing_matches_sympy() {
    run_partial("printing", 5, replay);
}

/// The oracle's encoding cannot hold an int past `str()`'s limit of 4300
/// digits, where every printer raises `ValueError`.
#[test]
fn huge_ints_do_not_print() {
    let digits = |n: usize| -> Expr {
        let text = format!("1{}", "0".repeat(n - 1));
        Expr::integer(text.parse::<rsympy_num::Int>().expect("an int"))
    };
    assert_eq!(sstr(&digits(4300)).len(), 4300);
    for f in [sstr, srepr, latex::latex] {
        let err = catch(|| f(&digits(4301))).expect_err("too many digits");
        assert_eq!(err.kind, ErrorKind::ValueError);
    }
}
