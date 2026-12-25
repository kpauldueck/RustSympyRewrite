//! The pretty printing methods (`_pretty`, `_print_contents_pretty`, ...) of
//! all modules of `sympy.physics.quantum`.
//!
//! They are found like the other printing methods, along the class's
//! `__mro__` ([`pretty`]); [`method`] is the code, by class and name.

use super::{
    Printer, gate, gate_text, lookup, no_attribute, print, qexpr, spin, split, text_value,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::printing::pretty::{Item, PrettyPrinter, SEQ, Seq};
use crate::printing::str::{StrPrinter, StrSettings};
use crate::printing::stringpict::{POW, Pict, row};

const DAGGER: &str = "\u{2020}";
/// `N-ARY CIRCLED TIMES OPERATOR`.
const OTIMES: &str = "\u{2a02}";

/// `e._pretty(printer)`, if the package defines it.
pub(super) fn hook(p: &PrettyPrinter, e: &Expr) -> Option<Pict> {
    (super::is_quantum(e) && lookup(e.cls(), "_pretty").is_some()).then(|| pretty(e, "_pretty", p))
}

/// `e.name(printer)`.
fn pretty(e: &Expr, name: &str, p: &PrettyPrinter) -> Pict {
    let Some((owner, _)) = lookup(e.cls(), name) else {
        no_attribute(e.cls(), name)
    };
    let class = split(owner).1;
    method(class, name, e, p).unwrap_or_else(|| not_ported(format!("{class}.{name}")))
}

/// `self._print_sequence_pretty(seq, sep, printer)`.
fn sequence(seq: Vec<Pict>, sep: &str) -> Pict {
    let join = |a: Pict, b: Pict| a.right(sep).right(b);
    let empty = || raise(ErrorKind::IndexError, "list index out of range");
    seq.into_iter().reduce(join).unwrap_or_else(empty)
}

/// `self._print_subscript_pretty(a, b)`.
fn subscript(a: impl Into<Pict>, b: &Pict) -> Pict {
    let a = a.into();
    let top = b.left(" ".repeat(a.width()));
    let bot = a.right(" ".repeat(b.width()));
    bot.below(top).bind(POW)
}

/// `self._pretty_brackets(height, use_unicode)`.
fn brackets(e: &Expr, height: i64, unicode: bool) -> [Pict; 2] {
    let (names, [slash, bslash, vert]) = if unicode {
        (
            ["lbracket_ucode", "rbracket_ucode"],
            ["\u{2571}", "\u{2572}", "\u{2502}"],
        )
    } else {
        (["lbracket", "rbracket"], ["/", "\\", "|"])
    };
    let texts = names.map(|name| text_value(e, name));
    // If height is 1, just return brackets
    if height == 1 {
        return texts.map(Pict::from);
    }
    // Make height even
    let half = usize::try_from(height + height % 2).expect("a height") / 2;
    let falling = |c: &str| {
        (0..half)
            .map(move |i| " ".repeat(i) + c)
            .collect::<Vec<_>>()
    };
    let rising = |c: &str| -> Vec<String> { falling(c).into_iter().rev().collect() };
    texts.map(|bracket| {
        let lines = match bracket {
            "<" | "\u{27e8}" => [rising(slash), falling(bslash)].concat(),
            ">" | "\u{27e9}" => [falling(bslash), rising(slash)].concat(),
            "|" | "\u{2758}" => vec![vert.to_string(); 2 * half],
            _ => raise(ErrorKind::ValueError, bracket),
        };
        Pict::new(lines.join("\n"), half as i64)
    })
}

/// The symbols of `cg`, modified from the `_print_Matrix` method: rows of
/// three pictures.
fn grid(rows: &[[Pict; 3]]) -> Pict {
    let width = |j: usize| rows.iter().map(|r| r[j].width()).max().unwrap_or(0);
    let widths = [width(0), width(1), width(2)];
    let lines = rows.iter().map(|r| {
        let cells = r.iter().zip(widths).map(|(s, maxw)| {
            let wdelta = maxw - s.width();
            let wleft = wdelta / 2;
            s.right(" ".repeat(wdelta - wleft)).left(" ".repeat(wleft))
        });
        sequence(cells.collect(), "  ")
    });
    let stack = |d: Pict, row: Pict| d.below(" ").below(row);
    lines.reduce(stack).expect("two or three rows")
}

/// `s` with spaces on the right, `pad` columns wide.
fn padded(s: &Pict, pad: usize) -> Pict {
    if pad > s.width() {
        s.right(" ".repeat(pad - s.width()))
    } else {
        s.clone()
    }
}

/// The spaces of `hilbert`, joined.
fn spaces(e: &Expr, sep: &str, p: &PrettyPrinter) -> Pict {
    let v = e.args().iter().map(|x| {
        let s = p.print(x);
        if x.is_cls(C::DirectSumHilbertSpace) || x.is_cls(C::TensorProductHilbertSpace) {
            s.parens(p.sym)
        } else {
            s
        }
    });
    joined(v, sep)
}

/// The pictures next to each other, starting from an empty one.
fn joined(v: impl Iterator<Item = Pict>, sep: &str) -> Pict {
    let mut all = Pict::from("");
    for (i, x) in v.enumerate() {
        if i > 0 {
            all = all.right(sep);
        }
        all = all.right(x);
    }
    all
}

/// `self._print_label_pretty(printer)` of a `CoupledSpinState`.
fn coupled_label(e: &Expr, p: &PrettyPrinter) -> Pict {
    let mut label = vec![p.print(e.arg(0)), p.print(e.arg(1))];
    for (i, ji) in (1..).zip(e.arg(2).args()) {
        let symb = p.sym.pretty_symbol(&format!("j{i}"), false);
        label.push(row![format!("{symb}="), p.print(ji)]);
    }
    let (coupled_n, coupled_jn) = spin::couplings(e);
    let inner = coupled_jn.len() - 1;
    for (jn, (n1, n2)) in coupled_jn[..inner].iter().zip(&coupled_n) {
        // the last character of `pretty_symbol("j%d")`
        let last = |i: &i64| {
            let symb = p.sym.pretty_symbol(&format!("j{i}"), false);
            symb.chars().last().map(String::from).unwrap_or_default()
        };
        let n: Vec<String> = spin::joined(n1, n2).iter().map(last).collect();
        label.push(row![format!("j{}=", n.join(",")), p.print(jn)]);
    }
    sequence(label, text_value(e, "_label_separator"))
}

/// `WignerD._pretty`.
fn wigner_d(e: &Expr, p: &PrettyPrinter) -> Pict {
    let v: Vec<Pict> = e.args().iter().map(|x| p.print(x)).collect();
    let top = &v[0];
    let bot = v[1].right(",").right(&v[2]);
    let pad = top.width().max(bot.width());
    let top = padded(&top.left(" "), pad);
    let bot = padded(&bot.left(" "), pad);
    let zero = |i: usize| py_eq(e.arg(i), &s::zero());
    let (letter, args) = if zero(3) && zero(5) {
        ("d", v[4].clone())
    } else {
        ("D", sequence(v[3..].to_vec(), ","))
    };
    let s = Pict::from(letter.to_string() + &" ".repeat(pad));
    s.above(top).below(bot).right(args.parens(p.sym))
}

/// `TensorProduct._pretty`.
fn tensor_product(e: &Expr, p: &PrettyPrinter) -> Pict {
    let args = e.args();
    if super::tensorproduct::is_combined(e) {
        let v = args.iter().map(|x| {
            let s = joined(x.args().iter().map(|a| p.print(a)), ", ");
            if x.args().len() > 1 {
                s.brackets(p.sym, "{", "}", false)
            } else {
                s
            }
        });
        return joined(v, ", ")
            .left(text_value(&args[0], "lbracket"))
            .right(text_value(&args[0], "rbracket"));
    }
    let v = args.iter().map(|x| {
        let s = p.print(x);
        if x.is_Add() || x.is_Mul() {
            s.parens(p.sym)
        } else {
            s
        }
    });
    joined(v, if p.unicode() { "\u{2a02} " } else { "x " })
}

fn method(class: &str, name: &str, e: &Expr, p: &PrettyPrinter) -> Option<Pict> {
    let sym = p.sym;
    let all = |v: &[Expr]| v.iter().map(|x| p.print(x)).collect::<Vec<_>>();
    let at = |i: usize| p.print(e.arg(i));
    let gate_name = || gate_text(e, "gate_name");
    // `Operator`'s name and the label in parentheses
    let called = || {
        let label = pretty(e, "_print_label_pretty", p).parens(sym);
        pretty(e, "_print_operator_name_pretty", p).right(label)
    };
    Some(match (class, name) {
        ("QExpr", "_pretty") => pretty(e, "_print_contents_pretty", p),
        ("QExpr", "_print_contents_pretty") => pretty(e, "_print_label_pretty", p),
        ("QExpr", "_print_label_pretty") => {
            sequence(all(&qexpr::label(e)), text_value(e, "_label_separator"))
        }

        ("StateBase", "_pretty") => {
            let pform = pretty(e, "_print_contents_pretty", p);
            let [lbracket, rbracket] = brackets(e, pform.height(), p.unicode());
            pform.left(lbracket).right(rbracket)
        }
        ("TimeDepState", "_print_time_pretty") => p.print(e.args().last().expect("a time")),
        ("TimeDepState", "_print_contents_pretty") => {
            let label = pretty(e, "_print_label_pretty", p);
            let time = pretty(e, "_print_time_pretty", p);
            let how = Seq {
                delimiter: ";",
                ..SEQ
            };
            p.print_seq(vec![Item::P(label), Item::P(time)], &how)
        }
        ("IntQubitState", "_print_label_pretty") => {
            let printer = StrPrinter::new(StrSettings::default());
            Pict::from(print(e, "_print_label", &Printer::Str(&printer)))
        }
        ("CoupledSpinState", "_print_label_pretty") => coupled_label(e, p),

        ("Operator", "_print_operator_name_pretty") => Pict::from(e.class_name()),
        ("Operator", "_print_contents_pretty") => {
            if qexpr::label(e).len() == 1 {
                pretty(e, "_print_label_pretty", p)
            } else {
                called()
            }
        }
        ("DifferentialOperator", "_print_pretty") => called(),
        ("IdentityOperator", "_print_contents_pretty") => Pict::from("I"),
        ("OuterProduct", "_pretty") => {
            pretty(e.arg(0), "_pretty", p).right(pretty(e.arg(1), "_pretty", p))
        }
        ("Density", "_print_operator_name_pretty") => Pict::from("\u{3c1}"),
        ("BosonOp" | "FermionOp", "_print_contents_pretty") => {
            if super::boson::is_annihilation(e) {
                at(0)
            } else {
                at(0).pow(sym, &DAGGER.into())
            }
        }
        ("RaisingOp", "_print_contents_pretty") => at(0).pow(sym, &DAGGER.into()),
        ("SpinOpBase", "_print_contents_pretty") => {
            subscript(e.arg(0).to_string(), &text_value(e, "_coord").into())
        }
        ("J2Op", "_print_contents_pretty") => {
            Pict::from(e.arg(0).to_string()).pow(sym, &"2".into())
        }
        ("Rotation", "_print_operator_name_pretty") => {
            Pict::from(if p.unicode() { "\u{211b} " } else { "R " })
        }
        ("WignerD", "_pretty") => wigner_d(e, p),

        ("AntiCommutator", "_pretty") => row![at(0), ",", at(1)].brackets(sym, "{", "}", false),
        ("Commutator", "_pretty") => row![at(0), ",", at(1)].brackets(sym, "[", "]", false),
        ("HBar", "_pretty") => Pict::from(if p.unicode() { "\u{210f}" } else { "hbar" }),
        ("InnerProduct", "_pretty") => {
            let (bra, ket) = (e.arg(0), e.arg(1));
            let b = pretty(bra, "_print_contents_pretty", p);
            let k = pretty(ket, "_print_contents_pretty", p);
            let height = b.height().max(k.height());
            let [lbracket, _] = brackets(bra, height, p.unicode());
            let [cbracket, rbracket] = brackets(ket, height, p.unicode());
            b.left(lbracket).right(cbracket).right(k).right(rbracket)
        }
        ("TensorProduct", "_pretty") => tensor_product(e, p),

        ("Wigner3j", "_pretty") => {
            grid(&[[at(0), at(2), at(4)], [at(1), at(3), at(5)]]).parens(sym)
        }
        ("Wigner6j", "_pretty") => {
            grid(&[[at(0), at(1), at(2)], [at(3), at(4), at(5)]]).brackets(sym, "{", "}", false)
        }
        ("Wigner9j", "_pretty") => grid(&[
            [at(0), at(1), at(2)],
            [at(3), at(4), at(5)],
            [at(6), at(7), at(8)],
        ])
        .brackets(sym, "{", "}", false),
        ("CG", "_pretty") => {
            let bot = sequence(all(&e.args()[..4]), ",");
            let top = sequence(all(&e.args()[4..]), ",");
            let pad = top.width().max(bot.width());
            let (bot, top) = (padded(&bot.left(" "), pad), padded(&top.left(" "), pad));
            let s = Pict::from("C".to_string() + &" ".repeat(pad));
            s.below(bot).above(top)
        }

        ("Gate" | "CNotGate", "_pretty") => {
            subscript(gate_name(), &pretty(e, "_print_label_pretty", p))
        }
        ("CGate", "_pretty") => {
            let controls = sequence(all(&gate::tuple_of(e, "controls")), ",");
            subscript(gate_name(), &controls).right(at(1).parens(sym))
        }
        ("UGate", "_pretty") => subscript(gate_name(), &sequence(all(&gate::targets(e)), ",")),

        ("HilbertSpace", "_pretty") => Pict::from("H"),
        ("ComplexSpace", "_pretty") => Pict::from("C").pow(sym, &at(0)),
        ("L2", "_pretty") => Pict::from("L").pow(sym, &"2".into()),
        ("FockSpace", "_pretty") => Pict::from("F"),
        ("TensorProductHilbertSpace", "_pretty") => {
            let sep = if p.unicode() { " \u{2a02} " } else { " x " };
            spaces(e, sep, p)
        }
        ("DirectSumHilbertSpace", "_pretty") => {
            spaces(e, if p.unicode() { " \u{2295} " } else { " + " }, p)
        }
        ("TensorPowerHilbertSpace", "_pretty") => {
            let exp = at(1).left(if p.unicode() { OTIMES } else { "x" });
            at(0).pow(sym, &exp)
        }
        _ => return None,
    })
}
