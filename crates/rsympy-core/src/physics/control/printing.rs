//! The systems in LaTeX and as pretty text: `_print_TransferFunction` and the
//! others for `sympy.physics.control` in `LatexPrinter` and `PrettyPrinter`.

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, fk, v};
use crate::printing::latex::LatexPrinter;
use crate::printing::obj_from_py;
use crate::printing::precedence::precedence_traditional;
use crate::printing::pretty::PrettyPrinter;
use crate::printing::stringpict::Pict;

fn make(name: &str, args: Vec<Obj>) -> V {
    call(&format!("{}{name}", super::lti::PATH), args, vec![])
}

fn sign(e: &V) -> &'static str {
    if e.attr("sign") == -1 { "+" } else { "-" }
}

pub(super) fn latex(p: &LatexPrinter, e: &Expr) -> Option<String> {
    let me = &v(e);
    let print = |e: V| p.print(&e.expr());
    let join = |sep: &str| {
        let args: Vec<String> = e.args().iter().map(|a| p.print(a)).collect();
        args.join(sep)
    };
    let parenthesize = |a: &Expr| p.parenthesize(a, precedence_traditional(e), false);
    Some(match e.cls() {
        C::TransferFunction | C::PIDController => format!(
            "\\frac{{{}}}{{{}}}",
            print(me.attr("num")),
            print(me.attr("den"))
        ),
        C::Series => {
            let args: Vec<String> = e.args().iter().map(parenthesize).collect();
            args.join(" ")
        }
        C::MIMOSeries => {
            let args = e.args().iter().rev().map(|a| match a.cls() {
                C::MIMOParallel => parenthesize(a),
                _ => p.print(a),
            });
            args.collect::<Vec<String>>().join("\\cdot")
        }
        C::Parallel | C::MIMOParallel => join(" + "),
        C::Feedback => feedback(p, me),
        C::MIMOFeedback => {
            let inverse = make("MIMOSeries", args![me.attr("sys2"), me.attr("sys1")]);
            format!(
                "\\left(I_{{\\tau}} {} {}\\right)^{{-1}} \\cdot {}",
                sign(me),
                print(inverse),
                print(me.attr("sys1"))
            )
        }
        C::TransferFunctionMatrix => {
            format!(
                "{}_\\tau",
                p.print_obj(&obj_from_py(&me.attr("_expr_mat").0))
            )
        }
        _ => return None,
    })
}

/// `den` of `_print_Feedback` in both printers, and the unit system.
fn feedback_denominator(e: &V, of_latex: bool) -> (V, V) {
    let (num, back) = (e.attr("sys1"), e.attr("sys2"));
    let one = make("TransferFunction", args![1, 1, e.attr("var")]);
    // (a PIDController is a TransferFunction)
    let class = |x: &V| match x.expr().cls() {
        C::PIDController => C::TransferFunction,
        c => c,
    };
    let factors = |x: &V| match class(x) {
        C::Series => x.attr("args").items(),
        _ => vec![x.clone()],
    };
    let series = |parts: &[Vec<V>]| {
        let parts = parts.iter().flatten().map(|x| x.0.clone());
        make("Series", parts.collect())
    };
    let (nums, backs) = (factors(&num), factors(&back));
    let around = match (class(&num), class(&back)) {
        (C::Series, C::Series) => series(&[nums, backs]),
        (C::Series, C::TransferFunction) => {
            if back == one {
                series(&[nums])
            } else if !of_latex {
                series(&[nums, backs])
            } else {
                // (SymPy makes a tuple of the two here)
                v(Obj::tuple(args![one, series(&[nums, backs])]))
            }
        }
        _ if num == one => series(&[backs]),
        (C::TransferFunction, C::Series) => series(&[nums, backs]),
        _ if back == one => series(&[nums]),
        _ => series(&[nums, backs]),
    };
    (around, one)
}

/// `_print_Feedback`.
fn feedback(p: &LatexPrinter, e: &V) -> String {
    let (around, one) = feedback_denominator(e, true);
    format!(
        "\\frac{{{}}}{{{} {} {}}}",
        p.print(&e.attr("sys1").expr()),
        p.print(&one.expr()),
        sign(e),
        p.print_obj(&obj_from_py(&around.0))
    )
}

/// `PrettyPrinter._print_<Class>(e)`.
pub(super) fn pretty(p: &PrettyPrinter, e: &Expr) -> Option<Pict> {
    let me = &v(e);
    let print = |e: &V| p.print_obj(&obj_from_py(&e.0));
    let sym = p.sym;
    // s.baseline = s.height()//2
    let centered = |s: Pict| {
        let middle = s.height() / 2;
        s.base(middle)
    };
    let next = |a: Pict, b: Pict| Pict::next(vec![a, b]);
    Some(match e.cls() {
        C::TransferFunction | C::PIDController => {
            let (num, den) = (me.attr("num"), me.attr("den"));
            if num == 1 {
                return Some(print(&v(1)).div(sym, &print(&den)));
            }
            let evaluate = || vec![("evaluate", Obj::Bool(false))];
            let inverse = fk("Pow", args![den, -1], evaluate());
            print(&fk("Mul", args![num, inverse], evaluate()))
        }
        C::Series => {
            let args = e.args().iter().map(|a| p.print(a).parens(sym));
            Pict::mul(sym, args.collect())
        }
        C::MIMOSeries => {
            let args = e.args().iter().rev().map(|a| {
                let s = centered(p.print(a));
                if a.is_cls(C::MIMOParallel) && e.args().len() > 1 {
                    s.parens(sym)
                } else {
                    s
                }
            });
            Pict::mul(sym, args.collect())
        }
        C::Parallel | C::MIMOParallel => {
            let add = |s: Pict, item: &Expr| {
                let mut s = next(centered(Pict::next(vec![s])), " + ".into());
                if item.is_cls(C::TransferFunctionMatrix) && e.is_cls(C::MIMOParallel) {
                    let last = s.height() - 1;
                    s = s.base(last);
                }
                next(s, p.print(item))
            };
            e.args()[1..].iter().fold(p.print(e.arg(0)), add)
        }
        C::Feedback => {
            let (den, one) = feedback_denominator(me, false);
            let unit = centered(Pict::next(vec![print(&one)]));
            let sign = format!(" {} ", sign(me));
            let denom = next(next(unit, sign.into()), print(&den));
            print(&me.attr("sys1")).div(sym, &denom)
        }
        C::MIMOFeedback => {
            let inverse = make("MIMOSeries", args![me.attr("sys2"), me.attr("sys1")]);
            let plant = print(&me.attr("sys1"));
            let loop_ = next(format!("I {} ", sign(me)).into(), print(&inverse));
            let loop_ = next(loop_.parens(sym).base(0), "-1 ".into());
            let mut loop_ = Pict::mul(sym, vec![centered(loop_), " ".into()]);
            if e.arg(0).is_cls(C::TransferFunctionMatrix) {
                let last = loop_.height() - 1;
                loop_ = loop_.base(last);
            }
            next(loop_, plant)
        }
        C::TransferFunctionMatrix => {
            let mat = print(&me.attr("_expr_mat"));
            let last = mat.height() - 1;
            let subscript = if p.unicode() { "\u{3c4}" } else { "{t}" };
            mat.base(last).right(subscript)
        }
        C::StateSpace => {
            let [a, b, c, d] = ["_A", "_B", "_C", "_D"].map(|name| me.attr(name));
            let mat = f("BlockMatrix", args![vec![vec![a, b], vec![c, d]]]);
            print(&mat.attr("blocks"))
        }
        _ => return None,
    })
}
