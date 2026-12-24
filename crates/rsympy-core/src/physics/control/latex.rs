//! LaTeX of the systems: `LatexPrinter._print_TransferFunction` and the
//! others for `sympy.physics.control`.

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, v};
use crate::printing::latex::LatexPrinter;
use crate::printing::obj_from_py;
use crate::printing::precedence::precedence_traditional;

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

/// `_print_Feedback`.
fn feedback(p: &LatexPrinter, e: &V) -> String {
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
    format!(
        "\\frac{{{}}}{{{} {} {}}}",
        p.print(&num.expr()),
        p.print(&one.expr()),
        sign(e),
        p.print_obj(&obj_from_py(&around.0))
    )
}
