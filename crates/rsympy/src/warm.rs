//! What a program can do before its first calculation.

use crate::{Parser, Result, diff, equivalent, factor, integrate, latex, parse, solve, symbol};

/// For the start of an application: does in the background what the first
/// calculations would wait for, and returns at once.
///
/// After a restart of the machine the system reads the parts of the program
/// that are used from the disk, and the first answer waits for that: 16 to 40
/// ms instead of 0.3 to 2.5 ms. This reads and marks one answer of each usual
/// kind in a thread of its own. No answer depends on it.
///
/// ```
/// rsympy::warm_up();
/// ```
pub fn warm_up() {
    let work = || {
        // (nobody waits for these answers)
        let _ = usual();
    };
    // (without a thread for it the first call takes longer, no more)
    let _ = std::thread::Builder::new()
        .name("rsympy warm-up".into())
        .spawn(work);
}

/// One calculation of each usual kind.
pub(crate) fn usual() -> Result<()> {
    let x = symbol("x");
    let right = parse("(x + 1)/2")?;
    let reader = || {
        Parser::new()
            .only(["x"])
            .implicit_multiplication()
            .exact_decimals()
    };
    for answer in [
        reader().parse("0.5x + 1/2")?,
        reader().parse_latex(r"\frac{x + 1}{2}")?,
    ] {
        equivalent(&right, answer)?;
    }
    let parabola = parse("x**2 - 5*x + 6")?;
    latex(factor(&parabola)?)?;
    for root in solve(&parabola, &x)? {
        latex(root)?;
    }
    let f = parse("x*sin(x) + sqrt(x)")?;
    latex(diff(&f, &x)?)?;
    latex(integrate(&f, &x)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    /// Else the first answers would wait again, and nobody would notice.
    #[test]
    fn nothing_of_it_fails() {
        super::usual().expect("no error");
    }
}
