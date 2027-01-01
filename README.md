# rsympy

[SymPy](https://www.sympy.org) 1.14 rewritten in Rust: it reads formulas,
simplifies, solves, differentiates, integrates, compares answers and prints
LaTeX. The aim is the same answer as SymPy to every question, except where SymPy
is [proved to be wrong](docs/SYMPY_MISTAKES.md); one switch brings its mistakes
back. It needs no Python. It is about 16 times as fast as SymPy on short random
problems and 25 times on heavy ones ([how that was measured](docs/PERFORMANCE.md)).

```rust
use rsympy::{Parser, equivalent, latex, parse, solve, symbol};

fn main() -> Result<(), rsympy::Error> {
    let key = parse("(x + 1)/2")?;
    let answer = Parser::new().implicit_multiplication().only(["x"]).parse("0.5x + 1/2")?;
    assert!(equivalent(&answer, &key)?);

    let roots = solve(parse("x**2 - 2")?, symbol("x"))?;
    assert_eq!(latex(&roots[1])?, r"\sqrt{2}");
    Ok(())
}
```

## Use it

It is not on crates.io. In the `Cargo.toml` of your program:

```toml
[dependencies]
rsympy = { path = "../RustSympyRewrite/crates/rsympy" }

[profile.dev.package."*"]
debug = false       # 0.8 GB on the disk instead of 4.7 GB
```

or by git, which downloads 440 MB, mostly data of our tests:

```toml
rsympy = { git = "https://github.com/kpauldueck/RustSympyRewrite" }
```

It needs Rust 1.97.

The first build takes 2.5 minutes, with `--release` 8 minutes, on 4 processors;
6 to 7 GB of memory have to be free. After that only your program is built, in
seconds. A program is 64 MB if it is stripped.

- [docs/API.md](docs/API.md): the functions, errors, time limits, what it costs,
  what to do with texts of strangers. `cargo doc -p rsympy --no-deps --open`
  shows each function with an example.
- [docs/MOVING.md](docs/MOVING.md): from SymPy to rsympy, Python and Rust side by
  side.
- [docs/PLATFORMS.md](docs/PLATFORMS.md): Windows, ARM, 32 bits, and browsers.
- [docs/SCIENCE.md](docs/SCIENCE.md): what works, what is slow and what is not
  there for scientific work.
- [docs/SYMPY_MISTAKES.md](docs/SYMPY_MISTAKES.md): where SymPy is wrong, how we know,
  and what fixing it takes.
- Programs to copy from: [homework.rs](crates/rsympy/examples/homework.rs) marks
  answers, [steps.rs](crates/rsympy/examples/steps.rs) finds the first wrong line
  of a solution, [pendulum.rs](crates/rsympy/examples/pendulum.rs) derives
  equations of motion and simulates them.

A program that you give to others has to carry the licences of SymPy, NumPy and
the rest: they are the text `rsympy::NOTICES`.

## What is not there

What rsympy cannot do yet is an `Error::NotPorted`, never a guess.

- Of SymPy's own 12,482 tests, 11,156 pass and none gives a wrong answer; 33 are
  not ported. The others cannot be compared: they need packages that are not
  there, or Python itself, or SymPy expects them to fail.
- NumPy, SciPy and Matplotlib: what SymPy uses, and SciPy's common solvers, fitting
  and minimizers ([docs/SCIENCE.md](docs/SCIENCE.md)).
- Compiling the code that SymPy generates (`autowrap`), and windows with plots.

## Check it

`./ci.sh` runs everything that has to hold: format, lints, tests, and whether the
stored answers are still SymPy's. It needs Python 3.13 and installs SymPy into
`.venv` by itself. `./ci.sh suite`, `direct`, `docs` and `api` compare more with
SymPy; the head of [ci.sh](ci.sh) says what each does. Nothing runs on GitHub
unless started there by hand.

To work on rsympy itself, begin with [docs/PORTING.md](docs/PORTING.md). The
crates are layers: `rsympy-num`, `-ntheory`, `-mpf` and `-poly` (numbers and
polynomials), `-core` and `-solvers` (SymPy), `-numpy`, `-scipy` and
`-matplotlib` (what it uses of those), and `rsympy`, the one to use.

## Licence

[MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), as you like. The notices of
the programs whose code it follows are in [licenses](licenses/README.md).
