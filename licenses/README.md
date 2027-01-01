# Notices of the code that rsympy translates

rsympy is written in Rust, but much of it follows the source of other programs
line by line, and some Python sources of SymPy, mpmath, NumPy and SciPy are
carried as they are.
Their licences allow that and ask for their notices, which are here. rsympy's
own licence is in the root of the repository.

| Program | What of it | Where | Licence |
|---|---|---|---|
| [SymPy](SYMPY) 1.14, with parts of Diofant, multipledispatch and latex2sympy | everything that is not named below | all crates | BSD, MIT (latex2sympy) |
| [mpmath](MPMATH) 1.3 | numbers of any precision and their functions | `rsympy-mpf`, `rsympy-core/src/parsing/core/mp*.rs` | BSD |
| [CPython](CPYTHON) 3.13 | parser and tokenizer, `list.sort`, the order of sets, hashes, `math`, `cmath`, `random` | `parsing/{lexer,parser}.rs`, `compare.rs`, `py.rs`, `combinatorics/pyset.rs`, `parsing/core/pyhash.rs`, `parsing/lambdify/{math,cmath}.rs` of `rsympy-core`; `rsympy-num/src/{int,random}.rs`; `rsympy-mpf/src/pyfloat.rs` | PSF |
| [ANTLR](ANTLR) 4.11 | the runtime of generated parsers | `rsympy-core/src/parsing/frontends/antlr` | BSD |
| [Lark](LARK) 1.3 | the Earley parser | `rsympy-core/src/parsing/frontends/lark` | MIT |
| NumPy, and what it contains (Mersenne Twister, PCG64, LAPACK, fdlibm) | arrays, random numbers, linear algebra; some of its own Python code, carried as it is | `rsympy-numpy`, `rsympy-core/src/parsing/numpy/generated_copied.py`, [LICENSE-NUMPY](../crates/rsympy-numpy/LICENSE-NUMPY) | BSD and alike |
| SciPy, and what it contains (Cephes, xsf, Boost, MINPACK, ODEPACK, QUADPACK, L-BFGS-B, SLSQP) | special functions, integration, differential equations, roots, minima, fitting; its own Python code for these, carried as it is | `rsympy-scipy`, `rsympy-core/src/parsing/scipy/copied`, [LICENSE-SCIPY](../crates/rsympy-scipy/LICENSE-SCIPY) | BSD and alike |
| Matplotlib, and what it contains or uses (Agg 2.4, ContourPy, the fonts DejaVu, STIX and BaKoMa) | plots, PNG and SVG files | `rsympy-matplotlib`, `rsympy-core/src/parsing/matplotlib`, [LICENSE-MATPLOTLIB](../crates/rsympy-matplotlib/LICENSE-MATPLOTLIB) | Matplotlib's (as PSF), BSD, OFL (STIX) and alike |

The packages from crates.io that a program with rsympy contains are in
[CRATES](CRATES). After a new dependency, add it there:
`cargo tree -p rsympy -e normal --prefix none | sort -u` lists them.

**A program that you give to others** has to carry these notices. All of them
are in one text, `rsympy::NOTICES`: write it into a file beside the program, or
show it where your program tells about itself.

What was changed: all of it is rewritten in Rust, in parts, or for the carried
Python sources cut to what is needed.

Code under the GPL or LGPL (glibc, GMP, FLINT, MPFR, GSL, PARI and others) must
not be followed, also not "only the steps". Where an answer depends on such a
library, write the function from its mathematics and compare the answers.
