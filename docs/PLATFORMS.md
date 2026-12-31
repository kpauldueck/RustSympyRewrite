# Where rsympy runs

## A calculator in the browser, from nothing

These steps end with a page that calculates `integrate(x*sin(x), x)` and
whatever else is typed, on the reader's own computer and without a server that
calculates. On Windows, type them into Git Bash.

1. Install Rust as <https://rustup.rs> says, and Python 3 for step 4 if it is
   not there.
2. Fetch what Rust needs for browsers (once):

       rustup target add wasm32-unknown-unknown
       rustup component add rust-src
       cargo install wasm-bindgen-cli --version 0.2.132

3. In the directory of this repository, build the page. The first time takes
   about ten minutes and 6 GB of memory:

       sh examples/browser/build.sh

4. Start a small web server, because browsers do not load such pages from
   files, and open <http://localhost:8000>:

       python3 -m http.server 8000 --directory examples/browser

To put it on a website, copy the directory `examples/browser` without `src` and
`target` to it. Only for that, make the first download smaller (13 MB becomes
6 MB): install [Node.js](https://nodejs.org) 24 or newer and `wasm-split` from
[Binaryen](https://github.com/WebAssembly/binaryen/releases), then run

    node examples/browser/split.mjs

In an app of your own, `examples/browser/calc.js` is what the page calls:
`await calc("evaluated", "integrate(x**2, x)")`. What follows is for whoever
wants to know more.

## What was tried

rsympy is written in safe Rust without C libraries, so it goes wherever Rust
goes. What was tried, on 31 December 2026 with Rust 1.97 (`./ci.sh` does not
repeat it, except for the first line):

| System | State |
|---|---|
| Linux, x86-64 | the one that all of `./ci.sh` checks |
| Linux, x86, 32 bits (`i686-unknown-linux-musl`) | run: SymPy's test suite and 1,167 random problems, one of which took too long |
| Windows, x86-64 (`x86_64-pc-windows-gnu`) | run in Wine: 787 random problems, `homework.rs` |
| Linux, ARM, 64 bits (`aarch64-unknown-linux-musl`) | run in QEMU: 326 random problems, `homework.rs` |
| Browsers (`wasm32-unknown-unknown`) | run in Chromium 159: `examples/browser`; the same program in Node.js 24 (Chrome's engine) with 1,018 random problems, 6 of which took too long, and in Bun 1.4 (Safari's engine) with 259 |
| WebAssembly outside browsers (`wasm32-wasip1`) | run in Node.js 24 and Bun 1.4 on an earlier version of the same day |
| macOS, ARM (`aarch64-apple-darwin`) | only compiled (`cargo check`): nobody had a Mac |

Not tried: Android and iOS, Firefox, `x86_64-pc-windows-msvc`, and machines
that store the high byte first.

The random problems (`oracle/fuzz.py`) had the same answers as on x86-64 Linux,
to the letter, except for `hash()` of numbers, which is arbitrary. Of the 11,183
tests of SymPy's suite that pass there, 11,168 pass with 32 bits. One of the
other 15 needs more than its 90 seconds. The rest compute with machine floats,
mostly the points of plots, and differ in the last digit: `sin`, `exp` and
their like come from the C library of the system (here musl instead of glibc),
and each rounds them in its own way. Python takes them from there too, so SymPy
should differ likewise (not tried). What `evalf` computes does not depend on it.

## Browsers

`examples/browser` is a page with a web worker that runs rsympy; its
`build.sh` builds it. What is special there:

- **Errors have to unwind.** rsympy passes SymPy's exceptions on by unwinding,
  and Rust's standard library for browsers comes without it. So it is built
  again, from the component `rust-src`:

      RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Cpanic=unwind" cargo build --release \
          --target wasm32-unknown-unknown -Zbuild-std=std,panic_unwind

  `-Zbuild-std` is not a stable option of Cargo. A nightly Rust takes it, and
  with `RUSTC_BOOTSTRAP=1` so does the stable one, though nobody promises that.
  This ends when Rust ships that library with unwinding, or makes `build-std`
  stable; the [page of the target][wasm] knows of no concrete plans for the
  first.
  With nothing but stable options it goes through Emscripten
  (`wasm32-unknown-emscripten`, which unwinds as it comes): `homework.rs` and
  20 problems had the same answers there, size and speed are about the same. But
  Emscripten should be the version that Rust's own library was built with (6.0.2
  worked for Rust 1.97), and calls from JavaScript have to be written by hand.

[wasm]: https://doc.rust-lang.org/stable/rustc/platform-support/wasm32-unknown-unknown.html

- **The browser must not be too old.** V8 12.4 (Chrome 124 and Node.js 22, from
  2024) crashes while it collects garbage during such an error. V8 13.6 (Chrome
  136 and Node.js 24, from 2025) does not.
- **There is no thread for calculations.** They run on the calling thread, so
  call from a web worker, or the page stands still meanwhile.
- **There is no clock.** Time limits only work after
  `rsympy::set_clock`, as in the example. A step that does not look
  at the clock cannot be left alone as on other systems. To be sure, end the
  worker from the page after a while.
- **The stack is small.** The engine gives calls about a megabyte, and nobody
  can ask how much is left. Expressions with 300 levels were fine. With 1,000
  levels some functions fill it: JavaScript gets a `RangeError`, and the program
  has stopped in the middle, so its memory must not be used again. The example
  starts a new worker then. Long before that, text nested in more than about 50
  brackets is a `RecursionError`.
- **Size.** The whole program has 48 MB; a server sends it in 13 MB with gzip,
  and in 9 MB with brotli at its highest level. `opt-level = 3` instead of
  `"s"` makes it a quarter larger. There is no single large thing in it to leave
  out: reading text and calling SymPy's functions by name is a quarter, data a
  sixth, physics a sixteenth.
- **Two parts.** `examples/browser/split.mjs` cuts the finished program in two:
  the functions that the problems in `problems.txt` call, and the rest. The page
  loads 6.0 MB (gzip) or 4.4 MB (brotli) first, and the other 8.0 or 5.2 MB only
  if a problem needs it, by itself and once. Of 517 other homework problems, 23
  did. If the second part cannot be loaded, that problem ends with an error that
  says so. The time limit does not count the download. An app that asks for
  other things puts its own problems in that file, and it has to be done again
  for each version.
- **Speed.** Loading takes 0.3 seconds from the same machine. Each part of the
  program is slow the first time, because the browser still compiles it: 20
  different school problems took 0.6 seconds in all, where the Linux program
  takes 25 ms. The same problems again take about 130 ms, 5 times as long as on
  Linux (measured while the machine was busy).

## For who works on rsympy

- A `usize` can have 32 bits: `i * i` for `i: usize` overflows, silently in a
  release build. Count in `u64` where values are more than indices.
- A word of `dashu_int` can have 32 bits as well: use
  `rsympy_num::limbs::{words_of, of_words}` instead of `as_words` and
  `from_words`.
- Take `Instant` from `rsympy_num::clock`, and a large stack from
  `crate::stack::with_room` in the core: the ones in `std` do not exist in browsers.
- The suite with 32 bits needs nothing but Rust's own linker and takes a
  few minutes. Overflow checks make silent mistakes loud:

      export CARGO_TARGET_I686_UNKNOWN_LINUX_MUSL_LINKER=rust-lld
      export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
      RSYMPY_SUITE=all cargo test --release -p rsympy --test suite \
          --target i686-unknown-linux-musl

- `examples/ask.rs` works everywhere, so `oracle/fuzz.py` can ask any build:
  set `RSYMPY_ASK` to a script that starts it in Wine, Node.js or an emulator.
